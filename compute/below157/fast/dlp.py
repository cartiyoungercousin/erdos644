"""LP=dlp: replace HiGHS in the certifying engine (cert.CertLP) by the dense dual simplex in dlp.cpp.
Every closure is certified exactly by the same routine as before; if the certificate fails, HiGHS is asked instead.
The search tree differs from the HiGHS one (other dual vectors), so node counts and survivor points differ."""
import ctypes as C, os, subprocess
from fractions import Fraction as Fr
import numpy as np, highspy
import cert, eng
from eng import X

here = os.path.dirname(os.path.abspath(__file__))
so = os.path.join(here, 'libdlpcover.so'); src = os.path.join(here, 'dlp.cpp')
if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
    subprocess.check_call(['g++', '-O3', '-mavx2', '-mfma', '-shared', '-fPIC', '-o', so + '.%d' % os.getpid(), src])
    os.replace(so + '.%d' % os.getpid(), so)
lib = C.CDLL(so)
P = C.c_void_p; I = C.c_int; D = C.c_double
def _f(name, res, *args):
    f = getattr(lib, name); f.restype = res; f.argtypes = list(args); return f
lp_new = _f('lp_new', P, I); lp_free = _f('lp_free', None, P); lp_col = _f('lp_col', None, P)
lp_row = _f('lp_row', None, P, I, P, P, D); lp_trunc = _f('lp_trunc', None, P, I, I)
lp_solve = _f('lp_solve', I, P, D, P, P, P); lp_min = _f('lp_min', I, P, I, P, P, D, P, P)
RULE = int(os.environ.get('DRULE', '1'))
MAXC, MAXR = 4000, 20000
STATS = dict(fallback=0)
CHECKPT = bool(os.environ.get('CHECKPT'))
if CHECKPT:
    import atexit; atexit.register(lambda: print('open-node points, worst row violation:', STATS.get('worst_row_violation')))

class _Info:
    def __init__(s, v): s.objective_function_value = v
class _Shim:
    def __init__(s, lp): s.lp = lp
    def getInfo(s): return _Info(s.lp.ob)

class DLP(cert.CertLP):
    def __init__(s, t0, thi=165.0):
        s.p = lp_new(RULE); s.nb = 0
        s.xb = (D * MAXC)(); s.yb = (D * MAXR)(); s.vb = D()
        s.xa = np.frombuffer(s.xb); s.ya = np.frombuffer(s.yb)
        super().__init__(t0, thi)
        s.h = _Shim(s); s.ob = 0.0; s.stop = t0 - 2e-7
    def __del__(s):
        if getattr(s, 'p', None): lp_free(s.p)
    def col(s, lo=0.0, hi=None):
        if s.nc: lp_col(s.p)
        s.nc += 1; assert s.nc < MAXC
        return X({s.nc - 1: 1.0})
    def ge0(s, e):
        s.R.append((tuple(e.c.items()), e.k, s.cur))
        n = len(e.c)
        lp_row(s.p, n, (I * n)(*e.c.keys()), (D * n)(*e.c.values()), e.k); s.nr += 1; assert s.nr < MAXR
    def trunc(s, nr, nc):
        del s.R[nr:]
        s.nr = min(s.nr, nr); s.nc = min(s.nc, nc)
        lp_trunc(s.p, s.nr, s.nc)
    def pt(s): return s.xa[:s.nc].copy()
    def _highs(s):
        """fresh HiGHS model of the current rows: the original closed() on it"""
        STATS['fallback'] += 1
        h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1); h.setOptionValue('presolve', 'off')
        E = np.array([], dtype=np.int32); Ev = np.array([], dtype=float)
        for j in range(s.nc): h.addCol(0.0, 0.0, 165.0 if j == 0 else highspy.kHighsInf, 0, E, Ev)
        h.changeObjectiveSense(highspy.ObjSense.kMaximize); h.changeColCost(0, 1.0)
        for cs, k, sl in s.R:
            h.addRow(-k, highspy.kHighsInf, len(cs), np.array([c for c, _ in cs], np.int32), np.array([a for _, a in cs], float))
        h.run(); return h
    def closed(s):
        st = lp_solve(s.p, s.stop, C.byref(s.vb), s.xb, s.yb)
        ob = s.vb.value
        if st == 0 and ob >= s.t0 - 1e-7:
            s.ob = ob
            if CHECKPT:
                x = s.xa
                STATS['worst_row_violation'] = max(STATS.get('worst_row_violation', 0.0), -min(k + sum(a * x[c] for c, a in cs) for cs, k, _ in s.R), -float(x[:s.nc].min()))
            return None
        if st != 3:
            y = s.ya[:s.nr]
            ok, b = s._cert(y, st == 1, Fr(0))
            if ok:
                s.ncert += 1
                if st != 1 and (s.worst is None or b > s.worst): s.worst = b
                return cert.mask_of(y > 1e-9)
        h = s._highs(); m = h.getModelStatus()
        if m == highspy.HighsModelStatus.kOptimal:
            ob = h.getInfo().objective_function_value
            sol = h.getSolution()
            if ob >= s.t0 - 1e-7:
                s.ob = ob; s.xa[:s.nc] = sol.col_value; return None
            y = np.array(sol.row_dual); inf = False
        elif m == highspy.HighsModelStatus.kInfeasible:
            _, has, ray = h.getDualRay(); inf = True
            y = np.array(ray) if has else np.zeros(s.nr)
        else:
            s.ob = s.t0; return None          # undetermined: the node stays open
        ok, b = s._cert(y, inf, Fr(0))
        if not ok and inf: ok = s._aux_cert(Fr(0)); y = np.ones(s.nr)
        s.ncert += 1
        if not ok: s.nfail += 1; s.fails.append(('dlp', float(ob)))
        elif not inf and (s.worst is None or b > s.worst): s.worst = b
        return cert.mask_of(np.abs(y) > 1e-9)
    def minexpr2(s, e):
        n = len(e.c); s.lastlb = None
        st = lp_min(s.p, n, (I * n)(*e.c.keys()), (D * n)(*e.c.values()), s.t0, C.byref(s.vb), s.yb)
        y = s.ya[:s.nr]
        if st == 0:
            s.lastlb = s._lbf(s, e, y)
            return (s.vb.value + e.k, cert.mask_of(y > 1e-9))
        if st == 1:
            s.lastinf = s._cert(y, True, s.t0F)[0]
            if not s.lastinf: s.lastinf = s._aux_cert(s.t0F)
            return (None, cert.mask_of(y > 1e-9) if y.any() else (1 << s.nr) - 1)
        STATS['fallback'] += 1
        return (-1e9, (1 << s.nr) - 1)      # undetermined: forces a sign split

def _lb_fraction(s, e, y):
    """the original lower-bound computation of cert.minexpr2, on Fractions"""
    best = None
    for sign in (1, -1):
        rr, K, Ys = s._combo(y, sign)
        d = {c: Fr(v) for c, v in e.c.items()}
        for c, v in rr.items(): d[c] = d.get(c, Fr(0)) - v
        lb = -s._maxbox({c: -v for c, v in d.items()}, s.t0F, Fr(165)) + Fr(e.k) - K - Ys
        best = lb if best is None else max(best, lb)
    return best

VSTATS = dict(cert=0, lb=0, mismatch=0)

def apply():
    import speedup
    DLP._lbf = staticmethod(speedup._lb)
    if os.environ.get('VERIFY'):
        fast_cert = DLP._cert
        def both(s, y, inf, tlo):
            a = fast_cert(s, y, inf, tlo); b = s._cert_fraction(y, inf, tlo)
            VSTATS['cert'] += 1; VSTATS['mismatch'] += a != b
            return b
        def both_lb(s, e, y):
            a = speedup._lb(s, e, y); b = _lb_fraction(s, e, y)
            VSTATS['lb'] += 1; VSTATS['mismatch'] += a != b
            return b
        DLP._cert = both; DLP._lbf = staticmethod(both_lb)
        import atexit; atexit.register(lambda: print('VERIFY against original Fraction code:', VSTATS))
    cert.Solver7.mklp = lambda s, t0: DLP(t0)
