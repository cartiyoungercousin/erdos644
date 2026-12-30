# Requests and covering patterns used here are those of F. Moreno Ruiz's 157k/187 proof or variants of them.
# The upper gap and requests R, N, D, O are due to L. Lopez Sanz (direction) and OpenAI Codex, erdos-644-adaptive, sixth note.
"""Search that builds a certificate tree in exactly the semantics of the Lean checker.
usage: python3 gen.py out.pkl [maxsec]
Rows are integer linear forms >= 0 over non-negative integer variables (all <= k); var 0 = T, var 1 = k."""
import sys, os, time, pickle, itertools, ctypes as C
from fractions import Fraction as Fr
from math import gcd
import numpy as np, highspy
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'genlib2'))
from eng import X, col, T, S, Sum, Clique, It, Split, Survivor, f, XM, H0
import strat, strat2, nstrat
from pats import Lib

# ------------------------------------------------------------------ constants of the theorem
TNUM = int(os.environ.get('TNUM', '156700'))   # the budget of the theorem, in units of k/187000
T1N, T1D = TNUM - 1, 187000          # T >= T1 k - 1,  T <= T1 k
ETAD = 187000                      # covers must exceed |v| (T + k/ETAD)
KMIN = 10 ** 12
DELTA = 10 ** 6
STOP = T1N / 1000 - 1.5e-5            # LP (k = 187): node closed if max T < STOP
CK = 1                             # column of k

# ------------------------------------------------------------------ rows
class Row:
    __slots__ = ('c', 'k', 'scale', 'lp', 'tag')

    def __init__(s, c, k, scale=None, lp=True, tag=''):
        s.c = {a: b for a, b in c.items() if b}
        s.k = k
        s.scale = scale or max([1] + [abs(v) for v in s.c.values()])
        s.lp = lp
        s.tag = tag

    def neg(s, strict=1):
        return Row({a: -b for a, b in s.c.items()}, -s.k - strict, s.scale, s.lp, 'neg')


def introw(e, scale=None, lp=True, tag=''):
    """X expression e >= 0 -> integer row (multiplied by the lcm of denominators)"""
    d = e.k.denominator
    for v in e.c.values():
        d = d * v.denominator // gcd(d, v.denominator)
    return Row({a: int(v * d) for a, v in e.c.items()}, int(e.k * d), scale * d if scale else None, lp, tag)


def combine(cert):
    c = {}
    k = 0
    for r, m in cert:
        for a, b in r.c.items():
            c[a] = c.get(a, 0) + m * b
        k += m * r.k
    return c, k


def check(cert):
    c, k = combine(cert)
    A = c.get(CK, 0) + sum(v for a, v in c.items() if a != CK and v > 0)
    return A <= 0 and A * KMIN + k < 0

# ------------------------------------------------------------------ LP
_lib = C.CDLL(os.path.join(here, 'libdlpcover.so'))
_P = C.c_void_p; _I = C.c_int; _D = C.c_double
def _f(name, res, *args):
    g = getattr(_lib, name); g.restype = res; g.argtypes = list(args); return g
lp_new = _f('lp_new', _P, _I); lp_free = _f('lp_free', None, _P); lp_col = _f('lp_col', None, _P)
lp_row = _f('lp_row', None, _P, _I, _P, _P, _D); lp_trunc = _f('lp_trunc', None, _P, _I, _I)
lp_solve = _f('lp_solve', _I, _P, _D, _P, _P, _P); lp_min = _f('lp_min', _I, _P, _I, _P, _P, _D, _P, _P)
MAXC, MAXR = 6000, 30000
STATS = dict(solve=0, fallback=0, exact=0, exactfail=0, cert=0)


class LP:
    def __init__(s, rule):
        s.p = lp_new(rule)
        s.nc = 1
        s.R = []            # all rows (Lean order)
        s.pos = {}          # id(row) -> index in R
        s.L = []            # LP rows: (Row or None)
        s.xb = (_D * MAXC)(); s.yb = (_D * MAXR)(); s.vb = _D()
        s.xa = np.frombuffer(s.xb); s.ya = np.frombuffer(s.yb)
        s.newcol()                                   # k
        s._push({CK: 1.0}, -187.0, None)
        s._push({CK: -1.0}, 187.0, None)
        s.ob = 0.0

    def newcol(s):
        lp_col(s.p); s.nc += 1
        assert s.nc < MAXC
        return s.nc - 1

    def _push(s, c, k, row):
        n = len(c)
        lp_row(s.p, n, (_I * n)(*c.keys()), (_D * n)(*c.values()), k)
        s.L.append(row)
        assert len(s.L) < MAXR

    def mask(s, rows):
        m = 0
        for r in rows:
            i = s.pos.get(id(r))
            if i is not None:
                m |= 1 << i
        return m

    def add(s, row):
        s.pos[id(row)] = len(s.R)
        s.R.append(row)
        if row.lp:
            s._push({a: b / row.scale for a, b in row.c.items()}, 0.0, row)

    def mark(s):
        return (len(s.R), len(s.L), s.nc)

    def trunc(s, m):
        nr, nl, nc = m
        for r in s.R[nr:]:
            del s.pos[id(r)]
        del s.R[nr:]
        del s.L[nl:]
        s.nc = nc
        lp_trunc(s.p, nl, nc)

    def pt(s):
        return s.pta.copy()

    # ---- fallback with HiGHS on the same LP
    def _highs(s, objc, sense_max, tlo):
        h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1)
        E = np.array([], dtype=np.int32); Ev = np.array([], dtype=float)
        for j in range(s.nc):
            h.addCol(0.0, tlo if j == 0 else 0.0, 165.0 if j == 0 else highspy.kHighsInf, 0, E, Ev)
        for row in s.L:
            if row is None:
                continue
            h.addRow(-0.0, highspy.kHighsInf, len(row.c), np.array(list(row.c), np.int32),
                     np.array([v / row.scale for v in row.c.values()], float))
        h.addRow(187.0, 187.0, 1, np.array([CK], np.int32), np.array([1.0]))
        for a, v in objc.items():
            h.changeColCost(a, v)
        h.changeObjectiveSense(highspy.ObjSense.kMaximize if sense_max else highspy.ObjSense.kMinimize)
        h.run()
        return h

    def rowduals(s, y):
        """dlp duals (per LP row) -> list of (Row, float weight on the unscaled integer row)"""
        out = []
        for i in np.nonzero(y[:len(s.L)] > 1e-11)[0]:
            row = s.L[i]
            if row is not None:
                out.append((row, float(y[i]) / row.scale))
        return out

    def solve(s):
        """returns None if open (s.pta set), else list (row, weight) of dual support"""
        STATS['solve'] += 1
        st = lp_solve(s.p, STOP, C.byref(s.vb), s.xb, s.yb)
        ob = s.vb.value
        if st == 0 and ob >= STOP:
            s.ob = ob
            s.pta = s.xa[:s.nc].copy()
            return None
        if st in (0, 1, 2):
            return s.rowduals(s.ya)
        STATS['fallback'] += 1
        h = s._highs({0: 1.0}, True, 0.0)
        m = h.getModelStatus()
        if m == highspy.HighsModelStatus.kOptimal:
            sol = h.getSolution()
            if h.getInfo().objective_function_value >= STOP:
                s.ob = h.getInfo().objective_function_value
                s.pta = np.array(sol.col_value)
                return None
            lr = [r for r in s.L if r is not None]
            return [(r, abs(v) / r.scale) for r, v in zip(lr, sol.row_dual) if abs(v) > 1e-11]
        if m == highspy.HighsModelStatus.kInfeasible:
            _, has, ray = h.getDualRay()
            lr = [r for r in s.L if r is not None]
            if has:
                return [(r, abs(v) / r.scale) for r, v in zip(lr, ray) if abs(v) > 1e-11]
            return [(r, 1.0 / r.scale) for r in lr]
        s.ob = 187.0
        raise RuntimeError('lp failed %s' % m)

    def minimise(s, e):
        """min of X expression e over the rows with T >= T1; None if infeasible"""
        n = len(e.c)
        st = lp_min(s.p, n, (_I * n)(*e.c.keys()), (_D * n)(*[float(v) for v in e.c.values()]), STOP,
                    C.byref(s.vb), s.yb)
        if st == 0:
            return s.vb.value + float(e.k)
        if st == 1:
            return None
        STATS['fallback'] += 1
        h = s._highs({a: float(v) for a, v in e.c.items()}, False, STOP)
        m = h.getModelStatus()
        if m == highspy.HighsModelStatus.kOptimal:
            return h.getInfo().objective_function_value + float(e.k)
        if m == highspy.HighsModelStatus.kInfeasible:
            return None
        return -1e9


R0 = None       # the two rows bounding T, set at the root
R1 = None


def fix_T(cert):
    """make the coefficient of T in the combination non-positive-useful: add T>=T1k-1 or T<=T1k"""
    c, _ = combine(cert)
    t = c.get(0, 0)
    if t < 0:
        m = (-t) // R0.c[0]
        if m:
            cert = cert + [(R0, m)]
    elif t > 0:
        m = -((-t) // T1D)
        cert = cert + [(R1, m)]
    return cert


def from_duals(dual, N=10 ** 15):
    cert = [(r, int(round(w * N))) for r, w in dual]
    cert = [(r, m) for r, m in cert if m > 0]
    cert = fix_T(cert)
    if check(cert):
        return cert
    return None


def reduce_cert(cert):
    g = 0
    for _, m in cert:
        g = gcd(g, m)
    return [(r, m // g) for r, m in cert] if g > 1 else cert


def exact_cert(rows, goals):
    """find non-negative integer multipliers on rows+goals (goal weights sum > 0) passing check(); None if none"""
    STATS['exact'] += 1
    allr = rows + goals
    n = len(allr)
    cols = sorted({a for r in allr for a in r.c} - {CK})
    ci = {a: i for i, a in enumerate(cols)}
    m = len(cols)
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1)
    h.setOptionValue('primal_feasibility_tolerance', 1e-10); h.setOptionValue('dual_feasibility_tolerance', 1e-10)
    E = np.array([], dtype=np.int32); Ev = np.array([], dtype=float)
    sc = [float(r.scale) for r in allr]
    for i, r in enumerate(allr):
        h.addCol((r.c.get(CK, 0) + r.k * 1e-3) / sc[i], 0.0, highspy.kHighsInf, 0, E, Ev)
    for j in range(m):
        h.addCol(1.0, 0.0, highspy.kHighsInf, 0, E, Ev)
    rowsm = [dict() for _ in range(m + 2)]
    for i, r in enumerate(allr):
        for a, v in r.c.items():
            if a == CK:
                rowsm[m][i] = v / sc[i]
            else:
                rowsm[ci[a]][i] = v / sc[i]
    for j in range(m):
        rowsm[j][n + j] = -1.0
        rowsm[m][n + j] = 1.0
    for i in range(len(rows), n):
        rowsm[m + 1][i] = 1.0
    for q, d in enumerate(rowsm):
        lo, hi = (1.0, 1.0) if q == m + 1 else (-highspy.kHighsInf, 0.0)
        h.addRow(lo, hi, len(d), np.array(list(d), np.int32), np.array(list(d.values()), float))
    h.addRow(-highspy.kHighsInf, 1e7, n, np.arange(n, dtype=np.int32), np.ones(n))
    h.run()
    if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        # a tight system can be reported infeasible: allow a tiny excess, the exact test still decides
        h.changeRowBounds(m, -highspy.kHighsInf, 1e-9)
        h.clearSolver()
        h.run()
    if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        STATS['exactfail'] += 1
        return None
    y = h.getSolution().col_value[:n]
    for lim in (1000, 10 ** 6, 10 ** 9, 10 ** 12):
        fr = []
        for i in range(n):
            if y[i] > 1e-11:
                q = Fr(y[i]).limit_denominator(lim) / int(allr[i].scale)
                if q > 0:
                    fr.append((allr[i], q))
        d = 1
        for _, q in fr:
            d = d * q.denominator // gcd(d, q.denominator)
        cert = [(r, int(q * d)) for r, q in fr]
        if check(cert):
            return reduce_cert(cert)
    cert = [(allr[i], int(round(y[i] / allr[i].scale * 10 ** 15))) for i in range(n) if y[i] > 1e-11]
    cert = [(r, v) for r, v in cert if v > 0]
    if check(cert):
        return cert
    STATS['exactfail'] += 1
    return None

# ------------------------------------------------------------------ state
class State:
    def __init__(s):
        s.cl = []; s.ids = {}; s.nint = 0; s.names = set(); s.ltx = set(); s.lty = set(); s.tests = []

    def copy(s):
        n = State()
        n.cl = list(s.cl); n.ids = dict(s.ids); n.nint = s.nint; n.names = set(s.names)
        n.ltx = set(s.ltx); n.lty = set(s.lty)
        n.x, n.y, n.z = s.x, s.y, s.z
        for k in ('g',):
            if k in s.__dict__:
                setattr(n, k, getattr(s, k))
        return n

    def sig(s, atom):
        return sum(1 << s.ids[m] for m in atom)


class CertC:
    """compact certificate: rows and multipliers packed 128 bits each"""
    __slots__ = ('r', 'w')

    def __init__(s, cert):
        s.r = tuple(r for r, _ in cert)
        if not all(0 <= m < 1 << 128 for _, m in cert):
            s.w = tuple(m for _, m in cert)
            return
        w = 0
        for i, (_, m) in enumerate(cert):
            w |= m << (128 * i)
        s.w = w

    def __iter__(s):
        w = s.w
        if type(w) is tuple:
            yield from zip(s.r, w)
            return
        for r in s.r:
            yield r, w & ((1 << 128) - 1)
            w >>= 128

    def __len__(s):
        return len(s.r)


class Node:
    """kind: leaf split req proj gap min cov; kids: list of Node"""
    __slots__ = ('kind', 'kids', 'rows', 'um', 'cert', 'tag', 'ids', 'row', 'clq', 'keep', 'items', 'beta', 'obls',
                 'name', 'mask', '_sz')

    def __init__(s, kind, **kw):
        s.kind = kind
        s.kids = () if kind == 'leaf' else []
        s.rows = () if kind == 'leaf' else []          # rows added for each child: list of lists
        s.um = 0           # rows of the node's state used below (bit per row index)
        for a, b in kw.items():
            setattr(s, a, b)

class Gen:
    def __init__(s, lib, names, rule=1, maxsec=1000, K=10):
        s.lib = lib
        s.lp = LP(rule)
        s.intros = names
        s.maxsec = maxsec
        s.start = time.time()
        s.nodes = 0
        s.frac = 0.0
        s.ndropped = 0
        s.indrop = 0
        s.path = []
        s.leaves = 0
        s.K = K
        s.act = {}
        s.allow = {}
        s.depthmax = 0

    # ---------------- root
    def root(s):
        global R0, R1
        lp = s.lp
        x, y, z = [col(lp.newcol()) for _ in range(3)]
        R0 = Row({0: T1D, CK: -T1N}, T1D, scale=T1D, lp=False, tag='Tlo')
        R1 = Row({0: -T1D, CK: T1N}, 0, scale=T1D, lp=False, tag='Thi')
        lp.add(R0); lp.add(R1)
        k = S
        for e, sc in ((2 * y - 2 * T + k, 2), (x - y, 1), (2 * k - T - 2 * x - y, 1), (x + y - 3 * T + 2 * k - z, 1),
                      (k - x - y, 1)):
            lp.add(introw(e, scale=sc, tag='root'))
        st = State()
        st.x, st.y, st.z = x, y, z
        st.ids = dict(B=0, C=1, E=2)
        fs = frozenset
        atoms = {fs('BE'): x, fs('BC'): y, fs('CE'): z, fs('B'): k - x - y, fs('C'): k - y - z, fs('E'): k - x - z}
        st.cl = [Clique('BCE', atoms)]
        s.mk_tests(st)
        return st

    # ---------------- tests
    def libmat(s, sz):
        if not hasattr(s, '_mat'):
            s._mat = {}
        if sz not in s._mat:
            ent = s.lib.ent[sz]
            mv = max(len(e[0]) for e in ent)
            A = np.zeros((len(ent), mv, 1 << sz))
            for i, e in enumerate(ent):
                A[i, :len(e[0])] = [[float(v) for v in r] for r in e[0]]
            s._mat[sz] = (A, mv)
        return s._mat[sz]

    def allowed(s, sz, ndm):
        k = (sz, ndm)
        if k not in s.allow:
            s.allow[k] = np.fromiter(((ndm & ~e[1]) == 0 for e in s.lib.ent[sz]), bool, len(s.lib.ent[sz]))
        return s.allow[k]

    def mk_tests(s, st):
        nc = s.lp.nc
        st.tests = []
        seen = set()
        groups = {}
        for ci, c in enumerate(st.cl):
            atoms = list(c.atoms.items())
            na = len(atoms)
            mem = c.mem
            Am = np.zeros((na, nc + 1))
            for r, (a, e) in enumerate(atoms):
                for cc, v in e.c.items():
                    Am[r, cc] = float(v)
                Am[r, nc] = float(e.k)
            inc = np.array([[m in a for m in mem] for a, _ in atoms], np.int64)
            order = sorted(range(len(mem)), key=lambda i: mem[i])
            for sz in range(2, min(len(mem), 7) + 1):
                if sz > 2 and sz != 3 and sz not in s.lib.ent:
                    continue
                for idx in itertools.combinations(order, sz):
                    sub = tuple(mem[i] for i in idx)
                    if sub in seen:
                        continue
                    ty = inc[:, list(idx)] @ (1 << np.arange(sz))
                    full = (1 << sz) - 1
                    if (ty == full).any():
                        continue
                    seen.add(sub)
                    if sz == 2:
                        st.tests.append((2, sub, ci, None))
                        continue
                    present = np.zeros(1 << sz, bool)
                    present[ty] = True
                    present[0] = False
                    q = np.nonzero(present)[0]
                    nd = sum(1 << int(a) for a in q if ((q | a) == full).any())
                    st.tests.append((sz, sub, ci, nd))
                    if sz in s.lib.ent:
                        M = np.zeros((1 << sz, nc + 1))
                        np.add.at(M, ty, Am)
                        M[0] = 0
                        groups.setdefault(sz, []).append((len(st.tests) - 1, M, nd))
        st.batch = {}
        for sz, g in groups.items():
            al = np.stack([s.allowed(sz, n) for _, _, n in g], axis=1)
            keep = al.any(1)
            A, mv = s.libmat(sz)
            A = A[keep].reshape(-1, A.shape[2])
            st.batch[sz] = ([t for t, _, _ in g], np.stack([M for _, M, _ in g]), al[keep], np.nonzero(keep)[0], A, mv)
        st.gen = s.gen_dis(st)
        E = []; astart = []; dstart = []; na = 0
        for tag, al, full in st.gen:
            dstart.append(na)
            for a in al:
                astart.append(len(E)); na += 1; E += a
        G = np.zeros((len(E), nc + 1))
        for r, e in enumerate(E):
            for cc, v in e.c.items():
                G[r, cc] = float(v)
            G[r, nc] = float(e.k)
        st.gmat = (G, np.array(astart), np.array(dstart))

    def gen_dis(s, st):
        """list of (tag, kept alternatives, full list of (alternative, kept))"""
        D = []
        x, y = st.x, st.y
        seen = set()
        for ci, c in enumerate(st.cl):
            for a, b in itertools.combinations(sorted(c.mem), 2):
                if (a, b) in seen or (a, b) in (('B', 'C'), ('B', 'E')):
                    continue
                seen.add((a, b))
                e = c.inter((a, b))
                full = [([2 * f - e], True), ([e - y], (a, b) not in st.lty)]
                D.append((('gap', ci, a, b), [al for al, k in full if k], full))
        # the upper gap (L. Lopez Sanz / OpenAI Codex): s <= 2k - T - 2y or 3s >= 4T - 2k
        seen = set()
        for ci, c in enumerate(st.cl):
            for a, b in itertools.combinations(sorted(c.mem), 2):
                if (a, b) in seen or (a, b) == ('B', 'C'):
                    continue
                seen.add((a, b))
                e = c.inter((a, b))
                full = [([H0 - 2 * y - e], True), ([e - XM], True)]
                D.append((('up', ci, a, b), [al for al, k in full if k], full))
        for t in st.tests:
            sz, sub, ci, nd = t
            if sz == 3 and sub != ('B', 'C', 'E'):
                c = st.cl[ci]
                prs = [(sub[0], sub[1]), (sub[0], sub[2]), (sub[1], sub[2])]
                d = [c.inter(p) for p in prs]
                full = [([e - XM], bool(e.c) and q not in st.ltx) for e, q in zip(d, prs)]
                if ('B', 'C') in prs:
                    o = [d[i] for i in range(3) if prs[i] != ('B', 'C')]
                    op = [prs[i] for i in range(3) if prs[i] != ('B', 'C')]
                    full += [([e - x], q not in st.ltx) for e, q in zip(o, op)]
                    full += [([o[0] - y, o[1] - y], not any(q in st.lty for q in op))]
                else:
                    for (u, q1), (v, q2) in itertools.combinations(list(zip(d, prs)), 2):
                        full.append(([u - y, v - y], bool(u.c and v.c) and q1 not in st.lty and q2 not in st.lty))
                D.append((('min', ci) + sub, [al for al, k in full if k], full))
        return D

    def violated(s, st, p, tol=1e-6):
        t = p[0]
        out = []
        G, astart, dstart = st.gmat
        p1 = np.append(p[:G.shape[1] - 1], 1.0)
        val = G @ p1
        best = np.maximum.reduceat(np.minimum.reduceat(val, astart), dstart)
        for i in np.nonzero(best < -tol)[0]:
            out.append((-best[i], ('g', int(i))))
        eta = p[CK] / ETAD
        for sz, (tids, Ms, al, cov, A, mv) in st.batch.items():
            V = Ms @ np.append(p[:Ms.shape[2] - 1], 1.0)
            L_ = (A @ V.T).reshape(len(cov), mv, len(tids)).max(1)
            L_ = np.where(al, L_, np.inf)
            bad = L_ < t + eta - tol
            for j in np.nonzero(bad.any(0))[0]:
                k = np.nonzero(bad[:, j])[0]
                k = k[np.argsort(L_[k, j], kind='stable')][:4]
                for i in k:
                    out.append((t + eta - L_[i, j], ('c', tids[j], int(cov[i]))))
        return out

    def alts(s, st, d):
        """-> (tag, list of alternatives (each a list of X >= 0))"""
        if d[0] == 'g':
            tag, al, full = st.gen[d[1]]
            return tag, al
        _, ti, j = d
        sz, sub, ci, nd = st.tests[ti]
        key = (ti, j)
        cache = st.__dict__.setdefault('_alt', {})
        if key not in cache:
            c = st.cl[ci]
            proj = {sum(1 << i for i, m in enumerate(sub) if m in k): e for k, e in c.proj(sub).items()}
            rr, am, pi, perm = s.lib.ent[sz][j]
            P = s.lib.pats[pi]
            al = []
            if not hasattr(s, '_int'):
                s._int = {}
            if key_int := s._int.get((sz, j)):
                tab = key_int
            else:
                tab = []
                for vi, r in enumerate(rr):
                    n = sum(P.verts[vi])
                    vals = [v * n for v in r]
                    assert all(v.denominator == 1 for v in vals)
                    tab.append((n, [int(v) for v in vals]))
                s._int[(sz, j)] = tab
            for n, ri in tab:
                e = Sum(proj[ty] * ri[ty] for ty in proj if ri[ty])
                al.append([(e - T * n) * ETAD - S * n])
            cache[key] = (('cov', ci, pi) + tuple(sub[perm[i]] for i in range(sz)), al)
        return cache[key]

    def rows_of(s, tag, alt, st):
        """integer rows of one alternative, scaled as the Lean checker scales them"""
        out = []
        if tag[0] == 'cov':
            ci, pi = tag[1], tag[2]
            r = alt[0]          # already |v| ETAD (sum r/|v| size - T - k/ETAD)
            vi = alt[1]
            n = sum(s.lib.pats[pi].verts[vi])
            out.append(introw(r, scale=ETAD * n, tag='cov'))
            assert all(v.denominator == 1 for v in r.c.values()) and r.k == 0
            return out
        for e in alt:
            if tag[0] == 'gap':
                out.append(introw(e, scale=1, tag='gap'))
            else:
                out.append(introw(e, scale=None, tag='min'))
        return out

    def lean_min_row(s, e):
        return introw(e)

    # ---------------- search
    def leaf(s, dual):
        cert = from_duals(dual)
        if cert is None:
            STATS['cert'] += 1
            cert = exact_cert([], [r for r, _ in dual] + [R0, R1])
        if cert is None:
            cert = exact_cert([], list(s.lp.R))
        assert cert is not None, 'no leaf certificate'
        s.leaves += 1
        return Node('leaf', cert=CertC(cert), um=s.lp.mask(r for r, _ in cert))

    def rec(s, st, depth, w=1.0):
        f0 = s.frac
        node = s.rec1(st, depth, w)
        s.frac = f0 + w
        return node

    def rec1(s, st, depth, w):
        lp = s.lp
        s.nodes += 1
        s.depthmax = max(depth, s.depthmax)
        if depth > 250:
            raise Survivor('depth point t=%.5f' % (lp.pt()[0] if hasattr(lp, 'pta') else 0.0))
        dual = lp.solve()
        if dual is not None:
            return s.leaf(dual)
        if time.time() - s.start > s.maxsec:
            raise Survivor('time')
        if s.nodes % 250 == 0:
            import resource
            print('  nodes %d leaves %d depth %d frac %.9f dropped %d/%d %.0fs rss %d %s | %s' % (s.nodes, s.leaves, depth, s.frac, s.indrop, s.ndropped, time.time() - s.start, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, STATS, ' '.join(s.path[:14])), flush=True)
        p = lp.pt()
        viol = s.violated(st, p)
        if viol:
            return s.branch(st, p, viol, depth, w)
        if st.nint < len(s.intros):
            return s.intro(st, p, depth, w)
        raise Survivor('point t=%.5f x=%.3f y=%.3f z=%.3f' % (p[0], st.x.ev(p), st.y.ev(p), st.z.ev(p)))

    def full_alts(s, st, d):
        """(tag, list of (rows-builder alternative, kept))"""
        if d[0] == 'g':
            tag, al, full = st.gen[d[1]]
            return tag, full
        tag, al = s.alts(st, d)
        return tag, [([a[0], vi], True) for vi, a in enumerate(al)]

    def branch(s, st, p, viol, depth, w):
        lp = s.lp
        viol.sort(key=lambda a: -a[0])
        cand = []
        for vv, d in viol[:60]:
            tag, al = s.alts(st, d)
            cand.append((len(al) - min(vv * 187 / p[CK], 20) / 5 - min(s.act.get(tag, 0), 3), tag, d))
        cand.sort(key=lambda a: a[0])
        best = None
        m = lp.mark()
        for _, tag, d in cand[:s.K]:
            tag2, full = s.full_alts(st, d)
            ch = []
            dead = []
            obs = 0.0
            for i, (al, kept) in enumerate(full):
                if not kept:
                    continue
                rows = s.rows_of(tag, al, st)
                for r in rows:
                    lp.add(r)
                dual = lp.solve()
                if dual is None:
                    ch.append((i, al))
                    obs += lp.ob - STOP
                else:
                    used = {id(r) for r, _ in dual}
                    if not any(id(r) in used for r in rows):
                        leaf = s.leaf(dual)
                        if not (leaf.um & lp.mask(rows)):
                            lp.trunc(m)
                            return leaf
                    dead.append((i, al, rows, dual))
                lp.trunc(m)
                if best is not None and len(ch) > best[0][0]:
                    break
            else:
                sc = (len(ch), obs)
                if best is None or sc < best[0]:
                    best = (sc, tag, full, ch, dead)
                if len(ch) <= 1:
                    break
        sc, tag, full, ch, dead = best
        kids = {}
        here_ = (1 << len(lp.R)) - 1
        nalt = max(1, len(ch) + len(dead))
        # closed children first (certificates from the same LP)
        for i, al, rows, dual in dead:
            for r in rows:
                lp.add(r)
            dual = lp.solve()
            assert dual is not None
            kids[i] = (rows, s.leaf(dual))
            lp.trunc(m)
            s.frac += w / nalt
        for i, al in ch:
            rows = s.rows_of(tag, al, st)
            for r in rows:
                lp.add(r)
            s.path.append('%s:%d/%d' % (tag[0], i, nalt))
            sub = s.rec(st, depth + 1, w / nalt)
            s.path.pop()
            used = sub.um & lp.mask(rows)
            lp.trunc(m)
            if not used:
                for k in s.act:
                    s.act[k] *= 0.99
                return sub
            kids[i] = (rows, sub)
        for i, (al, kept) in enumerate(full):
            if i in kids:
                continue
            rows = s.rows_of(tag, al, st)
            cert = exact_cert(list(lp.R), rows)
            for r in rows:
                lp.add(r)
            if cert is None:
                # search below it, forgetting the strictness facts (else the same test stays violated)
                s.ndropped += 1
                st2 = st.copy()
                st2.ltx, st2.lty = set(), set()
                s.mk_tests(st2)
                s.indrop += 1
                s.path.append('drop%s' % (tag,))
                sub = s.rec(st2, depth + 1, 0.0)
                s.path.pop()
                s.indrop -= 1
            else:
                sub = Node('leaf', cert=CertC(cert), um=lp.mask(r for r, _ in cert))
                s.leaves += 1
            used = sub.um & lp.mask(rows)
            lp.trunc(m)
            if not used:
                return sub
            kids[i] = (rows, sub)
        s.act[tag] = s.act.get(tag, 0) + 1
        node = Node('br', tag=tag, ids=[st.ids[n] for n in (tag[3:] if tag[0] == 'cov' else tag[2:])])
        node.kids = [kids[i][1] for i in range(len(full))]
        node.rows = [kids[i][0] for i in range(len(full))]
        for k in node.kids:
            node.um |= k.um & here_
        return node

    def pos(s, e):
        """is e >= 0 on the node? True/False or split"""
        e = X.of(e)
        if all(v >= 0 for v in e.c.values()) and e.k >= 0:
            return True
        m = s.lp.minimise(e)
        if m is None or m >= -1e-7:
            return True
        m = s.lp.minimise(-e)
        if m is None or m >= -1e-7:
            return False
        raise Split(e)

    def intro(s, st, p, depth, w):
        lp = s.lp
        name_fn = s.intros[st.nint]
        fn = ALL[name_fn]
        s.cur_st = st
        try:
            r = fn(s, st, p)
        except Split as sp:
            d = 1
            for v in list(sp.e.c.values()) + [sp.e.k]:
                d = d * v.denominator // gcd(d, v.denominator)
            a = introw(sp.e * d, tag='split')
            b = a.neg(1)
            m = lp.mark()
            node = Node('split', row=a)
            here_ = (1 << len(lp.R)) - 1
            for row in (a, b):
                lp.add(row)
                s.path.append('split%d' % len(node.kids))
                sub = s.rec(st, depth + 1, w / 2)
                s.path.pop()
                used = sub.um & lp.mask([row])
                lp.trunc(m)
                if not used:
                    return sub
                node.kids.append(sub)
                node.rows.append([row])
                node.um |= sub.um & here_
            return node
        if r is None:
            n = st.copy()
            n.nint += 1
            n.__dict__.update({k: v for k, v in st.__dict__.items() if k not in n.__dict__ and k != '_alt'})
            n.tests, n.batch, n.gen, n.gmat = st.tests, st.batch, st.gen, st.gmat
            return s.rec(n, depth, w)
        return s.request(st, r, depth, w)

    def request(s, st, r, depth, w):
        lp = s.lp
        name, ctx, items = r[:3]
        keep = len(r) > 3 and r[3]
        nodes = []
        # projection node if the context clique is new
        cl = st.cl
        for c in cl:
            if set(c.mem) == set(ctx.mem) and set(c.atoms) == set(ctx.atoms) and \
                    all((c.atoms[a] - ctx.atoms[a]).zero() for a in c.atoms):
                ctx = c
                break
        if any(c is ctx for c in cl):
            ci = next(i for i, c in enumerate(cl) if c is ctx)
        else:
            src = None
            for i, c in enumerate(cl):
                if set(ctx.mem) <= set(c.mem):
                    pr = c.proj(ctx.mem)
                    if set(pr) == set(ctx.atoms) and all((pr[a] - ctx.atoms[a]).zero() for a in pr):
                        src = i
                        break
            assert src is not None, 'projection source'
            mask = sum(1 << st.ids[m] for m in ctx.mem)
            # order atoms as the Lean projection does
            proj = {}
            last = {}
            for idx_, (a, e) in enumerate(cl[src].atoms.items()):
                k = a & frozenset(ctx.mem)
                if k:
                    proj[k] = proj.get(k, X()) + e
                    last[k] = idx_
            proj = {k: proj[k] for k in sorted(proj, key=last.get)}   # as `dd` in the checker
            ctx = Clique(ctx.mem, proj)
            cl = cl + [ctx]
            ci = len(cl) - 1
            nodes.append(('proj', src, mask))
        # classify items
        used = set()
        its = []
        for ats, am in items:
            ats = [a for a in ats if a in ctx.atoms]
            assert not (used & set(ats))
            used |= set(ats)
            am = X.of(am)
            szg = Sum(ctx.atoms[a] for a in ats)
            if (szg - am).zero():
                its.append((ats, None))
            elif not am.zero():
                its.append((ats, am))
        lt = []
        for pair in getattr(items, 'ltx', ()):
            lt.append(pair)
        for pair in getattr(items, 'lty', ()):
            lt.append(pair)
        # one extra point of the double, so that the trace of the new member is strictly smaller
        for K_, nm in getattr(items, 'ltx', ()):
            assert K_ == 'B' and nm == name
        if name in ('G', 'F'):
            at = frozenset('BE')
            s.one_point(st, ctx, its, used, at)
        if name == 'I':
            s.one_point(st, ctx, its, used, frozenset('BC'))
        # obligations
        obls = []
        beta = 0
        L = 1
        for ats, am in its:
            if am is not None:
                d = am.k.denominator
                for v in am.c.values():
                    d = d * v.denominator // gcd(d, v.denominator)
                L = L * d // gcd(L, d)
        litems = []
        cost = X()
        for ats, am in its:
            szg = Sum(ctx.atoms[a] for a in ats)
            if am is None:
                litems.append(([st.sig(a) for a in ats], None))
                cost = cost + szg
                continue
            d = am.k.denominator
            for v in am.c.values():
                d = d * v.denominator // gcd(d, v.denominator)
            num = am * d
            need1 = introw(num, tag='ob1')
            need2 = introw(szg * d - num, tag='ob2')
            tau = 0
            certs = []
            for g in (need1, need2):
                c, t = s.obligation(g)
                tau = max(tau, t)
                certs.append((g, c))
            # redo with the common tau
            final = []
            for g, c in certs:
                gr = Row({a: -b for a, b in g.c.items()}, -g.k - d * tau - 1, g.scale, True, 'goal')
                if c is None:
                    c2 = None
                else:
                    c2 = [(gr if isinstance(r_, str) else r_, m_) for r_, m_ in c]
                    if not check(c2):
                        c2 = s.refute_goal(gr)
                assert c2 is not None, ('obligation', name, g.c, g.k, tau)
                final.append((gr, c2))
            litems.append(([st.sig(a) for a in ats], (dict(num.c), int(num.k), d, tau)))
            for gr, c2 in final:
                obls.append(('ob', gr, c2))
            cost = cost + am
        # budget
        e = (T - cost) * L
        g = introw(e, tag='budget')
        for bt in (0, 10, 1000, 100000):
            gr = Row({a: -b for a, b in g.c.items()}, -g.k - L * bt - 1, g.scale, True, 'goal')
            c = s.refute_goal(gr)
            if c is not None:
                beta = bt
                break
        assert c is not None, ('budget', name, e.c, e.k)
        obls.append(('budget', gr, c))
        assert beta + sum(it[1][3] for it in litems if it[1]) <= DELTA
        # rows
        m0 = lp.mark()
        m = st.ids.__len__()
        full_atoms = {a for ats, am in its if am is None for a in ats}
        newatoms = {}
        ncol = {}
        added = []
        st2 = st.copy()
        st2.__dict__.pop('_alt', None)
        st2.ids[name] = m
        for a, ex in ctx.atoms.items():
            if a in full_atoms:
                newatoms[a] = ex
            else:
                n = col(lp.newcol())
                ncol[a] = n
                row = introw(ex - n, scale=1, tag='atom')
                lp.add(row)
                added.append(row)
                newatoms[a] = ex - n
                newatoms[a | {name}] = n
        for (ats, am), (sigs, info) in zip(its, litems):
            if am is None:
                continue
            _, _, d, tau = info
            szg = Sum(ctx.atoms[a] for a in ats)
            gn = Sum(ncol[a] for a in ats)
            row = introw((szg - gn - am) * d + (d * tau + d - 1), scale=d, tag='item')
            lp.add(row)
            added.append(row)
        o = S - Sum(ncol.values())
        row = introw(o, scale=1, tag='out')
        lp.add(row)
        added.append(row)
        newatoms[frozenset([name])] = o
        c2 = Clique(ctx.mem + (name,), newatoms)
        ncl = list(cl)
        if not keep:
            ncl[ci] = c2
        else:
            ncl.append(c2)
        st2.cl = ncl
        st2.nint = st.nint + 1
        st2.names.add(name)
        for a in getattr(items, 'ltx', ()):
            st2.ltx.add(a)
        for a in getattr(items, 'lty', ()):
            st2.lty.add(a)
            st2.ltx.add(a)
        s.mk_tests(st2)
        s.path.append('req:' + name)
        sub = s.rec(st2, depth, w)
        s.path.pop()
        lp.trunc(m0)
        here_ = (1 << len(lp.R)) - 1
        node = Node('req', clq=ci, keep=keep, items=litems, beta=beta, obls=obls, name=name)
        node.kids = [sub]
        node.rows = [added]
        node.um = sub.um & here_
        obls = [(t_, g_, CertC(c_)) for t_, g_, c_ in obls]
        node.obls = obls
        for _, _, cert in obls:
            node.um |= lp.mask(r for r, _ in cert)
        for kind, src, mask in reversed(nodes):
            p_ = Node('proj', clq=src, mask=mask)
            p_.kids = [node]
            p_.rows = [[]]
            p_.um = node.um
            node = p_
        return node

    def one_point(s, st, ctx, its, used, at):
        """request one extra point of the atom `at`"""
        assert at in ctx.atoms, ('no atom', at)
        for i, (ats, am) in enumerate(its):
            if at in ats:
                assert am is not None, 'atom already avoided'
                its[i] = (ats, am + 1)
                return
        used.add(at)
        its.append(([at], X({}, 1)))

    def refute_goal(s, gr):
        """certificate on the rows plus `gr` showing they are contradictory; None if not found"""
        lp = s.lp
        m = lp.mark()
        lp.add(gr)
        dual = lp.solve()
        cert = None
        if dual is not None:
            cert = from_duals(dual)
            if cert is None:
                cert = exact_cert([], [r for r, _ in dual] + [R0, R1])
        lp.trunc(m)
        if cert is None:
            cert = exact_cert(list(lp.R), [gr])
        return cert

    def obligation(s, g):
        """certificate that g.c.v + g.k >= -d*tau - 1 is forced; returns (cert with goal placeholder, tau)"""
        for tau in (0, 1, 30, 1000, 30000):
            d = 1
            gr = Row({a: -b for a, b in g.c.items()}, -g.k - tau - 1, g.scale, True, 'goal')
            if all(b >= 0 for b in g.c.values()) and g.k >= -tau:
                cert = [(gr, 1)]
                if check(cert):
                    return [('goal', 1)], tau
            c = s.refute_goal(gr)
            if c is not None:
                return [('goal' if r is gr else r, m) for r, m in c], tau
        return None, 30000


ALL = dict(G=strat.G, F=strat.F, I=strat.I, Wif=strat.Wif, Wig=strat.Wig, H1=strat.H1, H2=strat.H2)
ALL.update(strat2.EXTRA)
ALL.update(nstrat.NEW)
NAMES = os.environ.get('ORDER', 'G,R,N,D,O').split(',')


def size(node):
    out = dict()
    stack = [node]
    while stack:
        n = stack.pop()
        k = n.kind if n.kind != 'br' else n.tag[0]
        out[k] = out.get(k, 0) + 1
        stack.extend(n.kids)
    return out


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    lib = Lib(os.path.join(here, os.environ.get('LIB', 'libB.json')))
    g = Gen(lib, NAMES, rule=int(os.environ.get('DRULE', '1')), maxsec=float(sys.argv[2]) if len(sys.argv) > 2 else 600,
            K=int(os.environ.get('KB', '10')))
    st = g.root()
    out_ = sys.argv[1]
    try:
        tree = g.rec(st, 0)
    except Survivor as ex:
        print('SURVIVOR', ex, 'nodes', g.nodes, 'leaves', g.leaves, STATS)
        sys.exit(1)
    print('CLOSED nodes', g.nodes, 'leaves', g.leaves, 'depth', g.depthmax, '%.1fs' % (time.time() - g.start), STATS)
    print('tree', size(tree), 'dropped-open', g.ndropped, flush=True)
    import resource
    print('rss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
    import export2
    export2.export(sys.modules[__name__], tree, list(g.lp.R), lib.pats, out_)
    print('rss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
