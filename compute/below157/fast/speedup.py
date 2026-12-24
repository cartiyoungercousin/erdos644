"""Speed patches for the cover-search engine (eng.py, eng2.py, cert.py of the engine directory).
They change no LP row, no LP call, no tie-break: the search tree and every certificate value are meant to be identical.
  1. Sum / clique sums accumulate in one dict (same key order, same float additions).
  2. cover-test expressions (Solver.alts) are cached per test.
  3. certificates use exact integer arithmetic instead of Fractions (value = N / (2^e * 10^9)).
  4. mk_tests keeps the per-clique test matrices and builds new ones in one numpy pass (same summation order).
The engine directory must be on sys.path before apply() is called."""
import itertools, hashlib, inspect
from fractions import Fraction as Fr
import numpy as np
import eng, eng2
from eng import X, T, ETA, need

TEN9 = 10**9
# ------------------------------------------------------------------ 1. sums
def _sum(it):
    c = {}; k = 0.0; get = c.get
    for e in it:
        if e.__class__ is not X: e = X.of(e)
        for n, v in e.c.items():
            w = get(n, 0) + v
            if w == 0: c.pop(n, None)
            else: c[n] = w
        k = k + e.k
    return X(c, k)

# ------------------------------------------------------------------ 2. cover expressions
def alts(s, st, d):
    if d[0] == 'g': return st.gen[d[1]]
    _, ti, j = d; sz, sub, ci, mk, ex = st.tests[ti]
    cache = ex.__dict__.get('_al')
    if cache is None: cache = ex._al = {}
    got = cache.get(j)
    if got is None:
        items = list(ex.d().items())
        al = []
        for r in s.lib.M[sz][j]:
            r = r.tolist()
            c = {}; k = 0.0; get = c.get; nonzero = any(r)
            if not nonzero: continue
            for ty, e in items:
                a = r[ty]
                if a > 1e-12:
                    for n, v in e.c.items():
                        w = get(n, 0) + v * a
                        if w == 0: c.pop(n, None)
                        else: c[n] = w
                    k = k + e.k * a
            al.append([X(c, k) - T - ETA])
        got = cache[j] = al
    return (('cov', sub, j), got)

# ------------------------------------------------------------------ 3. exact certificates with integers
def _dy(x):
    m, d = x.as_integer_ratio(); return m, d.bit_length() - 1
def _slk(sl):
    """Fraction sl = N/(2^e*10^9)"""
    d = sl.denominator; e = (d & -d).bit_length() - 1; odd = d >> e
    q, rem = divmod(TEN9, odd); assert rem == 0, ('unexpected denominator', sl)
    return sl.numerator * q, e

def _row(s, i):
    rc = s._rc
    if len(rc) < len(s.R): rc.extend([None] * (len(s.R) - len(rc)))
    row = s.R[i]; got = rc[i]
    if got is not None and got[0] is row: return got
    cs, k, sl = row
    conv = [(c,) + _dy(a) for c, a in cs]; km, ke = _dy(k)
    er = ke
    for _, _, e in conv:
        if e > er: er = e
    ci = [(c, m << (er - e)) for c, m, e in conv]
    got = rc[i] = (row, ci, km << (er - ke), er) + _slk(sl)
    return got

def _icombo(s, y, sign):
    """sum of q_i*row_i over rows with sign*y_i>1e-9, exactly: (r dict at 2^-E, K at 2^-E, Ys at 2^-F/10^9, E, F)"""
    v = y if sign == 1 else -y
    idx = np.nonzero(v > 1e-9)[0]
    E = 0; F = 0; todo = []
    for i, q in zip(idx.tolist(), v[idx].tolist()):
        g = _row(s, i); qm, qe = _dy(q)
        todo.append((g, qm, qe))
        if qe + g[3] > E: E = qe + g[3]
        if qe + g[5] > F: F = qe + g[5]
    r = {}; K = 0; Ys = 0; get = r.get
    for (row, ci, km, er, sn, se), qm, qe in todo:
        m = qm << (E - qe - er)
        for c, a in ci: r[c] = get(c, 0) + m * a
        K += m * km
        Ys += (qm * sn) << (F - qe - se)
    return r, K, Ys, E, F

def _top(r, E, tlo, thi):
    """max over the box of sum r[c]*2^-E*x_c, returned as (N, exponent)"""
    lm, le = _dy(float(tlo)) if tlo else (0, 0)
    pos = 0; r0 = 0
    for c, v in r.items():
        if c == 0: r0 = v
        elif v > 0: pos += v
    t = max((r0 * lm), (r0 * thi) << le)      # at scale 2^-(E+le)
    return ((pos * 187) << le) + t, E + le

def _join(a, ea, Ys, F):
    """a*2^-ea + Ys*2^-F/10^9 as Fraction"""
    G = ea if ea > F else F
    return Fr(((a * TEN9) << (G - ea)) + (Ys << (G - F)), TEN9 << G)

def _cert(s, y, infeasible, tlo):
    y = np.asarray(y, float); best = None
    for sign in (1, -1):
        r, K, Ys, E, F = _icombo(s, y, sign)
        if not infeasible: r[0] = r.get(0, 0) + (1 << E)
        a, ea = _top(r, E, tlo, 165)
        a += K << (ea - E)
        b = _join(a, ea, Ys, F)
        if (b < 0) if infeasible else (b < s._lim): return True, b
        best = b if best is None else min(best, b)
    return False, best

def _lb(s, e, y):
    """exact lower bound of expression e from the duals y (best of both signs), t in [t0,165]"""
    ec = [(c,) + _dy(float(v)) for c, v in e.c.items()]
    km, ke = _dy(float(e.k))
    best = None
    for sign in (1, -1):
        rr, K, Ys, E, F = _icombo(s, y, sign)
        G = max([E, ke] + [x[2] for x in ec])
        d = {c: m << (G - x) for c, m, x in ec}
        sh = G - E
        for c, v in rr.items(): d[c] = d.get(c, 0) - (v << sh)
        a, ea = _top({c: -v for c, v in d.items()}, G, s.t0F, 165)
        a = -a + (km << (ea - ke)) - (K << (ea - E))
        lb = _join(a, ea, -Ys, F)
        best = lb if best is None else max(best, lb)
    return best

def minexpr2(s, e):
    import cert
    h = s.h; h.changeColBounds(0, s.t0, 165.0); h.changeColCost(0, 0.0)
    for c, v in e.c.items(): h.changeColCost(c, -v)
    s.lastlb = None
    try:
        r = s.solve()
        if r is None:
            _, has, ray = h.getDualRay(); s.lastinf = False
            if has: s.lastinf = s._cert(np.array(ray), True, s.t0F)[0]
            if not s.lastinf: s.lastinf = s._aux_cert(s.t0F)
            res = (None, cert.mask_of(np.abs(np.array(ray)) > 1e-9) if has else (1 << s.nr) - 1)
        else:
            res = (-r + e.k, s.used()); y = np.array(s.h.getSolution().row_dual)
            s.lastlb = _lb(s, e, y)
    except cert.LPFail: res = (-1e9, (1 << s.nr) - 1)
    for c in e.c: h.changeColCost(c, 0.0)
    h.changeColCost(0, 1.0); h.changeColBounds(0, 0.0, 165.0)
    return res

# ------------------------------------------------------------------ 4. mk_tests with per-clique cache
_COMB = {}
def _combs(n, sz):
    k = (n, sz)
    if k not in _COMB: _COMB[k] = np.array(list(itertools.combinations(range(n), sz)), np.int64).reshape(-1, sz)
    return _COMB[k]

def _clique_block(c, sz):
    """all structurally good sz-subsets of clique c: (subs, ndlists, ndbits, M (ntest x 2^sz x ncol), K (ntest x 2^sz))"""
    cache = c.__dict__.get('_blk')
    if cache is None:
        atoms = list(c.atoms.items()); na = len(atoms); mem = c.mem
        ncol = 1 + max((col for _, e in atoms for col in e.c), default=-1)
        Am = np.zeros((na, ncol + 1))
        for r, (a, e) in enumerate(atoms):
            for col, v in e.c.items(): Am[r, col] = v
            Am[r, ncol] = e.k
        inc = np.array([[m in a for m in mem] for a, _ in atoms], np.int64)
        order = sorted(range(len(mem)), key=lambda i: mem[i])
        cache = c._blk = ({}, Am, inc[:, order], tuple(mem[i] for i in order))
    blocks, Am, inc, names = cache
    got = blocks.get(sz)
    if got is None:
        idx = _combs(len(names), sz); full = (1 << sz) - 1; w = 1 << np.arange(sz)
        ty = (inc[:, idx] * w).sum(2).T                      # nsub x na
        good = ~(ty == full).any(1)
        idx = idx[good]; ty = ty[good]; n = len(idx); na = Am.shape[0]
        subs = [tuple(names[i] for i in row) for row in idx.tolist()]
        present = np.zeros((n, 1 << sz), bool); present[np.arange(n)[:, None], ty] = True; present[:, 0] = False
        U = np.arange(1 << sz)
        comp = ((U[:, None] | U[None, :]) == full)           # a|b == full
        ndm = present & (present @ comp)
        nds = [np.nonzero(row)[0].tolist() for row in ndm]
        bits = [sum(1 << a for a in q) for q in nds]
        M = K = None
        if sz > 2:
            flat = np.zeros((n << sz, Am.shape[1]))
            np.add.at(flat, (ty + (np.arange(n) << sz)[:, None]).ravel(), np.tile(Am, (n, 1)))
            flat = flat.reshape(n, 1 << sz, Am.shape[1]); flat[:, 0] = 0
            M = flat[:, :, :-1]; K = flat[:, :, -1]
        got = blocks[sz] = (subs, nds, bits, M, K)
    return got

def mk_tests(s, st):
    nc = s.lp.nc; st.tests = []; seen = set(); groups = {}
    have = getattr(s.lib, 'M', {})
    for ci, c in enumerate(st.cl):
        for sz in range(2, min(len(c.mem), 7) + 1):
            if sz > 2 and sz != 3 and sz not in have: continue
            subs, nds, bits, M, K = _clique_block(c, sz)
            picks = []
            for j, sub in enumerate(subs):
                if sub in seen: continue
                seen.add(sub)
                if sz == 2: st.tests.append((2, sub, ci, None, None)); continue
                st.tests.append((sz, sub, ci, (None, None, nds[j], bits[j], {}), eng2.LazyEx(c, sub)))
                if sz in have: picks.append((len(st.tests) - 1, j, bits[j]))
            if picks: groups.setdefault(sz, []).append((M, K, picks))
    st.batch = {}
    for sz, g in groups.items():
        picks = [p for _, _, pk in g for p in pk]
        al = np.stack([s.allowed(sz, n) for _, _, n in picks], axis=1)
        keep = al.any(1)
        key = (sz, len(keep), keep.tobytes())
        A = s.kept.get(key)
        mv = s.lib.M[sz].shape[1]
        if A is None:
            A = s.libmat(sz)
            A = s.kept[key] = A.reshape(-1, mv, A.shape[1])[keep].reshape(-1, A.shape[1])
        Ms = np.zeros((len(picks), 1 << sz, nc + 1)); o = 0
        for M, K, pk in g:
            js = [j for _, j, _ in pk]; n = len(js)
            Ms[o:o + n, :, :M.shape[2]] = M[js]; Ms[o:o + n, :, nc] = K[js]; o += n
        st.batch[sz] = ([t for t, _, _ in picks], Ms, al[keep], np.nonzero(keep)[0], A, mv)
    st.gen = s.gen_dis(st)
    E = []; astart = []; dstart = []; na = 0
    for tag, al in st.gen:
        dstart.append(na)
        for a in al:
            astart.append(len(E)); na += 1; E += a
    rows = []; cols = []; vals = []
    for r, e in enumerate(E):
        for col, v in e.c.items(): rows.append(r); cols.append(col); vals.append(v)
    G = np.zeros((len(E), nc + 1))
    G[rows, cols] = vals
    G[:, nc] = [e.k for e in E]
    st.gmat = (G, np.array(astart), np.array(dstart))

class _Kept(dict): pass

def apply():
    """install all patches; returns the list of patched names"""
    eng.Sum.__code__ = _sum.__code__          # every 'from eng import *' copy of Sum follows
    eng.Solver.alts = alts
    # mk_tests: cache of library rows restricted to the allowed covers, reset whenever the library changes
    def _kept(self):
        k = self.__dict__.get('_kept_')
        ver = sum(len(v) for v in self.lib.cov.values())
        if k is None or k.ver != ver: k = self.__dict__['_kept_'] = _Kept(); k.ver = ver
        return k
    eng2.Solver3.kept = property(_kept)
    eng2.Solver3.mk_tests = mk_tests
    done = ['Sum', 'alts', 'mk_tests']
    try:
        import cert
    except ImportError:
        return done
    C = cert.CertLP
    def _init(self, t0, thi=165.0):
        self._rc = []; _old_init(self, t0, thi); self._lim = self.t0F + cert.CT
    _old_init = C.__init__
    C.__init__ = _init
    C._cert_fraction = C._cert          # original Fraction routine, kept for cross-checks
    C._cert = _cert
    C.minexpr2 = minexpr2
    return done + ['certificates']
