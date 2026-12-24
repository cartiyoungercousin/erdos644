#!/usr/bin/env python3
"""Instrumented run of the cover-search engine (../engine, ../fast): same search order, but every
node, split, request and dual multiplier is recorded and written to a text dump for verify.py.

usage: python3 dumper.py t0 out.dump [--lib libA.json] [--names G,F,...] [--maxsec 900] [--highs]
Nothing here is trusted by verify.py.
"""
import sys, os, time, itertools, argparse
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ENG = os.path.join(HERE, '..', 'engine'); FAST = os.path.join(HERE, '..', 'fast')
sys.path.insert(0, ENG); sys.path.append(FAST)

ap = argparse.ArgumentParser()
ap.add_argument('t0', type=float); ap.add_argument('out')
ap.add_argument('--lib', default=os.path.join(ENG, 'libA.json'))
ap.add_argument('--names', default='G,F,I,Wif,Wgik,Wig,H1,H2,Ag,Ai')
ap.add_argument('--maxsec', type=float, default=900)
ap.add_argument('--highs', action='store_true', help='use the HiGHS LP instead of the compiled dual simplex')
ARG = ap.parse_args()

import numpy as np
import eng, eng2, eng5, cert
import speedup; speedup.apply()
import dlp
if not ARG.highs: dlp.apply()
import strat, strat2
from eng import X, T, S, f, XM, Survivor

SNAP = 2 ** 36            # multipliers are written as multiples of 2^-36


def akey(a): return '+'.join(sorted(a))


# ------------------------------------------------------------------ LP with row labels and certificate capture
BaseLP = cert.CertLP if ARG.highs else dlp.DLP


class RecLP(BaseLP):
    def __init__(s, t0):
        s.lab = []; s.cname = []; s.lq = []; s.cq = ['t']; s.last = None; s.leafcert = None
        super().__init__(t0)

    def col(s, lo=0.0, hi=None):
        r = super().col(lo, hi) if hi is not None else super().col(lo)
        s.cname.append(s.cq.pop(0)); return r

    def ge0(s, e):
        s.lab.append(s.lq.pop(0)); super().ge0(e)
        assert len(s.lab) == len(s.R)

    def trunc(s, nr, nc):
        super().trunc(nr, nc); del s.lab[nr:]; del s.cname[nc:]

    def pairs(s, y, sign):
        v = sign * np.asarray(y, float)
        return [(s.lab[i], float(v[i])) for i in np.nonzero(v > 1e-9)[0]]

    def _cert(s, y, infeasible, tlo):
        ok, b = super()._cert(y, infeasible, tlo)
        if ok:
            for sign in (1, -1):                       # which sign passed
                r, K, Ys, E, F = speedup._icombo(s, np.asarray(y, float), sign)
                if not infeasible: r[0] = r.get(0, 0) + (1 << E)
                a, ea = speedup._top(r, E, tlo, 165); a += K << (ea - E)
                bb = speedup._join(a, ea, Ys, F)
                if (bb < 0) if infeasible else (bb < s._lim): break
            s.last = (s.pairs(y, sign), infeasible)
        return ok, b

    def closed(s):
        s.last = None; s.leafcert = None
        u = super().closed()
        if u is not None: s.leafcert = s.last
        return u

    def lbcert(s, e, y):
        """multipliers (of the better sign) for the lower bound of e"""
        best = None
        for sign in (1, -1):
            rr, K, Ys = s._combo(y, sign)
            d = {c: Fr(v) for c, v in e.c.items()}
            for c, v in rr.items(): d[c] = d.get(c, Fr(0)) - v
            lb = -s._maxbox({c: -v for c, v in d.items()}, s.t0F, Fr(165)) + Fr(e.k) - K - Ys
            if best is None or lb > best[0]: best = (lb, sign)
        return s.pairs(y, best[1])

    def minexpr2(s, e):
        s.last = None; s.vcert = None
        if not ARG.highs:
            m, u = super().minexpr2(e)
            if m is not None and m > -1e8: s.vcert = s.lbcert(e, s.ya[:s.nr].copy())
        else:
            m, u = super().minexpr2(e)
            if m is not None and m > -1e8: s.vcert = s.lbcert(e, np.array(s.h.getSolution().row_dual))
        return m, u


# ------------------------------------------------------------------ cover library with patterns
def exact_vertices(nb, opts):
    hyper = set()
    for b in range(nb): hyper.add(tuple(int(i == b) for i in range(nb)))
    for os_ in opts:
        for o1, o2 in itertools.combinations(os_, 2):
            h = tuple((i in o1) - (i in o2) for i in range(nb))
            if any(h): hyper.add(max(h, tuple(-a for a in h)))
    if nb == 1: return [(Fr(1),)]
    out = set()
    for comb in itertools.combinations(sorted(hyper), nb - 1):
        A = [[Fr(1)] * nb + [Fr(1)]] + [[Fr(a) for a in h] + [Fr(0)] for h in comb]
        ok = True
        for c in range(nb):
            p = next((r for r in range(c, nb) if A[r][c] != 0), None)
            if p is None: ok = False; break
            A[c], A[p] = A[p], A[c]
            A[c] = [v / A[c][c] for v in A[c]]
            for r in range(nb):
                if r != c and A[r][c] != 0:
                    g = A[r][c]; A[r] = [a - g * b for a, b in zip(A[r], A[c])]
        if ok:
            l = tuple(A[i][nb] for i in range(nb))
            if all(v >= 0 for v in l): out.add(l)
    return sorted(out)


def lib_add(s, sz, m, save=True):
    """eng.Lib.add, additionally remembering the permuted pattern of every stored entry"""
    pats = s.__dict__.setdefault('pats', {})
    nb = 7 - sz; full = (1 << sz) - 1
    for a, b in itertools.combinations(m, 2):
        if a | b == full: assert all(set(x) & set(y) for x in m[a] for y in m[b]), (sz, m)
    verts = eng.lam_vertices(nb, [tuple(v) for v in m.values()])
    R = []
    for l in verts:
        r = np.zeros(1 << sz)
        for ty, os_ in m.items(): r[ty] = min(sum(l[b] for b in o) for o in os_)
        R.append(r)
    keep = []
    for i, r in enumerate(R):
        if any((j != i and (R[j] >= r - 1e-12).all() and ((R[j] > r + 1e-12).any() or j < i)) for j in range(len(R))): continue
        keep.append(r)
    R = np.array(keep) if keep else np.zeros((1, 1 << sz)); new = 0; asg = set(m)
    for p in itertools.permutations(range(sz)):
        idx = np.zeros(1 << sz, int)
        for ty in range(1 << sz): idx[ty] = sum(1 << p[i] for i in range(sz) if ty >> i & 1)
        RR = np.zeros_like(R); RR[:, idx] = R
        RR = RR[np.lexsort(RR.T)]
        am = sum(1 << int(idx[ty]) for ty in asg); key = (sz, am, RR.round(7).tobytes())
        if key in s.seen: continue
        s.seen.add(key); s.cov.setdefault(sz, []).append((RR, am)); new += 1
        pats.setdefault(sz, []).append({int(idx[ty]): [tuple(o) for o in v] for ty, v in m.items()})
    if new: s.raw.append((sz, {str(k): [list(o) for o in v] for k, v in m.items()})); s.pack(sz)
    if save: s.save()
    return new


eng.Lib.add = lib_add
eng.Lib.save = lambda s: None


# ------------------------------------------------------------------ recording solver
class Node:
    __slots__ = ('kind', 'data', 'ch', 'deps', 'mems')

    def __init__(s, kind, data, ch=(), deps=(), mems=()):
        s.kind = kind; s.data = data; s.ch = list(ch)
        d = set(deps); m = set(mems)
        for c in ch:
            n = c[1] if isinstance(c, tuple) else c
            d |= n.deps; m |= n.mems
        s.deps = frozenset(d); s.mems = frozenset(m)


class Rec(cert.Solver7):
    def __init__(s, *a, **k):
        s.uid = 0; s.viol = []; s.kept_req = 0; s.dropped_req = 0; s.uncert = 0; s.lcache = {}
        super().__init__(*a, **k)

    def mklp(s, t0): return RecLP(t0)

    def new_uid(s): s.uid += 1; return s.uid

    # ---- same disjunctions as eng.Solver.gen_dis, plus the names of the alternatives
    def gen_dis(s, st):
        D = list(st.dis); assert not D
        x, y = st.x, st.y; seen = set(); META = []
        for c in st.cl:
            for a, b in itertools.combinations(sorted(c.mem), 2):
                if (a, b) in seen or (a, b) in (('B', 'C'), ('B', 'E')): continue
                seen.add((a, b)); e = c.inter((a, b))
                al = [[2 * f - e]]; keys = ['le2f']
                if (a, b) not in st.lty: al.append([e - y]); keys.append('gey')
                D.append((('gap', a, b), al)); META.append(('GAP', c.cid, (a, b), keys))
        for (sz, sub, ci, mk, ex) in st.tests:
            if sz == 3 and sub != ('B', 'C', 'E'):
                d = [ex.get(3, X()), ex.get(5, X()), ex.get(6, X())]
                prs = [(sub[0], sub[1]), (sub[0], sub[2]), (sub[1], sub[2])]
                al = []; keys = []
                for e, q in zip(d, prs):
                    if e.c and q not in st.ltx: al.append([e - XM]); keys.append('xm=%s+%s' % q)
                if ('B', 'C') in prs:
                    o = [d[i] for i in range(3) if prs[i] != ('B', 'C')]
                    op = [prs[i] for i in range(3) if prs[i] != ('B', 'C')]
                    for e, q in zip(o, op):
                        if q not in st.ltx: al.append([e - x]); keys.append('x=%s+%s' % q)
                    if not any(q in st.lty for q in op):
                        al.append([o[0] - y, o[1] - y]); keys.append('yy=%s+%s;%s+%s' % (op[0] + op[1]))
                else:
                    for (u, q1), (v, q2) in itertools.combinations(list(zip(d, prs)), 2):
                        if u.c and v.c and q1 not in st.lty and q2 not in st.lty:
                            al.append([u - y, v - y]); keys.append('yy=%s+%s;%s+%s' % (q1 + q2))
                D.append((('min',) + sub, al)); META.append(('MIN', ex.cl.cid, sub, keys))
        st.genmeta = META
        return D

    def cov_meta(s, st, ti, j):
        sz, sub, ci, mk, ex = st.tests[ti]
        got = s.lcache.get((sz, j))
        if got is None:
            pat = s.lib.pats[sz][j]; nb = 7 - sz
            V = exact_vertices(nb, list(pat.values()))
            VR = np.array([[float(min(sum(l[b] for b in o) for o in pat[ty])) if ty in pat else 0.0
                            for ty in range(1 << sz)] for l in V])
            keys = []
            for r in s.lib.M[sz][j]:
                if not r.any(): continue
                err = np.abs(VR - r).max(1); k = int(np.argmin(err))
                assert err[k] < 1e-6, ('row is not an exact vertex row', sz, j, err[k])
                keys.append('lam=' + ','.join(str(v) for v in V[k]))
            got = s.lcache[(sz, j)] = (pat, keys)
        return ('COV', ex.cl.cid, sub, got[1], got[0])

    def meta_of(s, st, d):
        if d[0] == 'g': return st.genmeta[d[1]]
        return s.cov_meta(st, d[1], d[2])

    # ---- tree pieces
    def leaf(s, c):
        if c is None: s.uncert += 1; return Node('L', ([], False))
        pairs, inf = c
        deps = [l for l, _ in pairs]
        return Node('L', (pairs, inf), deps=deps)

    def backjump_check(s, tr, prefix, what):
        bad = [l for l in tr.deps if l.startswith(prefix)]
        if bad: s.viol.append((what, prefix, bad[:5]))

    def rec(s, st, depth):
        lp = s.lp; s.nodes += 1; s.depthmax = max(depth, s.depthmax)
        u = lp.closed()
        if u is not None: s.leaves += 1; return u, s.leaf(lp.leafcert)
        if time.time() - s.start > s.maxsec: s.surv = ('time', st, lp.pt()); raise Survivor
        p = lp.pt(); viol = s.violated(st, p)
        if viol: return s.branch(st, viol, depth)
        if st.nint < len(s.intros): return s.intro(st, p, depth)
        s.surv = ('point', st, p); raise Survivor

    def add_alt(s, uid, j, exprs):
        for i, e in enumerate(exprs):
            s.lp.lq.append('%d:%d:%d' % (uid, j, i)); s.soft(e)

    def branch(s, st, viol, depth):
        lp = s.lp; viol.sort(key=lambda a: -a[0]); best = None
        cand = []
        for vv, d in viol[:60]:
            tag, al = s.alts(st, d); cand.append((len(al) - min(vv, 20) / 5 - min(s.act.get(tag, 0), 3), tag, al, d))
        cand.sort(key=lambda a: a[0])
        nr = lp.nr; base = (1 << nr) - 1
        for _, tag, al, d in cand[:s.K]:
            ch = []; dead = 0; obs = 0; deadc = {}
            uid = s.new_uid()
            for j, a in enumerate(al):
                s.add_alt(uid, j, a)
                u = lp.closed()
                c = lp.leafcert
                if u is None: ch.append((j, a)); obs += lp.h.getInfo().objective_function_value - s.t0
                lp.trunc(nr, lp.nc)
                if u is not None:
                    if not u >> nr:
                        s.leaves += 1; tr = s.leaf(c)
                        s.backjump_check(tr, '%d:' % uid, 'candidate-leaf')
                        return u, tr
                    dead |= u & base; deadc[j] = c
                if best is not None and len(ch) > best[0][0]: break
            else:
                sc = (len(ch), obs)
                if best is None or sc < best[0]: best = (sc, tag, ch, al, dead, deadc, d, uid)
                if len(ch) <= 1: break
        sc, tag, ch, al, dead, deadc, d, uid = best; used = dead; kids = {}
        meta = s.meta_of(st, d)
        assert len(meta[3]) == len(al), (meta, len(al))
        s.leaves += len(al) - len(ch)
        for j, a in ch:
            s.add_alt(uid, j, a)
            u, tr = s.rec(st, depth + 1); lp.trunc(nr, lp.nc)
            if not u >> nr:
                for k in s.act: s.act[k] *= 0.99
                s.backjump_check(tr, '%d:%d:' % (uid, j), 'branch')
                return u, tr
            used |= u & base; kids[j] = tr
        s.act[tag] = s.act.get(tag, 0) + 1
        out = [(meta[3][j], kids[j] if j in kids else s.leaf(deadc[j])) for j in range(len(al))]
        mems = set(meta[2])
        return used, Node(meta[0], (uid, meta), out, mems=mems)

    def expr(s, e):
        lp = s.lp
        t = ['%s*%s' % (lp.cname[c], Fr(v)) for c, v in e.c.items()]
        if e.k or not t: t.append('c*%s' % Fr(e.k))
        return ','.join(t)

    def two(s, st, depth, exprs_list, kind, tag):
        lp = s.lp; used = 0; kids = []
        uid = s.new_uid(); ex = s.expr(exprs_list[0][0])
        for j, al in enumerate(exprs_list):
            nr = lp.nr
            for i, e in enumerate(al): lp.lq.append('%d:%d:%d' % (uid, j, i)); lp.ge0(e)
            u, tr = s.rec(st, depth + 1); lp.trunc(nr, lp.nc)
            if not u >> nr:
                s.backjump_check(tr, '%d:%d:' % (uid, j), 'sign')
                return u, tr
            used |= u & ((1 << nr) - 1); kids.append(('pos' if j == 0 else 'neg', tr))
        return used, Node('SIGN', (uid, ex), kids)

    def intro(s, st, p, depth):
        lp = s.lp; fn = s.intros[st.nint]; s.pmask = 0
        try: r = fn(s, st, p)
        except eng.Split as sp:
            return s.two(st, depth, [[sp.e], [-sp.e]], 'split', None)
        pmask = s.pmask
        if r is None:
            n = st.copy(); n.__dict__.update({k: v for k, v in st.__dict__.items() if k not in n.__dict__}); n.gen = st.gen; n.nint += 1
            return s.rec(n, depth)
        name, ctx, items = r[:3]
        cl = ctx; cost = X(); checks = []
        for gi, (ats, am) in enumerate(items):
            sz = eng.Sum(cl.atoms[a] for a in ats if a in cl.atoms)
            checks.append(('am', gi, am))
            if not (sz - am).zero(): checks.append(('left', gi, sz - am))
            cost = cost + am
        checks.append(('cost', 0, T - cost))
        slacks = {}; vals = []; vdeps = []
        for kind, gi, e in checks:
            if not e.c:
                assert e.k > -1e-9, ('bad const', name)
                if kind == 'left' and e.k < 0: slacks[gi] = Fr(-e.k)
                if kind == 'cost' and e.k < 0: lp.qover = max(lp.qover, Fr(-e.k))
                vals.append((kind, gi, []))
                continue
            m, u = lp.minexpr2(e)
            if m is None:
                lp.ncert += 1
                if not lp.lastinf: lp.nfail += 1; lp.fails.append(('inf-intro', name))
                s.leaves += 1; return u | pmask, s.leaf(lp.last)
            assert m > -1e-6, ('invalid query', name, m, e.c, e.k)
            pmask |= u
            vals.append((kind, gi, lp.vcert)); vdeps += [l for l, _ in lp.vcert]
            lb = lp.lastlb
            if lb is not None and lb < 0:
                if kind == 'left': slacks[gi] = -lb; lp.maxslack = max(lp.maxslack, -lb)
                elif kind == 'cost': lp.qover = max(lp.qover, -lb)
        # strictness claims of the request (engine: it.ltx / it.lty), each with its own certificate
        strict = []
        if isinstance(items, eng.It):
            for bound, pairs in (('x', items.ltx), ('y', items.lty)):
                for P_, Nm in pairs:
                    assert Nm == name
                    av = X()
                    for ats, am in items:
                        pres = [a for a in ats if a in cl.atoms]
                        if pres and all(P_ in a for a in pres): av = av + am
                    e = av - (S - (st.x if bound == 'x' else st.y))
                    if not e.c:
                        assert e.k > -1e-9, ('strictness not provided', name, P_, bound, e.k)
                        strict.append((P_, bound, []))
                    else:
                        m, u = lp.minexpr2(e)
                        assert m is None or m > -1e-6, ('strictness not provided', name, P_, bound, m)
                        cc = lp.last[0] if m is None else lp.vcert
                        strict.append((P_, bound, cc)); vdeps += [l for l, _ in cc]
        # text of the request (before the new columns exist)
        if ctx in st.cl: cref = ctx.cid
        else:
            for q in st.cl:
                if set(ctx.mem) <= set(q.mem):
                    pr = q.proj(ctx.mem)
                    if pr.keys() == ctx.atoms.keys() and all(pr[a].c == ctx.atoms[a].c and pr[a].k == ctx.atoms[a].k for a in pr):
                        break
            else: raise AssertionError('projection clique not found')
            cref = 'proj:%s:%s' % (q.cid, ','.join(ctx.mem))
        groups = []
        for gi, (ats, am) in enumerate(items):
            pres = [a for a in ats if a in cl.atoms]
            sz = eng.Sum(cl.atoms[a] for a in pres)
            groups.append((gi, [akey(a) for a in pres], (sz - am).zero(), s.expr(am)))
        uid = s.new_uid()
        nr, nc = lp.nr, lp.nc
        n = st.copy(); n.__dict__.update({k: v for k, v in st.__dict__.items() if k not in n.__dict__})
        c2 = s.add_member(cl, name, items, slacks, uid)
        c2.cid = name
        if ctx in n.cl: n.cl[n.cl.index(ctx)] = c2 if not (len(r) > 3 and r[3]) else ctx
        if c2 not in n.cl: n.cl.append(c2)
        n.nint += 1; n.names.add(name)
        for a in items.ltx if isinstance(items, eng.It) else (): n.ltx.add(a)
        for a in items.lty if isinstance(items, eng.It) else (): n.lty.add(a); n.ltx.add(a)
        s.mk_tests(n); u, tr = s.rec(n, depth); lp.trunc(nr, nc)
        node = Node('REQ', (uid, name, cref, groups, vals, strict), [tr], deps=vdeps, mems=[name])
        if u >> nr: return (u & ((1 << nr) - 1)) | pmask, node
        # the engine drops the request here; keep it if the subtree still talks about the new member
        if name in tr.mems or any(l.startswith('%d:' % uid) for l in tr.deps):
            s.kept_req += 1
            return u, node
        s.dropped_req += 1
        return u, tr

    def add_member(s, cl, name, items, slacks, uid):
        lp = s.lp; new = {}; tot = X(); done = set()

        def split(a):
            lp.cq.append('n:%s:%s' % (name, akey(a))); n = lp.col()
            lp.lq.append('%d:cap:%s' % (uid, akey(a))); lp.ge0(cl.atoms[a] - n)
            new[a] = cl.atoms[a] - n; new[a | {name}] = n
            return n

        for gi, (ats, am) in enumerate(items):
            ats = [a for a in ats if a in cl.atoms]
            sz = eng.Sum(cl.atoms[a] for a in ats); left = sz - am
            for a in ats: assert a not in done; done.add(a)
            if left.zero():
                for a in ats: new[a] = cl.atoms[a]
                continue
            grp = X()
            for a in ats:
                n = split(a); grp = grp + n; tot = tot + n
            lp.cur = cert.BASE + slacks.get(gi, Fr(0)); lp.lq.append('%d:grp:%d' % (uid, gi)); lp.ge0(left - grp); lp.cur = cert.BASE
        for a in cl.atoms:
            if a in done: continue
            tot = tot + split(a)
        o = S - tot; lp.lq.append('%d:out' % uid); lp.ge0(o); new[frozenset([name])] = o
        return eng.Clique(cl.mem + (name,), new)


# ------------------------------------------------------------------ writing
def snap(pairs, inf, extra):
    if not pairs and not extra: return []
    scale = 1.0
    if inf and pairs: scale = 1.0 / max(q for _, q in pairs)
    out = []
    for l, q in pairs:
        n = round(q * scale * SNAP)
        if n > 0: out.append((l, Fr(n, SNAP)))
    return out + extra


def certtext(c): return ' '.join('%s=%s' % (l, q) for l, q in c)


def write(node, out):
    k = node.kind
    if k == 'L':
        pairs, inf = node.data
        c = snap(pairs, inf, [] if inf else [('A.t0', Fr(1))])
        out.write('L %d %s\n' % (len(c), certtext(c)))
    elif k == 'SIGN':
        uid, ex = node.data
        out.write('SIGN %d %s %d\n' % (uid, ex, len(node.ch)))
        for key, ch in node.ch: out.write('ALT %s\n' % key); write(ch, out)
    elif k in ('GAP', 'MIN'):
        uid, meta = node.data
        out.write('%s %d %s %s %d\n' % (k, uid, meta[1], ','.join(meta[2]), len(node.ch)))
        for key, ch in node.ch: out.write('ALT %s\n' % key); write(ch, out)
    elif k == 'COV':
        uid, meta = node.data
        pat = ';'.join('%d:%s' % (ty, '|'.join(''.join(map(str, o)) for o in v)) for ty, v in sorted(meta[4].items()))
        out.write('COV %d %s %s %s %d\n' % (uid, meta[1], ','.join(meta[2]), pat, len(node.ch)))
        for key, ch in node.ch: out.write('ALT %s\n' % key); write(ch, out)
    elif k == 'REQ':
        uid, name, cref, groups, vals, strict = node.data
        out.write('REQ %d %s %s %d %d %d\n' % (uid, name, cref, len(groups), len(vals), len(strict)))
        for gi, atoms, full, am in groups:
            out.write('GRP %d %s %d %s\n' % (gi, ','.join(atoms) or '-', full, am))
        for kind, gi, c in vals:
            cc = snap(c or [], False, [])
            out.write('VAL %s %d %d %s\n' % (kind, gi, len(cc), certtext(cc)))
        for P_, bound, c in strict:
            cc = snap(c or [], False, [])
            out.write('STRICT %s %s %d %s\n' % (P_, bound, len(cc), certtext(cc)))
        write(node.ch[0], out)


def main():
    sys.setrecursionlimit(10000)
    names = ARG.names.split(',')
    ALL = dict(G=strat.G, F=strat.F, I=strat.I, Wif=strat.Wif, Wgi=strat.Wgi, Wig=strat.Wig,
               H1=strat.H1, H2=strat.H2, H3=strat.H3); ALL.update(strat2.EXTRA)

    def setup2(s, st):
        lp = s.lp
        lp.cq += ['x', 'y', 'z']
        lp.lq += ['A.ylb', 'A.yx', 'A.xy', 'A.zw', 'A.B']
        strat.setup(s, st)
        st.cl[0].cid = 'root'
        lp.lq.append('A.region'); lp.ge0(st.x - 10 * T + 1496)

    lib = eng.Lib(ARG.lib)
    s = Rec(ARG.t0, lib, setup2, [ALL[n] for n in names], maxsec=ARG.maxsec, verbose=False, pool=None,
            log=lambda m: print(m, flush=True), K=10)
    try:
        u, tree = s.rec(s.root, 0); closed = True
    except Survivor:
        closed = False; tree = None
    lp = s.lp
    print('closed' if closed else 'SURVIVOR(%s)' % s.surv[0], 'nodes', s.nodes, 'leaves', s.leaves, 'depth', s.depthmax,
          'time %.1f' % (time.time() - s.start))
    print('engine certificates', lp.ncert - lp.nfail, 'of', lp.ncert, 'worst', float(lp.worst) if lp.worst is not None else None)
    print('requests dropped by engine', s.dropped_req, 'kept because subtree names the member', s.kept_req,
          'uncertified leaves', s.uncert)
    print('backjumps that drop a row the returned subtree uses:', len(s.viol), s.viol[:3])
    if not closed:
        p = s.surv[2]; st = s.surv[1]
        print('survivor t=%.4f x=%.3f y=%.3f z=%.3f' % (p[0], st.x.ev(p), st.y.ev(p), st.z.ev(p)))
        return 1
    with open(ARG.out, 'w') as out:
        out.write('CASETREE 1 t0 %s k 187\n' % Fr(str(ARG.t0)))
        write(tree, out)
    print('dump written', ARG.out, os.path.getsize(ARG.out), 'bytes')
    return 0


if __name__ == '__main__':
    sys.exit(main())
