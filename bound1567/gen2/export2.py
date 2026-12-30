"""Write the search tree as Lean modules: patterns, the top of the tree with holes, and the subtrees in blocks.
Nothing here is trusted: the Lean checker re-verifies everything."""
import itertools, os
from fractions import Fraction as Fr
from math import gcd
from pats import exact_vertices

G = None            # the generator module (set by export)
PATS = None
used = {}


def patid(pi):
    if pi not in used:
        used[pi] = len(used)
    return used[pi]


def bval(v, o):
    return sum(x for i, x in enumerate(v) if o >> i & 1)


def mval(v, os_):
    return min((bval(v, o) for o in os_), default=0)


def solve_exact(cols, b):
    """x >= 0 with sum x_j cols[j] = b, by trying supports of independent columns"""
    n = len(b)
    for r in range(1, n + 1):
        for S_ in itertools.combinations(range(len(cols)), r):
            A = [[Fr(cols[j][i]) for j in S_] + [Fr(b[i])] for i in range(n)]
            row = 0
            piv = []
            for c in range(r):
                p = next((q for q in range(row, n) if A[q][c] != 0), None)
                if p is None:
                    break
                A[row], A[p] = A[p], A[row]
                A[row] = [a / A[row][c] for a in A[row]]
                for q in range(n):
                    if q != row and A[q][c] != 0:
                        f = A[q][c]
                        A[q] = [a - f * d for a, d in zip(A[q], A[row])]
                piv.append(c)
                row += 1
            if len(piv) < r or any(A[q][r] != 0 for q in range(row, n)):
                continue
            x = [A[i][r] for i in range(r)]
            if all(v >= 0 for v in x):
                return [(j, v) for j, v in zip(S_, x) if v > 0]
    return None


def pattern_data(pi):
    P = PATS[pi]
    s, nb = P.sz, P.nb
    opts = [P.opts.get(ty, []) for ty in range(1 << s)]
    allv = exact_vertices(nb, [[tuple(i for i in range(nb) if o >> i & 1) for o in os_] for os_ in opts if os_])
    verts = [tuple(v) for v in P.verts]
    dverts = []
    for v in allv:
        v = tuple(v)
        if v in verts:
            continue
        dom = next(i for i, w in enumerate(verts)
                   if all(mval(v, o) * sum(w) <= mval(w, o) * sum(v) for o in opts))
        dverts.append((v, dom))
    av = verts + [v for v, _ in dverts]
    live = [ty for ty in range(1 << s) if opts[ty]]
    stats = dict(leaves=0, gens=0)

    def build(gens, depth):
        assert depth < 60
        for ty in live:
            os_ = opts[ty]
            mins = [mval(g, os_) for g in gens]
            if not any(all(bval(g, o) == m for g, m in zip(gens, mins)) for o in os_):
                vec = [[bval(g, o) for g in gens] for o in os_]
                cand = [a for a in range(len(os_))
                        if not any(b != a and all(x <= y for x, y in zip(vec[b], vec[a])) and (vec[b] != vec[a] or b < a)
                                   for b in range(len(os_)))]
                i = next(a for a in cand if vec[a][0] == mins[0])
                k = next(t for t, m in enumerate(mins) if vec[i][t] != m)
                j = next(a for a in cand if vec[a][k] == mins[k])
                oi, oj = os_[i], os_[j]
                pos = [g for g in gens if bval(g, oj) < bval(g, oi)]
                neg = [g for g in gens if bval(g, oi) < bval(g, oj)]
                cs = [tuple((bval(p, oi) - bval(p, oj)) * q[c] + (bval(q, oj) - bval(q, oi)) * p[c] for c in range(nb))
                      for p in pos for q in neg]
                L = [g for g in gens if bval(g, oi) <= bval(g, oj)] + cs
                R = [g for g in gens if bval(g, oj) <= bval(g, oi)] + cs
                return '(.node %d %d %d %s %s)' % (ty, i, j, build(L, depth + 1), build(R, depth + 1))
        common = []
        for ty in live:
            os_ = opts[ty]
            common.append([a for a, o in enumerate(os_) if all(bval(g, o) == mval(g, os_) for g in gens)])
        for ch in itertools.product(*common):
            choice = [0] * (1 << s)
            for ty, a in zip(live, ch):
                choice[ty] = a
            ok = [vi for vi, v in enumerate(av) if all(bval(v, opts[ty][choice[ty]]) == mval(v, opts[ty]) for ty in live)]
            decs = []
            for g in gens:
                sol = solve_exact([av[vi] for vi in ok], g) if any(g) else []
                if sol is None:
                    break
                d = 1
                for _, x in sol:
                    d = d * x.denominator // gcd(d, x.denominator)
                decs.append('(%d, [%s])' % (d, ', '.join('(%d, %d)' % (ok[j], int(x * d)) for j, x in sol)))
            else:
                stats['leaves'] += 1
                stats['gens'] += len(gens)
                return '(.leaf %s [%s])' % (lst(choice), ', '.join(decs))
        raise AssertionError(('no decomposition', pi, gens))

    tree_ = build([tuple(1 if i == j else 0 for j in range(nb)) for i in range(nb)], 0)
    print('pattern', pi, 's', s, 'verts', len(verts), '+', len(dverts), stats)
    return '⟨%d, %d, [%s], [%s], [%s], %s⟩' % (
        s, nb, ', '.join(lst(o) for o in opts), ', '.join(lst(v) for v in verts),
        ', '.join('(%s, %d)' % (lst(v), d) for v, d in dverts), tree_)


def lst(l):
    return '[' + ', '.join(str(x) for x in l) + ']'


# ------------------------------------------------------------------ certificates
BITS = dict(mult=0, maxpos=0, leaves=0, shrunk=0, resolved=0)


def shrink(cert):
    """same rows, smaller multipliers, still passing the exact test"""
    M = max(w for _, w in cert)
    if M < 1 << 72:
        return cert
    for lim in (100, 1000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8, 10 ** 10):
        fr = [Fr(w, M).limit_denominator(lim) for _, w in cert]
        d = 1
        for q in fr:
            d = d * q.denominator // gcd(d, q.denominator)
        c2 = [(r, int(q * d)) for (r, _), q in zip(cert, fr) if q > 0]
        if d < 1 << 72 and G.check(c2):
            BITS['shrunk'] += 1
            return c2
    for N in (10 ** 9, 10 ** 12, 10 ** 15, 10 ** 18, 10 ** 20):
        c2 = [(r, (w * N + M // 2) // M) for r, w in cert]
        c2 = [(r, w) for r, w in c2 if w > 0]
        if G.check(c2):
            BITS['shrunk'] += 1
            return c2
    # solve again on the support
    rows = [r for r, _ in cert]
    c2 = G.exact_cert([], rows)
    assert c2 is not None, 'cannot shrink'
    assert max(w for _, w in c2) < 1 << 100, max(w for _, w in c2).bit_length()
    BITS['resolved'] += 1
    return c2


def leaf_nums(cert, pos, count):
    """pos: id(row) -> index in order of addition; count: number of rows"""
    cert = shrink(cert)
    m = {}
    rows = {}
    for r, w in cert:
        i = pos[id(r)]
        m[i] = m.get(i, 0) + w
        rows[i] = r
    g = 0
    for w in m.values():
        g = gcd(g, w)
    c = {}
    k = 0
    for i, w in m.items():
        w //= g
        m[i] = w
        for a, b in rows[i].c.items():
            c[a] = c.get(a, 0) + w * b
        k += w * rows[i].k
    bounds = sorted((a, v) for a, v in c.items() if a != CK and v > 0)
    A = c.get(CK, 0) + sum(v for _, v in bounds)
    assert A <= 0 and A * KMIN + k < 0
    positions = sorted((count - 1 - i, w) for i, w in m.items())
    es = 0
    prev = -1
    for n, (p, w) in enumerate(positions):
        skip = p - prev - 1
        prev = p
        assert 0 <= skip < 256 and 0 < w < 1 << 104, (skip, w)
        BITS['mult'] = max(BITS['mult'], w.bit_length())
        es |= (skip | w << 8) << (112 * n)
    assert len(positions) < 256
    bs = 0
    for n, (a, v) in enumerate(bounds):
        assert a < 4096 and v < 1 << 100
        bs |= (a | v << 12) << (112 * n)
    BITS['leaves'] += 1
    return hex(es), hex(bs)


def lin(c, k):
    ts = sorted((a, b) for a, b in c.items() if a != CK and b)
    return '⟨[%s], %d, %d⟩' % (', '.join('(%d, %d)' % (a, b) for a, b in ts), c.get(CK, 0), k)



CK, KMIN = 1, 10 ** 12


def size_of(n):
    try:
        return n._sz
    except AttributeError:
        n._sz = 1 + sum(size_of(k) for k in n.kids)
        return n._sz


def child_pos(n, i, pos, count):
    rows = n.rows[i]
    if not rows:
        return pos, count
    p = dict(pos)
    c = count
    for r in rows:
        p[id(r)] = c
        c += 1
    return p, c


def node_text(n, pos, count, kids):
    """Lean text of node n, given the texts of its children"""
    if n.kind == 'leaf':
        return '(.leaf %s %s)' % leaf_nums(n.cert, pos, count)
    if n.kind == 'split':
        return '(.split %s\n %s\n %s)' % (lin(n.row.c, n.row.k), kids[0], kids[1])
    if n.kind == 'proj':
        return '(.proj %d %d\n %s)' % (n.clq, n.mask, kids[0])
    if n.kind == 'req':
        items = []
        L = 1
        for sigs, info in n.items:
            if info is None:
                items.append('⟨%s, none⟩' % lst(sigs))
            else:
                numc, numk, d, tau = info
                items.append('⟨%s, some (%s, %d, %d)⟩' % (lst(sigs), lin(numc, numk), d, tau))
                L = L * d // gcd(L, d)
        obls = []
        for tag, goal, cert in n.obls:
            p = dict(pos)
            p[id(goal)] = count
            obls.append('(%s, %s)' % leaf_nums(list(cert), p, count + 1))
        return '(.req %d %s [%s] %d %d [%s]\n %s)' % (
            n.clq, 'true' if n.keep else 'false', ', '.join(items), L, n.beta, ', '.join(obls), kids[0])
    assert n.kind == 'br'
    if n.tag[0] == 'gap':
        assert len(kids) == 2
        return '(.gap %d %d %d\n %s)' % (n.tag[1], n.ids[0], n.ids[1], '\n '.join(kids))
    if n.tag[0] == 'up':
        assert len(kids) == 2
        return '(.up %d %d %d\n %s)' % (n.tag[1], n.ids[0], n.ids[1], '\n '.join(kids))
    if n.tag[0] == 'min':
        assert len(kids) == 6
        return '(.tri %d %d %d %d\n %s)' % (n.tag[1], n.ids[0], n.ids[1], n.ids[2], '\n '.join(kids))
    assert n.tag[0] == 'cov'
    cs = '.nil'
    for k in reversed(kids):
        cs = '(.cons %s\n %s)' % (k, cs)
    return '(.cov %d %s %d\n %s)' % (n.tag[1], lst(n.ids), patid(n.tag[2]), cs)


class Sink:
    """collects definitions; large subterms are named"""

    def __init__(s, prefix):
        s.prefix = prefix
        s.defs = []

    def name(s, text):
        nm = '%s_%d' % (s.prefix, len(s.defs))
        s.defs.append('noncomputable def %s : Cert :=\n  %s\n' % (nm, text))
        return nm


def full(n, pos, count, sink):
    """the whole subtree as one term, with named parts"""
    kids = []
    for i, k in enumerate(n.kids):
        p, c = child_pos(n, i, pos, count)
        t = full(k, p, c, sink)
        if 60 < size_of(k):
            t = sink.name(t)
        kids.append(t)
    return node_text(n, pos, count, kids)


def export(gmod, tree, rootrows, pats, outdir, limit=None, group=None, perfile=None):
    limit = limit or int(os.environ.get("LIMIT", "400"))
    group = group or int(os.environ.get("GROUP", "350"))
    perfile = perfile or int(os.environ.get("PERFILE", "1800"))
    global G, PATS
    G, PATS = gmod, pats
    used.clear()
    os.makedirs(os.path.join(outdir, 'Cand', 'P'), exist_ok=True)
    os.makedirs(os.path.join(outdir, 'Cand', 'Data'), exist_ok=True)
    pieces = []          # (size, text of definitions, name)
    top = Sink('top')

    def rec(n, pos, count):
        if size_of(n) <= limit:
            sink = Sink('c%d' % len(pieces))
            text = full(n, pos, count, sink)
            sink.defs.append('noncomputable def c%d : Cert :=\n  %s\n' % (len(pieces), text))
            pieces.append((size_of(n), '\n'.join(sink.defs), 'c%d' % len(pieces)))
            return '.hole'
        kids = []
        for i, k in enumerate(n.kids):
            p, c = child_pos(n, i, pos, count)
            t = rec(k, p, c)
            if len(t) > 4000:
                t = top.name(t)
            kids.append(t)
        return node_text(n, pos, count, kids)

    pos = {id(r): i for i, r in enumerate(rootrows)}
    main = rec(tree, pos, len(rootrows))

    # blocks of consecutive holes, then files of consecutive blocks
    blocks = []
    cur, sz = [], 0
    for i, (s, _, _) in enumerate(pieces):
        if cur and sz + s > group:
            blocks.append((cur, sz))
            cur, sz = [], 0
        cur.append(i)
        sz += s
    if cur:
        blocks.append((cur, sz))
    files = []
    cur, sz = [], 0
    for b in blocks:
        if cur and sz + b[1] > perfile:
            files.append(cur)
            cur, sz = [], 0
        cur.append(b)
        sz += b[1]
    if cur:
        files.append(cur)

    bno = 0
    for f, bs in enumerate(files):
        out = ['import Cand.Top', '', 'set_option maxRecDepth 100000', '', 'namespace Cand', '']
        first = bs[0][0][0]
        chain = []
        for ids, _ in bs:
            for i in ids:
                out.append(pieces[i][1])
            out.append('theorem block%d : checkFrom pats (holes.drop %d) [%s] = true := by\n  decide +kernel\n'
                       % (bno, ids[0], ', '.join(pieces[i][2] for i in ids)))
            chain.append('  have h%d : Covered S holes %d := covered_add pats_ok %s block%d rfl'
                         % (len(chain) + 1, ids[-1] + 1, 'h' if not chain else 'h%d' % len(chain), bno))
            bno += 1
        last = bs[-1][0][-1] + 1
        out.append('theorem file%d {α : Type*} [DecidableEq α] (S : Sys α) (h : Covered S holes %d) :\n'
                   '    Covered S holes %d := by\n%s\n  exact h%d\n' % (f, first, last, '\n'.join(chain), len(chain)))
        out.append('end Cand')
        open(os.path.join(outdir, 'Cand', 'P', 'P%d.lean' % f), 'w').write('\n'.join(out))

    ptxt = [None] * len(used)
    for pi, j in used.items():
        ptxt[j] = pattern_data(pi)
    open(os.path.join(outdir, 'Cand', 'Data', 'Pats.lean'), 'w').write(
        'import Cand.Check\n\nset_option maxRecDepth 100000\n\nnamespace Cand\n\ndef pats : List Pat :=\n  [%s]\n\nend Cand\n'
        % ',\n   '.join(ptxt))
    topf = ['import Cand.Main', 'import Cand.Data.Pats', '', 'set_option maxRecDepth 100000', '', 'namespace Cand', '']
    topf += top.defs
    topf.append('noncomputable def tree : Cert :=\n  %s\n' % main)
    topf.append('noncomputable def holes : List St := (expandH pats tree root).2\n')
    topf.append('theorem pats_ok : pats.all patOK = true := by\n  decide +kernel\n')
    topf.append('theorem top_ok : (expandH pats tree root).1 = true := by\n  decide +kernel\n')
    topf.append('theorem holes_len : holes.length = %d := by\n  decide +kernel\n' % len(pieces))
    topf.append('end Cand')
    open(os.path.join(outdir, 'Cand', 'Top.lean'), 'w').write('\n'.join(topf))

    imports = ['import Cand.P.P%d' % f for f in range(len(files))]
    body_ = ['theorem root_sound {α : Type*} [DecidableEq α] (S : Sys α) : Sound S root := by',
             '  have h0 : Covered S holes 0 := covered_zero S holes']
    for f in range(len(files)):
        body_.append('  have h%d := file%d S h%d' % (f + 1, f, f))
    body_.append('  exact sound_of_covered pats pats_ok tree root holes rfl top_ok (holes_len.symm ▸ h%d)' % len(files))
    open(os.path.join(outdir, 'Cand', 'Run.lean'), 'w').write(
        '\n'.join(imports) + '\n\nnamespace Cand\n\n' + '\n'.join(body_) + '\n\nend Cand\n')
    st = dict(pieces=len(pieces), blocks=len(blocks), files=len(files), nodes=size_of(tree),
              topnodes=main.count('(.') + sum(d.count('(.') for d in top.defs))
    st.update(BITS)
    print('export', st, flush=True)
