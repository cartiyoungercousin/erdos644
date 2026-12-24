#!/usr/bin/env python3
"""Checker for a CASETREE dump. Python standard library only, exact rationals, no code from the search engine.

usage: verify.py dump [--t0 6279/40] [--no-region] [--drop-axiom NAME] [--eta 1/1000] [--count] [--stats]

UNITS      sizes in k/187 (S = 187 is k).  t = column "t" = request budget (tau-1).  Claim checked:
           no configuration with t in [t0, 165] satisfies the axioms A.* and x >= 10t-1496.

WHAT IS PROVED, GIVEN (trusted, not checked here):
  A.ylb  y >= (2t-187)/2            A.yx  x >= y                A.xy  2x+y <= 374-t
  A.zw   z <= x+y-(3t-374)          A.B   x+y <= 187
         for a triple B,C,E of members with no common point, |B&E|=x, |B&C|=y, |C&E|=z
  U.gap  any two members P,Q:  |P&Q| <= 2(187-t)  or  |P&Q| >= y
  U.min  any three members with no common point: some pair > XM=(4t-374)/3, or at least two pairs >= y;
         if two of the three are B,C (pair = y), the other pairs u,v satisfy:
         u > XM or v > XM or u >= x or v >= x or (u >= y and v >= y)
  U.req  any set of at most tau-1 points is missed by some member
  U.cover  seven members have a transversal of size <= 2

FILE FORMAT (one record per line, tokens separated by one space, tree in preorder)
  CASETREE 1 t0 <q> k 187
  node :=
    L <m> <label=q>*m
        Leaf. Farkas certificate: with q >= 0 the box maximum of  sum q*row  is < 0.
        Box: t in [t0,165], every other column in [0,187].
    SIGN <uid> <expr> 2                          then 2 x ( "ALT pos|neg" node )
    GAP  <uid> <clique> <P,Q> <n>                then n x ( "ALT le2f|gey" node )
    MIN  <uid> <clique> <P,Q,R> <n>              then n x ( "ALT <key>" node )
        key := xm=P+Q  |  x=P+Q  |  yy=P+Q;P+R
    COV  <uid> <clique> <anchors> <pattern> <n>  then n x ( "ALT lam=q,q,..." node )
        pattern := type:opt|opt;type:opt...   type = bitmask over <anchors>, opt = block indices; 7-|anchors| blocks
    REQ  <uid> <name> <cref> <ng> <nv> <ns>
        ng x "GRP <i> <atoms|-> <full 0|1> <expr>"     atoms of the context clique, <expr> = points avoided there
        nv x "VAL am|left|cost <i> <m> <label=q>*m"     request is legal: am>=0, size-am>=0, t-sum(am)>=0
        ns x "STRICT <P> x|y <m> <label=q>*m"           request holds >= 187-x (187-y) points of P, so with one
                                                       more point the reply meets P in < x (< y) points
        then one node
        cref := clique id | proj:<clique id>:<members>
  expr   := var*q , ... , c*q      vars: t x y z n:<name>:<atom>;  atom := members joined by '+'
  label  := A.ylb|A.yx|A.xy|A.zw|A.B|A.region|A.t0
          | <uid>:<j>:<i>    row i of alternative j (position in the list) of split uid
          | <uid>:cap:<atom> | <uid>:grp:<i> | <uid>:out       rows of request uid
  VAL/STRICT certificate for target e: box maximum of (sum q*row - e) <= sigma, sigma <= 1e-6 (so e >= -sigma).
  Cliques: "root" = B,C,E; a request creates the clique <name> = context members + name.
"""
import sys, itertools, argparse
from fractions import Fraction as Fr

S = Fr(187)
THI = Fr(165)
SIGMA = Fr(1, 10 ** 6)


class Bad(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Bad(msg)


# ---------------- linear expressions: dict var -> Fraction, '' = constant
def const(c):
    return {'': Fr(c)} if c else {}


def var(v, c=1):
    return {v: Fr(c)}


def lin(*terms):
    """lin((coef, expr), ...)"""
    out = {}
    for c, e in terms:
        for v, a in e.items():
            w = out.get(v, 0) + c * a
            if w:
                out[v] = w
            else:
                out.pop(v, None)
    return out


def total(exprs):
    return lin(*[(1, e) for e in exprs])


T = var('t')
K = const(S)
X_, Y_, Z_ = var('x'), var('y'), var('z')
TWOF = lin((2, K), (-2, T))
XM = lin((Fr(4, 3), T), (Fr(-2, 3), K))


class Checker:
    def __init__(s, t0, region=True, drop=(), eta=Fr(1, 1000), count=False):
        s.t0 = t0; s.eta = eta; s.count = count; s.failures = []
        need(t0 < THI, 't0 out of range')
        s.cols = {'t', 'x', 'y', 'z'}
        axioms = {
            'A.ylb': lin((1, Y_), (-1, T), (Fr(1, 2), K)),
            'A.yx': lin((1, X_), (-1, Y_)),
            'A.xy': lin((2, K), (-1, T), (-2, X_), (-1, Y_)),
            'A.zw': lin((1, X_), (1, Y_), (-3, T), (2, K), (-1, Z_)),
            'A.B': lin((1, K), (-1, X_), (-1, Y_)),
            'A.t0': lin((1, T), (-1, const(t0))),
        }
        if region:
            axioms['A.region'] = lin((1, X_), (-10, T), (1, const(1496)))
        for d in drop:
            axioms.pop(d, None)
        s.rows = dict(axioms)
        # facts used to discard impossible alternatives: y > 0 and x <= XM for t >= t0
        s.ypos = (2 * t0 - S) / 2 > 0
        ex = lin((1, XM), (-1, X_))
        comb = lin((Fr(1, 2), axioms.get('A.xy', {})), (Fr(1, 2), axioms.get('A.ylb', {})), (-1, ex))
        s.x_le_xm = bool(axioms.get('A.xy')) and bool(axioms.get('A.ylb')) and s.boxmax(comb) <= 0
        B, C, E = 'B', 'C', 'E'
        atoms = {fz(B, E): X_, fz(B, C): Y_, fz(C, E): Z_,
                 fz(B): lin((1, K), (-1, X_), (-1, Y_)),
                 fz(C): lin((1, K), (-1, Y_), (-1, Z_)),
                 fz(E): lin((1, K), (-1, X_), (-1, Z_))}
        s.cliques = {'root': ((B, C, E), atoms)}
        s.strict = {}
        s.uids = set()
        s.stats = dict(L=0, SIGN=0, GAP=0, MIN=0, COV=0, REQ=0, STRICT=0, nodes=0)
        s.worst = None; s.maxsigma = Fr(0); s.vcache = {}; s.used_axioms = {}; s.strict_used = 0
        s.used_patterns = set(); s.vacuous = 0

    # -------- certificates
    def boxmax(s, e):
        m = e.get('', Fr(0))
        for v, a in e.items():
            if v == '':
                continue
            need(v in s.cols, 'unknown column ' + v)
            if v == 't':
                m += a * (THI if a > 0 else s.t0)
            elif a > 0:
                m += a * S
        return m

    def combine(s, tokens):
        out = {}
        for tok in tokens:
            label, q = tok.rsplit('=', 1)
            q = Fr(q)
            need(q >= 0, 'negative multiplier on ' + label)
            need(label in s.rows, 'row not in scope: ' + label)
            if label.startswith('A.'):
                s.used_axioms[label] = s.used_axioms.get(label, 0) + 1
            for v, a in s.rows[label].items():
                out[v] = out.get(v, 0) + q * a
        return out

    def atleast(s, e, tokens):
        """certificate that e >= -sigma on the node; returns sigma >= 0"""
        comb = s.combine(tokens)
        sig = s.boxmax(lin((1, comb), (-1, e)))
        need(sig <= SIGMA, 'certificate does not give e >= 0 (slack %s)' % float(sig))
        sig = max(sig, Fr(0))
        s.maxsigma = max(s.maxsigma, sig)
        return sig

    def parse_expr(s, text):
        out = {}
        for term in text.split(','):
            v, a = term.rsplit('*', 1)
            if v == 'c':
                v = ''
            else:
                need(v in s.cols, 'expression uses unknown column ' + v)
            out = lin((1, out), (1, {v: Fr(a)} if Fr(a) else {}))
        return out

    # -------- the tree
    def run(s, lines):
        s.it = iter(lines)
        head = next(s.it).split()
        need(head[0] == 'CASETREE' and head[1] == '1' and head[5] == '187', 'bad header')
        s.node()
        need(next(s.it, None) is None, 'trailing lines after the tree')
        return not s.failures

    def line(s):
        ln = next(s.it, None)
        need(ln is not None, 'file ends inside the tree')
        return ln.split()

    def node(s):
        w = s.line()
        kind = w[0]
        s.stats['nodes'] += 1
        need(kind in ('L', 'SIGN', 'GAP', 'MIN', 'COV', 'REQ'), 'unknown record ' + kind)
        s.stats[kind] += 1
        if kind == 'L':
            m = int(w[1])
            need(len(w) == 2 + m, 'leaf length')
            try:
                val = s.boxmax(s.combine(w[2:]))
                need(val < 0, 'leaf certificate not negative: %s' % float(val))
                if s.worst is None or val > s.worst:
                    s.worst = val
            except Bad as e:
                if not s.count:
                    raise
                s.failures.append(str(e))
            return
        uid = int(w[1])
        need(uid not in s.uids, 'uid reused')
        s.uids.add(uid)
        if kind == 'REQ':
            s.request(uid, w)
        else:
            s.split(kind, uid, w)

    def inter(s, atoms, members):
        m = frozenset(members)
        return total(e for a, e in atoms.items() if m <= a)

    def split(s, kind, uid, w):
        n = int(w[-1])
        alts = []                       # filled while reading: (key, rows)
        if kind == 'SIGN':
            e = s.parse_expr(w[2])
            rules = {'pos': [e], 'neg': [lin((-1, e))]}

            def required(seen):
                need(sorted(seen) == ['neg', 'pos'], 'sign split needs both branches')
        else:
            cid = w[2]
            need(cid in s.cliques, 'unknown clique ' + cid)
            members, atoms = s.cliques[cid]
            sub = w[3].split(',')
            need(len(set(sub)) == len(sub) and set(sub) <= set(members), 'members not in clique')
            if kind == 'GAP':
                need(len(sub) == 2, 'gap needs two members')
                rules, required = s.rule_gap(atoms, sub)
            elif kind == 'MIN':
                need(len(sub) == 3, 'min needs three members')
                need(not any(frozenset(sub) <= a for a in atoms), 'triple may have a common point')
                rules, required = s.rule_min(atoms, sub)
            else:
                rules, required = s.rule_cover(atoms, sub, w[4])
        seen = []
        for j in range(n):
            al = s.line()
            need(al[0] == 'ALT' and len(al) == 2, 'ALT expected')
            key = al[1]
            rows = rules(key) if callable(rules) else rules.get(s.canon(key))
            need(rows is not None, 'alternative not given by the rule: ' + key)
            seen.append(s.canon(key))
            labels = ['%d:%d:%d' % (uid, j, i) for i in range(len(rows))]
            for l, r in zip(labels, rows):
                need(l not in s.rows, 'duplicate row label')
                s.rows[l] = r
            s.node()
            for l in labels:
                del s.rows[l]
        need(len(set(seen)) == len(seen), 'alternative repeated')
        required(seen)

    @staticmethod
    def canon(key):
        if key.startswith('yy='):
            return 'yy=' + ';'.join(sorted(key[3:].split(';')))
        return key

    # ---- U.gap
    def rule_gap(s, atoms, sub):
        a, b = sorted(sub)
        e = s.inter(atoms, sub)
        table = {'le2f': [lin((1, TWOF), (-1, e))], 'gey': [lin((1, e), (-1, Y_))]}

        def required(seen):
            need('le2f' in seen, 'gap: branch |P&Q| <= 2f missing')
            if 'gey' not in seen:
                need('y' in s.strict.get((a, b), ()), 'gap: branch >= y missing for %s%s' % (a, b))
                s.strict_used += 1
        return table, required

    # ---- U.min
    def rule_min(s, atoms, sub):
        pairs = [tuple(sorted(p)) for p in itertools.combinations(sorted(sub), 2)]
        name = lambda p: '%s+%s' % p
        d = {name(p): s.inter(atoms, p) for p in pairs}

        def rows(key):
            tag, _, rest = key.partition('=')
            ps = rest.split(';')
            need(all(p in d for p in ps), 'pair not in triple: ' + key)
            if tag == 'xm' and len(ps) == 1:
                return [lin((1, d[ps[0]]), (-1, XM))]
            if tag == 'x' and len(ps) == 1:
                need(('B', 'C') in pairs and ps[0] != 'B+C', 'x= only next to the pair B,C')
                return [lin((1, d[ps[0]]), (-1, X_))]
            if tag == 'yy' and len(ps) == 2 and ps[0] != ps[1]:
                return [lin((1, d[p]), (-1, Y_)) for p in ps]
            raise Bad('bad alternative ' + key)

        if ('B', 'C') in pairs:
            u, v = [name(p) for p in pairs if p != ('B', 'C')]
            fact = ['xm=' + u, 'xm=' + v, 'x=' + u, 'x=' + v, s.canon('yy=%s;%s' % (u, v)), 'xm=B+C']
        else:
            fact = ['xm=' + name(p) for p in pairs]
            fact += [s.canon('yy=%s;%s' % (name(p), name(q))) for p, q in itertools.combinations(pairs, 2)]

        def impossible(key):
            """True if this alternative cannot hold on the node"""
            tag, _, rest = key.partition('=')
            for p in rest.split(';'):
                pt = tuple(p.split('+'))
                below = s.strict.get(pt, ())
                if not d[p]:                                  # no atom: pair is 0, threshold is > 0
                    if s.ypos:
                        return True
                if tag == 'xm':
                    if s.x_le_xm and (below or pt in (('B', 'C'), ('B', 'E'))):
                        return True                           # pair < x, or = y or x; all <= XM
                elif tag == 'x':
                    if below:                                 # < x, or < y <= x (A.yx)
                        if 'x' in below or 'A.yx' in s.rows:
                            return True
                elif tag == 'yy':
                    if 'y' in below:
                        return True
            return False

        def required(seen):
            for key in fact:
                if key in seen:
                    continue
                need(impossible(key), 'min: case %s missing' % key)
                s.vacuous += 1
        return rows, required

    # ---- U.cover
    def vertices(s, nb, pattern):
        key = (nb, tuple(sorted(tuple(sorted(tuple(sorted(o)) for o in v)) for v in pattern.values())))
        if key in s.vcache:
            return s.vcache[key]
        planes = {tuple(int(i == b) for i in range(nb)) for b in range(nb)}
        for opts in pattern.values():
            for o, p in itertools.combinations(opts, 2):
                h = tuple((i in o) - (i in p) for i in range(nb))
                if any(h):
                    planes.add(max(h, tuple(-a for a in h)))
        out = set()
        for comb in itertools.combinations(sorted(planes), nb - 1):
            A = [[Fr(1)] * (nb + 1)] + [[Fr(a) for a in h] + [Fr(0)] for h in comb]
            for c in range(nb):
                p = next((r for r in range(c, nb) if A[r][c]), None)
                if p is None:
                    break
                A[c], A[p] = A[p], A[c]
                A[c] = [v / A[c][c] for v in A[c]]
                for r in range(nb):
                    if r != c and A[r][c]:
                        g = A[r][c]
                        A[r] = [a - g * b for a, b in zip(A[r], A[c])]
            else:
                lam = tuple(A[i][nb] for i in range(nb))
                if all(v >= 0 for v in lam):
                    out.add(lam)
        s.vcache[key] = sorted(out)
        return s.vcache[key]

    def rule_cover(s, atoms, anchors, text):
        sz = len(anchors); nb = 7 - sz; full = (1 << sz) - 1
        need(sz >= 2 and nb >= 1, 'bad number of anchors')
        need(not any(frozenset(anchors) <= a for a in atoms), 'anchors may have a common point')
        size = {}
        for a, e in atoms.items():
            ty = sum(1 << i for i, m in enumerate(anchors) if m in a)
            if ty:
                size[ty] = lin((1, size.get(ty, {})), (1, e))
        pattern = {}
        for part in text.split(';'):
            ty, opts = part.split(':')
            ty = int(ty)
            need(0 < ty < full and ty not in pattern, 'bad type in pattern')
            pattern[ty] = [frozenset(int(c) for c in o) for o in opts.split('|')]
            need(all(o and all(0 <= b < nb for b in o) for o in pattern[ty]), 'bad block index')
        # every two points that could be a transversal of the anchors share a block
        for t1, t2 in itertools.combinations(sorted(size), 2):
            if t1 | t2 == full:
                need(t1 in pattern and t2 in pattern, 'type %d or %d has no block option' % (t1, t2))
                need(all(o & p for o in pattern[t1] for p in pattern[t2]), 'types %d,%d can avoid each other' % (t1, t2))
        s.used_patterns.add((sz, text))

        def weight(lam):
            return {ty: (min(sum(lam[b] for b in o) for o in pattern[ty]) if ty in pattern else Fr(0)) for ty in size}

        given = []

        def rows(key):
            if not key.startswith('lam='):
                return None
            lam = [Fr(v) for v in key[4:].split(',')]
            need(len(lam) == nb and all(v >= 0 for v in lam) and sum(lam) == 1, 'lambda not in the simplex')
            r = weight(lam)
            given.append(r)
            load = lin(*[(r[ty], size[ty]) for ty in size])
            return [lin((1, load), (-1, T), (-1, const(s.eta)))]

        def required(seen):
            for lam in s.vertices(nb, pattern):
                r = weight(lam)
                if not any(r.values()):
                    continue
                need(any(all(g[ty] >= r[ty] for ty in size) for g in given),
                     'cover: vertex %s not dominated by any branch' % (','.join(map(str, lam))))
        return rows, required

    # ---- U.req
    def request(s, uid, w):
        _, _, name, cref, ng, nv, ns = w
        ng, nv, ns = int(ng), int(nv), int(ns)
        need(all(name not in m for m, _ in s.cliques.values()) and '+' not in name and ':' not in name, 'member name reused')
        if cref.startswith('proj:'):
            _, qid, mem = cref.split(':')
            need(qid in s.cliques, 'unknown clique ' + qid)
            qm, qa = s.cliques[qid]
            members = tuple(mem.split(','))
            need(set(members) <= set(qm) and len(set(members)) == len(members), 'projection members')
            atoms = {}
            for a, e in qa.items():
                b = a & frozenset(members)
                if b:
                    atoms[b] = lin((1, atoms.get(b, {})), (1, e))
        else:
            need(cref in s.cliques, 'unknown clique ' + cref)
            members, atoms = s.cliques[cref]
        groups = {}; used = set()
        for i in range(ng):
            g = s.line()
            need(g[0] == 'GRP' and int(g[1]) == i, 'GRP expected')
            names = [] if g[2] == '-' else [frozenset(a.split('+')) for a in g[2].split(',')]
            for a in names:
                need(a in atoms and a not in used, 'group atom absent or used twice')
                used.add(a)
            groups[i] = (names, int(g[3]), s.parse_expr(g[4]))
        vals = {}
        for _ in range(nv):
            v = s.line()
            need(v[0] == 'VAL' and len(v) == 4 + int(v[3]), 'VAL expected')
            vals[(v[1], int(v[2]))] = v[4:]
        strict = []
        for _ in range(ns):
            v = s.line()
            need(v[0] == 'STRICT' and len(v) == 4 + int(v[3]), 'STRICT expected')
            strict.append((v[1], v[2], v[4:]))
        left = {}
        for i, (names, full, am) in groups.items():
            size = total(atoms[a] for a in names)
            need(('am', i) in vals, 'no certificate am>=0')
            s.atleast(am, vals[('am', i)])
            diff = lin((1, size), (-1, am))
            if full:
                need(not diff, 'group marked full but amount differs from size')
                left[i] = None
            else:
                need(('left', i) in vals, 'no certificate size-am>=0')
                sig = s.atleast(diff, vals[('left', i)])
                left[i] = lin((1, diff), (1, const(sig)))
        need(('cost', 0) in vals, 'no certificate cost<=t')
        s.atleast(lin((1, T), *[(-1, am) for _, _, am in groups.values()]), vals[('cost', 0)])
        claims = []
        for P, bound, cert in strict:
            need(P in members and bound in ('x', 'y'), 'bad STRICT')
            inside = [am for names, _, am in groups.values() if names and all(P in a for a in names)]
            s.atleast(lin((1, total(inside)), (-1, K), (1, X_ if bound == 'x' else Y_)), cert)
            claims.append((tuple(sorted((P, name))), bound))
            s.stats['STRICT'] += 1

        # rows of the reply
        new = {}; added_rows = []; added_cols = []
        outside = []

        def addrow(label, expr):
            need(label not in s.rows, 'duplicate row label')
            s.rows[label] = expr
            added_rows.append(label)

        def cut(a):
            an = '+'.join(sorted(a))
            col = 'n:%s:%s' % (name, an)
            need(col not in s.cols, 'column exists')
            s.cols.add(col); added_cols.append(col)
            addrow('%d:cap:%s' % (uid, an), lin((1, atoms[a]), (-1, var(col))))
            new[a] = lin((1, atoms[a]), (-1, var(col)))
            new[a | {name}] = var(col)
            outside.append(var(col))
            return var(col)

        for i, (names, full, am) in groups.items():
            if full:
                for a in names:
                    new[a] = atoms[a]
                continue
            trace = total([cut(a) for a in names])
            addrow('%d:grp:%d' % (uid, i), lin((1, left[i]), (-1, trace)))
        for a in atoms:
            if a not in used:
                cut(a)
        rest = lin((1, K), (-1, total(outside)))
        addrow('%d:out' % uid, rest)
        new[fz(name)] = rest

        s.cliques[name] = (members + (name,), new)
        old = {p: s.strict.get(p) for p, _ in claims}
        for p, b in claims:
            s.strict[p] = s.strict.get(p, frozenset()) | {b}
        s.node()
        for p, v in old.items():
            if v is None:
                s.strict.pop(p, None)
            else:
                s.strict[p] = v
        del s.cliques[name]
        for l in added_rows:
            del s.rows[l]
        for c in added_cols:
            s.cols.discard(c)


def fz(*a):
    return frozenset(a)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('dump')
    ap.add_argument('--t0', default='6279/40')
    ap.add_argument('--no-region', action='store_true')
    ap.add_argument('--drop-axiom', action='append', default=[])
    ap.add_argument('--eta', default='1/1000')
    ap.add_argument('--count', action='store_true', help='count failing leaves instead of stopping at the first')
    ap.add_argument('--stats', action='store_true')
    a = ap.parse_args()
    sys.setrecursionlimit(20000)
    c = Checker(Fr(a.t0), region=not a.no_region, drop=a.drop_axiom, eta=Fr(a.eta), count=a.count)
    with open(a.dump) as fh:
        lines = fh.read().splitlines()
    try:
        ok = c.run(lines)
    except (Bad, StopIteration, ValueError, KeyError, IndexError) as e:
        print('REJECTED at node %d: %s: %s' % (c.stats['nodes'], type(e).__name__, e))
        return 1
    if not ok:
        print('REJECTED: %d leaf certificates fail, e.g. %s' % (len(c.failures), c.failures[0]))
        return 1
    print('ACCEPTED: no configuration with t in [%s, %s]' % (a.t0, THI))
    print('records', c.stats)
    print('largest leaf maximum %s (must be < 0); largest sigma %s' % (float(c.worst), float(c.maxsigma)))
    if a.stats:
        print('axiom uses in certificates', c.used_axioms)
        print('distinct cover patterns used', len(c.used_patterns), '; vertex sets computed', len(c.vcache))
        print('alternatives discarded as impossible', c.vacuous, '; gap branches omitted by strictness', c.strict_used)
    return 0


if __name__ == '__main__':
    sys.exit(main())
