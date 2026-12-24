#!/usr/bin/env python3
"""Negative controls: corrupt the dump in one place and require verify.py to reject it.
usage: mutate.py dump [trials] [seed]"""
import sys, random, copy
from fractions import Fraction as Fr
import verify


def parse(lines):
    it = iter(lines); head = next(it)

    def node():
        w = next(it).split()
        n = {'w': w, 'extra': [], 'alts': [], 'child': None}
        if w[0] == 'REQ':
            for _ in range(int(w[4]) + int(w[5]) + int(w[6])):
                n['extra'].append(next(it).split())
            n['child'] = node()
        elif w[0] != 'L':
            for _ in range(int(w[-1])):
                a = next(it).split()
                n['alts'].append([a, node()])
        return n
    return head, node()


def emit(head, root):
    out = [head]

    def rec(n):
        out.append(' '.join(n['w']))
        for e in n['extra']:
            out.append(' '.join(e))
        for a, c in n['alts']:
            out.append(' '.join(a)); rec(c)
        if n['child'] is not None:
            rec(n['child'])
    rec(root)
    return out


def walk(n):
    yield n
    for _, c in n['alts']:
        yield from walk(c)
    if n['child'] is not None:
        yield from walk(n['child'])


def drop_alt(n, i):
    del n['alts'][i]; n['w'][-1] = str(len(n['alts']))


def m_drop_cov(n, rng):
    if not n['alts']:
        return False
    drop_alt(n, -1); return True


PRESENT = {}          # uid of a cover split -> point types present there (recorded on the unmutated dump)


class Recorder(verify.Checker):
    def rule_cover(s, atoms, anchors, text):
        PRESENT[s.cur_uid] = {sum(1 << i for i, m in enumerate(anchors) if m in a) for a in atoms} - {0}
        return super().rule_cover(atoms, anchors, text)

    def split(s, kind, uid, w):
        s.cur_uid = uid
        return super().split(kind, uid, w)


def m_break_pattern(n, rng):
    nb = 7 - len(n['w'][3].split(','))
    full = (1 << len(n['w'][3].split(','))) - 1
    pat = {int(p.split(':')[0]): p.split(':')[1].split('|') for p in n['w'][4].split(';')}
    here = PRESENT[int(n['w'][1])]
    pairs = [(a, b) for a in pat for b in pat if a < b and a | b == full and a in here and b in here]
    rng.shuffle(pairs)
    for a, b in pairs:
        comp = ''.join(str(i) for i in range(nb) if str(i) not in pat[b][0])
        if comp:
            pat[a][0] = comp
            n['w'][4] = ';'.join('%d:%s' % (t, '|'.join(o)) for t, o in sorted(pat.items()))
            return True
    return False


def m_uniform_lambda(n, rng):
    nb = 7 - len(n['w'][3].split(','))
    i = rng.randrange(len(n['alts']))
    new = 'lam=' + ','.join([str(Fr(1, nb))] * nb)
    if n['alts'][i][0][1] == new:
        return False
    n['alts'][i][0] = ['ALT', new]; return True


def m_drop_multiplier(n, rng):
    toks = [t for t in n['w'][2:] if not t.startswith('A.t0=')]
    if not toks:
        return False
    best = max(range(len(toks)), key=lambda i: Fr(toks[i].rsplit('=', 1)[1]))
    del toks[best]; n['w'] = ['L', str(len(toks))] + toks; return True


def m_inflate_request(n, rng):
    g = [e for e in n['extra'] if e[0] == 'GRP']
    e = rng.choice(g); e[4] = e[4] + ',c*1'; return True


def m_full_flag(n, rng):
    g = [e for e in n['extra'] if e[0] == 'GRP' and e[3] == '0']
    if not g:
        return False
    rng.choice(g)[3] = '1'; return True


def m_drop_group_atom(n, rng):
    g = [e for e in n['extra'] if e[0] == 'GRP' and ',' in e[2]]
    if not g:
        return False
    e = rng.choice(g); a = e[2].split(','); del a[rng.randrange(len(a))]; e[2] = ','.join(a); return True


def m_drop_strict(n, rng):
    idx = [i for i, e in enumerate(n['extra']) if e[0] == 'STRICT']
    if not idx:
        return False
    del n['extra'][rng.choice(idx)]; n['w'][6] = str(int(n['w'][6]) - 1); return True


def m_drop_branch(n, rng):
    if not n['alts']:
        return False
    drop_alt(n, -1); return True


def m_swap_sign(n, rng):
    """swap the subtrees and rename their references to the split row, so only the content differs"""
    uid = n['w'][1]
    a, b = n['alts'][0][1], n['alts'][1][1]
    for sub, old, new in ((a, '0', '1'), (b, '1', '0')):
        for m in walk(sub):
            for line in [m['w']] + m['extra']:
                line[:] = [t.replace('%s:%s:' % (uid, old), '%s:%s:' % (uid, new), 1) if t.startswith('%s:%s:' % (uid, old)) else t
                           for t in line]
    n['alts'][0][1], n['alts'][1][1] = b, a; return True


MUTATIONS = [
    ('drop a cover branch', 'COV', m_drop_cov),
    ('make two complementary types share no block', 'COV', m_break_pattern),
    ('replace a cover weight by the uniform one', 'COV', m_uniform_lambda),
    ('delete the largest multiplier of a leaf', 'L', m_drop_multiplier),
    ('request one unit more', 'REQ', m_inflate_request),
    ('claim a partly avoided group is fully avoided', 'REQ', m_full_flag),
    ('remove an atom from a request group', 'REQ', m_drop_group_atom),
    ('delete a strictness claim', 'REQ', m_drop_strict),
    ('drop a gap branch', 'GAP', m_drop_branch),
    ('drop a minimality branch', 'MIN', m_drop_branch),
    ('drop a sign branch', 'SIGN', m_drop_branch),
    ('swap the two sign subtrees', 'SIGN', m_swap_sign),
]


def check(lines, t0=Fr(6279, 40)):
    c = verify.Checker(t0)
    try:
        c.run(lines)
        return None
    except (verify.Bad, StopIteration, ValueError, KeyError, IndexError) as e:
        return str(e)


def main():
    sys.setrecursionlimit(20000)
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    head, root = parse(open(sys.argv[1]).read().splitlines())
    rc = Recorder(Fr(6279, 40))
    assert rc.run(emit(head, root)), 'unmutated dump must pass'
    nodes = list(walk(root))
    for title, kind, fn in MUTATIONS:
        cand = [i for i, n in enumerate(nodes) if n['w'][0] == kind]
        rng.shuffle(cand)
        done = rej = 0; why = {}
        for i in cand:
            if done == trials:
                break
            r2 = copy.deepcopy(root)
            target = list(walk(r2))[i]
            if not fn(target, rng):
                continue
            done += 1
            msg = check(emit(head, r2))
            if msg is not None:
                rej += 1; key = msg.split(':')[0][:40]; why[key] = why.get(key, 0) + 1
        print('%-48s rejected %2d of %2d  %s' % (title, rej, done, why), flush=True)


if __name__ == '__main__':
    main()
