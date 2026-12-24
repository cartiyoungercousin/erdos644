"""Experimental branch rules (they CHANGE the search tree; every closure is still certified by the engine).
env KB = candidates tried, SCORE = how the candidate is chosen:
  orig : (open children, sum of (LP value - t0))          sum : sum of (LP value - t0) only, then open children
  max  : (open children, largest LP value)                mix : open children + sum/GAP (env GAP, default 0.05)
  prod : open children first, then product of gains      """
import os
import eng2
SC = os.environ.get('SCORE', 'orig'); GAP = float(os.environ.get('GAP', '0.05'))
def branch(s, st, viol, depth):
    lp = s.lp; viol.sort(key=lambda a: -a[0]); best = None
    cand = []
    for vv, d in viol[:60]:
        tag, al = s.alts(st, d); cand.append((len(al) - min(vv, 20) / 5 - min(s.act.get(tag, 0), 3), tag, al))
    cand.sort(key=lambda a: a[0])
    nr = lp.nr; base = (1 << nr) - 1
    for _, tag, al in cand[:s.K]:
        ch = []; dead = 0; obs = 0; obm = 0
        for a in al:
            for e in a: s.soft(e)
            u = lp.closed()
            if u is None:
                g = lp.h.getInfo().objective_function_value - s.t0; ch.append(a); obs += g; obm = max(obm, g)
            lp.trunc(nr, lp.nc)
            if u is not None:
                if not u >> nr: s.leaves += 1; return u, ('leaf',)
                dead |= u & base
            if best is not None:
                if SC in ('orig', 'max', 'prod') and len(ch) > best[0][0]: break
                if SC == 'sum' and obs > best[0][0]: break
                if SC == 'mix' and len(ch) + obs / GAP > best[0][0]: break
        else:
            if SC == 'orig': sc = (len(ch), obs)
            elif SC == 'sum': sc = (obs, len(ch))
            elif SC == 'max': sc = (len(ch), obm)
            elif SC == 'mix': sc = (len(ch) + obs / GAP, 0)
            elif SC == 'prod': sc = (len(ch), obs * obm)
            if best is None or sc < best[0]: best = (sc, tag, ch, al, dead)
            if len(ch) <= 1: break
    sc, tag, ch, al, dead = best; used = dead; trees = []
    s.leaves += len(al) - len(ch)
    for a in ch:
        for e in a: s.soft(e)
        u, tr = s.rec(st, depth + 1); lp.trunc(nr, lp.nc)
        if not u >> nr:
            for k in s.act: s.act[k] *= 0.99
            return u, tr
        used |= u & base; trees.append((a, tr))
    s.act[tag] = s.act.get(tag, 0) + 1
    return used, ('br', tag, al, trees)
def apply(): eng2.Solver2.branch = branch
