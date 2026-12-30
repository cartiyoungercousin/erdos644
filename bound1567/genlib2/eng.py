"""Exact stand-in for the engine module `eng`, so that the lab's strategy files strat.py / strat2.py
run unchanged.  All sizes are numbers of points.  Column 0 is T (the request budget), column 1 is k."""
from fractions import Fraction as Fr


def _fr(v):
    if type(v) is int:
        return v
    if isinstance(v, Fr):
        return v.numerator if v.denominator == 1 else v
    if isinstance(v, int):
        return int(v)
    f = Fr(v).limit_denominator(1000)
    assert abs(float(f) - v) < 1e-12, v
    return f.numerator if f.denominator == 1 else f


class X:
    """linear expression {col: coef} + k with Fraction coefficients"""
    __slots__ = ('c', 'k')

    def __init__(s, c=None, k=0):
        s.c = c if c is not None else {}
        s.k = _fr(k)

    @staticmethod
    def of(v):
        return v if isinstance(v, X) else X({}, v)

    def __add__(s, o):
        o = X.of(o)
        c = dict(s.c)
        for n, v in o.c.items():
            w = c.get(n, 0) + v
            if w == 0:
                c.pop(n, None)
            else:
                c[n] = w
        return X(c, s.k + o.k)

    __radd__ = __add__

    def __neg__(s):
        return X({n: -v for n, v in s.c.items()}, -s.k)

    def __sub__(s, o):
        return s + (-X.of(o))

    def __rsub__(s, o):
        return X.of(o) - s

    def __mul__(s, a):
        a = _fr(a)
        return X({n: v * a for n, v in s.c.items()}, s.k * a) if a else X()

    __rmul__ = __mul__

    def __truediv__(s, a):
        return s * Fr(1, _fr(a))

    def ev(s, p):
        return float(s.k) + sum(float(v) * p[n] for n, v in s.c.items())

    def zero(s):
        return not s.c and s.k == 0


def col(n):
    return X({n: 1})


T = col(0)
S = col(1)          # this is k (187 units of the engine)
f = S - T
H0 = 2 * S - T
Q = 2 * T - S
P = 3 * T - 2 * S
L = P - f
XM = (4 * T - 2 * S) / 3


def Sum(it):
    c = {}
    k = 0
    for e in it:
        if type(e) is X:
            for n, v in e.c.items():
                w = c.get(n, 0) + v
                if w:
                    c[n] = w
                else:
                    c.pop(n, None)
            k += e.k
        else:
            k += _fr(e)
    return X(c, k)


class Clique:
    def __init__(s, mem, atoms):
        s.mem = tuple(mem)
        s.atoms = atoms

    def proj(s, sub):
        out = {}
        sub = frozenset(sub)
        for a, e in s.atoms.items():
            k = a & sub
            if k:
                out[k] = out.get(k, X()) + e
        return out

    def inter(s, sub):
        sub = frozenset(sub)
        return Sum(e for a, e in s.atoms.items() if sub <= a)


class It(list):
    ltx = ()
    lty = ()


class Survivor(Exception):
    pass


class Split(Exception):
    def __init__(s, e):
        s.e = e


def gen_query(*a, **k):
    raise NotImplementedError


Solver = None
