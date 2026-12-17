#!/usr/bin/env python3
"""Writes Fermat/FortyOne/Twenty/Kummer.lean and Fermat/FortyThree/TwentyOne/Kummer.lean: the
lemma on units for the exponents 41 and 43.

    python3 tools/gen_real_kummer.py 41 [output file]
    python3 tools/gen_real_kummer.py 43 [output file]

tools/gen_fifteen_kummer.py (fifteen components, exponent 31) and tools/gen_fourteen_kummer.py
(fourteen components, exponent 29) made general, with the same structure and names: the
logarithm proves the lemma on the subgroup `C` of the known units (`hlog`), and
`Fermat/Kummer/Saturation.lean` carries it to all units. 41 and 43 are regular primes. (Nothing
is taken from the file for 37, an irregular prime, where `Kummer.lean` proves something else.)

The numbers (the polynomial of `Λ_add`, the vectors `V_a`, the inverse matrix) are recomputed
here and compared with those of experiments/path_x_log.py 41 (43), copied below.

What depends on the exponent, besides the numbers: at 41 the cut has odd degree 19 and the
coefficients of `Λ(x + y + xy) − Λ(x) − Λ(y)` are all positive (as at 29 and 37); at 43 it has
even degree 20 and they are all negative (as at 23 and 31), so the sum is written with one
sign in front. As in the models `Λ` needs a higher `maxRecDepth` to be compiled, and the
statements with the 190 (210) terms are elaborated in a section where every exponent is read
as a natural number at once (see the comment written there).
"""
import os
import sys
from math import lcm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real
from path_x_log import inv_mod_matrix

if len(sys.argv) < 2 or sys.argv[1] not in ("41", "43"):
    sys.exit("usage: gen_real_kummer.py 41|43 [output file]")
P = int(sys.argv[1])
N = (P - 1) // 2   # components
D = N - 1          # degree of the cut
E = P - 1

# what depends on the exponent in names and words
CFG = {
    41: dict(dir=("FortyOne", "Twenty"), n_id="twenty", n_word="twenty", g_word="nineteen",
             p_id="fortyOne", p_cap="Forty-one", e_id="forty", e_word="forty", ord="41st",
             d_ord="nineteenth",
             exp=[1, 6, 5, 11, 16, 14, 2, 12, 10, 19, 9, 13, 4, 17, 20, 3, 18, 15, 8, 7],
             # `maxRecDepth` for `Λ`; `maxHeartbeats` (0: the default) for `Λ_add`,
             # `Λ_add_dvd`, `rem_eq_zero` and `hlog` (only `rem_eq_zero` at 43 needs more)
             maxrec=30000, hb_add=0, hb_dvd=0, hb_rem=0, hb_log=0),
    43: dict(dir=("FortyThree", "TwentyOne"), n_id="twentyOne", n_word="twenty-one",
             g_word="twenty", p_id="fortyThree", p_cap="Forty-three", e_id="fortyTwo",
             e_word="forty-two", ord="43rd", d_ord="twentieth",
             exp=[1, 3, 9, 16, 5, 15, 2, 6, 18, 11, 10, 13, 4, 12, 7, 21, 20, 17, 8, 19, 14],
             maxrec=30000, hb_add=0, hb_dvd=0, hb_rem=400000, hb_log=0),
}[P]
DIR = CFG["dir"]
RN = f"R{N}"
NS = f"Fermat.{DIR[0]}.{DIR[1]}"
NID, NW, GW, PID, EID, EW, ORD = (CFG[k] for k in ("n_id", "n_word", "g_word", "p_id", "e_id",
                                                  "e_word", "ord"))
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(
    ROOT, "Fermat", DIR[0], DIR[1], "Kummer.lean")

# --- what experiments/path_x_log.py prints (copied; everything is recomputed below) --------
# V: the vectors `V_a = Λ(η_a^(P−1) − 1)` modulo P; INV: the inverse modulo P of the matrix of
# their first N − 1 components (rows).
DATA = {}
DATA[41] = dict(
    V={2: [16, 20, 10, 19, 17, 31, 2, 13, 40, 34, 23, 28, 22, 21, 3, 6, 26, 8, 5, 25],
       3: [40, 32, 17, 34, 38, 14, 14, 23, 36, 24, 14, 16, 28, 39, 14, 14, 20, 14, 14, 6],
       4: [19, 26, 36, 27, 22, 15, 18, 33, 9, 12, 40, 18, 24, 34, 2, 40, 8, 36, 27, 5],
       5: [12, 23, 23, 22, 23, 27, 38, 5, 20, 2, 6, 21, 37, 39, 1, 28, 29, 23, 16, 15],
       6: [30, 34, 30, 33, 31, 37, 1, 4, 16, 27, 20, 1, 36, 3, 39, 30, 40, 24, 33, 23],
       7: [7, 11, 8, 10, 4, 40, 37, 25, 14, 21, 40, 5, 38, 2, 11, 1, 17, 8, 18, 11],
       8: [18, 19, 18, 14, 3, 36, 21, 39, 35, 20, 4, 2, 40, 13, 12, 18, 25, 26, 29, 18],
       9: [13, 5, 40, 29, 21, 28, 30, 10, 34, 38, 28, 36, 1, 12, 20, 13, 11, 31, 7, 3],
       10: [17, 7, 39, 1, 33, 5, 14, 36, 22, 15, 5, 14, 19, 26, 23, 8, 32, 29, 1, 23],
       11: [4, 5, 12, 15, 12, 19, 28, 1, 21, 6, 22, 7, 16, 40, 37, 31, 27, 12, 15, 39],
       12: [14, 9, 9, 2, 9, 13, 32, 6, 29, 26, 13, 24, 23, 25, 19, 33, 5, 9, 0, 28],
       13: [33, 6, 35, 32, 19, 17, 29, 34, 26, 20, 17, 29, 31, 4, 10, 9, 12, 35, 23, 30],
       14: [27, 21, 27, 27, 35, 1, 9, 24, 7, 3, 27, 27, 18, 5, 17, 27, 25, 13, 2, 27],
       15: [26, 29, 22, 13, 40, 20, 35, 19, 34, 25, 1, 4, 10, 14, 29, 26, 2, 37, 36, 29],
       16: [28, 38, 35, 4, 5, 8, 20, 32, 17, 7, 26, 23, 2, 19, 38, 26, 30, 10, 4, 38],
       17: [35, 12, 15, 28, 17, 18, 16, 22, 8, 36, 32, 0, 13, 27, 32, 32, 39, 32, 28, 9],
       18: [36, 33, 21, 9, 24, 34, 15, 18, 39, 22, 3, 15, 11, 31, 37, 3, 13, 3, 6, 37],
       19: [12, 10, 37, 31, 32, 29, 6, 18, 11, 8, 35, 6, 9, 22, 24, 12, 7, 15, 21, 24],
       20: [39, 28, 1, 7, 18, 13, 19, 20, 38, 35, 15, 33, 36, 16, 25, 21, 31, 22, 24, 10]},
    INV=[[7, 8, 27, 37, 35, 36, 6, 9, 20, 17, 1, 0, 12, 22, 16, 5, 37, 13, 15],
         [19, 23, 27, 31, 40, 1, 28, 22, 21, 13, 8, 9, 28, 18, 33, 32, 4, 33, 20],
         [35, 28, 36, 36, 35, 23, 24, 1, 28, 7, 20, 22, 4, 26, 29, 32, 19, 34, 6],
         [11, 14, 8, 31, 0, 19, 32, 2, 40, 12, 36, 1, 0, 0, 23, 0, 24, 0, 6],
         [7, 14, 28, 37, 22, 27, 6, 9, 15, 7, 12, 2, 35, 5, 28, 13, 10, 12, 15],
         [1, 23, 29, 18, 18, 1, 11, 21, 32, 13, 8, 9, 40, 32, 23, 33, 10, 28, 28],
         [6, 36, 36, 14, 26, 6, 38, 37, 28, 35, 2, 21, 35, 32, 29, 34, 19, 4, 7],
         [1, 15, 7, 22, 0, 33, 38, 13, 22, 31, 7, 37, 0, 0, 10, 0, 32, 0, 8],
         [7, 16, 23, 37, 5, 33, 6, 9, 27, 39, 2, 13, 22, 13, 6, 12, 11, 35, 15],
         [29, 23, 40, 1, 32, 1, 19, 3, 22, 13, 8, 9, 18, 33, 14, 28, 12, 40, 27],
         [25, 35, 36, 28, 32, 14, 39, 8, 28, 18, 30, 3, 26, 34, 29, 4, 19, 35, 2],
         [33, 10, 30, 28, 0, 34, 40, 3, 9, 4, 26, 8, 0, 0, 34, 0, 31, 0, 19],
         [7, 27, 35, 37, 13, 35, 6, 9, 5, 4, 34, 3, 5, 12, 20, 35, 6, 22, 15],
         [12, 23, 30, 9, 33, 1, 18, 31, 13, 13, 8, 9, 32, 28, 20, 40, 23, 18, 9],
         [39, 17, 36, 29, 34, 13, 34, 27, 28, 26, 13, 31, 32, 4, 29, 35, 19, 26, 14],
         [39, 22, 17, 30, 0, 29, 10, 35, 33, 5, 40, 27, 0, 0, 1, 0, 13, 0, 9],
         [7, 17, 13, 37, 12, 5, 6, 9, 19, 6, 40, 35, 13, 35, 21, 22, 18, 5, 15],
         [20, 23, 21, 8, 28, 1, 0, 14, 19, 13, 8, 9, 33, 40, 22, 18, 13, 32, 37],
         [40, 4, 36, 24, 4, 36, 5, 0, 28, 25, 21, 14, 34, 35, 29, 26, 19, 32, 33]],
)
DATA[43] = dict(
    V={2: [36, 38, 23, 28, 20, 29, 6, 27, 34, 22, 14, 1, 21, 32, 7, 19, 17, 2, 40, 24, 33],
       3: [6, 3, 3, 3, 11, 3, 26, 24, 10, 34, 3, 33, 3, 35, 28, 3, 1, 18, 41, 19, 37],
       4: [12, 12, 25, 25, 1, 19, 42, 22, 14, 7, 34, 30, 27, 16, 41, 41, 31, 3, 18, 13, 40],
       5: [17, 22, 6, 15, 20, 20, 0, 21, 20, 8, 28, 37, 30, 31, 13, 26, 24, 7, 20, 36, 29],
       6: [39, 39, 41, 26, 39, 23, 12, 30, 37, 25, 25, 4, 4, 13, 17, 10, 20, 35, 0, 16, 18],
       7: [13, 6, 18, 18, 39, 39, 30, 26, 33, 23, 8, 0, 27, 25, 4, 4, 2, 17, 4, 20, 31],
       8: [34, 26, 26, 3, 33, 26, 18, 39, 16, 4, 15, 20, 20, 11, 21, 26, 8, 32, 24, 40, 31],
       9: [0, 9, 6, 6, 14, 14, 29, 7, 34, 1, 37, 36, 36, 38, 20, 31, 4, 19, 16, 17, 13],
       10: [19, 19, 30, 5, 13, 15, 23, 6, 40, 37, 34, 21, 21, 10, 27, 27, 2, 39, 27, 12, 3],
       11: [16, 27, 2, 2, 12, 40, 25, 30, 3, 31, 31, 18, 18, 42, 24, 1, 21, 29, 36, 9, 13],
       12: [3, 15, 15, 28, 36, 4, 2, 23, 32, 5, 10, 24, 33, 19, 1, 1, 42, 6, 1, 37, 7],
       13: [9, 22, 22, 33, 16, 16, 41, 4, 16, 31, 40, 24, 24, 13, 38, 30, 28, 20, 37, 3, 6],
       14: [40, 40, 40, 32, 40, 17, 19, 33, 9, 40, 10, 40, 8, 15, 40, 42, 25, 2, 24, 6, 37],
       15: [35, 20, 25, 9, 26, 23, 3, 24, 31, 11, 11, 18, 40, 22, 16, 16, 27, 42, 5, 39, 30],
       16: [19, 3, 12, 9, 17, 17, 40, 10, 17, 25, 4, 27, 39, 28, 23, 23, 32, 22, 17, 35, 11],
       17: [23, 23, 0, 22, 23, 35, 15, 6, 13, 12, 30, 17, 19, 36, 23, 7, 14, 26, 21, 37, 28],
       18: [24, 42, 42, 1, 37, 42, 6, 36, 40, 28, 28, 15, 7, 39, 41, 20, 11, 38, 33, 19, 10],
       19: [37, 37, 29, 29, 14, 36, 9, 42, 6, 7, 7, 5, 23, 12, 39, 24, 27, 26, 30, 0, 34],
       20: [20, 40, 19, 12, 32, 32, 25, 3, 21, 27, 27, 16, 1, 38, 4, 13, 8, 23, 18, 34, 17],
       21: [37, 16, 9, 21, 29, 42, 22, 11, 36, 24, 26, 41, 3, 19, 10, 7, 5, 20, 15, 23, 14]},
    INV=[[37, 11, 3, 34, 18, 10, 4, 6, 0, 24, 30, 24, 30, 41, 32, 23, 37, 37, 3, 21],
         [35, 16, 27, 23, 12, 40, 27, 17, 24, 18, 33, 24, 24, 32, 38, 26, 12, 41, 24, 31],
         [26, 3, 27, 29, 10, 0, 30, 22, 18, 36, 14, 5, 28, 21, 6, 4, 6, 21, 34, 18],
         [15, 40, 8, 40, 1, 24, 8, 9, 36, 30, 14, 42, 8, 27, 11, 14, 4, 24, 21, 21],
         [21, 1, 2, 2, 33, 24, 18, 3, 30, 28, 38, 17, 11, 38, 41, 1, 38, 2, 24, 2],
         [32, 24, 20, 32, 39, 5, 5, 7, 28, 19, 32, 11, 32, 0, 35, 4, 27, 12, 5, 2],
         [37, 27, 14, 26, 7, 42, 8, 30, 19, 8, 7, 9, 42, 30, 39, 28, 33, 42, 5, 26],
         [24, 5, 12, 30, 12, 17, 32, 33, 8, 14, 1, 0, 29, 24, 19, 28, 1, 2, 29, 20],
         [18, 15, 3, 10, 42, 11, 32, 11, 14, 25, 42, 32, 32, 28, 22, 9, 6, 26, 23, 38],
         [22, 2, 35, 13, 36, 9, 13, 21, 25, 30, 33, 38, 13, 8, 0, 3, 36, 26, 41, 32],
         [2, 5, 41, 34, 40, 0, 7, 8, 30, 17, 22, 6, 13, 11, 10, 21, 30, 7, 35, 30],
         [5, 29, 9, 1, 20, 32, 25, 11, 17, 11, 28, 11, 37, 32, 40, 15, 34, 1, 33, 21],
         [26, 29, 14, 31, 23, 38, 19, 35, 11, 15, 39, 41, 31, 42, 0, 13, 14, 19, 24, 10],
         [36, 10, 1, 34, 1, 6, 17, 35, 15, 38, 1, 35, 6, 29, 24, 4, 17, 13, 13, 16],
         [23, 4, 38, 15, 11, 11, 8, 16, 38, 41, 31, 39, 0, 32, 24, 36, 38, 11, 19, 27],
         [26, 22, 42, 15, 41, 41, 40, 10, 41, 19, 25, 19, 41, 13, 5, 42, 5, 2, 30, 32],
         [7, 16, 22, 39, 1, 35, 3, 28, 19, 29, 29, 22, 32, 13, 42, 10, 35, 34, 35, 19],
         [7, 14, 25, 33, 25, 39, 14, 22, 29, 16, 9, 0, 21, 37, 17, 15, 38, 40, 22, 13],
         [31, 5, 3, 8, 25, 19, 19, 20, 16, 19, 12, 10, 27, 31, 11, 2, 19, 8, 16, 17],
         [25, 37, 13, 2, 6, 22, 6, 11, 19, 0, 33, 40, 38, 6, 9, 39, 19, 13, 20, 40]],
)
V, INV = DATA[P]["V"], DATA[P]["INV"]

# --- the cut logarithm -------------------------------------------------------------------
M = lcm(*range(1, D + 1))
assert M == 232792560 and M % P != 0
LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
assert LC[:10] == [232792560, -116396280, 77597520, -58198140, 46558512, -38798760, 33256080,
                   -29099070, 25865840, -23279256]


def pmul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return r


def padd(a, b, s=1):
    r = dict(a)
    for k, c in b.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c != 0}


def Lam(p):
    r, q = {}, {(0, 0): 1}
    for k in range(1, D + 1):
        q = pmul(q, p)
        r = padd(r, {m: LC[k - 1] * c for m, c in q.items()})
    return r


X, Y = {(1, 0): 1}, {(0, 1): 1}
diff = padd(padd(Lam(padd(padd(X, Y), pmul(X, Y))), Lam(X), -1), Lam(Y), -1)
terms = sorted(diff.items())
NT = len(terms)
assert NT == D * (D + 1) // 2 == {41: 190, 43: 210}[P]
assert all(i + j >= N for (i, j), _ in terms)
# a cut of odd degree (41, as 29 and 37): all coefficients positive; of even degree (43, as 23
# and 31): all negative, and the sum is written with one sign in front
NEG = D % 2 == 0
SGN = -1 if NEG else 1
assert all(SGN * c > 0 for _, c in terms)
terms = [(i, j, SGN * c) for (i, j), c in terms]


def pw(v, e):
    return '' if e == 0 else (f' * {v}' if e == 1 else f' * {v} ^ {e}')


def wrap(items, indent, first_prefix='', sep=' + ', last_suffix='', width=100):
    """Joins items with sep, breaking lines at separators; continuation lines get indent."""
    lines, cur = [], first_prefix
    for n, it in enumerate(items):
        piece = it + (sep.rstrip() if n < len(items) - 1 else last_suffix)
        cand = cur + ('' if cur.endswith('(') or cur == first_prefix or cur.strip() == ''
                      else ' ') + piece
        if len(cand) > width and cur.strip() != '' and cur != first_prefix:
            lines.append(cur)
            cur = indent + piece
        else:
            cur = cand
    lines.append(cur)
    return '\n'.join(lines)


def para(s, width=100):
    """Paragraphs of the head of the file, filled to the width (no break inside code)."""
    out = []
    for blk in s.split("\n\n"):
        parts = blk.split("`")
        blk = "`".join(x.replace(" ", "\x00") if n % 2 else x for n, x in enumerate(parts))
        words = blk.split(" ")
        cur = words[0]
        for wd in words[1:]:
            if len(cur) + 1 + len(wd) > width:
                out.append(cur)
                cur = wd
            else:
                cur += " " + wd
        out.append(cur)
        out.append("")
    return "\n".join(out[:-1]).replace("\x00", " ")


def opt(name, value, why):
    """A `set_option … in` with its reason, or nothing."""
    if not value:
        return ''
    return wrap(why.split(' '), '-- ', '-- ', ' ', '') + f'\nset_option {name} {value} in\n'


t_xy = [f'{c}{pw("x", i)}{pw("y", j)}' for i, j, c in terms]
t_ab = [f'{c}{pw("μ", i + j - N)}{pw("a", i)}{pw("b", j)}' for i, j, c in terms]


def trail(k):
    """The operator that follows the term of degree k."""
    return '' if k == D else (' +' if LC[k] > 0 else ' -')


lam_def = [f'{abs(LC[k - 1])} * x' + ('' if k == 1 else f' ^ {k}') + trail(k)
           for k in range(1, D + 1)]
lam_dvd = [f'{abs(LC[k - 1])}' + ('' if k == 1 else (f' * {P}' if k == 2 else f' * {P} ^ {k - 1}'))
           + ' * t' + ('' if k == 1 else f' ^ {k}') + trail(k) for k in range(1, D + 1)]

# --- the vectors -------------------------------------------------------------------------
assert sorted(V) == list(range(2, N + 1)) and len(INV) == D and all(len(r) == D for r in INV)
# the vectors, recomputed: V_a = Λ(η_a^(P−1) − 1) modulo P
R = Real(P)
assert R.EXP == CFG["exp"]
for a in range(2, N + 1):
    z = R.sub(R.pow(R.eta(a), E), R.ONE)
    acc, pw_ = R.ZERO, R.ONE
    for c in LC:
        pw_ = R.mul(pw_, z)
        acc = R.add(acc, R.scal(c, pw_))
    assert [c % P for c in acc] == V[a], a
A = list(range(2, N + 1))        # 2..N
# the inverse matrix, recomputed (the first invertible minor that path_x_log.py finds is this
# one, of the columns 0 to N − 2)
assert INV == inv_mod_matrix([V[a][:D] for a in A], P)
Q = {}
for a in A:
    for bi, b in enumerate(A):
        s = sum(V[a][c] * INV[c][bi] for c in range(D))
        d = 1 if a == b else 0
        assert (s - d) % P == 0
        Q[(a, b)] = (s - d) // P

SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')
SUP = str.maketrans('0123456789', '⁰¹²³⁴⁵⁶⁷⁸⁹')


def sub(n):
    return str(n).translate(SUB)


def sup(n):
    return str(n).translate(SUP)


HB_ADD_WHY = (f"`maxHeartbeats`: the {NT} terms on the right, and the powers of `x + y + x * y` "
              f"up to the degree {D} on the left, take `ring` more than the default limit")
HB_DVD_WHY = (f"`maxHeartbeats`: the {NT} terms, twice, take `ring` more than the default limit")
HB_REM_WHY = (f"`maxHeartbeats`: the {GW} combinations of {GW} equations take a little more than "
              f"the default limit of 200000 (measured: 251212; the nineteen at 41 stay below it)")
HB_LOG_WHY = (f"`maxHeartbeats`: the {GW} factors take more than the default limit")

o = []
w = o.append

LAM_DOC = wrap([('' if k == 1 else ('− ' if LC[k - 1] < 0 else '+ ')) + f'{abs(LC[k - 1])}x' +
                ('' if k == 1 else sup(k)) for k in range(1, D + 1)],
               '    ', '`Λ x = ', ' ', '`:')
LAST = f"η{sub(N)}"
SIGNS = ("all negative (as at 23, degree 10, and at 31, degree 14; at 29, 37 and 41, degrees "
         "13, 17 and 19, they are all positive)" if NEG else
         "all positive (as at 29, degree 13, and at 37, degree 17; at 23, 31 and 43, degrees "
         "10, 14 and 20, they are all negative)")
if N % 2 == 0:
    PARITY_DOC = (
        f"**The even degree.** The norm of {NW} components does not see the sign "
        f"(`Nm (−x) = Nm x`), as for fourteen and eighteen. The norm is used twice here "
        f"(`μ_dvd_pow_{EID}_sub_one`, `not_{PID}_dvd_unit`), both times only through \"a unit "
        f"has norm `±1`\", so nothing depends on the parity. The sign of `u` disappears in "
        f"`u{sup(E)}`, and `(−1){sup(P)} = −1`. The cut has odd degree {D} here, and the "
        f"coefficients of `Λ(x + y + xy) − Λ(x) − Λ(y)` are {SIGNS}.")
else:
    PARITY_DOC = (
        f"**The odd degree.** The norm of {NW} components sees the sign (`Nm (−x) = −Nm x`), "
        f"as for eleven and fifteen and unlike for fourteen, eighteen and twenty. The norm is "
        f"used twice here (`μ_dvd_pow_{EID}_sub_one`, `not_{PID}_dvd_unit`), both times only "
        f"through \"a unit has norm `±1`\", so nothing depends on the parity. The sign of `u` "
        f"disappears in `u{sup(E)}`, and `(−1){sup(P)} = −1`. What does change with the parity "
        f"is the cut: it has even degree {D} here, and the coefficients of "
        f"`Λ(x + y + xy) − Λ(x) − Λ(y)` are {SIGNS}, so `Λ_add` is written with one sign in "
        f"front of the sum.")
MODS = {41: "the whole numbers modulo 83", 43: "the whole numbers modulo 173 and modulo 431"}[P]
SETTINGS = [f"`Λ` is compiled with `maxRecDepth {CFG['maxrec']}`"]
for key, name in (("hb_add", "Λ_add"), ("hb_dvd", "Λ_add_dvd"), ("hb_rem", "rem_eq_zero"),
                  ("hb_log", "hlog")):
    if CFG[key]:
        SETTINGS.append(f"`{name}` is checked with `maxHeartbeats {CFG[key]}`")
SIZE_DOC = (
    f"**What {NW} components change in the proofs.** The statements and the proofs are those "
    f"of the files for 29 and 31. " + "; ".join(SETTINGS) + ". Every other declaration stays "
    f"within the default limits.")

w(f'''import Fermat.{DIR[0]}.{DIR[1]}.Units

/-!
# The lemma on units for the numbers with {NW} components

Generated by `tools/gen_real_kummer.py {P}`; change the generator, not this file.
''')
w(para(
    f"The numbers are the {N}-tuples of integers of `Fermat/{DIR[0]}/{DIR[1]}/Basic.lean`. "
    f"Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the {N}-tuples, the "
    f"group of {N}-tuples that have an inverse, and (through `Units.lean`) {MODS}. No real "
    f"numbers, no number fields, no polynomials.\n\n"
    f"It is the companion, for the exponent {P}, of `Fermat/ThirtyOne/Fifteen/Kummer.lean` "
    f"(fifteen components, exponent 31), of `Fermat/TwentyNine/Fourteen/Kummer.lean` (fourteen "
    f"components, exponent 29) and of `Fermat/TwentyThree/Eleven/Kummer.lean` (eleven "
    f"components, exponent 23), and follows them step by step with the same names. (The file "
    f"of the same name for 37 is not a model: 37 is an irregular prime, and that file proves "
    f"another statement.)\n\n"
    f"## What is proved\n\n"
    f"**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo {P} "
    f"is a {ORD} power.**\n\n"
    f"This is classical: it is Kummer's lemma for the regular prime {P}, usually proved with "
    f"`p`-adic logarithms or with Bernoulli numbers, together with the fact that the index of "
    f"the circular units in all units is prime to {P}.\n\n"
    f"**As at 23, 29 and 31, and unlike at 13, 17 and 19, the proof does not use a list of all "
    f"units, and none is proved here**: whether the subgroup `C` of the signed products of "
    f"powers of `η₂, …, {LAST}` (`Units.lean`) is the whole group of units is left open. The "
    f"logarithm below proves the lemma for the elements of `C` (`hlog`); `Units.lean` proves "
    f"that every unit has a power in `C` (`htors`), that `C` is saturated at {P} (`hsat`) and "
    f"that `1` is the only {ORD} root of `1` (`hroot`); and "
    f"`Fermat.Kummer.Saturation.kummer_of_saturated` puts the four together: for a unit "
    f"`u ≡ k` with `u^m ∈ C`, `m = {P}^a·m'`, the power `u^m'` is still congruent to a whole "
    f"number, its `{P}^a`-th power is in `C`, so by saturation and the absence of roots of one "
    f"it is in `C` itself, hence a {ORD} power by `hlog`; and `m'` is prime to {P}.\n\n"
    f"## How\n\n"
    f"**The number `μ`.** `μ = 2 − t₁` has norm {P}, and `μ{sup(N)} = {P}·κ` for a {N}-tuple "
    f"`κ` (`μ_pow_{NID}`, in `Basic.lean`): modulo {P}, a multiple of `μ{sup(N)}` is zero. "
    f"Every number is congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: "
    f"each `t_k − 2` is a multiple of `μ`), and for a unit that whole number is prime to {P}, "
    f"so its {E}th power is `1` modulo {P} (Fermat's little theorem, `pow_{EID}_sub_one`): "
    f"**`w{sup(E)} ≡ 1` modulo `μ` for every unit `w`** (`μ_dvd_pow_{EID}_sub_one`).\n\n"
    f"**The cut logarithm.**"))
w(LAM_DOC)
w(para(
    f"{M} times the series of `log (1 + x)`, cut after the {CFG['d_ord']} term ({M} is the "
    f"least common multiple of `1, …, {D}`; it is prime to {P}). Every term of "
    f"`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least {N} (`Λ_add`, an identity that "
    f"holds in any commutative ring). So if `μ` divides `x` and `y`, the difference is a "
    f"multiple of `μ{sup(N)}`, hence of {P} (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: "
    f"**on the numbers congruent to `1` modulo `μ`, `ℓ` turns products into sums, modulo "
    f"{P}** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the bookkeeping). In particular "
    f"`ℓ(w{sup(P)}) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo {P} (`Λ_dvd`).\n\n"
    f"**The {GW} vectors.** For the {GW} units `η₂, …, {LAST}` of `Units.lean`, "
    f"`ℓ(η_a{sup(E)})` is computed modulo {P} (`logIs_η2` … `logIs_η{N}`): the {GW} "
    f"{N}-tuples `V₂, …, V{sub(N)}`. They are independent modulo {P}: whole numbers "
    f"`r₂, …, r{sub(N)}` between 0 and {E} with `Σ r_a·V_a ≡ 0` are all zero "
    f"(`rem_eq_zero`).\n\n"
    f"**The lemma on `C`** (`hlog`). An element of `C` is "
    f"`u = ± z{sup(P)} · η₂^r₂ ⋯ {LAST}^r{sub(N)}` with `0 ≤ r_a < {P}` (`mem_C_iff`, "
    f"`word_split`). Then `u{sup(E)} = (z{sup(E)}){sup(P)} · Π (η_a{sup(E)})^r_a`, all factors "
    f"congruent to 1 modulo `μ`, so `ℓ(u{sup(E)}) ≡ Σ r_a·V_a` modulo {P}. On the other hand "
    f"`u ≡ k` modulo {P} with `k` prime to {P}, so `u{sup(E)} ≡ k{sup(E)} ≡ 1` modulo {P} and "
    f"`ℓ(u{sup(E)}) ≡ 0`. Hence every `r_a` is zero and "
    f"`u = ± z{sup(P)} = (± z){sup(P)}`.\n\n"
    f"{PARITY_DOC}\n\n"
    f"{SIZE_DOC}\n\n"
    f"The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo {P} of the matrix of "
    f"their first {GW} components are printed by `experiments/path_x_log.py {P}` (computed "
    f"outside Lean; every use of them is checked here)."))
w(f'''-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors
''')
w(f'''namespace {NS}

/-! ### The number `μ` -/

/-- `μ` divides {P} ({P} is `μ{sup(N)}` times a unit). -/
theorem μ_dvd_{PID} : μ ∣ ({P} : {RN}) := by
  have h := (μ_dvd_intCast {P}).mpr (dvd_refl {P})
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for {P}**, by the {EW} cases. -/
theorem pow_{EID}_sub_one {{c : ℤ}} (h : ¬ ({P} : ℤ) ∣ c) : ({P} : ℤ) ∣ c ^ {E} - 1 := by
  have h0 : ({P} : ℤ) ∣ c - c % {P} := ⟨c / {P}, by omega⟩
  have h1 : ({P} : ℤ) ∣ c ^ {E} - (c % {P}) ^ {E} := h0.trans (sub_dvd_pow_sub_pow c (c % {P}) {E})''')
w(wrap([f'c % {P} = {i}' for i in range(1, P)], '      ', '  have h2 : ', ' ∨ ', ' := by'))
w(f'''    omega
  have h3 : ({P} : ℤ) ∣ (c % {P}) ^ {E} - 1 := by''')
w(wrap(['h'] * E, '      ', '    rcases h2 with ', ' | ', ' <;>'))
w(f'''      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by {P} is divisible by {P} as a {N}-tuple. -/
theorem {PID}_dvd_intCast {{n : ℤ}} (h : ({P} : ℤ) ∣ n) : ({P} : {RN}) ∣ (n : {RN}) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : {RN}), by push_cast; ring⟩

/-- **The {E}th power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_{EID}_sub_one (w : {RN}ˣ) : μ ∣ (w : {RN}) ^ {E} - 1 := by
  have hc := μ_dvd_sub (w : {RN})
  generalize 2 * sumc (w : {RN}) = c at hc
  have h{P} : ¬ ({P} : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : {RN}) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : {RN}) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : {RN}) ^ {E} - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_{EID}_sub_one h{P})
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : {RN}) ^ {E} - (c : {RN}) ^ {E} := hc.trans (sub_dvd_pow_sub_pow _ _ {E})
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

-- `maxRecDepth`: a sum of {GW} products is nested deeper than the default limit allows when
-- Lean compiles the definition (the ten terms at 23 stay below it)
set_option maxRecDepth {CFG["maxrec"]} in
/-- {M} times the series of `log (1 + x)`, cut after the {CFG["d_ord"]} term. -/
def Λ (x : {RN}) : {RN} :=''')
w(wrap(lam_def, '    ', '  ', ' ', ''))
w(f'''
section

-- In this section every exponent is read as a natural number at once. Without this rule Lean
-- settles the type of each exponent by a default, one exponent in each round, and tries all
-- the others again in every round. For the {NT} terms of `Λ_add` below ({2 * NT} exponents; three
-- for each term in `Λ_add_dvd`) that takes more than the default limit of heartbeats (so it
-- did already for the 91 terms at 29 and the 105 at 31; the 55 terms at 23 stay below it).
local macro_rules | `($x ^ $y) => `(HPow.hPow $x ($y : ℕ))

{opt("maxHeartbeats", CFG["hb_add"], HB_ADD_WHY)}/-- **The cut logarithm is additive up to terms of degree {NW}**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least {N}. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : {RN}) :
    Λ (x + y + x * y) - Λ x - Λ y =''')
if NEG:
    w(wrap(t_xy, '        ', '      -(', ' + ', ') := by'))
else:
    w(wrap(t_xy, '        ', '      ', ' + ', ' := by'))
w(f'''  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

{opt("maxHeartbeats", CFG["hb_dvd"], HB_DVD_WHY)}/-- For multiples of `μ` the cut logarithm is additive modulo {P}: every term of the difference
is a multiple of `μ{sup(N)} = {P}·κ`. -/
theorem Λ_add_dvd {{x y : {RN}}} (hx : μ ∣ x) (hy : μ ∣ y) :
    ({P} : {RN}) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy''')
if NEG:
    w(wrap(t_ab, '    ', '  refine ⟨κ * -(', ' + ', '), ?_⟩'))
    w('  rw [Λ_add]')
    w(wrap(t_ab, '    ', '  linear_combination (-(', ' + ', ')) *'))
else:
    w(wrap(t_ab, '    ', '  refine ⟨κ * (', ' + ', '), ?_⟩'))
    w('  rw [Λ_add]')
    w(wrap(t_ab, '    ', '  linear_combination (', ' + ', ') *'))
w(f'''    μ_pow_{NID}

/-- The cut logarithm of a multiple of {P} is a multiple of {P}. -/
theorem Λ_dvd {{x : {RN}}} (h : ({P} : {RN}) ∣ x) : ({P} : {RN}) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h''')
w(wrap(lam_dvd, '    ', '  refine ⟨', ' ', ', ?_⟩'))
w(f'''  simp only [Λ]
  ring

end

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : {RN}) : {RN} := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {{w w' : {RN}}} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo {P}.** -/
theorem ℓ_mul {{w w' : {RN}}} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    ({P} : {RN}) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo {P}. -/
def LogIs (w L : {RN}) : Prop := μ ∣ w - 1 ∧ ({P} : {RN}) ∣ ℓ w - L

theorem LogIs.self {{w : {RN}}} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {{w w' L L' : {RN}}} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {{w w' L' : {RN}}} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : {RN}) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : {RN}) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {{w L : {RN}}} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : {RN}) * L = ((n : ℤ) : {RN}) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a {ORD} power is zero modulo {P}. -/
theorem logIs_pow_{PID} {{w : {RN}}} (h : μ ∣ w - 1) : LogIs (w ^ {P}) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow {P}
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ {P}) = A at ht ⊢
  linear_combination ht

/-! ### The {GW} vectors -/
''')
for a in A:
    w(f'/-- The cut logarithm of `η{sub(a)}{sup(E)}` modulo {P}. -/')
    w(f'def V{a} : {RN} := ⟨{", ".join(map(str, V[a]))}⟩')
w('\nset_option Elab.async false\n')
for a in A:
    w(f'theorem logIs_η{a} : LogIs (η{a} ^ {E}) V{a} :=')
    w(f'  ⟨μ_dvd_pow_{EID}_sub_one H{a}, ({PID}_dvd_iff _).mpr (by decide +kernel)⟩\n')

w(f'''{opt("maxHeartbeats", CFG["hb_rem"], HB_REM_WHY)}/-- **The {GW} vectors are independent modulo {P}**: the matrix of their first {GW}
components is invertible modulo {P}, so a combination with coefficients between 0 and {E} that
vanishes modulo {P} has all its coefficients zero. -/''')
w(wrap([f'{{{" ".join(f"r{a}" for a in A)} : ℕ}}'] + [f'(h{a} : r{a} < {P})' for a in A],
       '    ', 'theorem rem_eq_zero ', ' ', ''))
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', f'    (h : ({P} : {RN}) ∣ ', ' + ', ') :'))
w(wrap([f'r{a} = 0' for a in A], '      ', '    ', ' ∧ ', ' := by'))
w(wrap([f'⟨k{c}, c{c}⟩' for c in range(D)] + ['-⟩ :='], '      ', '  obtain ⟨', ', ', ''))
w(f'    ({PID}_dvd_iff _).mp h')
simps = ([f'add_x{c}' for c in range(D)] + [f'intCast_mul_x{c}' for c in range(D)] +
         [f'V{a}' for a in A])
w(wrap(simps, '    ', '  simp only [', ', ', '] at ' + ' '.join(f'c{c}' for c in range(D))))
w(f'  -- the columns of the inverse matrix modulo {P}')
for bi, b in enumerate(A):
    w(f'  obtain ⟨m{b}, e{b}⟩ : ∃ m : ℤ, (r{b} : ℤ) = {P} * m :=')
    w(wrap([f'{INV[c][bi]} * k{c}' for c in range(D)], '      ', '    ⟨', ' + ', ' -'))
    w(wrap([f'{Q[(a, b)]} * r{a}' for a in A], '        ', '      (', ' + ', '), by'))
    w(wrap([f'{INV[c][bi]} * c{c}' for c in range(D)], '        ',
           '      linear_combination ', ' + ', '⟩'))
w('  clear h ' + ' '.join(f'c{c}' for c in range(D)))
w(wrap(['refine', '⟨' + ", ".join(["?_"] * D) + '⟩', '<;>', 'omega'], '    ', '  ', ' ', ''))

gs = ' '.join(f'g{a}' for a in A)
qs = ' '.join(f'q{a}' for a in A)
rs = ' '.join(f'r{a}' for a in A)
w(f'''
/-! ### The lemma on the known units -/

/-- {CFG["p_cap"]} does not divide a unit. -/
theorem not_{PID}_dvd_unit (w : {RN}ˣ) : ¬ ({P} : {RN}) ∣ (w : {RN}) := by
  intro h
  have h1 : IsUnit ({P} : {RN}) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm ({P} : {RN}) = {P ** N} := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo {P}: `m` is prime to {P}. -/
theorem not_dvd_of_unit (w : {RN}ˣ) {{m : ℤ}} (h : ({P} : {RN}) ∣ (w : {RN}) - m) : ¬ ({P} : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h ({PID}_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_{PID}_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < {P} ∧ a = q * {P} + r :=
  ⟨a / {P}, (a % {P}).toNat, by omega, by omega⟩

/-- Splitting one exponent into a multiple of {P} and a remainder. -/
theorem word_split_base {{G : Type*}} [CommGroup G] (g : G) (q : ℤ) (r : ℕ) :
    g ^ (q * {P} + (r : ℤ)) = (g ^ q) ^ {P} * g ^ r := by
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat]

/-- One more factor in a product that is already split. -/
theorem word_split_step {{G : Type*}} [CommGroup G] {{X A B : G}} (h : X = A ^ {P} * B) (g : G)
    (q : ℤ) (r : ℕ) : X * g ^ (q * {P} + (r : ℤ)) = (A * g ^ q) ^ {P} * (B * g ^ r) := by
  rw [h, word_split_base, mul_pow, mul_mul_mul_comm]

/-- Splitting the exponents of a word into multiples of {P} and remainders, in any commutative
group. (One factor after the other, with `word_split_step`, as in the file for 31: sorting all
the factors at once by the rules of commutativity, as the files for 23 and 29 do for ten and
thirteen units, passes the limit of heartbeats from fourteen units on.) -/''')
w(wrap(['theorem', 'word_split', '{G : Type*}', '[CommGroup G]', f'(ε {gs} : G)'], '    ', '',
       ' ', ''))
w(wrap([f'({qs} : ℤ)'], '      ', '    ', ' ', '') if len(qs) < 88 else
  wrap(('(' + qs + ' : ℤ)').split(' '), '      ', '    ', ' ', ''))
w(wrap(('(' + rs + ' : ℕ) :').split(' '), '      ', '    ', ' ', ''))
w(wrap([f'g{a} ^ (q{a} * {P} + (r{a} : ℤ))' for a in A], '        ', '    ε * (', ' * ', ') ='))
w(wrap([f'g{a} ^ q{a}' for a in A], '          ', '      ε * (', ' * ', f') ^ {P} *'))
w(wrap([f'g{a} ^ r{a}' for a in A], '          ', '        (', ' * ', ') := by'))
w('  rw [mul_assoc ε]')
w('  congr 1')
w(f'  have h{A[0]} := word_split_base g{A[0]} q{A[0]} r{A[0]}')
for a in A[1:-1]:
    w(f'  have h{a} := word_split_step h{a - 1} g{a} q{a} r{a}')
w(f'  exact word_split_step h{A[-1] - 1} g{A[-1]} q{A[-1]} r{A[-1]}')
w(f"""
{opt("maxHeartbeats", CFG["hb_log"], HB_LOG_WHY)}/-- **The lemma on the known units**: an element of `C` that is congruent to a whole number
modulo {P} is a {ORD} power. (At 19 this is the whole lemma, because there every unit is known to
be in the subgroup.) -/
theorem hlog : ∀ c ∈ C, (∃ k : ℤ, ({P} : {RN}) ∣ (c : {RN}) - k) → ∃ v : {RN}ˣ, c = v ^ {P} := by
  rintro u hC ⟨k, hk⟩""")
w(wrap([f'a{a}' for a in A], '    ', '  obtain ⟨ε, ', ', ', ', hε, hu⟩ :='))
w('    (mem_C_iff u).mp hC')
for a in A:
    w(f'  obtain ⟨q{a}, r{a}, hr{a}, rfl⟩ := exists_quot_rem a{a}')
w(f'  -- `u = ε · z{sup(P)} · η₂^r₂ ⋯ {LAST}^r{sub(N)}`')
w(f'  obtain ⟨z, hz⟩ : ∃ z : {RN}ˣ,')
w(wrap([f'H{a} ^ r{a}' for a in A], '        ', f'      u = ε * z ^ {P} * (', ' * ', ') :='))
w(wrap([f'H{a} ^ q{a}' for a in A], '      ', '    ⟨', ' * ', ','))
w('      by rw [hu, word_split]⟩')
w(f'  have hval : (u : {RN}) = (ε : {RN}) * (z : {RN}) ^ {P} *')
w(wrap([f'η{a} ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('    rw [hz]')
w(wrap(['Units.val_mul', 'Units.val_pow_eq_pow_val'] + [f'val_H{a}' for a in A], '      ',
       '    simp only [', ', ', ']'))
w(f'  -- `u{sup(E)} = (z{sup(E)}){sup(P)} · Π (η_a{sup(E)})^r_a` (the sign disappears)')
w(f'  have hpow : (u : {RN}) ^ {E} = ((z : {RN}) ^ {E}) ^ {P} *')
w(wrap([f'(η{a} ^ {E}) ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w(f"""    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u{sup(E)}`, computed from the factors""")
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', f'  have L : LogIs ((u : {RN}) ^ {E}) (',
       ' + ', ') := by'))
w('    rw [hpow]')
w(f'    exact (logIs_pow_{PID} (μ_dvd_pow_{EID}_sub_one z)).mul_of_zero_left')
parts = (['(' * D + 'logIs_η2.pow r2).mul'] +
         [f'(logIs_η{a}.pow r{a})).mul' for a in A[1:-1]] + [f'(logIs_η{A[-1]}.pow r{A[-1]}))'])
w(wrap(parts, '        ', '      ', ' ', ''))
w(f"""  -- and computed from `u ≡ k` modulo {P}
  have hk{P} : ¬ ({P} : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : ({P} : {RN}) ∣ (u : {RN}) ^ {E} - (k : {RN}) ^ {E} := hk.trans (sub_dvd_pow_sub_pow _ _ {E})
  have h2 : ({P} : {RN}) ∣ (k : {RN}) ^ {E} - 1 := by
    have := {PID}_dvd_intCast (pow_{EID}_sub_one hk{P})
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : ({P} : {RN}) ∣ (u : {RN}) ^ {E} - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : ({P} : {RN}) ∣ ℓ ((u : {RN}) ^ {E}) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish""")
w(wrap(["rfl"] * D, '    ', '  obtain ⟨', ', ', '⟩ :=', width=92))
w(wrap([f"hr{a}" for a in A] + ['h5'], '      ', '    rem_eq_zero ', ' ', ''))
w(f"""  have hε{P} : ε ^ {P} = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε{P}]

/-! ### The lemma on units -/

/-- **The lemma on units**: a unit that is congruent to a whole number modulo {P} is a
{ORD} power. From the lemma on `C` (`hlog`) and the three facts of `Units.lean`: every unit has a
power in `C` (`htors`), `C` is saturated at {P} (`hsat`), and `1` is the only {ORD} root of `1`
(`hroot`). -/
theorem kummer (u : {RN}ˣ) (h : ∃ k : ℤ, ({P} : {RN}) ∣ (u : {RN}) - k) : ∃ v : {RN}ˣ, u = v ^ {P} :=
  Fermat.Kummer.Saturation.kummer_of_saturated (p := {P}) (by norm_num) C htors hsat hlog hroot
    u h

end {NS}

#print axioms {NS}.hlog
#print axioms {NS}.kummer""")

text = '\n'.join(o) + '\n'
bad = [(n + 1, l) for n, l in enumerate(text.split('\n')) if len(l) > 100]
assert not bad, bad
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(text)
print('written', OUT, len(text.split('\n')) - 1, 'lines')
