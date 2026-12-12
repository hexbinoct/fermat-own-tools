#!/usr/bin/env python3
"""Writes Fermat/ThirtySeven/Eighteen/Units.lean: what the descent at 37 needs about the units
of the numbers with eighteen components, without a list of all units.

    python3 tools/gen_eighteen_units.py [output file]

Adapted from tools/gen_fifteen_units.py (the same file for fifteen components, exponent 31)
and tools/gen_fourteen_units.py (fourteen components, exponent 29; even degree, as here), with
the same structure and names. What changes: seventeen units instead of fourteen; the degree is
even; the characters use the auxiliary prime 149 (seventeen homomorphisms, indexed by
`Fin 17`, with the cofactor 4); the declarations `tauSeq…`, `phi…`, `phiHom` are public
(there is no file `Principal.lean` for 37 that states them again, and the next file uses
them), with a lemma `φ_apply` and a global instance `fact_prime_149`; `T_shift_sum` gets twice
the default limit of heartbeats, the 153 squares of `sq_le_T` are written with `(2 : ℕ)`, and
the words `S0`, …, `S17` a higher `maxRecDepth`.

37 is an irregular prime. Nothing in this file sees it: the three facts proved here (`htors`,
`hsat`, `hroot`) hold as at the regular primes. The irregularity appears in `Kummer.lean`
(tools/gen_eighteen_kummer.py), where the logarithm has a kernel.

The constants are computed here with the class `Real` of experiments/path_x_real.py, exactly
(whole numbers), and compared with what experiments/path_y_saturation.py 37 prints: the
seventeen units `η_k` and their inverses, the reducing unit `s`, its conjugates as words in
the `η_k`, the numbers `D(d)`, the seventeen characters with the table `A` of exponents and
its inverse `B` modulo 37, and the combination that proves that a character respects products.
The generated file checks all of them again inside Lean.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real
from path_y_saturation import solve_mod

P = 37
N = 18
NG = N - 1                           # the number of units eta_2 .. eta_18
Q = 149                              # the auxiliary prime of the characters
MAXREC = 60000                       # `maxRecDepth` for the words `S0`, …, `S17`
R = Real(P)
E = R.EXP
assert R.g == 2 and E == [1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 18]
I = range(N)
KS = list(range(2, N + 1))          # the units eta_2 .. eta_18

# --- data ----------------------------------------------------------------------------------
ETA = {k: R.eta(k) for k in KS}
ETAI = {k: R.inverse(ETA[k]) for k in KS}
for k in KS:
    assert R.mul(ETA[k], ETAI[k]) == R.ONE

# the reducing unit and its conjugates as words (printed by path_y_saturation.py 37)
S_EXP = (-1, -1, 0, 1, 3, 1, 3, 3, 2, 3, 1, -1, 0, -2, -3, -2, -6)
WORDS = [(+1, (-1, -1, 0, 1, 3, 1, 3, 3, 2, 3, 1, -1, 0, -2, -3, -2, -6)),
         (+1, (-1, -2, -1, -3, -1, -2, 0, 0, 1, -1, 3, 1, 1, 3, 3, 2, 3)),
         (+1, (-6, 2, -1, 3, -2, 3, -1, 1, -3, 1, -1, 3, -2, -1, 0, 1, 0)),
         (+1, (3, 1, -6, 0, 2, -1, -1, -2, 3, 3, -2, -1, 3, 1, -1, -3, 1)),
         (+1, (0, -3, 3, -1, 1, 1, -6, 3, 0, -1, 2, -2, -1, 3, -1, 3, -2)),
         (-1, (1, 3, 0, -1, -3, 3, 3, -1, -1, -2, 1, 2, 1, -1, -6, 0, 3)),
         (+1, (-2, 0, 1, -6, 3, -1, 0, 1, -1, 2, -3, 1, 3, -2, 3, -1, -1)),
         (-1, (3, -1, -2, 3, 0, -2, 1, 3, -6, 1, 3, -3, -1, 2, 0, -1, 1)),
         (-1, (-1, -1, 3, 0, -1, 2, -2, -1, 3, -3, 0, 3, -2, 1, 1, -6, 3)),
         (-1, (1, -6, -1, 1, -1, 1, 3, -2, 0, 3, -1, 0, 2, -3, -2, 3, -1)),
         (+1, (3, 3, 1, -2, -6, -3, -1, 2, 1, 0, -1, -1, 1, 3, 3, 0, -2)),
         (+1, (-1, 0, 3, 3, 3, 3, 1, 1, -2, -1, -6, -1, -3, 0, -1, 1, 2)),
         (-1, (-2, 1, -1, -1, 0, 0, 3, -3, 3, -1, 3, -6, 3, -1, 1, -2, 1)),
         (+1, (2, -2, -2, 1, 1, -1, -1, 3, -1, -6, 0, 3, 0, -1, 3, 3, -3)),
         (+1, (1, 3, 2, 3, -2, -1, -2, 0, 1, 3, 1, 0, -1, -6, -1, -1, 3)),
         (-1, (-3, -1, 1, -1, 3, -6, 2, -1, 3, 0, -2, 1, -1, 3, -2, 1, 0)),
         (+1, (3, 1, -3, -2, -1, 3, 1, -1, -1, 1, 3, -2, -6, 0, 2, 3, -1)),
         (-1, (0, 3, 3, 2, 1, 0, -3, -6, -2, -2, -1, 3, 3, 1, 1, -1, -1))]
assert len(WORDS) == N and WORDS[0] == (+1, S_EXP)


def word(sign, e):
    u = R.ONE
    for k, a in zip(KS, e):
        g = ETA[k] if a >= 0 else ETAI[k]
        for _ in range(abs(a)):
            u = R.mul(u, g)
    return R.scal(sign, u)


S0 = word(*WORDS[0])
assert S0 == (-20938259, -83150680, -323103161, -1148977945, -2782087559, -493940225,
              -1640548093, -2864338502, -184847525, -692444046, -2110995005, -2321234297,
              -1881902748, -2661677540, -912904030, -2506572422, -1393874374,
              -2906064159) and R.T(S0) == 725203386727433344222
SJ = [R.sh(S0, j) for j in I]
for j in I:
    assert word(*WORDS[j]) == SJ[j]
D = [R.T(R.mul(S0, SJ[d])) - R.T(S0) for d in I]
assert D == [525919952120939245163119405703162620895592, -481507582343993847876,
             -639751901894429007342, -316958355258025379414, -154710559739702447171,
             -619893853127776750907, -593986099585343132300, -691203171581894886833,
             -683847454627571035968, -454207037936207330682, -683847454627571035968,
             -691203171581894886833, -593986099585343132300, -619893853127776750907,
             -154710559739702447171, -316958355258025379414, -639751901894429007342,
             -481507582343993847876]
assert all(x < 0 for x in D[1:])
C0 = min(-x for x in D[1:])
assert C0 == 154710559739702447171
BOUND = N * (D[0] + C0) // C0
assert BOUND == 61188836457603222451699 and C0 * (BOUND + 1) > N * (D[0] + C0)
SMALL = BOUND // N
assert SMALL == 3399379803200179025094 and N * (SMALL + 1) > BOUND

# the characters: seventeen modulo 149 (printed by path_y_saturation.py 37)
RS = [44, 146, 122, 7, 37, 131, 65, 47, 66, 26, 35, 24, 127, 51, 31, 121, 78]
Z, ZI, DQ = 16, 28, 4
# (prime, image of t_1, element of order 37, cofactor), in the order of the rows of A
CHARS = [(Q, r, Z, DQ) for r in RS]
assert len(CHARS) == NG
A = [[0, 1, 13, 30, 3, 16, 7, 14, 28, 8, 30, 9, 25, 32, 34, 8, 26],
     [13, 3, 7, 28, 30, 25, 34, 26, 8, 32, 9, 8, 14, 16, 30, 1, 0],
     [2, 13, 29, 31, 25, 33, 8, 27, 15, 12, 36, 36, 29, 6, 7, 24, 7],
     [31, 17, 21, 32, 33, 1, 17, 24, 25, 3, 32, 19, 13, 12, 15, 27, 24],
     [35, 2, 15, 0, 23, 7, 8, 14, 16, 33, 32, 21, 20, 7, 10, 15, 4],
     [27, 23, 6, 13, 34, 27, 5, 5, 22, 4, 34, 10, 25, 31, 29, 11, 35],
     [9, 18, 35, 21, 14, 14, 10, 29, 34, 22, 12, 29, 30, 24, 21, 28, 16],
     [27, 2, 23, 31, 1, 19, 21, 30, 33, 18, 25, 9, 30, 7, 1, 23, 6],
     [12, 14, 23, 30, 31, 31, 23, 2, 20, 16, 24, 26, 18, 32, 36, 16, 11],
     [17, 25, 10, 18, 34, 22, 12, 6, 17, 9, 23, 35, 16, 9, 2, 4, 2],
     [24, 5, 8, 18, 36, 30, 17, 22, 29, 20, 26, 22, 32, 0, 6, 29, 1],
     [16, 7, 15, 32, 7, 35, 2, 8, 21, 4, 20, 14, 15, 0, 23, 33, 10],
     [36, 28, 23, 5, 4, 36, 7, 31, 17, 21, 35, 25, 29, 19, 16, 28, 21],
     [26, 5, 1, 25, 3, 21, 12, 7, 19, 15, 20, 13, 20, 5, 12, 9, 28],
     [21, 12, 30, 5, 2, 8, 19, 14, 5, 13, 35, 33, 35, 6, 31, 18, 13],
     [33, 11, 31, 6, 35, 3, 11, 16, 33, 17, 19, 28, 3, 29, 4, 12, 10],
     [30, 17, 32, 0, 6, 36, 22, 22, 24, 29, 18, 29, 26, 5, 1, 8, 20]]
B = [[24, 11, 6, 30, 20, 27, 3, 2, 21, 36, 20, 8, 28, 23, 19, 8, 17],
     [18, 7, 24, 28, 21, 22, 3, 9, 21, 20, 12, 1, 25, 9, 31, 29, 4],
     [24, 6, 3, 15, 12, 21, 36, 21, 13, 30, 32, 4, 33, 34, 16, 33, 19],
     [6, 18, 18, 34, 25, 17, 22, 15, 28, 6, 19, 1, 21, 9, 35, 4, 26],
     [26, 10, 4, 28, 2, 20, 28, 11, 19, 23, 13, 7, 31, 3, 22, 3, 6],
     [36, 20, 19, 3, 4, 25, 7, 1, 8, 28, 34, 0, 16, 25, 23, 17, 10],
     [19, 28, 34, 34, 6, 17, 10, 9, 13, 32, 29, 9, 8, 26, 12, 25, 16],
     [20, 18, 17, 34, 27, 33, 25, 21, 16, 36, 24, 14, 3, 17, 5, 8, 5],
     [12, 28, 11, 9, 0, 32, 3, 35, 31, 20, 29, 15, 13, 22, 16, 19, 12],
     [20, 12, 3, 11, 13, 22, 9, 32, 19, 29, 12, 31, 0, 35, 28, 15, 16],
     [21, 2, 31, 22, 34, 18, 14, 14, 11, 17, 33, 5, 24, 30, 2, 13, 15],
     [18, 1, 34, 30, 33, 21, 9, 29, 16, 31, 18, 3, 12, 27, 30, 13, 10],
     [21, 4, 26, 2, 29, 1, 26, 18, 1, 11, 24, 17, 35, 9, 8, 5, 20],
     [29, 28, 2, 12, 9, 11, 15, 32, 17, 33, 8, 17, 29, 36, 26, 30, 20],
     [9, 15, 35, 27, 13, 27, 7, 6, 18, 34, 30, 26, 10, 31, 28, 24, 15],
     [16, 34, 20, 23, 8, 3, 10, 7, 25, 0, 4, 1, 17, 19, 28, 25, 36],
     [35, 14, 13, 1, 16, 31, 34, 25, 17, 22, 22, 20, 4, 33, 5, 7, 34]]


def tau_seq(r, m, q):
    t = [2 % q, r % q]
    while len(t) <= m:
        t.append((r * t[-1] - t[-2]) % q)
    return t


def exponents(q, r, z, dq):
    """The row of the table of a character: its exponents on eta_2 .. eta_18."""
    t = tau_seq(r, N + 1, q)
    assert t[N + 1] == t[N] and (1 + sum(t[1:N + 1])) % q == 0
    dl = {pow(z, i, q): i for i in range(P)}
    return [dl[pow(sum(ETA[k][i] * t[E[i]] for i in I) % q, dq, q)] for k in KS]


assert all(Q % d for d in range(2, 13)) and 13 * 13 > Q          # 149 is prime
assert (Q - 1) == P * DQ and Z * ZI % Q == 1 and Z != 1 and pow(Z, P, Q) == 1
ALL_R = [(pow(Z, j, Q) + pow(Z, -j, Q)) % Q for j in range(1, N + 1)]
assert RS == ALL_R[:NG]
assert A == [exponents(*c) for c in CHARS]
# one prime is enough here, as at 23 and 31: the first seventeen of the eighteen characters
# modulo 149 are independent modulo 37 (at 29 the fourteen characters modulo 59 had rank 12)
RANK = solve_mod([exponents(Q, r, Z, DQ) for r in ALL_R], P)[0]
assert RANK == NG
assert solve_mod(A, P) == (NG, B)
for i in range(NG):
    for k in range(NG):
        assert (sum(B[i][j] * A[j][k] for j in range(NG)) - (1 if i == k else 0)) % P == 0

# the combination of `phi_mul`: which relations, with which coefficients
IDX = {k: i for i, k in enumerate(E)}
m_terms = []                       # (name, proof, coefficient)
f_coeff = {k: [] for k in range(N + 1, P)}
for a in range(1, N + 1):
    for b in range(a, N + 1):      # the relation tau_b * tau_a = tau_(a+b) + tau_(b-a)
        i, j = IDX[a], IDX[b]
        co = f'p{i} * q{i}' if a == b else f'(p{i} * q{j} + p{j} * q{i})'
        m_terms.append((f'm{a}_{b}', f'τ {b} * τ {a} = τ {a + b} + τ {b - a}',
                        f'hmul {a} {b - a}', co))
for i in I:
    for j in I:
        if E[i] + E[j] >= N + 1:
            f_coeff[E[i] + E[j]].append(f'p{i} * q{j}')

# check of the combination on random values (tau as free numbers is not possible, so the
# bookkeeping is checked: the product rule of `Real.mul` against the relations)
import random
random.seed(P)
for _ in range(20):
    x = tuple(random.randint(-9, 9) for _ in I)
    y = tuple(random.randint(-9, 9) for _ in I)
    acc = {k: 0 for k in range(0, P)}
    for i in I:
        for j in I:
            acc[E[i] + E[j]] += x[i] * y[j]
            acc[abs(E[i] - E[j])] += x[i] * y[j]
    for k in range(N + 1, P):
        acc[P - k] += acc[k]
    sq = sum(x[i] * y[i] for i in I)
    assert acc[0] == sq
    z = R.mul(x, y)
    assert all(z[IDX[k]] == acc[k] - 2 * sq for k in range(1, N + 1))

# --- writing -------------------------------------------------------------------------------
NB = "\x00"


def cut(s, ops, top=False):
    """Cuts s after every ` op` (op one of the characters of ops, between spaces; with `top`
    only outside all brackets); with ops == " ", at the spaces outside all brackets."""
    out, depth, start, i = [], 0, 0, 0
    while i < len(s):
        ch = s[i]
        if ch in "([⟨{":
            depth += 1
        elif ch in ")]⟩}":
            depth -= 1
        elif ch == " ":
            if ops == " ":
                if depth == 0:
                    out.append(s[start:i])
                    start = i + 1
            elif (i + 2 < len(s) and s[i + 1] in ops and s[i + 2] == " "
                  and (depth == 0 or not top)):
                out.append(s[start:i + 2])
                start = i + 3
                i += 2
        i += 1
    out.append(s[start:])
    return out


def wrap(s, indent, ops=None, width=100):
    """Breaks s into lines of at most `width` characters; continuation lines get `indent`
    spaces. Without `ops`: at spaces, but a line never starts with an operator or with `:=`
    and never breaks at `^`. With `ops`: only after these operators (a piece that is still too
    long is cut after its outermost `*`, and continued two spaces further in); with
    ops == " ": only at spaces outside all brackets."""
    if ops is None:
        out = []
        s = s.replace(" ^ ", f"{NB}^{NB}").replace(" := by", f"{NB}:={NB}by")
        for op in "+*-∧=":
            s = s.replace(f" {op} ", f"{NB}{op} ")
        for para in s.split("\n"):
            lead = len(para) - len(para.lstrip(" "))
            words = para.strip(" ").split(" ")
            cur = " " * lead + words[0]
            for w in words[1:]:
                if len(cur) + 1 + len(w) > width:
                    out.append(cur)
                    cur = " " * indent + w
                else:
                    cur += " " + w
            out.append(cur)
        return "\n".join(out).replace(NB, " ")
    lead = len(s) - len(s.lstrip(" "))
    def fit(c, extra):
        """A piece that is too long is cut after its outermost `*`, and if it has none (or a
        part is still too long: seventeen conjugations in a row) after its first `*`."""
        if indent + extra + len(c) <= width:
            return [(c, extra)]
        sub = cut(c, "*", top=True)
        if len(sub) > 1:
            return fit(sub[0], extra) + [y for x in sub[1:] for y in fit(x, max(extra, 2))]
        i = c.find(" * ")
        if i < 0:
            return [(c, extra)]
        return [(c[:i + 2], extra), (c[i + 3:], extra)]

    pieces = []
    for c in cut(s.strip(" "), ops):
        pieces += fit(c, 0)
    out, cur = [], " " * lead + pieces[0][0]
    for c, extra in pieces[1:]:
        if len(cur) + 1 + len(c) > width or extra:
            out.append(cur)
            cur = " " * (indent + extra) + c
        else:
            cur += " " + c
    out.append(cur)
    return "\n".join(out)


def tup(x):
    return "⟨" + ", ".join(str(a) for a in x) + "⟩"


def shs(x, d):
    """`sh` applied d times to the term x."""
    if d == 0:
        return x
    return "sh (" * (d - 1) + "sh " + x + ")" * (d - 1)


def par(s, d):
    """A term in argument position."""
    return s if d == 0 else f"({s})"


def lit(c):
    return f"({c})" if c < 0 else str(c)


SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")


def eta_reading(k):
    ks = list(range(k - 1, 0, -2))[::-1]
    return " + ".join((["1"] if k % 2 == 1 else []) + [f"t{a}" for a in ks])


def eta_reading_doc(k):
    ks = list(range(k - 1, 0, -2))[::-1]
    return " + ".join((["1"] if k % 2 == 1 else []) + [f"t{str(a).translate(SUB)}" for a in ks])


def word_doc(sign, e):
    fs = [f"η{str(k).translate(SUB)}" + ("" if a == 1 else str(a).translate(SUP))
          for k, a in zip(KS, e) if a != 0]
    return ("−" if sign < 0 else "") + "·".join(fs)


o = []
w = o.append

S_DOC = '    s = ' + word_doc(*WORDS[0]) + '\n' + wrap('      = ' + tup(S0), 9)

w(f'''import Fermat.Kummer.Saturation
import Fermat.ThirtySeven.Eighteen.Basic

/-!
# The units of the numbers with eighteen components: what the descent needs

Generated by `tools/gen_eighteen_units.py`; change the generator, not this file.

The numbers are the 18-tuples of integers of `Fermat/ThirtySeven/Eighteen/Basic.lean`.
Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the 18-tuples, the group of
18-tuples that have an inverse, and the whole numbers modulo 149 (`ZMod 149`, in one section).
No real numbers, no number fields, no polynomials, no logarithms.

It is the companion, for the exponent 37, of `Fermat/ThirtyOne/Fifteen/Units.lean` (fifteen
components, exponent 31), of `Fermat/TwentyNine/Fourteen/Units.lean` (fourteen components,
exponent 29) and of `Fermat/TwentyThree/Eleven/Units.lean` (eleven components, exponent 23),
and follows them section by section with the same names.

**37 is an irregular prime**, the first one. Nothing in this file sees that: the three facts
below hold at 37 as they do at 23, 29 and 31, with the same proofs. What fails at 37 is the
fourth fact that the regular primes have, the logarithm lemma on `C`; `Kummer.lean` proves what
is true in its place.

## What is proved, and what is not

For 13, 17 and 19 the companion of this file proves that every unit is a signed product of
powers of the "circular" units `η_k` (`unit_eq` in `Fermat/Nineteen/Nine/Units.lean`), with a
search by the kernel through all small numbers. **This file does not prove that for 37**, as
its models do not for 23, 29 and 31: there is no list of all units here and no search. It
proves three weaker facts about the subgroup

    C = {{ ± η₂^a₂ · η₃^a₃ ⋯ η₁₈^a₁₈ }}

of the known units (`C`, `mem_C_iff`), where, in the usual reading,
`η_k = (ζ^k − ζ^(−k)) / (ζ − ζ⁻¹) = ζ^(k−1) + ζ^(k−3) + … + ζ^(−(k−1))`:

* `htors`: **every unit has a positive power in `C`**;
* `hsat`: **an element of `C` that is the 37th power of a unit is the 37th power of an element
  of `C`**;
* `hroot`: **`1` is the only unit whose 37th power is `1`**.

With the statement about the logarithm on `C` (`hlog_mod`, in `Kummer.lean`) these give the
lemma on units up to the powers of one unit, by
`Fermat.Kummer.Saturation.kummer_of_saturated_mod`.

All three are classical. In the usual language the first says that the circular units have
finite index in the units of the real field of the 37th roots of unity, and the second that
this index is prime to 37. (Recalled, not proved and not used here: the index is the class
number of that field, which is 1, so `C` is in fact the whole group of units; the irregularity
of 37 is in the other factor of the class number of the field of the 37th roots of unity.)
Whether `C` is the whole group of units is left open by this file: it proves only what the
descent needs.

## How

**One reducing unit** (`reduction_identity`, `T_mul_T_le`). `T x` is the sum of the eighteen
conjugates of `x²` (`tr_sq`), so for any `s`, with `σ` the conjugation `sh`,

    Σ_j [T(u·σ^j s) − T(u)]·T(σ^j s·y) = Σ_d [T(s·σ^d s) − T(s)]·T(u·σ^d y)

(`red_generic`, from `T_mul_T` and `T_shift_sum`: both sides are the same sum of products of
conjugates of `u²`, `s²`, `y²`). For the unit

{S_DOC}

the eighteen numbers `D(d) = T(s·σ^d s) − T(s)` are negative for `d ≠ 0` (at most
`−{C0}`). So if `u·w = 1` and no conjugate of `s` lowers `T(u)`, the left side
with `y = w` is `≥ 0`, and with `T(u)·T(w) = Σ_d T(u·σ^d w)` and `T(1) = 18` this gives
`T(u)·T(w) ≤ {BOUND}`. At 19 eight reducing units with weights from a linear
programme were used, to get a bound small enough for a search; here, as at 23, 29 and 31, any
bound will do, and one unit is enough. (`s` was found by `experiments/path_y_saturation.py`,
which also prints the other constants of this file.)

**Finitely many classes** (`exists_small`, `htors`). A unit `w` has `T(w) ≥ 18`
(`eighteen_le_T`, from the inequality of the means `amgm` and `Nm w = ±1`). Among the numbers
`T(u·c)`, `c ∈ C`, take the least: no conjugate of `s` lowers it, because the conjugates of `s`
are in `C` (`S0`, …, `S17`: explicit words, the values checked by the kernel). So every class
`u·C` contains a number with `T ≤ {SMALL}`. There are finitely many numbers below
a bound (`finite_T_le`: `x_i² ≤ T(x)`), and the pigeonhole principle
(`Fermat.Kummer.Saturation.exists_pow_mem_of_finite`) gives a power of `u` in `C`.

**Characters modulo 149** (`hsat`). `149 = 4·37 + 1`. For `r` in a commutative ring the
sequence `τ_0 = 2`, `τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies
`τ_a·τ_b = τ_(a+b) + τ_(a−b)` (`tauSeq_mul`); if `τ_19 = τ_18` then `τ_(37−k) = τ_k`
(`tauSeq_fold`), and if also `1 + τ_1 + … + τ_18 = 0` then `t_k ↦ τ_k` is a ring homomorphism
(`phi_mul`, `phiHom`). Modulo 149 the eighteen numbers `r = 16^j + 16^(−j)`, `j = 1, …, 18`,
qualify (computed); seventeen of them are used (`rs`, `j = 1, …, 17`). On units each gives a
homomorphism `ψ j` to the units modulo 149, and `(ψ j u)⁴` is a power `16^a` of `16`, which
has order 37 modulo 149; `a` is `0` modulo 37 when `u` is a 37th power. The table `Amat` of
these exponents on `η₂, …, η₁₈` (`hA_val`, checked by computation) is invertible modulo 37
(`Bmat`, `hBA`). So a word in the `η_k` that is a 37th power has all exponents divisible by 37
(`Fermat.Kummer.Saturation.saturated_of_characters`). One auxiliary prime is enough here, as
at 23 (with 47) and at 31 (with 311); at 29 the characters modulo 59 had a table of rank 12
only and a second prime was needed.

**No root of one** (`hroot`). `37 = μ¹⁸·(unit)` with `μ` of norm 37 (`Basic.lean`). A unit `x`
is congruent to a whole number `k` modulo `μ`; if `x³⁷ = 1` then `37 ∣ k³⁷ − 1`, so `37 ∣ k − 1`
(Fermat's little theorem, `thirtySeven_dvd_pow_sub`) and `x ≡ 1` modulo `μ`; then `x = 1` by
the binomial theorem (`Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one`).

**The even degree.** As for fourteen components, and unlike for eleven and fifteen, the norm of
eighteen components does not see the sign (`Nm (−x) = Nm x`). Nothing in this file depends on
the parity of the degree: units enter through `Nm w = ±1`, squared (`eighteen_le_T`), and the
sign `−1` of `C` through `(−1)⁴ = 1` (the characters) and `(−1)³⁷ = −1`.

**Public names.** In the files for 29 and 31 the declarations from `tauSeq` to `phiHom` are
`private`, because a file `Principal.lean` of the same directory states them too. There is no
such file for 37, and the files after this one compute with the homomorphisms `φ j` to the
whole numbers modulo 149 (`φ_apply`: `φ j x = phi (tauSeq (rs j)) x`, a sum that `decide`
evaluates for an explicit `x`). So here they are public, and `fact_prime_149` (149 is a prime
number) is an instance for every file that imports this one.

**What eighteen components change in the proofs.** The statements and the proofs are those of
the models, with two adjustments: `T_shift_sum` is checked with twice the default limit of
heartbeats (its 5832 products on each side are too many for the default), and in `sq_le_T` the
exponents of the 153 squares are written `(2 : ℕ)`, as in `T_eq_sumSq` of `Basic.lean`. The
words `S0`, …, `S17` need a higher `maxRecDepth` than at 31.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.ThirtySeven.Eighteen

/-! ### 1. The seventeen units and the subgroup `C` -/
''')
for k in KS:
    w(f'/-- `η{str(k).translate(SUB)} = {eta_reading_doc(k)}`. -/')
    w(f'def η{k} : R18 := {tup(ETA[k])}')
for k in KS:
    w(f'/-- The inverse of `η{str(k).translate(SUB)}`. -/')
    w(f'def η{k}i : R18 := {tup(ETAI[k])}')
w('')
for k in KS:
    w(f'theorem η{k}_eq : η{k} = {eta_reading(k)} := by decide')
w('')
for k in KS:
    w(f'/-- The unit `η{str(k).translate(SUB)}`. -/')
    w(f'def H{k} : R18ˣ := ⟨η{k}, η{k}i, by decide, by decide⟩')
w('')
for k in KS:
    w(f'@[simp] theorem val_H{k} : (H{k} : R18) = η{k} := rfl')
for k in KS:
    w(f'theorem val_H{k}_inv : ((H{k}⁻¹ : R18ˣ) : R18) = η{k}i := rfl')
Hs = [f'H{k}' for k in KS]
NUM = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
       "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen"]
As = [f'a{k}' for k in KS]
w(f'''
/-- The seventeen known units. -/
def gens : Fin 17 → R18ˣ :=
  ![{", ".join(Hs)}]

/-- **The known units**: the signed products of powers of `η₂, …, η₁₈`. -/
def C : Subgroup R18ˣ := Fermat.Kummer.Saturation.std gens (-1) (by simp)

{chr(10).join(f"theorem gens_{NUM[i]} : gens {i} = H{k} := rfl" for i, k in enumerate(KS))}

/-- A product over seventeen indices, written out (Mathlib stops at eight). -/
theorem prod_univ_seventeen {{M : Type*}} [CommMonoid M] (f : Fin 17 → M) :
    ∏ i, f i =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 * f 12 * f 13 *
        f 14 * f 15 * f 16 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_eight]
  rfl

/-- A word of `Fermat/Kummer/Saturation.lean` in the seventeen units, written out. -/
theorem word_gens (ε : R18ˣ) (e : Fin 17 → ℤ) :
    Fermat.Kummer.Saturation.word gens ε e =''')
w(wrap('      ε * (' + ' * '.join(f'H{k} ^ e {i}' for i, k in enumerate(KS)) + ') := by', 8))
w(wrap('  rw [Fermat.Kummer.Saturation.word, prod_univ_seventeen, ' +
       ', '.join(f'gens_{NUM[i]}' for i in range(NG)) + ']', 4))
w('''
/-- A signed product of powers of the seventeen units is in `C`. -/
theorem word_mem_C {ε : R18ˣ} (hε : ε = 1 ∨ ε = -1)''')
w(f'    ({" ".join(As)} : ℤ) :')
w(wrap('    ε * (' + ' * '.join(f'H{k} ^ a{k}' for k in KS) + ') ∈ C := by', 6))
w(f'''  rw [C, Fermat.Kummer.Saturation.mem_std]
  refine ⟨ε, ![{", ".join(As)}], hε, ?_⟩
  rw [word_gens]
  simp only [Matrix.cons_val]

/-- **The elements of `C`**, written out. -/
theorem mem_C_iff (u : R18ˣ) :''')
w(f'    u ∈ C ↔ ∃ (ε : R18ˣ) ({" ".join(As)} : ℤ),')
w(wrap('      (ε = 1 ∨ ε = -1) ∧ u = ε * (' + ' * '.join(f'H{k} ^ a{k}' for k in KS) + ') := by',
       8))
w('''  constructor
  · rw [C, Fermat.Kummer.Saturation.mem_std]
    rintro ⟨ε, e, hε, rfl⟩''')
w(wrap(f'    exact ⟨ε, {", ".join(f"e {i}" for i in range(NG))}, hε, word_gens ε e⟩', 6))
w(f'''  · rintro ⟨ε, {", ".join(As)}, hε, rfl⟩
    exact word_mem_C hε {" ".join(As)}

theorem neg_one_mem_C : (-1 : R18ˣ) ∈ C := Fermat.Kummer.Saturation.sign_mem_std

/-! ### 2. One reducing unit -/

/-- `T (u * s)` under a name of its own. The proofs by linear arithmetic below work with
dozens of numbers of this shape, and must tell them apart without unfolding the rule of
multiplication. -/
def TM (u s : R18) : ℤ := T (u * s)

theorem T_mul_eq (u s : R18) : T (u * s) = TM u s := rfl

/-- The product of two values of the trace form: `T u · T y = Σ_d T (u · σ^d y)`. Both sides are
sums of the 324 products of a conjugate of `u²` with a conjugate of `y²` (`tr_sq`). -/
theorem T_mul_T (u y : R18) :''')
w(wrap('    T u * T y = ' + ' + '.join(f'T (u * {shs("y", d)})' for d in I) + ' := by', 6, '+'))
w('''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_eighteen]
  ring

-- `maxHeartbeats`: the 5832 products on each side take `ring` between one and two times the
-- default limit of 200000 (about half a minute; the 3375 products at 31 stay below it)
set_option maxHeartbeats 400000 in
/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum
of the 5832 products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). -/
theorem T_shift_sum (u s v y : R18) :''')
lhs = [f'T (u * {shs("s", j)}) * T ({shs("v", j)} * y)' for j in I]
rhs = [f'T (s * {shs("v", d)}) * T (u * {shs("y", d)})' for d in I]
w(wrap('    ' + ' + '.join(lhs) + ' =', 6, '+'))
w(wrap('      ' + ' + '.join(rhs) + ' := by', 6, '+'))
w('''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_eighteen]
  ring

/-- **A reducing unit against its own conjugates.** For any `s`, with conjugates `s_j = σ^j s`
and the whole numbers `d_k = T (s · σ^k s) − T s`:

    Σ_j [T (u · s_j) − T u] · T (s_j · y) = Σ_k d_k · T (u · σ^k y).

The conjugates and the eighteen numbers are parameters, so that for an explicit `s` the two
hypotheses are closed statements, checked by computation. -/''')
ss = [f's{j}' for j in I]
ds = [f'd{j}' for j in I]
w(f'theorem red_generic {{{" ".join(ss)} : R18}}')
w(f'    {{{" ".join(ds)} : ℤ}}')
w(wrap('    (hs : ' + ' ∧ '.join(f's{j + 1} = sh s{j}' for j in range(N - 1)) + ')', 6, '∧'))
w(wrap('    (hd : ' + ' ∧ '.join(f'T (s0 * s{j}) - T s0 = d{j}' for j in I) + ') (u y : R18) :',
       6, '∧'))
w(wrap('    ' + ' + '.join(f'(T (u * s{j}) - T u) * T (s{j} * y)' for j in I) + ' =', 6, '+'))
w(wrap('      ' + ' + '.join(f'd{d} * T (u * {shs("y", d)})' for d in I) + ' := by', 6, '+'))
w(f'''  obtain ⟨{", ".join(["rfl"] * (N - 1))}⟩ := hs
  obtain ⟨{", ".join(["rfl"] * (N // 2))},
    {", ".join(["rfl"] * (N - N // 2))}⟩ := hd
  have h1 := T_shift_sum u s0 s0 y
  have h2 := T_mul_T y s0
  have h3 := T_mul_T u y
  simp only [mul_comm y] at h2
  simp only [T_mul_eq] at h1 h2 h3 ⊢
  linear_combination h1 + T u * h2 - T s0 * h3
''')
for j in I:
    doc = (f'The reducing unit `s = {word_doc(*WORDS[0])}`.' if j == 0 else
           f'The conjugate `σ{str(j).translate(SUP)} s = {word_doc(*WORDS[j])}` of the '
           'reducing unit.')
    w(wrap(f'/-- {doc} -/', 0))
    w(wrap(f'def s{j} : R18 := {tup(SJ[j])}', 2))
w('''
/-- **The reduction identity**: an identity between integer polynomials in the 36 components of
`u` and `y`. The coefficients on the right are `D(d) = T (s · σ^d s) − T s`; all but the first
are negative. -/
theorem reduction_identity (u y : R18) :''')
w(wrap('    ' + ' + '.join(f'(T (u * s{j}) - T u) * T (s{j} * y)' for j in I) + ' =', 6, '+'))
w(wrap('      ' + ' + '.join(f'{lit(D[d])} * T (u * {shs("y", d)})' for d in I) + ' :=', 6, '+'))
w('''  red_generic (by decide +kernel) (by decide +kernel) u y

/-- **Reduced units are small**: if no conjugate of `s` lowers `T u`, then''')
w(f'`T u · T u⁻¹ ≤ {BOUND}`. -/')
w('theorem T_mul_T_le {u w : R18} (huw : u * w = 1)')
w(wrap('    ' + ' '.join(f'(h{j} : T u ≤ T (u * s{j}))' for j in I) + ' :', 4, ' '))
w(f'    T u * T w ≤ {BOUND} := by')
w('''  have key := reduction_identity u w
  have hT := T_mul_T u w
  have e1 : T (u * w) = 18 := by rw [huw, T_one]''')
w(wrap('  simp only [T_mul_eq] at key hT e1 ' + ' '.join(f'h{j}' for j in I), 4))
for j in I:
    w(f'  have a{j} : 0 ≤ (TM u s{j} - T u) * TM s{j} w :=')
    w(f'    mul_nonneg (sub_nonneg.2 h{j}) (T_nonneg _)')
for d in range(1, N):
    line = f'  have b{d} : 0 ≤ TM u {par(shs("w", d), d)} := T_nonneg _'
    if len(line) > 100:
        line = line.replace(' := ', ' :=\n    ')
    if len(line.split('\n')[0]) > 100:
        line = line.replace(' TM u ', ' TM u\n      ')
    w(line)
w('''  linarith

/-! ### 3. Finitely many classes, hence torsion -/

/-- **A unit has `T ≥ 18`**: the inequality of the means, with norm `±1`. (The norm enters
squared, so the parity of the degree plays no part.) -/
theorem eighteen_le_T (w : R18ˣ) : 18 ≤ T (w : R18) := by
  have h := amgm (w : R18)
  have hN : Nm (w : R18) ^ 2 = 1 := by
    rcases (isUnit_iff_Nm _).mp w.isUnit with hn | hn <;> rw [hn] <;> norm_num
  rw [hN, mul_one] at h
  by_contra hlt
  have h1 : T (w : R18) ≤ 17 := by omega
  have h2 : T (w : R18) ^ 18 ≤ 17 ^ 18 := pow_le_pow_left₀ (T_nonneg _) h1 18
  have h3 : (17 : ℤ) ^ 18 < 18 ^ 18 := by norm_num
  linarith

/-- The square of every component is at most the trace form. (In the proof the exponents of the
153 squares of differences are written `(2 : ℕ)`, as in `T_eq_sumSq`: left to be read as natural
numbers one after the other they cost too much.) -/
theorem sq_le_T (x : R18) :''')
w(wrap('    ' + ' ∧ '.join(f'x.x{i} ^ 2 ≤ T x' for i in I) + ' := by', 6, '∧'))
w('  have h := T_eq_sumSq x')
pairs = [f'(x.x{i} - x.x{j}) ^ (2 : ℕ)' for i in I for j in I if i < j]
w(wrap('  have hD : 0 ≤ ' + ' + '.join(pairs) + ' := by', 6, '+'))
w('    positivity')
for i in I:
    w(f'  have h{i} := sq_nonneg x.x{i}')
w(f'  refine ⟨{", ".join(["?_"] * N)}⟩ <;> linarith')
xs = ", ".join(f"x.x{i}" for i in I)
w(f"""
/-- The eighteen components of a number, as a function. -/
def comps (x : R18) : Fin 18 → ℤ :=
{wrap("  ![" + xs + "]", 4)}

/-- The number with given components. -/
def ofComps (v : Fin 18 → ℤ) : R18 :=
  ⟨{", ".join(f"v {i}" for i in I)}⟩

theorem ofComps_comps (x : R18) : ofComps (comps x) = x := rfl

/-- **There are finitely many numbers with trace form below a bound.** -/
theorem finite_T_le (B : ℤ) : {{x : R18 | T x ≤ B}}.Finite := by
  have hfin : (ofComps '' Set.Icc (fun _ => -B) (fun _ => B)).Finite :=
    (Set.finite_Icc _ _).image _
  refine hfin.subset fun x hx => ?_
  have hx' : T x ≤ B := hx
  obtain ⟨{", ".join(f"h{i}" for i in I)}⟩ :=
    sq_le_T x
  have b : ∀ a : ℤ, a ^ 2 ≤ T x → -B ≤ a ∧ a ≤ B := by
    intro a ha
    have e1 := Int.le_self_sq a
    have e2 := Int.le_self_sq (-a)
    rw [neg_sq] at e2
    constructor <;> linarith
  have hall : ∀ i : Fin 18, -B ≤ comps x i ∧ comps x i ≤ B := by
    intro i
    fin_cases i""")
w(wrap('    exacts [' + ', '.join(f'b _ h{i}' for i in I) + ']', 6))
w("""  exact (Set.mem_image _ _ _).mpr ⟨comps x,
    Set.mem_Icc.mpr ⟨fun i => (hall i).1, fun i => (hall i).2⟩, ofComps_comps x⟩
""")
w(f'''-- `maxRecDepth` in front of the eighteen definitions: when Lean prepares the unfolding lemma
-- of a definition (for `rw [S0]`) it compares the two sides with the rule of multiplication
-- unfolded; for a product of seventeen units that is nested deeper than the default limit
-- allows (8000 was enough for ten units and not for thirteen; 30000 was enough for fourteen
-- and is not for seventeen; {MAXREC} is)''')
for j in I:
    sg, e = WORDS[j]
    w(f'set_option maxRecDepth {MAXREC} in')
    w(f'/-- The conjugate `σ{str(j).translate(SUP)} s` of the reducing unit, as a word in the '
      'seventeen units. -/' if j else
      '/-- The reducing unit, as a word in the seventeen units. -/')
    w(f'def S{j} : R18ˣ :=')
    w(wrap('  ' + ('1' if sg > 0 else '-1') + ' * (' +
           ' * '.join(f'H{k} ^ ({a} : ℤ)' for k, a in zip(KS, e)) + ')', 4, '*'))
w('')
for j in I:
    sg, e = WORDS[j]
    w(f'theorem S{j}_mem : S{j} ∈ C := by')
    w(f'  rw [S{j}]')
    w(f'  exact word_mem_C ({"Or.inl" if sg > 0 else "Or.inr"} rfl) ' + ' '.join(['_'] * NG))
    w('')
w('''/-- Brings the value of a word to a product of powers of the `η_k` and of their inverses. -/
macro "val_word" : tactic =>''')
w(wrap('  `(tactic| simp only [Units.val_mul, Units.val_neg, Units.val_one, zpow_neg, zpow_ofNat, '
       'zpow_zero, zpow_one, ← inv_pow, Units.val_pow_eq_pow_val, ' +
       ', '.join(f'val_H{k}' for k in KS) + ', ' +
       ', '.join(f'val_H{k}_inv' for k in KS) + '])', 4))
w('')
for j in I:
    w(f'theorem val_S{j} : (S{j} : R18) = s{j} := by')
    w(f'  rw [S{j}]')
    w('  val_word')
    w('  decide +kernel')
    w('')
w('''/-- **Every class modulo `C` contains a small number**: the least `T (u · c)`, `c ∈ C`, is not
lowered by any conjugate of the reducing unit. -/''')
w(f'theorem exists_small (u : R18ˣ) : ∃ c ∈ C, T ((u * c : R18ˣ) : R18) ≤ {SMALL} := by')
w('''  classical
  have hP : ∃ n : ℕ, ∃ c ∈ C, (T ((u * c : R18ˣ) : R18)).toNat = n := ⟨_, 1, C.one_mem, rfl⟩
  obtain ⟨c₀, hc₀, h0⟩ := Nat.find_spec hP
  have hmin : ∀ c ∈ C, T ((u * c₀ : R18ˣ) : R18) ≤ T ((u * c : R18ˣ) : R18) := by
    intro c hc
    have h1 : Nat.find hP ≤ (T ((u * c : R18ˣ) : R18)).toNat := Nat.find_min' hP ⟨c, hc, rfl⟩
    have h2 := T_nonneg ((u * c₀ : R18ˣ) : R18)
    have h3 := T_nonneg ((u * c : R18ˣ) : R18)
    omega
  refine ⟨c₀, hc₀, ?_⟩
  have key : ∀ t ∈ C, T ((u * c₀ : R18ˣ) : R18) ≤ T (((u * c₀ : R18ˣ) : R18) * (t : R18)) := by
    intro t ht
    have h1 := hmin (c₀ * t) (C.mul_mem hc₀ ht)
    rwa [← mul_assoc, Units.val_mul (u * c₀) t] at h1
  have hinv : ((u * c₀ : R18ˣ) : R18) * (((u * c₀)⁻¹ : R18ˣ) : R18) = 1 := Units.mul_inv _''')
w('  have h1 := T_mul_T_le hinv')
for j in I:
    w(f'    (by rw [← val_S{j}]; exact key _ S{j}_mem)')
w('''  have h2 := eighteen_le_T (u * c₀)⁻¹
  have h3 := T_nonneg ((u * c₀ : R18ˣ) : R18)
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  omega

/-- **Every unit has a positive power in `C`.** -/
theorem htors : ∀ u : R18ˣ, ∃ m : ℕ, 0 < m ∧ u ^ m ∈ C :=''')
w(f'  Fermat.Kummer.Saturation.exists_pow_mem_of_finite C {{x : R18 | T x ≤ {SMALL}}}')
w('''    (finite_T_le _) exists_small

/-! ### 4. Characters modulo 149

The homomorphisms to a commutative ring `A` that send `t₁` to `r`: the sequence `τ_0 = 2`,
`τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies `τ_a·τ_b = τ_(a+b) + τ_(a−b)` (`tauSeq_mul`),
which is the rule for the products `t_a·t_b`; if moreover `τ_19 = τ_18` it has `τ_(37−k) = τ_k`
(`tauSeq_fold`), and if `1 + τ_1 + … + τ_18 = 0` then `t_k ↦ τ_k` respects the rule for the
number one. So `phi` below respects sums, products and one. (The lemmas about `tauSeq` are
those of `Fermat/TwentyThree/Eleven/Units.lean`, proved again here for eighteen components.
The declarations from `tauSeq` to `phiHom` are public here, unlike in the files for 29 and 31:
the files after this one compute with them.) -/

/-- The sequence `τ_0 = 2`, `τ_1 = r`, `τ_(k+2) = r·τ_(k+1) − τ_k` in a commutative ring. -/
def tauSeq {A : Type*} [CommRing A] (r : A) : ℕ → A
  | 0 => 2
  | 1 => r
  | n + 2 => r * tauSeq r (n + 1) - tauSeq r n

theorem tauSeq_zero {A : Type*} [CommRing A] (r : A) : tauSeq r 0 = 2 := rfl

theorem tauSeq_one {A : Type*} [CommRing A] (r : A) : tauSeq r 1 = r := rfl

theorem tauSeq_add_two {A : Type*} [CommRing A] (r : A) (n : ℕ) :
    tauSeq r (n + 2) = r * tauSeq r (n + 1) - tauSeq r n := rfl

/-- **The rule of the products**: `τ_a · τ_b = τ_(a+b) + τ_(a−b)`, written with `a = d + b`. -/
theorem tauSeq_mul {A : Type*} [CommRing A] (r : A) :
    ∀ b d : ℕ, tauSeq r (d + b) * tauSeq r b = tauSeq r (d + b + b) + tauSeq r d
  | 0, d => by
    change tauSeq r d * 2 = tauSeq r d + tauSeq r d
    ring
  | 1, d => by
    have e : tauSeq r (d + 1 + 1) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    rw [e, tauSeq_one]
    ring
  | b + 2, d => by
    have h1 : tauSeq r (d + (b + 2)) * tauSeq r (b + 1) =
        tauSeq r (d + (b + 2) + (b + 1)) + tauSeq r (d + 1) := by
      have h := tauSeq_mul r (b + 1) (d + 1)
      rw [show d + 1 + (b + 1) = d + (b + 2) by omega] at h
      exact h
    have h0 : tauSeq r (d + (b + 2)) * tauSeq r b =
        tauSeq r (d + (b + 2) + b) + tauSeq r (d + 2) := by
      have h := tauSeq_mul r b (d + 2)
      rw [show d + 2 + b = d + (b + 2) by omega] at h
      exact h
    have e1 : tauSeq r (b + 2) = r * tauSeq r (b + 1) - tauSeq r b := rfl
    have e2 : tauSeq r (d + (b + 2) + (b + 2)) =
        r * tauSeq r (d + (b + 2) + (b + 1)) - tauSeq r (d + (b + 2) + b) := rfl
    have e3 : tauSeq r (d + 2) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    linear_combination tauSeq r (d + (b + 2)) * e1 + r * h1 - h0 - e2 - e3

/-- If the sequence turns round between the eighteenth and the nineteenth term, it runs
backwards from there: `τ_(37−k) = τ_k`. -/
theorem tauSeq_fold {A : Type*} [CommRing A] (r : A)
    (f19 : tauSeq r 19 = tauSeq r 18) :''')
w(wrap('    ' + ' ∧ '.join(f'tauSeq r {k} = tauSeq r {P - k}' for k in range(N + 2, P)) + ' := by',
       6, '∧'))
for k in range(3, P):
    w(f'  have r{k} : tauSeq r {k} = r * tauSeq r {k - 1} - tauSeq r {k - 2} := rfl')
w(f'  have f{N + 2} : tauSeq r {N + 2} = tauSeq r {N - 1} := by')
w(f'    linear_combination r{N + 2} - r{N + 1} + r * f{N + 1} + f{N + 1}')
for k in range(N + 3, P):
    w(f'  have f{k} : tauSeq r {k} = tauSeq r {P - k} := by')
    w(f'    linear_combination r{k} - r{P + 2 - k} + r * f{k - 1} - f{k - 2}')
w(wrap(f'  exact ⟨{", ".join(f"f{k}" for k in range(N + 2, P))}⟩', 4))
w('''
/-- The map `t_k ↦ τ k` on the eighteen components, which belong to''')
w(wrap('`' + ', '.join('t' + str(k).translate(SUB) for k in E) + '` in this order. -/', 0))
w('def phi {A : Type*} [CommRing A] (τ : ℕ → A) (x : R18) : A :=')
w(wrap('  ' + ' + '.join(f'x.x{i} * τ {E[i]}' for i in I), 4, '+'))
sum_tau = '1 + ' + ' + '.join(f'τ {k}' for k in range(1, N + 1)) + ' = 0'
w('''
theorem phi_zero {A : Type*} [CommRing A] (τ : ℕ → A) : phi τ 0 = 0 := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'zero_x{i}' for i in I) +
       ', Int.cast_zero, zero_mul, add_zero]', 4))
w('''
theorem phi_add {A : Type*} [CommRing A] (τ : ℕ → A) (x y : R18) :
    phi τ (x + y) = phi τ x + phi τ y := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'add_x{i}' for i in I) + ']', 4))
w('''  push_cast
  ring

/-- `phi` sends one to one, because one is `−t₁ − … − t₁₈`. -/
theorem phi_one {A : Type*} [CommRing A] (τ : ℕ → A)''')
w(wrap(f'    (hsum : {sum_tau}) : phi τ 1 = 1 := by', 6, '+'))
w(wrap('  simp only [phi, ' + ', '.join(f'one_x{i}' for i in I) + ']', 4))
w('''  push_cast
  linear_combination -hsum

/-- **`phi` respects products.** The difference `phi (x * y) − phi x * phi y` is a combination,
with the products of a component of `x` and a component of `y` as coefficients, of the 171
relations `τ_a·τ_b = τ_(a+b) + τ_(b−a)` (`1 ≤ a ≤ b ≤ 18`), of the relations `τ_k = τ_(37−k)`,
of `τ_0 = 2` and of `1 + τ_1 + … + τ_18 = 0`. -/
theorem phi_mul {A : Type*} [CommRing A] (τ : ℕ → A) (h0 : τ 0 = 2)
    (hmul : ∀ b d : ℕ, τ (d + b) * τ b = τ (d + b + b) + τ d)''')
w(wrap('    ' + ' '.join(f'(f{k} : τ {k} = τ {P - k})' for k in range(N + 1, P)), 4, ' '))
w(wrap(f'    (hsum : {sum_tau}) (x y : R18) :', 6, '+'))
w('    phi τ (x * y) = phi τ x * phi τ y := by')
for name, stmt, prf, co in m_terms:
    w(f'  have {name} : {stmt} := {prf}')
w(f'  obtain ⟨{", ".join(f"a{i}" for i in I)}⟩ := x')
w(f'  obtain ⟨{", ".join(f"b{i}" for i in I)}⟩ := y')
w(wrap('  simp only [phi, ' + ', '.join(f'mul_x{i}' for i in I) + ']', 4))
w('  push_cast')
for i in I:
    w(f'  generalize ((a{i} : ℤ) : A) = p{i}')
for i in I:
    w(f'  generalize ((b{i} : ℤ) : A) = q{i}')
sq = '(' + ' + '.join(f'p{i} * q{i}' for i in I) + ')'
lc = ('-' + ' - '.join(f'{co} * {name}' for name, stmt, prf, co in m_terms) + ' - ' +
      ' - '.join(f'({" + ".join(f_coeff[k])}) * f{k}' for k in range(N + 1, P)) +
      f' - 2 * {sq} * hsum - {sq} * h0')
w(wrap('  linear_combination ' + lc, 4))
w('''
/-- **The ring homomorphism that sends `t₁` to `r`**, for `r` with `τ_19 = τ_18` and
`1 + τ_1 + … + τ_18 = 0`. -/
def phiHom {A : Type*} [CommRing A] (r : A) (f19 : tauSeq r 19 = tauSeq r 18)''')
sum_seq = '1 + ' + ' + '.join(f'tauSeq r {k}' for k in range(1, N + 1)) + ' = 0'
w(wrap(f'    (hsum : {sum_seq}) : R18 →+* A where', 6, '+'))
w('''  toFun := phi (tauSeq r)
  map_one' := phi_one _ hsum
  map_mul' := by''')
fs = ' '.join(f'f{k}' for k in range(N + 2, P))
w(wrap(f'    obtain ⟨{", ".join(f"f{k}" for k in range(N + 2, P))}⟩ := tauSeq_fold r f19', 6))
w(wrap(f'    exact phi_mul _ (tauSeq_zero r) (tauSeq_mul r) f19 {fs} hsum', 6))
w('''  map_zero' := phi_zero _
  map_add' := phi_add _

/-- 149 is a prime number: the whole numbers modulo 149 are a field. (An instance for every file
that imports this one; in the files for 29 and 31 the corresponding instances are local.) -/
instance fact_prime_149 : Fact (Nat.Prime 149) := ⟨by norm_num⟩

/-- The images of `t₁` under seventeen of the eighteen homomorphisms to the whole numbers modulo
149: `16^j + 16^(−j)` for `j = 1, …, 17` (the order of `experiments/path_y_saturation.py`; `16`
has order 37 modulo 149). -/''')
w(wrap(f'def rs : Fin {NG} → ZMod 149 := ![{", ".join(str(r) for r in RS)}]', 2))
w('''
theorem rs_fold : ∀ j, tauSeq (rs j) 19 = tauSeq (rs j) 18 := by decide +kernel
''')
sum_rs = '1 + ' + ' + '.join(f'tauSeq (rs j) {k}' for k in range(1, N + 1)) + ' = 0'
w(wrap(f'theorem rs_sum : ∀ j, {sum_rs} := by', 4, '+'))
w(f'''  decide +kernel

/-- The seventeen ring homomorphisms to the whole numbers modulo 149. -/
def φ (j : Fin {NG}) : R18 →+* ZMod 149 := phiHom (rs j) (rs_fold j) (rs_sum j)

/-- The value of `φ j`, as the sum that `decide` evaluates for an explicit number. -/
theorem φ_apply (j : Fin {NG}) (x : R18) : φ j x = phi (tauSeq (rs j)) x := rfl

/-- The seventeen characters: the homomorphisms on the units. -/
def ψ (j : Fin {NG}) : R18ˣ →* (ZMod 149)ˣ := Units.map (φ j : R18 →* ZMod 149)

theorem val_ψ (j : Fin {NG}) (u : R18ˣ) :
    ((ψ j u : (ZMod 149)ˣ) : ZMod 149) = phi (tauSeq (rs j)) (u : R18) := rfl

/-- `16` modulo 149, of order 37. -/
def z149 : (ZMod 149)ˣ := ⟨{Z}, {ZI}, by decide, by decide⟩

theorem z149_ne_one : z149 ≠ 1 := by decide

theorem z149_pow : z149 ^ 37 = 1 := by decide +kernel

/-- The seventeen units as 18-tuples. -/''')
w(wrap(f'def ηs : Fin {NG} → R18 := ![{", ".join(f"η{k}" for k in KS)}]', 2))
w(f'''
theorem val_gens : ∀ k, ((gens k : R18ˣ) : R18) = ηs k := by decide

/-- The table of exponents: `(ψ j η_k)⁴ = 16 ^ Amat j k`. Rows: the characters; columns:
`η₂, …, η₁₈`. -/
def Amat : Fin {NG} → Fin {NG} → ℕ :=''')
w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in A) + ']')
w(f'''
/-- The inverse of `Amat` modulo 37. -/
def Bmat : Fin {NG} → Fin {NG} → ℤ :=''')
w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in B) + ']')
w(f'''
/-- The table, checked: {NG * NG} equalities modulo 149. -/
theorem hA_val : ∀ j k, phi (tauSeq (rs j)) (ηs k) ^ 4 = (16 : ZMod 149) ^ Amat j k := by
  decide +kernel

theorem hA : ∀ j k, ψ j (gens k) ^ 4 = z149 ^ ((Amat j k : ℕ) : ℤ) := by
  intro j k
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_ψ, val_gens]
  exact hA_val j k

theorem hBA : ∀ i k, ((37 : ℕ) : ℤ) ∣
    (∑ j, Bmat i j * ((Amat j k : ℕ) : ℤ)) - (if i = k then 1 else 0) := by
  decide +kernel

theorem ψ_neg_one (j : Fin {NG}) : ψ j (-1) ^ 4 = 1 := by
  rw [← map_pow, Even.neg_one_pow (n := 4) ⟨2, rfl⟩, map_one]

/-- **`C` is saturated at 37**: an element of `C` that is the 37th power of a unit is the 37th
power of an element of `C`. -/
theorem hsat : ∀ c ∈ C, (∃ w : R18ˣ, c = w ^ 37) → ∃ v ∈ C, c = v ^ 37 :=
  Fermat.Kummer.Saturation.saturated_of_characters (p := 37) (by norm_num) (by decide) gens
    (fun _ : Fin {NG} => 149) ψ (fun _ => z149) (fun _ => z149_ne_one) (fun _ => z149_pow)
    (fun _ => 4) (fun _ => rfl) (fun j k => ((Amat j k : ℕ) : ℤ)) hA Bmat hBA (-1) (by simp)
    ψ_neg_one''')
w('''
/-! ### 5. No 37th root of one except one -/

/-- `μ` has no inverse: its norm is 37. -/
theorem not_isUnit_μ : ¬ IsUnit μ := by
  rw [isUnit_iff_Nm, Nm_μ]
  omega

/-- **Fermat's little theorem for 37**, in the form `37 ∣ k³⁷ − k`, by the thirty-seven cases. -/
theorem thirtySeven_dvd_pow_sub (k : ℤ) : (37 : ℤ) ∣ k ^ 37 - k := by
  have h0 : (37 : ℤ) ∣ k - k % 37 := ⟨k / 37, by omega⟩
  have h1 : (37 : ℤ) ∣ k ^ 37 - (k % 37) ^ 37 := h0.trans (sub_dvd_pow_sub_pow k (k % 37) 37)''')
w(wrap('  have h2 : ' + ' ∨ '.join(f'k % 37 = {i}' for i in range(P)) + ' := by', 6, '∨'))
w('''    omega
  have h3 : (37 : ℤ) ∣ (k % 37) ^ 37 - k % 37 := by''')
w(wrap('    rcases h2 with ' + ' | '.join(['h'] * P) + ' <;>', 6, '|'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_sub (dvd_add h1 h3) h0
  have e : k ^ 37 - (k % 37) ^ 37 + ((k % 37) ^ 37 - k % 37) - (k - k % 37) = k ^ 37 - k := by
    ring
  rwa [e] at h4

/-- A unit whose 37th power is `1` is congruent to `1` modulo `μ`. -/
theorem μ_dvd_sub_one_of_pow {x : R18} (hx : x ^ 37 = 1) : μ ∣ x - 1 := by
  have hc := μ_dvd_sub x
  generalize 2 * sumc x = k at hc
  have h1 : μ ∣ x ^ 37 - (k : R18) ^ 37 := hc.trans (sub_dvd_pow_sub_pow _ _ 37)
  rw [hx] at h1
  have h2 : (37 : ℤ) ∣ 1 - k ^ 37 := by
    rw [← μ_dvd_intCast]
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_pow] using h1
  have h3 : (37 : ℤ) ∣ k - 1 := by
    have h4 := dvd_add h2 (thirtySeven_dvd_pow_sub k)
    have e : 1 - k ^ 37 + (k ^ 37 - k) = -(k - 1) := by ring
    rw [e] at h4
    exact (dvd_neg).mp h4
  have h5 : μ ∣ ((k - 1 : ℤ) : R18) := (μ_dvd_intCast _).mpr h3
  have h6 := dvd_add hc h5
  have e : x - (k : R18) + ((k - 1 : ℤ) : R18) = x - 1 := by push_cast; ring
  rwa [e] at h6

/-- **`1` is the only unit whose 37th power is `1`.** -/
theorem hroot : ∀ x : R18ˣ, x ^ 37 = 1 → x = 1 := by
  intro x hx
  have hx' : (x : R18) ^ 37 = 1 := by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  refine Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one (p := 37) (n := 18)
    (by norm_num) (by norm_num) (by norm_num) μ not_isUnit_μ ?_ ?_ x
    (μ_dvd_sub_one_of_pow hx') hx
  · refine ⟨⟨κi, κ, ?_, κ_mul_κi⟩, ?_⟩
    · rw [mul_comm]
      exact κ_mul_κi
    · rw [Nat.cast_ofNat]
      exact thirtySeven_eq.symm
  · rw [Nat.cast_ofNat]
    decide

end Fermat.ThirtySeven.Eighteen

#print axioms Fermat.ThirtySeven.Eighteen.mem_C_iff
#print axioms Fermat.ThirtySeven.Eighteen.htors
#print axioms Fermat.ThirtySeven.Eighteen.hsat
#print axioms Fermat.ThirtySeven.Eighteen.hroot''')

text = "\n".join(o) + "\n"
bad = [(n + 1, len(l)) for n, l in enumerate(text.split("\n")) if len(l) > 100]
assert not bad, bad
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat", "ThirtySeven", "Eighteen", "Units.lean")
with open(out, "w", encoding="utf8") as f:
    f.write(text)
print("written", out, len(text.split("\n")) - 1, "lines")
