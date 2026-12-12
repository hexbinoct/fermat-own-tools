"""Writes Fermat/ThirtySeven/Eighteen/Basic.lean: the numbers with eighteen whole-number
components (the real numbers at 37) as a commutative ring, with conjugation, trace form, norm,
the prime above 37, no zero divisors, units and the inequality of the means.

    python3 tools/gen_eighteen_basic.py [output file]

Adapted from tools/gen_fourteen_basic.py (the same file for fourteen components, exponent 29,
the model for an even degree) and tools/gen_fifteen_basic.py (fifteen components, exponent 31).
What differs from the first: the tower of `Core.lean` is 2 · 3 · 3, three steps instead of two
(`prodConj_eq_tower`, `Nm_eq_nmf`); the inequality of the means comes from thirty-two terms
instead of sixteen (`Fermat/Kummer/AmGmEighteen.lean`); and, as for fifteen components, the two
laws of distribution, the commutativity of the product and a bound for the trace form are
declarations of their own. Four proofs are arranged differently, because eighteen components
are too many for the direct way (measured on a machine with 15 GB; the generated file says so
where they stand): the associativity of the product is proved by `ring` for one component only
and carried to the others by the shift (`shf_mul`; eighteen proofs by `ring` keep 7.5 GB
occupied), the table of multiplication `tk_mul` is checked row by row (in one piece the kernel
needs almost 8 GB), the trace of the square `tr_sq` computes one component only (all eighteen
are 234,000 heartbeats), and the exponents of `T_eq_sumSq` are written `(2 : ℕ)` (with 171
exponents `2` Lean does not finish reading the statement); `eq_components` and `μ_dvd_sub` use
a smaller set of rewriting rules than the macro `r18` (with it `μ_dvd_sub` runs out of
heartbeats). The constants (the table of multiplication, the unit `κ = μ¹⁸/37`
and its inverse, the quotients `(e_i − 2)/μ`, the norms of the basis numbers) are computed here
with the class `Real` of experiments/path_x_real.py and checked again inside Lean by the
generated file.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real

R = Real(37)
n = 18
P = 37
NB = "\x00"
assert R.g == 2 and R.EXP == [1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 18]
I = range(n)
SUB = {1: "₁", 2: "₂", 3: "₃", 4: "₄", 5: "₅", 6: "₆", 7: "₇", 8: "₈", 9: "₉", 10: "₁₀",
       11: "₁₁", 12: "₁₂", 13: "₁₃", 14: "₁₄", 15: "₁₅", 16: "₁₆", 17: "₁₇", 18: "₁₈"}
SUP = {1: "", 2: "²", 3: "³", 4: "⁴", 5: "⁵", 6: "⁶", 7: "⁷", 8: "⁸", 9: "⁹", 10: "¹⁰",
       11: "¹¹", 12: "¹²", 13: "¹³", 14: "¹⁴", 15: "¹⁵", 16: "¹⁶", 17: "¹⁷", 18: "¹⁸"}


def wrap(s, indent, width=100):
    """Break at spaces; the first line keeps its own leading spaces."""
    out = []
    for op in "+*-∧∨":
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


def S(k, a="x"):
    """sh applied k times to a, with unbreakable spaces."""
    a = a.replace(" ", NB)
    for _ in range(k):
        a = f"sh{NB}{a}" if (NB not in a and " " not in a) else f"sh{NB}({a})"
    return a


def names(prefix, lo=0):
    return ", ".join(f"{prefix}_x{i}" for i in range(lo, n))


def unit(i):
    return tuple(int(k == i) for k in I)


table = {(i, j): R.mul(unit(i), unit(j)) for i in I for j in I}
# component 0 of the product, for the description at the head of the file
SQ2 = [i for i in I if table[(i, i)][0] == -2]
SQ1 = [i for i in I if table[(i, i)][0] == -1]
PAIRS0 = [(i, j) for i in I for j in range(i + 1, n) if table[(i, j)][0]]
assert len(SQ1) == 1 and len(SQ2) == n - 1 and len(PAIRS0) == n - 1
COMP0 = wrap("Component 0 of `x·y` is `−2("
             + " + ".join(f"x{i}y{i}" for i in SQ2)
             + f"){NB}−{NB}x{SQ1[0]}y{SQ1[0]}` plus the seventeen symmetric pairs `"
             + ", ".join(f"({i},{j})" for i, j in PAIRS0)
             + "`; the other components are the same formula with all indices shifted (the "
             "conjugation is a shift).", 0)
# the chain of the indices: each is twice the previous one modulo 37, up to sign
assert all(R.fold(2 * R.EXP[i]) == R.EXP[(i + 1) % n] for i in I)
# the same chain, written out for the head of the file: `1 → 2 → … → 32 = −5`, `5 → 10 → …`
CH, seg = [], "1"
for i in I:
    k = 2 * R.EXP[i]
    nxt = R.EXP[(i + 1) % n]
    if k <= n:
        seg += f"{NB}→{NB}{k}"
    else:
        assert k < P and nxt == P - k
        CH.append(f"`{seg}{NB}→{NB}{k}{NB}={NB}−{nxt}`")
        seg = str(nxt)
assert seg == "1"
CHAIN = wrap("modulo 37, up to sign (" + ", ".join(CH) + "):", 0)
READ = wrap("    " + " + ".join(f"x{i}·t{SUB[R.EXP[i]]}" for i in I) + ",", 6)
ELIST = ",\n".join("    " + ",  ".join(f"e{i} = t{SUB[R.EXP[i]]}" for i in range(lo, lo + 6))
                   for lo in range(0, n, 6)) + "."
SHIFT = "(" + ", ".join(f"x{(i - 1) % n}" for i in I) + ")"
# 2 is a primitive root modulo 37: its powers up to sign are all eighteen classes
assert len({R.fold(pow(2, k, P)) for k in range(n)}) == n
# the norms of the basis numbers
NME = [R.norm(unit(i)) for i in I]
assert NME == [-1] * n

L = []
A = L.append

HEADER = r'''import Fermat.Kummer.AmGmEighteen
import Fermat.Kummer.Conjugations
import Fermat.ThirtySeven.Eighteen.Core

/-!
# Numbers with eighteen whole-number components (the real numbers at 37)

Generated by `tools/gen_eighteen_basic.py`; change the generator, not this file.

A number of this file is eighteen integers `(x0, x1, …, x17)`, read as

@READ@

where `t_k = ζ^k + ζ^(−k)` for a 37th root of unity `ζ`. Neither `ζ` nor any real or complex
number appears below: a number *is* the 18-tuple, and the only thing taken from that reading is
the rule for multiplying two 18-tuples. Everything here is built from whole numbers only: `ℤ`,
`ℕ` and the structure `R18`. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 37, of `Fermat/ThirtyOne/Fifteen/Basic.lean` (fifteen
components, exponent 31), of `Fermat/TwentyNine/Fourteen/Basic.lean` (fourteen components,
exponent 29), of `Fermat/TwentyThree/Eleven/Basic.lean` (eleven components, exponent 23), of
`Fermat/Nineteen/Nine/Basic.lean` (nine components, exponent 19), of
`Fermat/Seventeen/Eight/Basic.lean` (eight components, exponent 17) and of
`Fermat/Thirteen/Six/Basic.lean` (six components, exponent 13), and follows the second section
by section with the same names. As for fourteen components the degree is even, and the norm can
be taken along a chain of subfields, here in three steps.

Four proofs are arranged differently from those files, because eighteen components are too
many for the direct way; each says why where it stands: the associativity of the product (only
one component by `ring`, the others by the shift, `shf_mul`), the table of multiplication
`tk_mul` (one row at a time), the trace of the square `tr_sq` (only one component computed) and
the way the exponents are written in `T_eq_sumSq`. The statements are the same.

## The order of the eighteen basis numbers

The basis is ordered so that each basis number is the previous one with its index doubled
@CHAIN@

@ELIST@

Then the conjugation `ζ ↦ ζ²` is the cyclic shift `sh`:

    (x0, …, x17) ↦ @SHIFT@.

## The rule of multiplication

It comes from `t_i·t_j = t_(i+j) + t_(i−j)`, with `t_k = t_(−k) = t_(37−k)`, `t₀ = 2` and
`t₁ + … + t₁₈ = −1`. So `2 = −2(t₁ + … + t₁₈)`: **the number one is the 18-tuple of eighteen
`−1`**, and the whole number `n` is `(−n, …, −n)`. The eighteen formulas of the product are
written by `tools/gen_real_core.py 37` into `Fermat/ThirtySeven/Eighteen/Core.lean` (which
imports nothing, so that files of kernel computations can be checked without loading Mathlib),
and the whole table is checked inside Lean by `tk_mul` below.

@COMP0@

## What is in this file

* The arithmetic of `R18`, with a `CommRing` instance in which every axiom is an identity
  between integer polynomials (`ring` on each of the eighteen components).
* The conjugation `sh`, a ring homomorphism with `sh¹⁸ = id` (`sh_eighteen`); its underlying
  function is `shf` of `Core.lean` (`sh_eq_shf`).
* The form `T x = 37·(x0² + … + x17²) − 2·(x0 + … + x17)²` (`T_eq`). It is never negative,
  vanishes only at zero, and is "the trace of the square": the eighteen conjugates of `x²` add
  up to `T x` (`tr_sq`).
* The norm `Nm x`, **defined without writing down a form of degree eighteen**: the product
  `prodConj x` of the eighteen conjugates of `x` is fixed by the shift, so its eighteen
  components are equal, and `Nm x` is minus the first of them: `prodConj x = Nm x`
  (`prodConj_eq_Nm`). The norm is multiplicative (`Nm_mul`). **The degree is even**, as for
  six, eight and fourteen components and unlike nine, eleven and fifteen: `Nm (−x) = Nm x`
  (`Nm_neg`) and the norm of the whole number `n` is `n¹⁸` (`Nm_intCast`). The eighteen basis
  numbers have norm `−1` (`Nm_e0`, …, `Nm_e17`), as for fourteen components. The norm is also
  the function `nmf` of `Core.lean` (`Nm_eq_nmf`), which takes the product in three steps along
  the chain of subfields `18 = 2 · 3 · 3`: first `y = x · sh⁹ x`, a number fixed by `sh⁹`, then
  `z = y · sh³ y · sh⁶ y`, a number fixed by `sh³`, then the product of the three conjugates
  `z, sh z, sh² z` (`prodConj_eq_tower`).
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent through the prime above 37, as for
  eight, nine, eleven, fourteen and fifteen components. The number `μ = 2 − t₁` has norm 37
  (`Nm_μ`), its eighteenth power is 37 times a unit (`μ_pow_eighteen`), and `μ` divides a
  number exactly when 37 divides the sum of its components (`μ_dvd_iff`). The sum of the
  components of a product is twice the product of the sums, modulo 37 (`sumc_mul`); so a number
  of norm zero has a sum of components divisible by 37, is divisible by `μ`, and the quotient
  again has norm zero. Eighteen steps give a divisor 37, and dividing by 37 divides the trace
  form by `37²`. Hence no zero divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides an 18-tuple
  exactly when it divides the eighteen components (`intCast_dvd_iff`).
* The eighteen conjugations as a `Fermat.Kummer.Conjugations R18 18` (`conj18`).
* **The inequality of the means** `18¹⁸·Nm² ≤ T¹⁸` (`amgm`): the eighteen conjugates of `x²`
  are squares, with sum `T` and product `Nm²`, so by `Fermat.Kummer.isSumSq_amgm_eighteen` the
  whole number `32³²·T¹⁴·(T¹⁸ − 18¹⁸Nm²)` is a sum of squares; a whole number that is a sum of
  squares is `≥ 0` (`Fermat.Kummer.Conjugations.intCast_nonneg_of_isSumSq`), and `T > 0` unless
  `x = 0`.

All of this is classical: in the usual language these are the integers of the real subfield of
the field of 37th roots of unity (the cyclic field of degree eighteen and conductor 37), with
its norm and its trace form; that 37 is the eighteenth power of a prime of norm 37 there, up to
a unit, is the usual statement that 37 is totally ramified.

## A note for proofs that use this file

Do not ask Lean to see by computation (`rfl`, or `exact` up to unfolding) that two products of
several numbers are equal when they are not written the same way: it then unfolds the rule of
multiplication, and for a product of eighteen factors (such as `prodConj`) it does not finish.
Rewrite to the same written form with `rw` or `simp only` (as in `conj18` below), or use `ring`
in `R18` with the factors as atoms; `r18` (components, then `ring`) is for identities with few
multiplications, and `decide +kernel` for identities between closed numbers.

A definition whose value is a product of six or more numbers needs
`set_option maxRecDepth @DEPTH@ in` in front of it (see `prodConj`); otherwise `rw` and
`simp only` with the name of the definition fail with "maximum recursion depth has been
reached". (The files for up to fourteen components have 8000 there, the file for fifteen
16000; for the eighteen factors of `prodConj` and the seventeen of `adj` that is not enough.)

Because the degree is even, the norm does not see the sign of a number (`Nm (−x) = Nm x`): do
not copy from the files for nine, eleven and fifteen components a step that replaces `Nm (−x)`
by `−Nm x`.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.ThirtySeven.Eighteen
'''
DEPTH = "@MAXREC@"
A(HEADER.replace("@COMP0@", COMP0).replace("@DEPTH@", DEPTH).replace("@READ@", READ)
  .replace("@CHAIN@", CHAIN).replace("@ELIST@", ELIST).replace("@SHIFT@", SHIFT))

# --- component lemmas
for i in I:
    A(f"@[simp] theorem zero_x{i} : (0 : R18).x{i} = 0 := rfl")
for i in I:
    A(f"@[simp] theorem one_x{i} : (1 : R18).x{i} = -1 := rfl")
for i in I:
    A(f"@[simp] theorem add_x{i} (x y : R18) : (x + y).x{i} = x.x{i} + y.x{i} := rfl")
for i in I:
    A(f"@[simp] theorem neg_x{i} (x : R18) : (-x).x{i} = -x.x{i} := rfl")
for i in I:
    A(f"@[simp] theorem sub_x{i} (x y : R18) : (x - y).x{i} = x.x{i} - y.x{i} := rfl")

for c in I:
    terms = []
    for i in I:
        co = table[(i, i)][c]
        assert co in (-2, -1)
        t = f"x.x{i}{NB}*{NB}y.x{i}"
        if co == -2:
            terms.append(f"2{NB}*{NB}({t})" if i else f"-2{NB}*{NB}({t})")
        else:
            terms.append(t if i else f"-({t})")
    s = f"{NB}- ".join(terms)
    for i in I:
        for j in range(i + 1, n):
            co = table[(i, j)][c]
            assert co in (0, 1) and table[(j, i)][c] == co
            if co:
                s += f"{NB}+ (x.x{i}{NB}*{NB}y.x{j}{NB}+{NB}x.x{j}{NB}*{NB}y.x{i})"
    A(f"@[simp] theorem mul_x{c} (x y : R18) :")
    A(wrap(f"    (x * y).x{c} = {s} := rfl", 6))
for i in I:
    A(f"@[simp] theorem natCast_x{i} (n : ℕ) : (n : R18).x{i} = -(n : ℤ) := rfl")
for i in I:
    A(f"@[simp] theorem intCast_x{i} (n : ℤ) : (n : R18).x{i} = -n := rfl")
# the components of the shift `shf` of `Core.lean`: needed already for the associativity
for i in I:
    A(f"@[simp] theorem shf_x{i} (x : R18) : (shf x).x{i} = x.x{(i - 1) % n} := rfl")

BASE = ", ".join(names(p) for p in ("zero", "one", "add", "neg", "sub", "mul", "natCast",
                                    "intCast"))
A("")
A("/-- Reduce an identity between numbers to eighteen identities between integers. -/")
A('macro "r18_ext" : tactic =>')
A("  `(tactic| (ext <;>")
A(wrap(f"    simp only [{BASE}]))", 6))
A("")
A("/-- **The shift is multiplicative.** (It is the conjugation `sh` below; the statement is "
  "needed")
A("before the ring is there, for the associativity of the product.) -/")
A("theorem shf_mul (x y : R18) : shf (x * y) = shf x * shf y := by")
A(wrap(f"  ext <;> simp only [{names('shf')}, {names('mul')}] <;> ring", 4))
A(r'''
/-! The product is associative: eighteen identities between integer polynomials in 54 variables,
one for each component. Only the first is proved by `ring` (@ASSOCHB@ heartbeats, of the
200,000 that are the default limit). The other seventeen follow from it, because the shift is
multiplicative and moves the components: component 17 of a product is component 0 of the product
of the shifted numbers, component 16 is component 17 of it, and so on.

(In the files for up to fifteen components each component is proved by `ring`. Here that would
be eighteen proofs of a quarter of a minute, and each of them leaves about 0.4 GB of memory
occupied until the end of the file: measured, 7.5 GB for the eighteen. With the table of
multiplication below computed in one piece as well, the file did not get through on a machine
with 15 GB.) -/
''')
A("private theorem mul_assoc_x0 (x y z : R18) : (x * y * z).x0 = (x * (y * z)).x0 := by")
A(wrap(f"  simp only [{names('mul')}]; ring", 4))
prev = 0
for c in range(n - 1, 0, -1):
    A("")
    A(f"private theorem mul_assoc_x{c} (x y z : R18) : (x * y * z).x{c} = (x * (y * z)).x{c} "
      ":= by")
    A(f"  have h := mul_assoc_x{prev} (shf x) (shf y) (shf z)")
    A(f"  simp only [← shf_mul, shf_x{prev}] at h")
    A("  exact h")
    prev = c
A("")
A("/-- The product is associative. -/")
A("private theorem mul_assoc_aux (x y z : R18) : x * y * z = x * (y * z) := by")
A("  ext")
for c in I:
    A(f"  · exact mul_assoc_x{c} x y z")
A(r'''
/-! The two laws of distribution and the commutativity of the product are declarations of their
own as well, as for fifteen components (for fourteen everything fitted into the instance).
@DISTRHB@ -/

private theorem left_distrib_aux (x y z : R18) : x * (y + z) = x * y + x * z := by
  r18_ext <;> ring

private theorem right_distrib_aux (x y z : R18) : (x + y) * z = x * z + y * z := by
  r18_ext <;> ring

private theorem mul_comm_aux (x y : R18) : x * y = y * x := by
  r18_ext <;> ring

instance : CommRing R18 where
  add_assoc x y z := by r18_ext <;> ring
  zero_add x := by r18_ext <;> ring
  add_zero x := by r18_ext <;> ring
  add_comm x y := by r18_ext <;> ring
  neg_add_cancel x := by r18_ext <;> ring
  sub_eq_add_neg x y := by r18_ext <;> ring
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul x := by r18_ext <;> ring
  mul_zero x := by r18_ext <;> ring
  mul_assoc := mul_assoc_aux
  one_mul x := by r18_ext <;> ring
  mul_one x := by r18_ext <;> ring
  mul_comm := mul_comm_aux
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r18_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

-- stated with `ofNat(n)`, so that `simp only` finds them for the numerals `2`, `37`, …''')
for i in I:
    A(wrap(f"@[simp] theorem ofNat_x{i} (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R18).x{i} = "
           f"-ofNat(n){NB}:={NB}rfl", 4))
A("")
A("/-- Reduce an identity between numbers to eighteen identities between integers, unfolding "
  "numerals")
A("and powers as well, and prove them by `ring`. -/")
A('macro "r18" : tactic =>')
A("  `(tactic| (ext <;>")
A(wrap(f"    simp only [pow_succ, pow_zero, {BASE}, {names('ofNat')}] <;> ring))", 6))
A("")
A("/-- **Multiplying by a whole number multiplies the eighteen components.** (The whole number "
  "`m`")
A("is the 18-tuple `(−m, …, −m)`, so this is a statement about the rule of multiplication.) -/")
A("theorem intCast_mul (m : ℤ) (x : R18) :")
A(wrap("    (m : R18) * x = ⟨" + ", ".join(f"m{NB}*{NB}x.x{i}" for i in I) + "⟩ := by", 6))
A("  r18")
A("")
for i in I:
    A(f"@[simp] theorem intCast_mul_x{i} (m : ℤ) (x : R18) : ((m : R18) * x).x{i} = m * x.x{i} "
      ":= by")
    A("  rw [intCast_mul]")
A(r'''
/-- Different whole numbers are different 18-tuples. -/
instance : CharZero R18 where
  cast_injective m n h := by
    have := congrArg R18.x0 h
    simp only [natCast_x0] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → R18) := by
  intro m n h
  have := congrArg R18.x0 h
  simp only [intCast_x0] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : R18) :
    (m : R18) ∣ x ↔''')
A(wrap("      " + " ∧ ".join(f"m{NB}∣{NB}x.x{i}" for i in I) + " := by", 8))
A("  constructor")
A("  · rintro ⟨y, rfl⟩")
A(wrap(f"    simp only [{names('intCast_mul')}]", 6))
A(wrap("    exact ⟨" + ", ".join(f"⟨y.x{i},{NB}rfl⟩" for i in I) + "⟩", 6))
A(wrap("  · rintro ⟨" + ", ".join(f"⟨a{i},{NB}h{i}⟩" for i in I) + "⟩", 6))
A("    refine ⟨⟨" + ", ".join(f"a{i}" for i in I) + "⟩, ?_⟩")
A("    rw [intCast_mul]")
A("    ext")
for i in I:
    A(f"    · exact h{i}")
A("")
A("theorem thirtySeven_dvd_iff (x : R18) :")
A(wrap("    (37 : R18) ∣ x ↔ " + " ∧ ".join(f"(37{NB}:{NB}ℤ){NB}∣{NB}x.x{i}" for i in I)
       + " := by", 6))
A("  have h := intCast_dvd_iff 37 x")
A("  rwa [Int.cast_ofNat] at h")
A("")
A("/-! ### The special numbers -/")
A("")
for i in I:
    k = R.EXP[i]
    assert R.tk(k) == unit(i)
    A(f"/-- `t{SUB[k]} = ζ{SUP[k]} + ζ⁻{SUP[k] or '¹'}`, the basis number `e{i}`. -/")
    A(f"abbrev t{k} : R18 := e{i}")
A("")
A("/-- `t_k` for `k` modulo 37: `t₀ = 2` and `t_k = t_(37−k)`. -/")
A("def tk : Fin 37 → R18 :=")
A(wrap("  ![2, " + ", ".join(f"t{k}" for k in list(range(1, n + 1)) + list(range(n, 0, -1)))
       + "]", 4))
assert R.mul(R.tk(1), R.tk(1)) == R.add(R.tk(2), R.int(2))
assert R.mul(R.tk(1), R.tk(2)) == R.add(R.tk(3), R.tk(1))
assert R.mul(R.tk(18), R.tk(18)) == R.add(R.tk(1), R.int(2))
assert R.tk(*range(1, n + 1)) == R.int(-1)
A(r'''
/-! The table of multiplication, one row at a time: 37 kernel computations of 37 products each.
(In the files for fewer components the whole table is one computation. Here that one takes a
minute and, while it runs, almost 8 GB of memory, which the kernel gives back only at the end of
the declaration: measured. Row by row it is the same minute of work, a second and a half at a
time, and the memory does not grow.) -/
''')
for k in range(P):
    A(f"private theorem tk_mul_row{k} : ∀ i : Fin 37, i.val = {k} → ∀ j : Fin 37,")
    A("    tk i * tk j = tk (i + j) + tk (i - j) := by decide +kernel")
A(r'''
/-- **The whole table of multiplication, checked**: `t_i · t_j = t_(i+j) + t_(i−j)` for all
indices modulo 37 (1369 products). -/
theorem tk_mul : ∀ i j : Fin 37, tk i * tk j = tk (i + j) + tk (i - j) := by
  intro i
  have hi := i.isLt''')
A(wrap("  have h : " + " ∨ ".join(f"i.val{NB}={NB}{k}" for k in range(P)) + " := by", 6))
A("    omega")
A(wrap("  rcases h with " + " | ".join(["h"] * P), 4))
for k in range(P):
    A(f"  · exact tk_mul_row{k} i h")
A(r'''
theorem tk_neg : ∀ i : Fin 37, tk (-i) = tk i := by decide +kernel

theorem t1_sq : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t3 + t1 := by decide
theorem t18_sq : t18 * t18 = t1 + 2 := by decide
theorem t_sum :
    t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13 + t14 + t15 + t16 + t17 +
      t18 = -1 := by
  decide

/-- Every number is `x0·e0 + x1·e1 + … + x17·e17`. -/
theorem eq_components (x : R18) :''')
A(wrap("    x = " + " + ".join(f"(x.x{i}{NB}:{NB}R18){NB}*{NB}e{i}" for i in I) + " := by", 6))
ES = ", ".join(f"e{i}" for i in I)
A(wrap(f"  ext <;> simp only [{ES}, {names('add')}, {names('intCast_mul')}] <;> ring", 4))
A("")
A("/-! ### The conjugation -/")
A("")
A(r'''
/-- The conjugation `ζ ↦ ζ²`: the cyclic shift
`(x0, …, x17) ↦ @SHIFT@`.
Its underlying function is `shf` of `Core.lean`. -/
def sh : R18 →+* R18 where
  toFun := shf
  map_one' := by decide
  map_zero' := by decide''')
A(wrap(f"  map_add' x y := by ext <;> simp only [{names('shf')}, {names('add')}]", 4))
A("  map_mul' := shf_mul")
A("")
A("theorem sh_eq_shf (x : R18) : sh x = shf x := rfl")
A("")
for i in I:
    A(f"@[simp] theorem sh_x{i} (x : R18) : (sh x).x{i} = x.x{(i - 1) % n} := rfl")
A("")
for i in I:
    assert R.sh(unit(i)) == unit((i + 1) % n)
    A(f"theorem sh_e{i} : sh e{i} = e{(i + 1) % n} := by decide")
A(r'''
/-- The conjugation doubles the index: it takes `t_k` to `t_(2k)`. -/
theorem sh_tk : ∀ k : Fin 37, sh (tk k) = tk (2 * k) := by decide +kernel

/-- Eighteen shifts are the identity. -/''')
A(wrap(f"theorem sh_eighteen (x : R18) : {S(n)}{NB}={NB}x := rfl", 4))
A(r'''
theorem sh_intCast (n : ℤ) : sh (n : R18) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h''')
A(wrap(f"  have := congrArg (fun z => {S(n - 1, 'z')}) h", 4))
A("  simpa only [sh_eighteen] using this")
A(r'''
/-- A number fixed by the shift is a whole number: its eighteen components are equal. -/
theorem eq_intCast_of_sh_eq {z : R18} (h : sh z = z) : z = ((-z.x0 : ℤ) : R18) := by''')
for i in range(1, n):
    A(f"  have h{i} := congrArg R18.x{i} h")
A(wrap(f"  simp only [{names('sh', 1)}] at{NB}" + NB.join(f"h{i}" for i in range(1, n)), 4))
A(wrap(f"  ext <;> simp only [{names('intCast')}] <;> omega", 4))
A("")
A("/-! ### The trace form -/")
A("")
SQ = " + ".join(f"x.x{i}{NB}^{NB}2" for i in I)
SM = " + ".join(f"x.x{i}" for i in I)
N2 = f"(2{NB}:{NB}ℕ)"
SQN = " + ".join(f"x.x{i}{NB}^{NB}{N2}" for i in I)
PAIRS = " + ".join(f"(x.x{i}{NB}-{NB}x.x{j}){NB}^{NB}{N2}" for i in I for j in range(i + 1, n))
A("/-- The trace form of `Core.lean` (the sum of the squares of the eighteen conjugates, as a "
  "form in")
A("the components), written with squares. -/")
A("theorem T_eq (x : R18) :")
A(wrap(f"    T x = 37 * ({SQ}) - 2 * ({SM}) ^ 2 := by", 8))
A("  simp only [T]; ring")
A("")
A("/-- The trace form as a sum of squares. (The exponents are written `(2 : ℕ)`: with the 171 "
  "exponents")
A("`2` of this statement left to be read as natural numbers one after the other, Lean does not "
  "finish")
A("reading it. The statement is the same.) -/")
A("theorem T_eq_sumSq (x : R18) :")
A(wrap(f"    T x = {SQN} +", 6))
A(wrap(f"      2 * ({PAIRS}) := by", 8))
A("  simp only [T]; ring")
A(r'''
theorem T_nonneg (x : R18) : 0 ≤ T x := by
  rw [T_eq_sumSq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 18 := by decide

/-- The trace form is at least the sum of the squares of the components. (A step of its own,
as for fifteen components and unlike for fourteen: with the 153 squares of differences among its
hypotheses, each of the eighteen uses of `linarith` below would be expensive.) -/
private theorem sumSq_le_T (x : R18) :''')
A(wrap(f"    {SQ} ≤ T{NB}x := by", 6))
A(r'''  rw [T_eq_sumSq]
  exact le_add_of_nonneg_right (by positivity)

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : R18) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hS := sumSq_le_T x
    rw [h] at hS''')
for i in I:
    A(f"    have h{i} := sq_nonneg x.x{i}")
for i in I:
    A(f"    have e{i} : x.x{i} ^ 2 = 0 := by linarith")
A("    ext")
for i in I:
    A(f"    · exact pow_eq_zero_iff two_ne_zero |>.mp e{i}")
A(r'''  · rintro rfl
    exact T_zero

theorem T_pos {x : R18} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : R18) : T (sh x) = T x := by''')
A(wrap(f"  simp only [T, {names('sh')}]; ring", 4))
A("")
A("theorem T_neg (x : R18) : T (-x) = T x := by")
A(wrap(f"  simp only [T, {names('neg')}]; ring", 4))
A("")
A("theorem T_intCast (n : ℤ) : T (n : R18) = 18 * n ^ 2 := by")
A(wrap(f"  simp only [T, {names('intCast')}]; ring", 4))
A("")
A("theorem T_intCast_mul (m : ℤ) (x : R18) : T ((m : R18) * x) = m ^ 2 * T x := by")
A(wrap(f"  simp only [T, {names('intCast_mul')}]", 4))
A("  ring")
A("")
A("/-- **The form `T` is the trace of the square**: the eighteen conjugates of `x²` add up to "
  "`T x`.")
A("(The sum is fixed by the shift, so it is a whole number, minus its first component; only "
  "that")
A("component is computed. Computing all eighteen, as the files for fewer components do, is "
  "eighteen")
A("times the work and more than the default limit of 200,000 heartbeats.) -/")
A("theorem tr_sq (x : R18) :")
TRSUM = " + ".join(S(k, "x * x") for k in I)
A(wrap(f"    {TRSUM} = ((T{NB}x{NB}:{NB}ℤ){NB}:{NB}R18) := by", 6))
A("  refine (eq_intCast_of_sh_eq ?_).trans ?_")
A("  · simp only [map_add, sh_eighteen]; ring")
A("  · congr 1")
A(wrap(f"    simp only [T, add_x0, sh_x0, {names('sh', 2)}, {names('mul')}]", 6))
A("    ring")
A("")
A("/-! ### The norm -/")
A("")
PROD = " * ".join(S(k) for k in I)
ADJ = " * ".join(S(k) for k in range(1, n))
A(r'''-- `maxRecDepth`: when Lean prepares the unfolding lemma of a definition (for `rw [prodConj]`,
-- `simp only [prodConj]`) it compares the two sides with the rule of multiplication unfolded;
-- for a product of six or more numbers that is nested deeper than the default limit allows
-- (and for eighteen factors deeper than the values that were enough up to fifteen)
set_option maxRecDepth @MAXREC@ in
/-- The product of the eighteen conjugates of a number. -/
def prodConj (x : R18) : R18 :=''')
A(wrap(f"  {PROD}", 4))
A(r'''
theorem prodConj_mul (x y : R18) : prodConj (x * y) = prodConj x * prodConj y := by
  simp only [prodConj, map_mul]; ring

theorem prodConj_sh (x : R18) : prodConj (sh x) = prodConj x := by
  simp only [prodConj, sh_eighteen]; ring

/-- The degree is even: the product of the eighteen conjugates does not change with the sign of
the number. -/
theorem prodConj_neg (x : R18) : prodConj (-x) = prodConj x := by
  simp only [prodConj, map_neg]; ring

/-- The product of the eighteen conjugates is fixed by the conjugation. -/
theorem sh_prodConj (x : R18) : sh (prodConj x) = prodConj x := by
  simp only [prodConj, map_mul, sh_eighteen]; ring

/-- The norm: the product of the eighteen conjugates, which is a whole number. No form of
degree eighteen is written down: the product is fixed by the shift, so its eighteen components
are equal, and the norm is minus the first of them (the whole number `n` is the 18-tuple
`(−n, …, −n)`). -/
def Nm (x : R18) : ℤ := -(prodConj x).x0

/-- **The norm is the product of the eighteen conjugates.** -/
theorem prodConj_eq_Nm (x : R18) : prodConj x = ((Nm x : ℤ) : R18) :=
  eq_intCast_of_sh_eq (sh_prodConj x)

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : R18) : Nm (x * y) = Nm x * Nm y := by
  apply intCast_injective
  rw [Int.cast_mul, ← prodConj_eq_Nm, ← prodConj_eq_Nm, ← prodConj_eq_Nm, prodConj_mul]

theorem Nm_zero : Nm 0 = 0 := by decide +kernel
theorem Nm_one : Nm 1 = 1 := by decide +kernel''')
for i in I:
    nm = R.norm(unit(i))
    assert nm == -1 and nm == NME[i]
    A(f"theorem Nm_e{i} : Nm e{i} = {nm} := by decide +kernel")
A(r'''
theorem Nm_sh (x : R18) : Nm (sh x) = Nm x := by
  simp only [Nm, prodConj_sh]

/-- The norm has even degree: it does not change with the sign of its argument. -/
theorem Nm_neg (x : R18) : Nm (-x) = Nm x := by
  simp only [Nm, prodConj_neg]

theorem Nm_intCast (n : ℤ) : Nm (n : R18) = n ^ 18 := by
  apply intCast_injective
  rw [← prodConj_eq_Nm, Int.cast_pow]
  simp only [prodConj, sh_intCast]
  ring

theorem Nm_intCast_mul (m : ℤ) (x : R18) : Nm ((m : R18) * x) = m ^ 18 * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : R18) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : R18} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

set_option maxRecDepth @MAXREC@ in
/-- The product of the other seventeen conjugates: `x · adj x = Nm x`. -/
def adj (x : R18) : R18 :=''')
A(wrap(f"  {ADJ}", 4))
A(r'''
theorem mul_adj (x : R18) : x * adj x = ((Nm x : ℤ) : R18) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : R18) : Nm (adj x) = Nm x ^ 17 := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-- Congruent numbers have congruent products of conjugates. -/
theorem prodConj_sub_dvd (m : ℤ) {x y : R18} (h : (m : R18) ∣ x - y) :
    (m : R18) ∣ prodConj x - prodConj y := by
  have hs : ∀ {u v : R18}, (m : R18) ∣ u - v → (m : R18) ∣ sh u - sh v := by
    intro u v huv
    have := map_dvd sh huv
    rwa [sh_intCast, map_sub] at this
  have h1 := hs h''')
for i in range(2, n):
    A(f"  have h{i} := hs h{i - 1}")
A("  simp only [prodConj]")
nest = "h"
for i in range(1, n):
    nest = f"(dvd_mul_sub_mul{NB if i == 1 else ' '}{nest}{NB}h{i})"
A(wrap("  exact " + nest[1:-1], 4))
A(r'''
/-- **Congruent numbers have congruent norms.** -/
theorem Nm_sub_dvd (m : ℤ) {x y : R18} (h : (m : R18) ∣ x - y) : m ∣ Nm x - Nm y := by
  have h1 := prodConj_sub_dvd m h
  rw [prodConj_eq_Nm, prodConj_eq_Nm, ← Int.cast_sub, intCast_dvd_iff] at h1
  have h2 := h1.1
  rw [intCast_x0] at h2
  exact (dvd_neg).mp h2

/-- The product of the eighteen conjugates, taken in three steps along the chain of subfields:
`y = x · sh⁹x` (fixed by `sh⁹`: a number of the subfield of degree nine), then
`z = y · sh³y · sh⁶y` (fixed by `sh³`: a number of the subfield of degree three), and then the
product `z · sh z · sh²z` of the three conjugates of `z`. -/
theorem prodConj_eq_tower (x : R18) :
    prodConj x =
@TOWER@ := by
  simp only [prodConj, map_mul]; ring

/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with five
multiplications instead of seventeen: one for `y = x · sh⁹x`, two for `z = y · sh³y · sh⁶y`,
and two for the product of the three conjugates of `z`. -/
theorem Nm_eq_nmf (x : R18) : Nm x = nmf x := by
  unfold nmf
  simp only [← sh_eq_shf]
  rw [Nm, prodConj_eq_tower]

/-! ### The norm vanishes only at zero

As for eight, nine, eleven, fourteen and fifteen components, the descent goes through the prime
above 37: the number `μ = 2 − t₁` of norm 37, whose eighteenth power is 37 times a unit. Modulo
`μ` every basis number is 2, so a number is congruent to twice the sum of its components, and
`μ` divides it exactly when 37 divides that sum. (For six components the descent used the prime
2: an even norm forces even components. That would be available here as well, because 2 stays
prime in these numbers: `2` is a primitive root modulo 37, so its powers up to sign are all
eighteen classes. This is classical, recalled and neither proved nor used in this file; the
argument through `μ` is the one that works for every prime.) -/

/-- `μ = 2 − t₁`: a number of norm 37. -/
def μ : R18 := ⟨-3, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2⟩

theorem μ_eq : μ = 2 - t1 := by decide

theorem Nm_μ : Nm μ = 37 := by decide +kernel
''')
mu = (-3,) + (-2,) * (n - 1)
assert R.sub(R.int(2), R.tk(1)) == mu and R.norm(mu) == 37
ok, kap = R.divides(R.int(37), R.pow(mu, n))
assert ok and kap == (-477638700, -47763870, -142671300, -238404012, -245273910, -307727700,
                      -244456080, -245273928, -395757780, -211444800, -245221284, -245284116,
                      -245499540, -245274120, -261511908, -245272335, -247818340, -245273927)
kapi = R.inverse(kap)
assert kapi == (-157939075897047671346741836, -627212683932695858169412089,
                -2437194754226578251401850283, -8666838826341431039742409509,
                -20985524206111038237726725445, -3725833327739693694050691336,
                -12374794461560273899570012924, -21605950097872273267942309730,
                -1394320676805502678299471349, -5223164611797969480295581689,
                -15923415721449771383512517007, -17509268666645132196801471089,
                -14195353249407621193614581917, -20077261142976550399305400689,
                -6886113111538229146856693790, -18907289983120316258967215313,
                -10514113519548891119928154872, -21920690294964164839655875497)
assert R.mul(kap, kapi) == R.ONE
A("/-- The unit `μ¹⁸/37`. -/")
A("def κ : R18 :=")
A(wrap("  ⟨" + ", ".join(map(str, kap)) + "⟩", 4))
A("")
A("/-- The inverse of `κ`. -/")
A("def κi : R18 :=")
A(wrap("  ⟨" + ", ".join(map(str, kapi)) + "⟩", 4))
A(r'''
theorem κ_mul_κi : κ * κi = 1 := by decide +kernel

/-- **37 is the eighteenth power of `μ`, up to a unit** (37 is totally ramified). -/
theorem μ_pow_eighteen : μ ^ 18 = 37 * κ := by decide +kernel

theorem thirtySeven_eq : (37 : R18) = μ ^ 18 * κi := by
  rw [μ_pow_eighteen, mul_assoc, κ_mul_κi, mul_one]

theorem prime_thirtySeven : Prime (37 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The sum of the eighteen components. -/''')
A(wrap(f"def sumc (x : R18) : ℤ := {SM}", 2))
A(r'''
theorem sumc_zero : sumc 0 = 0 := by decide

/-- The sum of the components of a product: twice the product of the sums, up to a multiple
of 37. -/
theorem sumc_mul (x y : R18) :
    sumc (x * y) = 2 * sumc x * sumc y -''')
DOT = " + ".join(f"x.x{i}{NB}*{NB}y.x{i}" for i in I)
A(wrap(f"      37 * ({DOT}) := by", 8))
A(wrap(f"  simp only [sumc, {names('mul')}]", 4))
A("  ring")
A("")
A("theorem sumc_sh (x : R18) : sumc (sh x) = sumc x := by")
A(wrap(f"  simp only [sumc, {names('sh')}]", 4))
A("  ring")
A(r'''
/-- Modulo 37, the sum of the components of a product is twice the product of the sums. -/
theorem sumc_mul_modEq (x y : R18) : sumc (x * y) ≡ 2 * sumc x * sumc y [ZMOD 37] := by
  rw [Int.modEq_iff_dvd, sumc_mul]''')
A(wrap(f"  exact ⟨{DOT}, by{NB}ring⟩", 4))
A(r'''
/-- One step of the product of the conjugates: multiplying by a number with the same sum of
components as `x`. -/
theorem sumc_mul_modEq_step {a x y : R18} {m : ℤ} (h : sumc a ≡ m [ZMOD 37])
    (hy : sumc y = sumc x) : sumc (a * y) ≡ 2 * m * sumc x [ZMOD 37] := by
  have h1 := sumc_mul_modEq a y
  rw [hy] at h1
  exact h1.trans ((h.mul_left 2).mul_right _)

/-- Modulo 37, the sum of the components of the product of the eighteen conjugates of `x` is
`2¹⁷` times the eighteenth power of the sum of the components of `x`. -/
theorem sumc_prodConj (x : R18) : sumc (prodConj x) ≡ 2 ^ 17 * sumc x ^ 18 [ZMOD 37] := by
  have s : ∀ y : R18, sumc y = sumc x → sumc (sh y) = sumc x := fun y h => (sumc_sh y).trans h
  have s1 := s x rfl''')
for i in range(2, n):
    A(f"  have s{i} := s _ s{i - 1}")
nest = "(Int.ModEq.refl (sumc x))".replace(" ", NB)
for i in range(1, n):
    nest = f"(sumc_mul_modEq_step {nest} s{i})"
A(wrap("  have c := " + nest[1:-1], 4))
e = f"sumc{NB}x"
for i in range(1, n):
    e = f"2 * {e} * sumc{NB}x" if i == 1 else f"2 * ({e}) * sumc{NB}x"
A("  have e : 2 ^ 17 * sumc x ^ 18 =")
A(wrap(f"      {e} := by", 8))
A("    ring")
A("  rw [prodConj, e]")
A("  exact c")
A("")
A("/-! Every basis number is congruent to 2 modulo `μ`. The eighteen quotients `(e_i − 2)/μ` "
  "were")
A("computed outside Lean (`experiments/path_x_real.py`); each identity is checked here. -/")
A("")
W = [(1,) * 18, (1,) + (2,) * 17,
     (1, 2, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4),
     (1, 2, 4, 8, 8, 5, 8, 8, 3, 6, 8, 8, 8, 8, 7, 8, 8, 8),
     (1, 2, 4, 8, 16, 5, 10, 16, 3, 6, 12, 13, 11, 15, 7, 14, 9, 16),
     (1, 2, 4, 5, 5, 5, 5, 5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5),
     (1, 2, 4, 8, 10, 5, 10, 10, 3, 6, 10, 10, 10, 10, 7, 10, 9, 10),
     (1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 17),
     (1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
     (1, 2, 4, 6, 6, 5, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6),
     (1, 2, 4, 8, 12, 5, 10, 12, 3, 6, 12, 12, 11, 12, 7, 12, 9, 12),
     (1, 2, 4, 8, 13, 5, 10, 13, 3, 6, 12, 13, 11, 13, 7, 13, 9, 13),
     (1, 2, 4, 8, 11, 5, 10, 11, 3, 6, 11, 11, 11, 11, 7, 11, 9, 11),
     (1, 2, 4, 8, 15, 5, 10, 15, 3, 6, 12, 13, 11, 15, 7, 14, 9, 15),
     (1, 2, 4, 7, 7, 5, 7, 7, 3, 6, 7, 7, 7, 7, 7, 7, 7, 7),
     (1, 2, 4, 8, 14, 5, 10, 14, 3, 6, 12, 13, 11, 14, 7, 14, 9, 14),
     (1, 2, 4, 8, 9, 5, 9, 9, 3, 6, 9, 9, 9, 9, 7, 9, 9, 9),
     (1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 18)]
for i in I:
    ok, w = R.divides(mu, R.sub(unit(i), R.int(2)))
    assert ok and w == W[i]
    A(wrap(f"theorem e{i}_sub_two : e{i} - 2 = μ * ⟨" + ", ".join(map(str, w))
           + f"⟩ := by{NB}decide", 4))
A(r'''
/-- **Modulo `μ` every number is twice the sum of its components** (every basis number is
congruent to 2, because `t_k − 2` is `t₁ − 2` times a number). -/
theorem μ_dvd_sub (x : R18) : μ ∣ x - ((2 * sumc x : ℤ) : R18) := by
  have e : x - ((2 * sumc x : ℤ) : R18) =''')
A(wrap("      " + " + ".join(f"(x.x{i}{NB}:{NB}R18){NB}*{NB}(e{i}{NB}-{NB}2)" for i in I)
       + " := by", 8))
A(wrap(f"    ext <;> simp only [sumc, {ES}, {names('add')}, {names('sub')}, {names('intCast')}, "
       f"{names('intCast_mul')}, {names('ofNat')}] <;> ring", 6))
A("  rw [e]")
for i in I:
    A(wrap(f"  have d{i} : μ ∣ (x.x{i} : R18) * (e{i} - 2) := "
           f"(Dvd.intro{NB}_{NB}e{i}_sub_two.symm).mul_left{NB}_", 4))
nest = "d0"
for i in range(1, n):
    nest = f"(dvd_add{NB if i == 1 else ' '}{nest}{NB}d{i})"
A(wrap("  exact " + nest[1:-1], 4))
A(r'''
/-- `μ` divides a whole number exactly when 37 does. -/
theorem μ_dvd_intCast (m : ℤ) : μ ∣ (m : R18) ↔ (37 : ℤ) ∣ m := by
  constructor
  · intro h
    have h1 := Nm_dvd h
    rw [Nm_μ, Nm_intCast] at h1
    exact prime_thirtySeven.dvd_of_dvd_pow h1
  · rintro ⟨k, rfl⟩
    refine ⟨μ ^ 17 * κi * (k : R18), ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, thirtySeven_eq]
    ring

/-- **`μ` divides a number exactly when 37 divides the sum of its components.** -/
theorem μ_dvd_iff (x : R18) : μ ∣ x ↔ (37 : ℤ) ∣ sumc x := by
  rw [dvd_iff_dvd_of_dvd_sub (μ_dvd_sub x), μ_dvd_intCast]
  omega

/-- A number of norm zero is divisible by `μ`. -/
theorem μ_dvd_of_Nm_eq_zero {x : R18} (h : Nm x = 0) : μ ∣ x := by
  rw [μ_dvd_iff]
  have h0 : prodConj x = 0 := by rw [prodConj_eq_Nm, h, Int.cast_zero]
  have h1 := sumc_prodConj x
  rw [h0, sumc_zero, Int.modEq_iff_dvd, sub_zero] at h1
  have h2 : (37 : ℤ) ∣ sumc x ^ 18 := by
    generalize sumc x ^ 18 = t at h1
    omega
  exact prime_thirtySeven.dvd_of_dvd_pow h2

/-- A number of norm zero is divisible by every power of `μ`, with a quotient of norm zero. -/
theorem exists_μ_pow_mul (k : ℕ) :
    ∀ x : R18, Nm x = 0 → ∃ y : R18, x = μ ^ k * y ∧ Nm y = 0 := by
  induction k with
  | zero =>
    intro x h
    exact ⟨x, by rw [pow_zero, one_mul], h⟩
  | succ k ih =>
    intro x h
    obtain ⟨y, hx, hy⟩ := ih x h
    obtain ⟨z, hz⟩ := μ_dvd_of_Nm_eq_zero hy
    refine ⟨z, by rw [hx, hz, pow_succ, mul_assoc], ?_⟩
    rw [hz, Nm_mul, Nm_μ] at hy
    omega

/-- Descent: a number of norm zero is 37 times a number of norm zero (it is divisible by
`μ¹⁸`, which is 37 times a unit), and the trace form of the quotient is smaller by the factor
`37²`. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : R18, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨y, hx, hy⟩ := exists_μ_pow_mul 18 x hN
    have hx' : x = ((37 : ℤ) : R18) * (κ * y) := by
      rw [hx, μ_pow_eighteen, Int.cast_ofNat, mul_assoc]
    have hN' : Nm (κ * y) = 0 := by rw [Nm_mul, hy, mul_zero]
    have hT' : T x = 37 ^ 2 * T (κ * y) := by rw [hx', T_intCast_mul]
    have h0 := T_nonneg (κ * y)
    have hz : κ * y = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      omega
    rw [hx', hz, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : R18) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : R18} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; units -/

instance : Nontrivial R18 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors R18 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain R18 := NoZeroDivisors.to_isDomain R18

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : R18) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : R18) * Nm ((u⁻¹ : R18ˣ) : R18) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The eighteen conjugations -/

/-- A product over eighteen indices, written out (Mathlib stops at eight). -/
theorem prod_univ_eighteen {M : Type*} [CommMonoid M] (f : Fin 18 → M) :
    ∏ i, f i =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 * f 12 * f 13 *
        f 14 * f 15 * f 16 * f 17 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

/-- A sum over eighteen indices, written out (Mathlib stops at eight). -/
theorem sum_univ_eighteen {M : Type*} [AddCommMonoid M] (f : Fin 18 → M) :
    ∑ i, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 +
        f 14 + f 15 + f 16 + f 17 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- The eighteen conjugations: the powers of the shift. -/
def conjs : Fin 18 → R18 →+* R18 :=''')


def comp(k):
    if k == 0:
        return f"RingHom.id{NB}R18"
    s = "sh"
    for _ in range(k - 1):
        s = f"sh.comp{NB}({s})" if "comp" in s else f"sh.comp{NB}{s}"
    return s


def comp_line(k):
    """The deepest compositions are longer than a line: they get lines of their own."""
    c = comp(k)
    if len(c) < 90:
        return c
    parts = c.split(NB)
    rows = [NB.join(parts[lo:lo + 8]) for lo in range(0, len(parts), 8)]
    return "\n    " + "\n      ".join(rows)


A(wrap("  ![" + ", ".join(comp_line(k) for k in I) + "]", 4))
A("")
WORD = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen"]
for k in I:
    A(wrap(f"@[simp] theorem conjs_{WORD[k]} (x : R18) : conjs {k} x = {S(k)}{NB}:={NB}rfl", 4))
CJ = ", ".join(f"conjs_{w}" for w in WORD)
A(r'''
/-- The eighteen conjugations, the norm and the trace form, in the form used by
`Fermat/Kummer/Conjugations.lean`. -/
def conj18 : Fermat.Kummer.Conjugations R18 18 where
  σ := conjs
  N := Nm
  norm_eq a := by''')
A(wrap(f"    rw [prod_univ_eighteen, {CJ}, ←{NB}prodConj_eq_Nm{NB}a, prodConj]", 6))
A("  tr_sq_nonneg x := ⟨T x, T_nonneg x, by")
A(wrap(f"    rw [sum_univ_eighteen, {CJ}, tr_sq]⟩", 6))
A(r'''
@[simp] theorem conj18_N (x : R18) : conj18.N x = Nm x := rfl
@[simp] theorem conj18_σ (i : Fin 18) : conj18.σ i = conjs i := rfl

/-! ### The inequality of the means -/

/-- **The inequality of the means**: `18¹⁸·Nm² ≤ T¹⁸`. Read with real numbers: the product of
the squares of the eighteen conjugates is at most the eighteenth power of their mean. Here: the
eighteen conjugates of `x²` are squares, with sum `T x` and product `Nm x ^ 2`, so
`32³²·T¹⁴·(T¹⁸ − 18¹⁸·Nm²)` is a sum of squares (`Fermat.Kummer.isSumSq_amgm_eighteen`); it is a
whole number, and a whole number that is a sum of squares is not negative. If `T x > 0` the
factors `32³²` and `T¹⁴` are divided out; otherwise `x = 0` and both sides are zero. -/
theorem amgm (x : R18) : 18 ^ 18 * Nm x ^ 2 ≤ T x ^ 18 := by
  have h0 : IsSumSq (x * x) := .mul_self x''')
for i in range(1, n):
    A(f"  have h{i} := Fermat.Kummer.isSumSq_map sh h{i - 1}")
A(wrap("  have h := Fermat.Kummer.isSumSq_amgm_eighteen " + " ".join(f"h{i}" for i in I), 4))
PRSQ = " * ".join(S(k, "x * x") for k in I)
A(wrap(f"  have hp : {PRSQ} =", 6))
A(r'''      ((Nm x ^ 2 : ℤ) : R18) := by
    have e := prodConj_eq_Nm (x * x)
    rw [Nm_mul] at e
    rw [pow_two]
    exact e
  have e : 32 ^ 32 * (((T x : ℤ) : R18) ^ 14 *
      (((T x : ℤ) : R18) ^ 18 - 18 ^ 18 * ((Nm x ^ 2 : ℤ) : R18))) =
      ((32 ^ 32 * (T x ^ 14 * (T x ^ 18 - 18 ^ 18 * Nm x ^ 2)) : ℤ) : R18) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [tr_sq, hp, e] at h
  have h18 := conj18.intCast_nonneg_of_isSumSq (by norm_num) h
  rcases (T_nonneg x).eq_or_lt with hT | hT
  · have hx : x = 0 := (T_eq_zero_iff x).mp hT.symm
    rw [hx, Nm_zero, T_zero]
    norm_num
  · have hm : 0 ≤ T x ^ 14 * (T x ^ 18 - 18 ^ 18 * Nm x ^ 2) :=
      nonneg_of_mul_nonneg_right h18 (by norm_num)
    have hd : 0 ≤ T x ^ 18 - 18 ^ 18 * Nm x ^ 2 :=
      nonneg_of_mul_nonneg_right hm (pow_pos hT 14)
    exact sub_nonneg.mp hd

end Fermat.ThirtySeven.Eighteen

#print axioms Fermat.ThirtySeven.Eighteen.instCommRingR18
#print axioms Fermat.ThirtySeven.Eighteen.prodConj_eq_Nm
#print axioms Fermat.ThirtySeven.Eighteen.Nm_eq_nmf
#print axioms Fermat.ThirtySeven.Eighteen.Nm_eq_zero_iff
#print axioms Fermat.ThirtySeven.Eighteen.amgm''')

# the tower 2 · 3 · 3 of `Core.lean`: y = x · sh⁹x, z = y · sh³y · sh⁶y, then z · sh z · sh²z
Y = f"x * {S(9)}"
Z = f"{Y} * {S(3, Y)} * {S(6, Y)}"
TOWER = wrap("      " + f"{Z} * {S(1, Z)} * {S(2, Z)}".replace(f"{NB}*{NB}", " * "), 8)
MAXREC = "32000"
ASSOCHB = "about 144,000"
DISTRHB = ("They take about 88,000, 89,000 and 41,000 heartbeats, and the instance about "
           "112,000.")
txt = ("\n".join(L) + "\n").replace("@MAXREC@", MAXREC).replace("@TOWER@", TOWER)
txt = txt.replace("@ASSOCHB@", ASSOCHB).replace("@SHIFT@", SHIFT).replace("@DISTRHB@", DISTRHB)
assert NB not in txt and "@" not in txt.replace("@[", "")
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat/ThirtySeven/Eighteen/Basic.lean")
with open(out, "w", encoding="utf8") as f:
    f.write(txt)
lines = txt.splitlines()
print(out, len(lines), "lines; longest", max(len(l) for l in lines))
for k, l in enumerate(lines, 1):
    if len(l) > 100:
        print("LONG", k, len(l), l[:60])
