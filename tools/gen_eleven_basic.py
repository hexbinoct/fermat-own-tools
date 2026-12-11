"""Writes Fermat/Nineteen/Nine/Basic.lean (a one-off helper for a hand-adapted file)."""
import os
import sys

ROOT = "/home/user/fermat-own-tools"
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real

R = Real(19, 2)
n = 9
P = 19
NB = "\x00"
assert R.EXP == [1, 2, 4, 8, 3, 6, 7, 5, 9]
I = range(n)


def wrap(s, indent, width=100):
    """Break at spaces; the first line keeps its own leading spaces."""
    out = []
    for op in "+*-∧":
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


L = []
A = L.append

HEADER = r'''import Fermat.Kummer.AmGmNine
import Fermat.Kummer.Conjugations
import Fermat.Nineteen.Nine.Core

/-!
# Numbers with nine whole-number components (the real numbers at 19)

A number of this file is nine integers `(x0, x1, …, x8)`, read as

    x0·t₁ + x1·t₂ + x2·t₄ + x3·t₈ + x4·t₃ + x5·t₆ + x6·t₇ + x7·t₅ + x8·t₉,

where `t_k = ζ^k + ζ^(−k)` for a 19th root of unity `ζ`. Neither `ζ` nor any real or complex
number appears below: a number *is* the nonuple, and the only thing taken from that reading is
the rule for multiplying two nonuples. Everything here is built from whole numbers only: `ℤ`,
`ℕ` and the structure `R11`. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 19, of `Fermat/Seventeen/Eight/Basic.lean` (eight
components, exponent 17) and of `Fermat/Thirteen/Six/Basic.lean` (six components, exponent 13),
and follows the first section by section with the same names.

## The order of the nine basis numbers

The basis is ordered so that each basis number is the previous one with its index doubled
modulo 19, up to sign (`1 → 2 → 4 → 8 → 16 = −3`, `3 → 6 → 12 = −7`, `7 → 14 = −5`,
`5 → 10 = −9`, `9 → 18 = −1`):

    e0 = t₁,  e1 = t₂,  e2 = t₄,  e3 = t₈,  e4 = t₃,  e5 = t₆,  e6 = t₇,  e7 = t₅,  e8 = t₉.

Then the conjugation `ζ ↦ ζ²` is the cyclic shift
`sh (x0, …, x8) = (x8, x0, x1, x2, x3, x4, x5, x6, x7)`.

## The rule of multiplication

It comes from `t_i·t_j = t_(i+j) + t_(i−j)`, with `t_k = t_(−k) = t_(19−k)`, `t₀ = 2` and
`t₁ + … + t₉ = −1`. So `2 = −2(t₁ + … + t₉)`: **the number one is the nonuple of nine `−1`**,
and the whole number `n` is `(−n, …, −n)`. The nine formulas of the product are written by
`tools/gen_real_core.py 19` into `Fermat/Nineteen/Nine/Core.lean` (which imports nothing, so
that files of kernel computations can be checked without loading Mathlib), and the whole table
is checked inside Lean by `tk_mul` below.

Component 0 of `x·y` is `−2(x0y0 + x1y1 + x2y2 + x3y3 + x4y4 + x5y5 + x6y6 + x7y7) − x8y8` plus
the eight symmetric pairs `(0,1), (1,4), (2,4), (2,7), (3,6), (3,8), (5,6), (5,7)`; the other
components are the same formula with all indices shifted (the conjugation is a shift).

## What is in this file

* The arithmetic of `R11`, with a `CommRing` instance in which every axiom is an identity between
  integer polynomials (`ring` on each of the nine components).
* The conjugation `sh`, a ring homomorphism with `sh⁹ = id` (`sh_nine`); its underlying
  function is `shf` of `Core.lean` (`sh_eq_shf`).
* The form `T x = 19·(x0² + … + x8²) − 2·(x0 + … + x8)²` (`T_eq`). It is never negative,
  vanishes only at zero, and is "the trace of the square": the nine conjugates of `x²` add up to
  `T x` (`tr_sq`).
* The norm `Nm x`, **defined without writing down a form of degree nine**: the product
  `prodConj x` of the nine conjugates of `x` is fixed by the shift, so its nine components are
  equal, and `Nm x` is minus the first of them: `prodConj x = Nm x` (`prodConj_eq_Nm`). The norm
  is multiplicative (`Nm_mul`). **The degree is odd**, and that is the one place where this file
  differs in substance from the files for six and eight components: `Nm (−x) = −Nm x`
  (`Nm_neg`), the norm of the whole number `n` is `n⁹` (`Nm_intCast`), and the nine basis
  numbers have norm `−1`, not `1` (`Nm_e0`, …, `Nm_e8`). The norm is also the function `nmf` of
  `Core.lean`, which takes the product in two steps of three (`Nm_eq_nmf`).
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent through the prime above 19, as for
  eight components. The number `μ = 2 − t₁` has norm 19 (`Nm_μ`), its ninth power is 19 times a
  unit (`μ_pow_nine`), and `μ` divides a number exactly when 19 divides the sum of its
  components (`μ_dvd_iff`). The sum of the components of a product is twice the product of the
  sums, modulo 19 (`sumc_mul`); so a number of norm zero has a sum of components divisible by
  19, is divisible by `μ`, and the quotient again has norm zero. Nine steps give a divisor 19,
  and dividing by 19 divides the trace form by `19²`. Hence no zero divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides a nonuple
  exactly when it divides the nine components (`intCast_dvd_iff`).
* The nine conjugations as a `Fermat.Kummer.Conjugations R11 9` (`conj11`).
* **The inequality of the means** `9⁹·Nm² ≤ T⁹` (`amgm`): the nine conjugates of `x²` are
  squares, so by `Fermat.Kummer.isSumSq_amgm_nine` twice `(their sum)⁹ − 9⁹·(their product)` is
  a sum of squares; it is twice the whole number `T⁹ − 9⁹Nm²`, and a whole number that is a sum
  of squares is `≥ 0` (`Fermat.Kummer.Conjugations.intCast_nonneg_of_isSumSq`).

All of this is classical: in the usual language these are the integers of the real subfield of
the field of 19th roots of unity (the cyclic field of degree nine and conductor 19), with its
norm and its trace form; that 19 is the ninth power of a prime of norm 19 there, up to a unit,
is the usual statement that 19 is totally ramified.

## A note for proofs that use this file

Do not ask Lean to see by computation (`rfl`, or `exact` up to unfolding) that two products of
several numbers are equal when they are not written the same way: it then unfolds the rule of
multiplication, and for a product of nine factors (such as `prodConj`) it does not finish.
Rewrite to the same written form with `rw` or `simp only` (as in `conj11` below), or use `ring`
in `R11` with the factors as atoms; `r11` (components, then `ring`) is for identities with few
multiplications, and `decide +kernel` for identities between closed numbers.

A definition whose value is a product of six or more numbers needs
`set_option maxRecDepth 8000 in` in front of it (see `prodConj`); otherwise `rw` and `simp only`
with the name of the definition fail with "maximum recursion depth has been reached".

Because the degree is odd, the sign of a number is seen by its norm: do not copy from the files
for six and eight components a step that replaces `Nm (−x)` by `Nm x`.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Nineteen.Nine
'''
A(HEADER)

# --- component lemmas
for i in I:
    A(f"@[simp] theorem zero_x{i} : (0 : R11).x{i} = 0 := rfl")
for i in I:
    A(f"@[simp] theorem one_x{i} : (1 : R11).x{i} = -1 := rfl")
for i in I:
    A(f"@[simp] theorem add_x{i} (x y : R11) : (x + y).x{i} = x.x{i} + y.x{i} := rfl")
for i in I:
    A(f"@[simp] theorem neg_x{i} (x : R11) : (-x).x{i} = -x.x{i} := rfl")
for i in I:
    A(f"@[simp] theorem sub_x{i} (x y : R11) : (x - y).x{i} = x.x{i} - y.x{i} := rfl")


def unit(i):
    return tuple(int(k == i) for k in I)


table = {(i, j): R.mul(unit(i), unit(j)) for i in I for j in I}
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
    A(f"@[simp] theorem mul_x{c} (x y : R11) :")
    A(wrap(f"    (x * y).x{c} = {s} := rfl", 6))
for i in I:
    A(f"@[simp] theorem natCast_x{i} (n : ℕ) : (n : R11).x{i} = -(n : ℤ) := rfl")
for i in I:
    A(f"@[simp] theorem intCast_x{i} (n : ℤ) : (n : R11).x{i} = -n := rfl")

BASE = ", ".join(names(p) for p in ("zero", "one", "add", "neg", "sub", "mul", "natCast",
                                    "intCast"))
A("")
A("/-- Reduce an identity between numbers to nine identities between integers. -/")
A('macro "r11_ext" : tactic =>')
A("  `(tactic| (ext <;>")
A(wrap(f"    simp only [{BASE}]))", 6))
A("")
A(r'''/-- The product is associative: nine identities between integer polynomials in 27 variables.
It is stated before the instance so that it is checked as a declaration of its own (inside the
instance, together with the other axioms, it runs out of the default time limit). -/
private theorem mul_assoc_aux (x y z : R11) : x * y * z = x * (y * z) := by r11_ext <;> ring

instance : CommRing R11 where
  add_assoc x y z := by r11_ext <;> ring
  zero_add x := by r11_ext <;> ring
  add_zero x := by r11_ext <;> ring
  add_comm x y := by r11_ext <;> ring
  neg_add_cancel x := by r11_ext <;> ring
  sub_eq_add_neg x y := by r11_ext <;> ring
  left_distrib x y z := by r11_ext <;> ring
  right_distrib x y z := by r11_ext <;> ring
  zero_mul x := by r11_ext <;> ring
  mul_zero x := by r11_ext <;> ring
  mul_assoc := mul_assoc_aux
  one_mul x := by r11_ext <;> ring
  mul_one x := by r11_ext <;> ring
  mul_comm x y := by r11_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r11_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

-- stated with `ofNat(n)`, so that `simp only` finds them for the numerals `2`, `19`, …''')
for i in I:
    A(f"@[simp] theorem ofNat_x{i} (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R11).x{i} = -ofNat(n) "
      ":= rfl")
A("")
A("/-- Reduce an identity between numbers to nine identities between integers, unfolding "
  "numerals")
A("and powers as well, and prove them by `ring`. -/")
A('macro "r11" : tactic =>')
A("  `(tactic| (ext <;>")
A(wrap(f"    simp only [pow_succ, pow_zero, {BASE}, {names('ofNat')}] <;> ring))", 6))
A("")
A("/-- **Multiplying by a whole number multiplies the nine components.** (The whole number "
  "`m` is")
A("the nonuple `(−m, …, −m)`, so this is a statement about the rule of multiplication.) -/")
A("theorem intCast_mul (m : ℤ) (x : R11) :")
A(wrap("    (m : R11) * x = ⟨" + ", ".join(f"m{NB}*{NB}x.x{i}" for i in I) + "⟩ := by", 6))
A("  r11")
A("")
for i in I:
    A(f"@[simp] theorem intCast_mul_x{i} (m : ℤ) (x : R11) : ((m : R11) * x).x{i} = m * x.x{i} "
      ":= by")
    A("  rw [intCast_mul]")
A(r'''
/-- Different whole numbers are different nonuples. -/
instance : CharZero R11 where
  cast_injective m n h := by
    have := congrArg R11.x0 h
    simp only [natCast_x0] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → R11) := by
  intro m n h
  have := congrArg R11.x0 h
  simp only [intCast_x0] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : R11) :
    (m : R11) ∣ x ↔''')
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
A("theorem nineteen_dvd_iff (x : R11) :")
A(wrap("    (19 : R11) ∣ x ↔ " + " ∧ ".join(f"(19{NB}:{NB}ℤ){NB}∣{NB}x.x{i}" for i in I)
       + " := by", 6))
A("  have h := intCast_dvd_iff 19 x")
A("  rwa [Int.cast_ofNat] at h")
A("")
A("/-! ### The special numbers -/")
A("")
SUB = {1: "₁", 2: "₂", 3: "₃", 4: "₄", 5: "₅", 6: "₆", 7: "₇", 8: "₈", 9: "₉"}
SUP = {1: "", 2: "²", 3: "³", 4: "⁴", 5: "⁵", 6: "⁶", 7: "⁷", 8: "⁸", 9: "⁹"}
for i in I:
    k = R.EXP[i]
    A(f"/-- `t{SUB[k]} = ζ{SUP[k]} + ζ⁻{SUP[k] or '¹'}`, the basis number `e{i}`. -/")
    A(f"abbrev t{k} : R11 := e{i}")
A("")
A("/-- `t_k` for `k` modulo 19: `t₀ = 2` and `t_k = t_(19−k)`. -/")
A("def tk : Fin 19 → R11 :=")
A("  ![2, " + ", ".join(f"t{k}" for k in list(range(1, 10)) + list(range(9, 0, -1))) + "]")
A(r'''
/-- **The whole table of multiplication, checked**: `t_i · t_j = t_(i+j) + t_(i−j)` for all
indices modulo 19 (361 products). -/
theorem tk_mul : ∀ i j : Fin 19, tk i * tk j = tk (i + j) + tk (i - j) := by decide +kernel

theorem tk_neg : ∀ i : Fin 19, tk (-i) = tk i := by decide +kernel

theorem t1_sq : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t3 + t1 := by decide
theorem t9_sq : t9 * t9 = t1 + 2 := by decide
theorem t_sum : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 = -1 := by decide

/-- Every number is `x0·e0 + x1·e1 + … + x8·e8`. -/
theorem eq_components (x : R11) :''')
A(wrap("    x = " + " + ".join(f"(x.x{i}{NB}:{NB}R11){NB}*{NB}e{i}" for i in I) + " := by", 6))
ES = ", ".join(f"e{i}" for i in I)
A(f"  simp only [{ES}]; r11")
A("")
A("/-! ### The conjugation -/")
A("")
for i in I:
    A(f"@[simp] theorem shf_x{i} (x : R11) : (shf x).x{i} = x.x{(i - 1) % n} := rfl")
A(r'''
/-- The conjugation `ζ ↦ ζ²`: the cyclic shift
`(x0, …, x8) ↦ (x8, x0, x1, x2, x3, x4, x5, x6, x7)`. Its underlying function is `shf` of
`Core.lean`. -/
def sh : R11 →+* R11 where
  toFun := shf
  map_one' := by decide
  map_zero' := by decide''')
A(wrap(f"  map_add' x y := by ext <;> simp only [{names('shf')}, {names('add')}]", 4))
A(wrap(f"  map_mul' x y := by ext <;> simp only [{names('shf')}, {names('mul')}] <;> ring", 4))
A("")
A("theorem sh_eq_shf (x : R11) : sh x = shf x := rfl")
A("")
for i in I:
    A(f"@[simp] theorem sh_x{i} (x : R11) : (sh x).x{i} = x.x{(i - 1) % n} := rfl")
A("")
for i in I:
    A(f"theorem sh_e{i} : sh e{i} = e{(i + 1) % n} := by decide")
A(r'''
/-- The conjugation doubles the index: it takes `t_k` to `t_(2k)`. -/
theorem sh_tk : ∀ k : Fin 19, sh (tk k) = tk (2 * k) := by decide +kernel

/-- Nine shifts are the identity. -/''')
A(f"theorem sh_nine (x : R11) : {S(9)} = x := rfl".replace(NB, " "))
A(r'''
theorem sh_intCast (n : ℤ) : sh (n : R11) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h''')
A(f"  have := congrArg (fun z => {S(8, 'z')}) h".replace(NB, " "))
A("  simpa only [sh_nine] using this")
A(r'''
/-- A number fixed by the shift is a whole number: its nine components are equal. -/
theorem eq_intCast_of_sh_eq {z : R11} (h : sh z = z) : z = ((-z.x0 : ℤ) : R11) := by''')
for i in range(1, n):
    A(f"  have h{i} := congrArg R11.x{i} h")
A(wrap(f"  simp only [{names('sh', 1)}] at " + " ".join(f"h{i}" for i in range(1, n)), 4))
A(wrap(f"  ext <;> simp only [{names('intCast')}] <;> omega", 4))
A("")
A("/-! ### The trace form -/")
A("")
SQ = " + ".join(f"x.x{i}{NB}^{NB}2" for i in I)
SM = " + ".join(f"x.x{i}" for i in I)
PAIRS = " + ".join(f"(x.x{i}{NB}-{NB}x.x{j}){NB}^{NB}2" for i in I for j in range(i + 1, n))
A("/-- The trace form of `Core.lean` (the sum of the squares of the nine conjugates, as a "
  "form in")
A("the components), written with squares. -/")
A("theorem T_eq (x : R11) :")
A(wrap(f"    T x = 19 * ({SQ}) - 2 * ({SM}) ^ 2 := by", 8))
A("  simp only [T]; ring")
A("")
A("/-- The trace form as a sum of squares. -/")
A("theorem T_eq_sumSq (x : R11) :")
A(wrap(f"    T x = {SQ} +", 6))
A(wrap(f"      2 * ({PAIRS}) := by", 8))
A("  simp only [T]; ring")
A(r'''
theorem T_nonneg (x : R11) : 0 ≤ T x := by
  rw [T_eq_sumSq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 9 := by decide

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : R11) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [T_eq_sumSq] at h''')
A(wrap(f"    have hD : 0 ≤ {PAIRS} := by", 8))
A("      positivity")
for i in I:
    A(f"    have h{i} := sq_nonneg x.x{i}")
for i in I:
    A(f"    have e{i} : x.x{i} ^ 2 = 0 := by linarith")
A("    ext")
for i in I:
    A(f"    · exact pow_eq_zero_iff two_ne_zero |>.mp e{i}")
A(r'''  · rintro rfl
    exact T_zero

theorem T_pos {x : R11} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : R11) : T (sh x) = T x := by''')
A(wrap(f"  simp only [T, {names('sh')}]; ring", 4))
A("")
A("theorem T_neg (x : R11) : T (-x) = T x := by")
A(wrap(f"  simp only [T, {names('neg')}]; ring", 4))
A("")
A("theorem T_intCast (n : ℤ) : T (n : R11) = 9 * n ^ 2 := by")
A(wrap(f"  simp only [T, {names('intCast')}]; ring", 4))
A("")
A("theorem T_intCast_mul (m : ℤ) (x : R11) : T ((m : R11) * x) = m ^ 2 * T x := by")
A(wrap(f"  simp only [T, {names('intCast_mul')}]", 4))
A("  ring")
A("")
A("/-- **The form `T` is the trace of the square**: the nine conjugates of `x²` add up to "
  "`T x`. -/")
A("theorem tr_sq (x : R11) :")
TRSUM = " + ".join(S(k, "x * x") for k in I)
A(wrap(f"    {TRSUM} = ((T{NB}x{NB}:{NB}ℤ){NB}:{NB}R11) := by", 6))
A(wrap(f"  ext <;> simp only [T, {names('add')}, {names('sh')}, {names('mul')}, "
       f"{names('intCast')}] <;> ring", 4))
A("")
A("/-! ### The norm -/")
A("")
PROD = " * ".join(S(k) for k in I)
ADJ = " * ".join(S(k) for k in range(1, n))
A(r'''-- `maxRecDepth`: when Lean prepares the unfolding lemma of a definition (for `rw [prodConj]`,
-- `simp only [prodConj]`) it compares the two sides with the rule of multiplication unfolded;
-- for a product of six or more numbers that is nested deeper than the default limit allows
set_option maxRecDepth 8000 in
/-- The product of the nine conjugates of a number. -/
def prodConj (x : R11) : R11 :=''')
A(wrap(f"  {PROD}", 4))
A(r'''
theorem prodConj_mul (x y : R11) : prodConj (x * y) = prodConj x * prodConj y := by
  simp only [prodConj, map_mul]; ring

theorem prodConj_sh (x : R11) : prodConj (sh x) = prodConj x := by
  simp only [prodConj, sh_nine]; ring

/-- The degree is odd: the product of the nine conjugates changes sign with the number. -/
theorem prodConj_neg (x : R11) : prodConj (-x) = -prodConj x := by
  simp only [prodConj, map_neg]; ring

/-- The product of the nine conjugates is fixed by the conjugation. -/
theorem sh_prodConj (x : R11) : sh (prodConj x) = prodConj x := by
  simp only [prodConj, map_mul, sh_nine]; ring

/-- The norm: the product of the nine conjugates, which is a whole number. No form of degree
nine is written down: the product is fixed by the shift, so its nine components are equal, and
the norm is minus the first of them (the whole number `n` is the nonuple of nine `−n`). -/
def Nm (x : R11) : ℤ := -(prodConj x).x0

/-- **The norm is the product of the nine conjugates.** -/
theorem prodConj_eq_Nm (x : R11) : prodConj x = ((Nm x : ℤ) : R11) :=
  eq_intCast_of_sh_eq (sh_prodConj x)

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : R11) : Nm (x * y) = Nm x * Nm y := by
  apply intCast_injective
  rw [Int.cast_mul, ← prodConj_eq_Nm, ← prodConj_eq_Nm, ← prodConj_eq_Nm, prodConj_mul]

theorem Nm_zero : Nm 0 = 0 := by decide +kernel
theorem Nm_one : Nm 1 = 1 := by decide +kernel''')
for i in I:
    A(f"theorem Nm_e{i} : Nm e{i} = -1 := by decide +kernel")
A(r'''
theorem Nm_sh (x : R11) : Nm (sh x) = Nm x := by
  simp only [Nm, prodConj_sh]

/-- The norm has odd degree: it changes sign with its argument. -/
theorem Nm_neg (x : R11) : Nm (-x) = -Nm x := by
  simp only [Nm, prodConj_neg, neg_x0]

theorem Nm_intCast (n : ℤ) : Nm (n : R11) = n ^ 9 := by
  apply intCast_injective
  rw [← prodConj_eq_Nm, Int.cast_pow]
  simp only [prodConj, sh_intCast]
  ring

theorem Nm_intCast_mul (m : ℤ) (x : R11) : Nm ((m : R11) * x) = m ^ 9 * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : R11) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : R11} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

set_option maxRecDepth 8000 in
/-- The product of the other eight conjugates: `x · adj x = Nm x`. -/
def adj (x : R11) : R11 :=''')
A(wrap(f"  {ADJ}", 4))
A(r'''
theorem mul_adj (x : R11) : x * adj x = ((Nm x : ℤ) : R11) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : R11) : Nm (adj x) = Nm x ^ 8 := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-- Congruent numbers have congruent products of conjugates. -/
theorem prodConj_sub_dvd (m : ℤ) {x y : R11} (h : (m : R11) ∣ x - y) :
    (m : R11) ∣ prodConj x - prodConj y := by
  have hs : ∀ {u v : R11}, (m : R11) ∣ u - v → (m : R11) ∣ sh u - sh v := by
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
theorem Nm_sub_dvd (m : ℤ) {x y : R11} (h : (m : R11) ∣ x - y) : m ∣ Nm x - Nm y := by
  have h1 := prodConj_sub_dvd m h
  rw [prodConj_eq_Nm, prodConj_eq_Nm, ← Int.cast_sub, intCast_dvd_iff] at h1
  have h2 := h1.1
  rw [intCast_x0] at h2
  exact (dvd_neg).mp h2

/-- The product of the nine conjugates, taken in two steps along the chain of subfields:
`y = x · sh³x · sh⁶x` (fixed by `sh³`), and `y · sh y · sh²y`. -/
theorem prodConj_eq_tower (x : R11) :
    prodConj x =''')
Y = f"x * {S(3)} * {S(6)}"
A(wrap(f"      {Y} * sh{NB}({Y}) * sh{NB}(sh{NB}({Y})) := by", 8))
A(r'''  simp only [prodConj, map_mul]; ring

/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with four
multiplications (and two shifts by three, then two shifts) instead of eight. -/
theorem Nm_eq_nmf (x : R11) : Nm x = nmf x := by
  unfold nmf
  simp only [← sh_eq_shf]
  rw [Nm, prodConj_eq_tower]

/-! ### The norm vanishes only at zero

As for eight components, the descent goes through the prime above 19: the number `μ = 2 − t₁`
of norm 19, whose ninth power is 19 times a unit. Modulo `μ` every basis number is 2, so a
number is congruent to twice the sum of its components, and `μ` divides it exactly when 19
divides that sum. (For six components the descent used the prime 2: an even norm forces even
components. That would be available here as well, because 2 stays prime in these numbers:
`2` has order 18 modulo 19. This is classical, recalled and neither proved nor used in this
file; the argument through `μ` is the one that works for every prime.) -/

/-- `μ = 2 − t₁`: a number of norm 19. -/
def μ : R11 := ⟨-3, -2, -2, -2, -2, -2, -2, -2, -2⟩

theorem μ_eq : μ = 2 - t1 := by decide

theorem Nm_μ : Nm μ = 19 := by decide +kernel
''')
mu = (-3,) + (-2,) * 8
assert R.sub(R.int(2), R.tk(1)) == mu and R.norm(mu) == 19
ok, kap = R.divides(R.int(19), R.pow(mu, 9))
assert ok and kap == (-4862, -884, -2108, -2558, -3536, -2516, -2567, -2720, -2559)
kapi = R.inverse(kap)
assert kapi == (-52587125, -204649554, -732289709, -1824092349, -439708152, -1360398795,
                -1627861265, -1050687765, -1927828296)
assert R.mul(kap, kapi) == R.ONE
A("/-- The unit `μ⁹/19`. -/")
A("def κ : R11 := ⟨" + ", ".join(map(str, kap)) + "⟩")
A("")
A("/-- The inverse of `κ`. -/")
A("def κi : R11 :=")
A(wrap("  ⟨" + ", ".join(map(str, kapi)) + "⟩", 4))
A(r'''
theorem κ_mul_κi : κ * κi = 1 := by decide +kernel

/-- **19 is the ninth power of `μ`, up to a unit** (19 is totally ramified). -/
theorem μ_pow_nine : μ ^ 9 = 19 * κ := by decide +kernel

theorem nineteen_eq : (19 : R11) = μ ^ 9 * κi := by
  rw [μ_pow_nine, mul_assoc, κ_mul_κi, mul_one]

theorem prime_nineteen : Prime (19 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The sum of the nine components. -/''')
A(f"def sumc (x : R11) : ℤ := {SM}")
A(r'''
theorem sumc_zero : sumc 0 = 0 := by decide

/-- The sum of the components of a product: twice the product of the sums, up to a multiple
of 19. -/
theorem sumc_mul (x y : R11) :
    sumc (x * y) = 2 * sumc x * sumc y -''')
DOT = " + ".join(f"x.x{i}{NB}*{NB}y.x{i}" for i in I)
A(wrap(f"      19 * ({DOT}) := by", 8))
A(wrap(f"  simp only [sumc, {names('mul')}]", 4))
A("  ring")
A("")
A("theorem sumc_sh (x : R11) : sumc (sh x) = sumc x := by")
A(wrap(f"  simp only [sumc, {names('sh')}]", 4))
A("  ring")
A(r'''
/-- Modulo 19, the sum of the components of a product is twice the product of the sums. -/
theorem sumc_mul_modEq (x y : R11) : sumc (x * y) ≡ 2 * sumc x * sumc y [ZMOD 19] := by
  rw [Int.modEq_iff_dvd, sumc_mul]''')
A(wrap(f"  exact ⟨{DOT}, by{NB}ring⟩", 4))
A(r'''
/-- One step of the product of the conjugates: multiplying by a number with the same sum of
components as `x`. -/
theorem sumc_mul_modEq_step {a x y : R11} {m : ℤ} (h : sumc a ≡ m [ZMOD 19])
    (hy : sumc y = sumc x) : sumc (a * y) ≡ 2 * m * sumc x [ZMOD 19] := by
  have h1 := sumc_mul_modEq a y
  rw [hy] at h1
  exact h1.trans ((h.mul_left 2).mul_right _)

/-- Modulo 19, the sum of the components of the product of the nine conjugates of `x` is
`2⁸` times the ninth power of the sum of the components of `x`. -/
theorem sumc_prodConj (x : R11) : sumc (prodConj x) ≡ 2 ^ 8 * sumc x ^ 9 [ZMOD 19] := by
  have s : ∀ y : R11, sumc y = sumc x → sumc (sh y) = sumc x := fun y h => (sumc_sh y).trans h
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
A("  have e : 2 ^ 8 * sumc x ^ 9 =")
A(wrap(f"      {e} := by", 8))
A("    ring")
A("  rw [prodConj, e]")
A("  exact c")
A("")
A("/-! Every basis number is congruent to 2 modulo `μ`. The nine quotients `(e_i − 2)/μ` "
  "were")
A("computed outside Lean (`experiments/path_x_real.py`); each identity is checked here. -/")
A("")
W = [(1, 1, 1, 1, 1, 1, 1, 1, 1), (1, 2, 2, 2, 2, 2, 2, 2, 2), (1, 2, 4, 4, 3, 4, 4, 4, 4),
     (1, 2, 4, 8, 3, 6, 7, 5, 8), (1, 2, 3, 3, 3, 3, 3, 3, 3), (1, 2, 4, 6, 3, 6, 6, 5, 6),
     (1, 2, 4, 7, 3, 6, 7, 5, 7), (1, 2, 4, 5, 3, 5, 5, 5, 5), (1, 2, 4, 8, 3, 6, 7, 5, 9)]
for i in I:
    ok, w = R.divides(mu, R.sub(unit(i), R.int(2)))
    assert ok and w == W[i]
    A(f"theorem e{i}_sub_two : e{i} - 2 = μ * ⟨" + ", ".join(map(str, w)) + "⟩ := by decide")
A(r'''
/-- **Modulo `μ` every number is twice the sum of its components** (every basis number is
congruent to 2, because `t_k − 2` is `t₁ − 2` times a number). -/
theorem μ_dvd_sub (x : R11) : μ ∣ x - ((2 * sumc x : ℤ) : R11) := by
  have e : x - ((2 * sumc x : ℤ) : R11) =''')
A(wrap("      " + " + ".join(f"(x.x{i}{NB}:{NB}R11){NB}*{NB}(e{i}{NB}-{NB}2)" for i in I)
       + " := by", 8))
A(f"    simp only [sumc, {ES}]; r11")
A("  rw [e]")
for i in I:
    A(f"  have d{i} : μ ∣ (x.x{i} : R11) * (e{i} - 2) := (Dvd.intro _ e{i}_sub_two.symm)"
      ".mul_left _")
nest = "d0"
for i in range(1, n):
    nest = f"(dvd_add{NB if i == 1 else ' '}{nest}{NB}d{i})"
A(wrap("  exact " + nest[1:-1], 4))
A(r'''
/-- `μ` divides a whole number exactly when 19 does. -/
theorem μ_dvd_intCast (m : ℤ) : μ ∣ (m : R11) ↔ (19 : ℤ) ∣ m := by
  constructor
  · intro h
    have h1 := Nm_dvd h
    rw [Nm_μ, Nm_intCast] at h1
    exact prime_nineteen.dvd_of_dvd_pow h1
  · rintro ⟨k, rfl⟩
    refine ⟨μ ^ 8 * κi * (k : R11), ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, nineteen_eq]
    ring

/-- **`μ` divides a number exactly when 19 divides the sum of its components.** -/
theorem μ_dvd_iff (x : R11) : μ ∣ x ↔ (19 : ℤ) ∣ sumc x := by
  rw [dvd_iff_dvd_of_dvd_sub (μ_dvd_sub x), μ_dvd_intCast]
  omega

/-- A number of norm zero is divisible by `μ`. -/
theorem μ_dvd_of_Nm_eq_zero {x : R11} (h : Nm x = 0) : μ ∣ x := by
  rw [μ_dvd_iff]
  have h0 : prodConj x = 0 := by rw [prodConj_eq_Nm, h, Int.cast_zero]
  have h1 := sumc_prodConj x
  rw [h0, sumc_zero, Int.modEq_iff_dvd, sub_zero] at h1
  have h2 : (19 : ℤ) ∣ sumc x ^ 9 := by
    generalize sumc x ^ 9 = t at h1
    omega
  exact prime_nineteen.dvd_of_dvd_pow h2

/-- A number of norm zero is divisible by every power of `μ`, with a quotient of norm zero. -/
theorem exists_μ_pow_mul (k : ℕ) : ∀ x : R11, Nm x = 0 → ∃ y : R11, x = μ ^ k * y ∧ Nm y = 0 := by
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

/-- Descent: a number of norm zero is 19 times a number of norm zero (it is divisible by `μ⁹`,
which is 19 times a unit), and the trace form of the quotient is smaller by the factor `19²`. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : R11, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨y, hx, hy⟩ := exists_μ_pow_mul 9 x hN
    have hx' : x = ((19 : ℤ) : R11) * (κ * y) := by
      rw [hx, μ_pow_nine, Int.cast_ofNat, mul_assoc]
    have hN' : Nm (κ * y) = 0 := by rw [Nm_mul, hy, mul_zero]
    have hT' : T x = 19 ^ 2 * T (κ * y) := by rw [hx', T_intCast_mul]
    have h0 := T_nonneg (κ * y)
    have hz : κ * y = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      omega
    rw [hx', hz, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : R11) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : R11} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; units -/

instance : Nontrivial R11 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors R11 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain R11 := NoZeroDivisors.to_isDomain R11

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : R11) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : R11) * Nm ((u⁻¹ : R11ˣ) : R11) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The nine conjugations -/

/-- A product over nine indices, written out (Mathlib stops at eight). -/
theorem prod_univ_nine {M : Type*} [CommMonoid M] (f : Fin 9 → M) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

/-- A sum over nine indices, written out (Mathlib stops at eight). -/
theorem sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- The nine conjugations: the powers of the shift. -/
def conjs : Fin 9 → R11 →+* R11 :=''')


def comp(k):
    if k == 0:
        return f"RingHom.id{NB}R11"
    s = "sh"
    for _ in range(k - 1):
        s = f"sh.comp{NB}({s})" if "comp" in s else f"sh.comp{NB}{s}"
    return s


A(wrap("  ![" + ", ".join(comp(k) for k in I) + "]", 4))
A("")
WORD = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight"]
for k in I:
    A(f"@[simp] theorem conjs_{WORD[k]} (x : R11) : conjs {k} x = {S(k)} := rfl".replace(NB, " "))
CJ = ", ".join(f"conjs_{w}" for w in WORD)
A(r'''
/-- The nine conjugations, the norm and the trace form, in the form used by
`Fermat/Kummer/Conjugations.lean`. -/
def conj11 : Fermat.Kummer.Conjugations R11 9 where
  σ := conjs
  N := Nm
  norm_eq a := by''')
A(wrap(f"    rw [prod_univ_nine, {CJ}, ← prodConj_eq_Nm a, prodConj]", 6))
A("  tr_sq_nonneg x := ⟨T x, T_nonneg x, by")
A(wrap(f"    rw [sum_univ_nine, {CJ}, tr_sq]⟩", 6))
A(r'''
@[simp] theorem conj11_N (x : R11) : conj11.N x = Nm x := rfl
@[simp] theorem conj11_σ (i : Fin 9) : conj11.σ i = conjs i := rfl

/-! ### The inequality of the means -/

/-- **The inequality of the means**: `9⁹·Nm² ≤ T⁹`. Read with real numbers: the product of the
squares of the nine conjugates is at most the ninth power of their mean. Here: the nine
conjugates of `x²` are squares, so twice `(their sum)⁹ − 9⁹·(their product)` is a sum of squares
(`Fermat.Kummer.isSumSq_amgm_nine`); it is a whole number, and a whole number that is a sum of
squares is not negative. -/
theorem amgm (x : R11) : 9 ^ 9 * Nm x ^ 2 ≤ T x ^ 9 := by
  have h0 : IsSumSq (x * x) := .mul_self x''')
for i in range(1, n):
    A(f"  have h{i} := Fermat.Kummer.isSumSq_map sh h{i - 1}")
A("  have h := Fermat.Kummer.isSumSq_amgm_nine " + " ".join(f"h{i}" for i in I))
PRSQ = " * ".join(S(k, "x * x") for k in I)
A(wrap(f"  have hp : {PRSQ} =", 6))
A(r'''      ((Nm x ^ 2 : ℤ) : R11) := by
    have e := prodConj_eq_Nm (x * x)
    rw [Nm_mul] at e
    rw [pow_two]
    exact e
  have e : 2 * ((((T x : ℤ) : R11)) ^ 9 - 9 ^ 9 * ((Nm x ^ 2 : ℤ) : R11)) =
      ((2 * (T x ^ 9 - 9 ^ 9 * Nm x ^ 2) : ℤ) : R11) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [tr_sq, hp, e] at h
  have h9 := conj11.intCast_nonneg_of_isSumSq (by norm_num) h
  linarith

end Fermat.Nineteen.Nine

#print axioms Fermat.Nineteen.Nine.instCommRingR11
#print axioms Fermat.Nineteen.Nine.prodConj_eq_Nm
#print axioms Fermat.Nineteen.Nine.Nm_eq_nmf
#print axioms Fermat.Nineteen.Nine.Nm_eq_zero_iff
#print axioms Fermat.Nineteen.Nine.amgm''')

txt = "\n".join(L) + "\n"
assert NB not in txt
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "Fermat/Nineteen/Nine/Basic.lean")
with open(out, "w", encoding="utf8") as f:
    f.write(txt)
lines = txt.splitlines()
print(out, len(lines), "lines; longest", max(len(l) for l in lines))
for k, l in enumerate(lines, 1):
    if len(l) > 100:
        print("LONG", k, len(l), l[:60])
