import Fermat.Zeta11.KnownUnits
import Fermat.Kummer.Cumulants
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The lemma on units for the ten-component numbers, for units of the known form

Numbers `a₀ + a₁ζ + … + a₉ζ⁹` with `1 + ζ + … + ζ¹⁰ = 0` (the ring `Z11`). The known units are
`±1`, `ζ` and `η₂, η₃, η₄, η₅` (`Fermat/Zeta11/KnownUnits.lean`).

**What is proved** (`kummer_of_form`). A unit `±ζᵏ·η₂ᵃ·η₃ᵇ·η₄ᶜ·η₅ᵈ` that is congruent to a whole
number modulo 11 is the 11th power of a unit; in fact 11 divides each of `k, a, b, c, d`
(`exponents_dvd`). That every unit has this form is not proved here and not used here.

How it is proved.

* *Moments.* For `x = Σ aᵢζⁱ` put `m_k(x) = Σ iᵏ·aᵢ`, a whole number (`mom`). For `k ≤ 8` the
  moments of a product follow the rule of Leibniz modulo 11:
  `m_k(xy) = Σ_j C(k,j)·m_j(x)·m_{k−j}(y) − 11·W_k(x, y)` with `W_k` written out (`mom_mul_0` …
  `mom_mul_8`); each is an identity between polynomials in the twenty components, checked by
  expanding. The reason behind it: multiplying the two rows of ten puts `xᵢ·yⱼ` at `ζ^(i+j)`;
  what falls at `ζ¹¹ … ζ¹⁸` comes back to `ζ⁰ … ζ⁷`, what falls at `ζ¹⁰` is spread as `−1` over
  all ten places, and `0ᵏ + 1ᵏ + … + 10ᵏ` is divisible by 11 for `k ≤ 9`.
* *Additive quantities.* Modulo 11 the zeroth moment of a unit is not zero, so one can divide by
  it: `μ_k(u) = m_k(u)/m_0(u)` in the field of whole numbers modulo 11 (`mu`). The first, second,
  fourth, sixth and eighth cumulants of these (`Fermat/Kummer/Cumulants.lean`) are additive:
  `cum (u·v) = cum u + cum v` (`cum_mul`, `Cum`). They vanish on a unit congruent to a whole
  number modulo 11 (`cum_eq_zero_of_congr`).
* *The five known units.* The cumulants of `ζ, η₂, η₃, η₄, η₅` are computed (`cum_zetaU` …
  `cum_eta5`); they form a 5 × 5 matrix modulo 11 (`Rmat`) of determinant 5, with the inverse
  written out (`Smat`, `Rmat_mul_Smat`).
* *Conclusion.* For `u = ±ζᵏ·η₂ᵃ·η₃ᵇ·η₄ᶜ·η₅ᵈ`, `cum u` is the row `(k, a, b, c, d)` times the
  matrix (`cum_form`). If it is zero, the row is zero modulo 11, and
  `u = (±ζ^(k/11)·η₂^(a/11)·η₃^(b/11)·η₄^(c/11)·η₅^(d/11))¹¹`.

What is classical. The additive quantities are Kummer's logarithmic derivatives (1847–1850) in
another dress; the matrix is invertible because 11 divides none of the Bernoulli numbers
`B₂, B₄, B₆, B₈`, that is, because 11 is a regular prime. None of this is a tool Fermat had.
The whole numbers modulo 11 are used as a field (Mathlib's `ZMod 11`); nothing else is borrowed.

The identities `mom_mul_0 … mom_mul_8`, the rows and the inverse matrix were produced by
`experiments/path_r_moments.py`; Lean checks all of them.
-/

open Finset Fermat.Kummer

namespace Fermat.Zeta11

namespace Z11

/-! ### Moments -/

/-- The `k`-th moment `Σ iᵏ·aᵢ` of a number (with `0⁰ = 1`): a whole number. -/
def mom (k : ℕ) (x : Z11) : ℤ :=
  0 ^ k * x.a0 + 1 ^ k * x.a1 + 2 ^ k * x.a2 + 3 ^ k * x.a3 + 4 ^ k * x.a4 + 5 ^ k * x.a5
    + 6 ^ k * x.a6 + 7 ^ k * x.a7 + 8 ^ k * x.a8 + 9 ^ k * x.a9

/-! ### The rule of Leibniz, order by order

Multiplying two rows of ten puts `xᵢ·yⱼ` at `ζ^(i+j)`. The sums `ov10 … ov18` collect what falls
beyond `ζ⁹`; the product obeys the rule of Leibniz up to 11 times a combination of them. The
definitions and the nine identities are printed by `experiments/path_r_moments.py --lean`. -/

/-- The products `xᵢ·yⱼ` with `i + j = 10`. -/
def ov10 (x y : Z11) : ℤ :=
  x.a1 * y.a9 + x.a2 * y.a8 + x.a3 * y.a7 + x.a4 * y.a6 + x.a5 * y.a5 + x.a6 * y.a4 + x.a7 * y.a3
    + x.a8 * y.a2 + x.a9 * y.a1

/-- The products `xᵢ·yⱼ` with `i + j = 11`. -/
def ov11 (x y : Z11) : ℤ :=
  x.a2 * y.a9 + x.a3 * y.a8 + x.a4 * y.a7 + x.a5 * y.a6 + x.a6 * y.a5 + x.a7 * y.a4 + x.a8 * y.a3
    + x.a9 * y.a2

/-- The products `xᵢ·yⱼ` with `i + j = 12`. -/
def ov12 (x y : Z11) : ℤ :=
  x.a3 * y.a9 + x.a4 * y.a8 + x.a5 * y.a7 + x.a6 * y.a6 + x.a7 * y.a5 + x.a8 * y.a4 + x.a9 * y.a3

/-- The products `xᵢ·yⱼ` with `i + j = 13`. -/
def ov13 (x y : Z11) : ℤ :=
  x.a4 * y.a9 + x.a5 * y.a8 + x.a6 * y.a7 + x.a7 * y.a6 + x.a8 * y.a5 + x.a9 * y.a4

/-- The products `xᵢ·yⱼ` with `i + j = 14`. -/
def ov14 (x y : Z11) : ℤ :=
  x.a5 * y.a9 + x.a6 * y.a8 + x.a7 * y.a7 + x.a8 * y.a6 + x.a9 * y.a5

/-- The products `xᵢ·yⱼ` with `i + j = 15`. -/
def ov15 (x y : Z11) : ℤ :=
  x.a6 * y.a9 + x.a7 * y.a8 + x.a8 * y.a7 + x.a9 * y.a6

/-- The products `xᵢ·yⱼ` with `i + j = 16`. -/
def ov16 (x y : Z11) : ℤ :=
  x.a7 * y.a9 + x.a8 * y.a8 + x.a9 * y.a7

/-- The products `xᵢ·yⱼ` with `i + j = 17`. -/
def ov17 (x y : Z11) : ℤ :=
  x.a8 * y.a9 + x.a9 * y.a8

/-- The products `xᵢ·yⱼ` with `i + j = 18`. -/
def ov18 (x y : Z11) : ℤ :=
  x.a9 * y.a9

/-- Prove one instance of the rule of Leibniz: unfold everything and compare coefficients. -/
local macro "leibniz" : tactic =>
  `(tactic| (simp only [mom, ov10, ov11, ov12, ov13, ov14, ov15, ov16, ov17, ov18, mul_a0, mul_a1,
      mul_a2, mul_a3, mul_a4, mul_a5, mul_a6, mul_a7, mul_a8, mul_a9]; ring))

theorem mom_mul_0 (x y : Z11) :
    mom 0 (x * y) = mom 0 x * mom 0 y - 11 * ov10 x y := by
  leibniz

theorem mom_mul_1 (x y : Z11) :
    mom 1 (x * y) = mom 0 x * mom 1 y + mom 1 x * mom 0 y - 11 * (5 * ov10 x y + ov11 x y + ov12 x y
      + ov13 x y + ov14 x y + ov15 x y + ov16 x y + ov17 x y + ov18 x y) := by
  leibniz

theorem mom_mul_2 (x y : Z11) :
    mom 2 (x * y) = mom 0 x * mom 2 y + 2 * mom 1 x * mom 1 y + mom 2 x * mom 0 y
      - 11 * (35 * ov10 x y + 11 * ov11 x y + 13 * ov12 x y + 15 * ov13 x y + 17 * ov14 x y
      + 19 * ov15 x y + 21 * ov16 x y + 23 * ov17 x y + 25 * ov18 x y) := by
  leibniz

theorem mom_mul_3 (x y : Z11) :
    mom 3 (x * y) = mom 0 x * mom 3 y + 3 * mom 1 x * mom 2 y + 3 * mom 2 x * mom 1 y
      + mom 3 x * mom 0 y - 11 * (275 * ov10 x y + 121 * ov11 x y + 157 * ov12 x y + 199 * ov13 x y
      + 247 * ov14 x y + 301 * ov15 x y + 361 * ov16 x y + 427 * ov17 x y + 499 * ov18 x y) := by
  leibniz

theorem mom_mul_4 (x y : Z11) :
    mom 4 (x * y) = mom 0 x * mom 4 y + 4 * mom 1 x * mom 3 y + 6 * mom 2 x * mom 2 y
      + 4 * mom 3 x * mom 1 y + mom 4 x * mom 0 y - 11 * (2303 * ov10 x y + 1331 * ov11 x y
      + 1885 * ov12 x y + 2595 * ov13 x y + 3485 * ov14 x y + 4579 * ov15 x y + 5901 * ov16 x y
      + 7475 * ov17 x y + 9325 * ov18 x y) := by
  leibniz

theorem mom_mul_5 (x y : Z11) :
    mom 5 (x * y) = mom 0 x * mom 5 y + 5 * mom 1 x * mom 4 y + 10 * mom 2 x * mom 3 y
      + 10 * mom 3 x * mom 2 y + 5 * mom 4 x * mom 1 y + mom 5 x * mom 0 y - 11 * (20075 * ov10 x y
      + 14641 * ov11 x y + 22621 * ov12 x y + 33751 * ov13 x y + 48871 * ov14 x y + 68941 * ov15 x y
      + 95041 * ov16 x y + 128371 * ov17 x y + 170251 * ov18 x y) := by
  leibniz

theorem mom_mul_6 (x y : Z11) :
    mom 6 (x * y) = mom 0 x * mom 6 y + 6 * mom 1 x * mom 5 y + 15 * mom 2 x * mom 4 y
      + 20 * mom 3 x * mom 3 y + 15 * mom 4 x * mom 2 y + 6 * mom 5 x * mom 1 y + mom 6 x * mom 0 y
      - 11 * (179855 * ov10 x y + 161051 * ov11 x y + 271453 * ov12 x y + 438795 * ov13 x y
      + 684437 * ov14 x y + 1035139 * ov15 x y + 1523781 * ov16 x y + 2190083 * ov17 x y
      + 3081325 * ov18 x y) := by
  leibniz

theorem mom_mul_7 (x y : Z11) :
    mom 7 (x * y) = mom 0 x * mom 7 y + 7 * mom 1 x * mom 6 y + 21 * mom 2 x * mom 5 y
      + 35 * mom 3 x * mom 4 y + 35 * mom 4 x * mom 3 y + 21 * mom 5 x * mom 2 y
      + 7 * mom 6 x * mom 1 y + mom 7 x * mom 0 y - 11 * (1643675 * ov10 x y + 1771561 * ov11 x y
      + 3257437 * ov12 x y + 5704399 * ov13 x y + 9582847 * ov14 x y + 15531181 * ov15 x y
      + 24396121 * ov16 x y + 37278067 * ov17 x y + 55581499 * ov18 x y) := by
  leibniz

theorem mom_mul_8 (x y : Z11) :
    mom 8 (x * y) = mom 0 x * mom 8 y + 8 * mom 1 x * mom 7 y + 28 * mom 2 x * mom 6 y
      + 56 * mom 3 x * mom 5 y + 70 * mom 4 x * mom 4 y + 56 * mom 5 x * mom 3 y
      + 28 * mom 6 x * mom 2 y + 8 * mom 7 x * mom 1 y + mom 8 x * mom 0 y
      - 11 * (15248303 * ov10 x y + 19487171 * ov11 x y + 39089245 * ov12 x y + 74157315 * ov13 x y
      + 134162045 * ov14 x y + 232984099 * ov15 x y + 390416061 * ov16 x y + 634007075 * ov17 x y
      + 1001290525 * ov18 x y) := by
  leibniz

/-! ### Moments modulo 11 -/

instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem eleven_eq_zero : (11 : ZMod 11) = 0 := by decide

/-- Finish one case of the rule of Leibniz modulo 11: write out the sum and drop the multiple
of 11. -/
local macro "drop_eleven" : tactic =>
  `(tactic| (simp only [sum_range_succ, sum_range_zero, Nat.choose]; push_cast
             rw [eleven_eq_zero]; ring))

/-- **The rule of Leibniz for moments**, modulo 11. -/
theorem mom_mul (k : ℕ) (hk : k ≤ 8) (x y : Z11) :
    ((mom k (x * y) : ℤ) : ZMod 11) =
      ∑ j ∈ range (k + 1),
        (k.choose j : ZMod 11) * (mom j x : ZMod 11) * (mom (k - j) y : ZMod 11) := by
  interval_cases k
  · rw [mom_mul_0]; drop_eleven
  · rw [mom_mul_1]; drop_eleven
  · rw [mom_mul_2]; drop_eleven
  · rw [mom_mul_3]; drop_eleven
  · rw [mom_mul_4]; drop_eleven
  · rw [mom_mul_5]; drop_eleven
  · rw [mom_mul_6]; drop_eleven
  · rw [mom_mul_7]; drop_eleven
  · rw [mom_mul_8]; drop_eleven

/-- The zeroth moment is multiplicative modulo 11. -/
theorem mom_zero_mul (x y : Z11) :
    ((mom 0 (x * y) : ℤ) : ZMod 11) = (mom 0 x : ZMod 11) * (mom 0 y : ZMod 11) := by
  rw [mom_mul_0]
  push_cast
  rw [eleven_eq_zero]
  ring

theorem mom_zero_one : mom 0 (1 : Z11) = 1 := by decide

/-- The moments of a whole number: only the zeroth is not zero. -/
theorem mom_intCast (k : ℕ) (hk : k ≠ 0) (n : ℤ) : mom k (n : Z11) = 0 := by
  simp only [mom, intCast_a0, intCast_a1, intCast_a2, intCast_a3, intCast_a4, intCast_a5,
    intCast_a6, intCast_a7, intCast_a8, intCast_a9, zero_pow hk]
  ring

/-- Numbers congruent modulo 11 have the same moments modulo 11. -/
theorem mom_congr (k : ℕ) {x y : Z11} (h : (11 : Z11) ∣ x - y) :
    ((mom k x : ℤ) : ZMod 11) = ((mom k y : ℤ) : ZMod 11) := by
  have h' : ((11 : ℤ) : Z11) ∣ x - y := by exact_mod_cast h
  obtain ⟨⟨b0, e0⟩, ⟨b1, e1⟩, ⟨b2, e2⟩, ⟨b3, e3⟩, ⟨b4, e4⟩, ⟨b5, e5⟩, ⟨b6, e6⟩, ⟨b7, e7⟩, ⟨b8, e8⟩,
    ⟨b9, e9⟩⟩ := intCast_dvd_iff.mp h'
  simp only [sub_a0, sub_a1, sub_a2, sub_a3, sub_a4, sub_a5, sub_a6, sub_a7, sub_a8, sub_a9]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have e : mom k x = mom k y + 11 * (0 ^ k * b0 + 1 ^ k * b1 + 2 ^ k * b2 + 3 ^ k * b3 + 4 ^ k * b4
      + 5 ^ k * b5 + 6 ^ k * b6 + 7 ^ k * b7 + 8 ^ k * b8 + 9 ^ k * b9) := by
    simp only [mom]
    linear_combination 0 ^ k * e0 + 1 ^ k * e1 + 2 ^ k * e2 + 3 ^ k * e3 + 4 ^ k * e4 + 5 ^ k * e5
      + 6 ^ k * e6 + 7 ^ k * e7 + 8 ^ k * e8 + 9 ^ k * e9
  rw [e, Int.cast_add, Int.cast_mul, Int.cast_ofNat, eleven_eq_zero, zero_mul, add_zero]

/-- The zeroth moment of a unit is not divisible by 11. -/
theorem mom_zero_ne (u : Z11ˣ) : ((mom 0 (u : Z11) : ℤ) : ZMod 11) ≠ 0 := by
  intro h
  have := mom_zero_mul (u : Z11) ((u⁻¹ : Z11ˣ) : Z11)
  rw [Units.mul_inv, mom_zero_one, h, zero_mul, Int.cast_one] at this
  exact one_ne_zero this

/-! ### The additive quantities -/

/-- Normalised moments of a unit: `m_k(u) / m_0(u)` modulo 11. -/
def mu (u : Z11ˣ) (k : ℕ) : ZMod 11 :=
  (mom k (u : Z11) : ZMod 11) / (mom 0 (u : Z11) : ZMod 11)

theorem mu_zero (u : Z11ˣ) : mu u 0 = 1 := div_self (mom_zero_ne u)

/-- The rule of Leibniz for the normalised moments of a product of two units. -/
theorem mu_mul (u v : Z11ˣ) (k : ℕ) (hk : k ≤ 8) :
    mu (u * v) k = ∑ j ∈ range (k + 1), (k.choose j : ZMod 11) * mu u j * mu v (k - j) := by
  have hu := mom_zero_ne u
  have hv := mom_zero_ne v
  simp only [mu, Units.val_mul]
  rw [mom_mul k hk, mom_zero_mul, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  field_simp

/-- The normalised moments of a unit congruent to a whole number modulo 11 vanish from the first
on. -/
theorem mu_eq_zero_of_congr (u : Z11ˣ) (h : ∃ n : ℤ, (11 : Z11) ∣ (u : Z11) - n) (k : ℕ)
    (hk : k ≠ 0) : mu u k = 0 := by
  obtain ⟨n, hn⟩ := h
  rw [mu, mom_congr k hn, mom_intCast k hk, Int.cast_zero, zero_div]

/-- The normalised moments, when the inverse of the zeroth moment modulo 11 is given. -/
theorem mu_eq_of_inv (u : Z11ˣ) (c : ZMod 11) (hc : c * (mom 0 (u : Z11) : ZMod 11) = 1) (k : ℕ) :
    mu u k = (mom k (u : Z11) : ZMod 11) * c := by
  rw [mu, div_eq_mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_left hc

/-- The five cumulants of a unit: Kummer's logarithmic derivatives of orders 1, 2, 4, 6, 8. -/
def cum (u : Z11ˣ) : Fin 5 → ZMod 11 :=
  ![kap1 (mu u), kap2 (mu u), kap4 (mu u), kap6 (mu u), kap8 (mu u)]

/-- **The cumulants are additive**: `cum (u·v) = cum u + cum v`. -/
theorem cum_mul (u v : Z11ˣ) : cum (u * v) = cum u + cum v := by
  obtain ⟨h1, h2, h4, h6, h8⟩ := kap_add (mu_zero u) (mu_zero v) (fun k hk => mu_mul u v k hk)
  ext i
  fin_cases i <;> simp [cum, h1, h2, h4, h6, h8]

/-- The five cumulants as an additive map on the group of units. -/
def Cum : Additive Z11ˣ →+ (Fin 5 → ZMod 11) :=
  AddMonoidHom.mk' (fun u => cum u.toMul) fun _ _ => cum_mul _ _

theorem Cum_ofMul (u : Z11ˣ) : Cum (Additive.ofMul u) = cum u := rfl

theorem cum_one : cum 1 = 0 := Cum.map_zero

theorem cum_zpow (u : Z11ˣ) (n : ℤ) : cum (u ^ n) = n • cum u := by
  rw [← Cum_ofMul, ofMul_zpow, map_zsmul, Cum_ofMul]

/-- The cumulants vanish on a unit congruent to a whole number modulo 11. -/
theorem cum_eq_zero_of_congr (u : Z11ˣ) (h : ∃ n : ℤ, (11 : Z11) ∣ (u : Z11) - n) : cum u = 0 := by
  have hμ : ∀ k, k ≠ 0 → mu u k = 0 := mu_eq_zero_of_congr u h
  ext i
  fin_cases i <;> simp [cum, kap1, kap2, kap4, kap6, kap8, hμ]

theorem cum_neg_one : cum (-1) = 0 :=
  cum_eq_zero_of_congr _ ⟨-1, by simp⟩

/-- The cumulants of a unit from its normalised moments up to the eighth. -/
theorem cum_eq_of_mu {u : Z11ˣ} {ν : ℕ → ZMod 11} (h : ∀ k, k ≤ 8 → mu u k = ν k) :
    cum u = ![kap1 ν, kap2 ν, kap4 ν, kap6 ν, kap8 ν] := by
  simp only [cum, kap1, kap2, kap4, kap6, kap8, h _ (by norm_num : (1 : ℕ) ≤ 8),
    h _ (by norm_num : (2 : ℕ) ≤ 8), h _ (by norm_num : (3 : ℕ) ≤ 8),
    h _ (by norm_num : (4 : ℕ) ≤ 8), h _ (by norm_num : (5 : ℕ) ≤ 8),
    h _ (by norm_num : (6 : ℕ) ≤ 8), h _ (by norm_num : (7 : ℕ) ≤ 8),
    h _ (by norm_num : (8 : ℕ) ≤ 8)]

/-! ### The five known units -/

theorem cum_zetaU : cum zetaU = ![1, 0, 0, 0, 0] := by
  rw [cum_eq_of_mu fun k _ => mu_eq_of_inv zetaU 1 (by decide +kernel) k]
  decide +kernel

theorem cum_eta2 : cum eta2 = ![0, 1, 9, 5, 3] := by
  rw [cum_eq_of_mu fun k _ => mu_eq_of_inv eta2 6 (by decide +kernel) k]
  decide +kernel

theorem cum_eta3 : cum eta3 = ![0, 10, 4, 4, 6] := by
  rw [cum_eq_of_mu fun k _ => mu_eq_of_inv eta3 4 (by decide +kernel) k]
  decide +kernel

theorem cum_eta4 : cum eta4 = ![0, 5, 10, 6, 1] := by
  rw [cum_eq_of_mu fun k _ => mu_eq_of_inv eta4 3 (by decide +kernel) k]
  decide +kernel

theorem cum_eta5 : cum eta5 = ![0, 8, 7, 8, 10] := by
  rw [cum_eq_of_mu fun k _ => mu_eq_of_inv eta5 9 (by decide +kernel) k]
  decide +kernel

/-- The cumulants of `ζ, η₂, η₃, η₄, η₅`, row by row. Its determinant is 5 modulo 11. -/
def Rmat : Matrix (Fin 5) (Fin 5) (ZMod 11) :=
  !![1, 0, 0, 0, 0; 0, 1, 9, 5, 3; 0, 10, 4, 4, 6; 0, 5, 10, 6, 1; 0, 8, 7, 8, 10]

/-- The inverse of `Rmat` modulo 11. -/
def Smat : Matrix (Fin 5) (Fin 5) (ZMod 11) :=
  !![1, 0, 0, 0, 0; 0, 4, 3, 1, 9; 0, 3, 1, 5, 9; 0, 6, 7, 8, 2; 0, 2, 10, 8, 7]

theorem Rmat_mul_Smat : Rmat * Smat = 1 := by decide +kernel

theorem Smat_mul_Rmat : Smat * Rmat = 1 := by decide +kernel

/-- A row that the matrix of cumulants sends to zero is zero. -/
theorem eq_zero_of_vecMul_Rmat {v : Fin 5 → ZMod 11} (h : Matrix.vecMul v Rmat = 0) : v = 0 := by
  have h' := congrArg (fun w => Matrix.vecMul w Smat) h
  simpa only [Matrix.vecMul_vecMul, Rmat_mul_Smat, Matrix.vecMul_one, Matrix.zero_vecMul] using h'

/-! ### Units of the known form -/

/-- The cumulants of `±ζᵏ·η₂ᵃ·η₃ᵇ·η₄ᶜ·η₅ᵈ`: the row `(k, a, b, c, d)` times the matrix. -/
theorem cum_form (s : Z11ˣ) (hs : s = 1 ∨ s = -1) (k a b c d : ℤ) :
    cum (s * zetaU ^ k * eta2 ^ a * eta3 ^ b * eta4 ^ c * eta5 ^ d) =
      Matrix.vecMul ![(k : ZMod 11), (a : ZMod 11), (b : ZMod 11), (c : ZMod 11), (d : ZMod 11)]
        Rmat := by
  have hs0 : cum s = 0 := by
    rcases hs with rfl | rfl
    · exact cum_one
    · exact cum_neg_one
  rw [cum_mul, cum_mul, cum_mul, cum_mul, cum_mul, cum_zpow, cum_zpow, cum_zpow, cum_zpow,
    cum_zpow, hs0, cum_zetaU, cum_eta2, cum_eta3, cum_eta4, cum_eta5]
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, Rmat, zsmul_eq_mul]

/-- If `±ζᵏ·η₂ᵃ·η₃ᵇ·η₄ᶜ·η₅ᵈ` is congruent to a whole number modulo 11, then 11 divides each of
the exponents. -/
theorem exponents_dvd (s : Z11ˣ) (hs : s = 1 ∨ s = -1) (k a b c d : ℤ)
    (h : ∃ n : ℤ, (11 : Z11) ∣
      ((s * zetaU ^ k * eta2 ^ a * eta3 ^ b * eta4 ^ c * eta5 ^ d : Z11ˣ) : Z11) - n) :
    (11 : ℤ) ∣ k ∧ (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b ∧ (11 : ℤ) ∣ c ∧ (11 : ℤ) ∣ d := by
  have h0 := cum_eq_zero_of_congr _ h
  rw [cum_form s hs] at h0
  have hv := eq_zero_of_vecMul_Rmat h0
  have key : ∀ (i : Fin 5) (m : ℤ),
      (![(k : ZMod 11), (a : ZMod 11), (b : ZMod 11), (c : ZMod 11), (d : ZMod 11)] i = m) →
        (11 : ℤ) ∣ m := fun i m hm => by
    have : ((m : ℤ) : ZMod 11) = 0 := by rw [← hm, hv]; rfl
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m 11).mp this
  exact ⟨key 0 k rfl, key 1 a rfl, key 2 b rfl, key 3 c rfl, key 4 d rfl⟩

theorem zpow_eleven_mul (g : Z11ˣ) (m : ℤ) : g ^ (11 * m) = (g ^ m) ^ 11 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

/-- **The lemma on units, for units of the known form.** A unit `±ζᵏ·η₂ᵃ·η₃ᵇ·η₄ᶜ·η₅ᵈ` that is
congruent to a whole number modulo 11 is the 11th power of a unit. -/
theorem kummer_of_form (s : Z11ˣ) (hs : s = 1 ∨ s = -1) (k a b c d : ℤ) (u : Z11ˣ)
    (hu : u = s * zetaU ^ k * eta2 ^ a * eta3 ^ b * eta4 ^ c * eta5 ^ d)
    (h : ∃ n : ℤ, (11 : Z11) ∣ (u : Z11) - n) : ∃ v : Z11ˣ, u = v ^ 11 := by
  subst hu
  obtain ⟨⟨k', rfl⟩, ⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩ := exponents_dvd s hs k a b c d h
  have hs11 : s ^ 11 = s := by
    rcases hs with rfl | rfl
    · exact one_pow 11
    · exact Odd.neg_one_pow (by decide)
  refine ⟨s * zetaU ^ k' * eta2 ^ a' * eta3 ^ b' * eta4 ^ c' * eta5 ^ d', ?_⟩
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hs11, zpow_eleven_mul, zpow_eleven_mul,
    zpow_eleven_mul, zpow_eleven_mul, zpow_eleven_mul]

end Z11

end Fermat.Zeta11

#print axioms Fermat.Zeta11.Z11.kummer_of_form
