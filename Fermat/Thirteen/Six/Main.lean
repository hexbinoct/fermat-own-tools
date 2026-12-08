import Fermat.Thirteen.Six.Euclid
import Fermat.Thirteen.Six.Kummer
import Fermat.Kummer.RealDescent
import Fermat.Kummer.Conjugations

/-!
# Exponent 13, by the descent on sextuples of whole numbers

> **Theorem** (`caseII_thirteen_six`, `fermatLastTheoremThirteen_six`). Case II of Fermat's
> Last Theorem holds for the exponent 13, and so does the theorem itself.

The number system is the one of `Fermat/Thirteen/Six/Basic.lean`: sextuples of integers with an
explicit rule of multiplication (the real numbers built from a 13th root of unity). It is
built from whole numbers only: in this file and in the files on sextuples that it rests on
there are no real numbers, no number fields and no polynomials. The descent is the general
one of `Fermat/Kummer/RealDescent.lean` (`RealSetting.caseII`); this file proves what it asks
of a number system, as `Fermat/Seven/Triple/Main.lean` does for triples at 7:

* unique factorisation: division with remainder, `Fermat/Thirteen/Six/Euclid.lean`;
* the lemma on units: `Fermat/Thirteen/Six/Kummer.lean`;
* the prime above 13: `μ = 2 − t₁`, of norm 13, with `μ⁶ = 13·unit` (defined in `Kummer.lean`);
* the six numbers `cⱼ = 2 − tⱼ`, each `μ` times a unit, and so is each difference, and the
  factorisation `x¹³ + y¹³ = (x + y)·∏ⱼ ((x + y)² − cⱼ·xy)`, which is
  `(x + y)(A⁶ − 13A⁵B + 65A⁴B² − 156A³B³ + 182A²B⁴ − 91AB⁵ + 13B⁶)`, `A = (x + y)²`, `B = xy`;
* every number is a whole number modulo `μ`, and `μ` divides a whole number only if 13 does;
* the size `|Nm|` and the one inequality between sizes, from the six conjugations and the
  trace form (`conj6`, through `Fermat/Kummer/Conjugations.lean`).

Case I for 13 comes from Sophie Germain's method.

All of this is classical: it is Kummer's proof for the regular prime 13 run in the real
subfield of the 13th roots of unity. What was worked out for this project is the route that
stays inside whole numbers. The explicit units and quotients below were computed with
`experiments/path_w_log.py` and are checked here by the kernel.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Thirteen.Six

open Fermat.Kummer

/-- The numbers `cⱼ = 2 − tⱼ` (in the order of the basis). -/
def c : Fin 6 → R6 := ![2 - e0, 2 - e1, 2 - e2, 2 - e3, 2 - e4, 2 - e5]

theorem Nm_two : Nm (2 : R6) = 64 := by decide +kernel

/-- A number times a number of norm `±1` is associated to it. -/
theorem associated_of_mul {x y e : R6} (he : Nm e = 1 ∨ Nm e = -1) (h : x * e = y) :
    Associated x y := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_Nm e).mpr he
  exact ⟨u, h⟩

/-- `μ` is prime: its norm is the prime 13, so it is irreducible, and every ideal is
principal. -/
theorem mu_prime : Prime μ := by
  have h13 : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  refine Irreducible.prime (irreducible_iff.mpr ⟨?_, ?_⟩)
  · intro h
    have := (isUnit_iff_Nm μ).mp h
    rw [Nm_μ] at this
    omega
  · intro x y hxy
    have hN : (13 : ℤ) = Nm x * Nm y := by rw [← Nm_mul, ← hxy, Nm_μ]
    rcases h13.irreducible.isUnit_or_isUnit hN with h | h
    · exact Or.inl ((isUnit_iff_Nm x).mpr (Int.isUnit_iff.mp h))
    · exact Or.inr ((isUnit_iff_Nm y).mpr (Int.isUnit_iff.mp h))

/-- `μ⁶ = 13·(−132, −33, −66, −72, −88, −71)`, and the second factor has norm 1. -/
theorem mu_pow_six : Associated (μ ^ 6) (13 : R6) :=
  (associated_of_mul (e := κ) (Or.inl (by decide +kernel)) μ_pow_six.symm).symm

/-- The quotients `cⱼ / μ`. -/
def cq : Fin 6 → R6 :=
  ![⟨-1, -1, -1, -1, -1, -1⟩, ⟨-1, -2, -2, -2, -2, -2⟩, ⟨-1, -2, -4, -4, -3, -4⟩, ⟨-1, -2, -4, -5, -3, -5⟩, ⟨-1, -2, -3, -3, -3, -3⟩, ⟨-1, -2, -4, -5, -3, -6⟩]

theorem cq_spec : ∀ j, (Nm (cq j) = 1 ∨ Nm (cq j) = -1) ∧ μ * cq j = c j := by decide +kernel

theorem c_assoc : ∀ j, Associated μ (c j) :=
  fun j => associated_of_mul (cq_spec j).1 (cq_spec j).2

/-- The quotients `(cᵢ − cⱼ) / μ`. -/
def dq : Fin 6 → Fin 6 → R6 :=
  ![![0, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 3, 3, 2, 3⟩, ⟨0, 1, 3, 4, 2, 4⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 1, 3, 4, 2, 5⟩],
    ![⟨0, -1, -1, -1, -1, -1⟩, 0, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 3, 1, 3⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 2, 3, 1, 4⟩],
    ![⟨0, -1, -3, -3, -2, -3⟩, ⟨0, 0, -2, -2, -1, -2⟩, 0, ⟨0, 0, 0, 1, 0, 1⟩, ⟨0, 0, -1, -1, 0, -1⟩, ⟨0, 0, 0, 1, 0, 2⟩],
    ![⟨0, -1, -3, -4, -2, -4⟩, ⟨0, 0, -2, -3, -1, -3⟩, ⟨0, 0, 0, -1, 0, -1⟩, 0, ⟨0, 0, -1, -2, 0, -2⟩, ⟨0, 0, 0, 0, 0, 1⟩],
    ![⟨0, -1, -2, -2, -2, -2⟩, ⟨0, 0, -1, -1, -1, -1⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 2, 0, 2⟩, 0, ⟨0, 0, 1, 2, 0, 3⟩],
    ![⟨0, -1, -3, -4, -2, -5⟩, ⟨0, 0, -2, -3, -1, -4⟩, ⟨0, 0, 0, -1, 0, -2⟩, ⟨0, 0, 0, 0, 0, -1⟩, ⟨0, 0, -1, -2, 0, -3⟩, 0]]

theorem dq_spec : ∀ i j, i ≠ j →
    (Nm (dq i j) = 1 ∨ Nm (dq i j) = -1) ∧ μ * dq i j = c i - c j := by decide +kernel

theorem c_sub : ∀ i j, i ≠ j → Associated μ (c i - c j) :=
  fun i j hij => associated_of_mul (dq_spec i j hij).1 (dq_spec i j hij).2

/-! ### The factorisation of `x¹³ + y¹³` -/

theorem c_sym1 :
    c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = (13 : R6) := by
  decide +kernel

theorem c_sym2 :
    c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 0 * c 4 + c 0 * c 5 + c 1 * c 2 + c 1 * c 3 + c 1 * c
    4 + c 1 * c 5 + c 2 * c 3 + c 2 * c 4 + c 2 * c 5 + c 3 * c 4 + c 3 * c 5 + c 4 * c 5 = (65 : R6) := by
  decide +kernel

theorem c_sym3 :
    c 0 * c 1 * c 2 + c 0 * c 1 * c 3 + c 0 * c 1 * c 4 + c 0 * c 1 * c 5 + c 0 * c 2 * c 3 + c
    0 * c 2 * c 4 + c 0 * c 2 * c 5 + c 0 * c 3 * c 4 + c 0 * c 3 * c 5 + c 0 * c 4 * c 5 + c 1
    * c 2 * c 3 + c 1 * c 2 * c 4 + c 1 * c 2 * c 5 + c 1 * c 3 * c 4 + c 1 * c 3 * c 5 + c 1 *
    c 4 * c 5 + c 2 * c 3 * c 4 + c 2 * c 3 * c 5 + c 2 * c 4 * c 5 + c 3 * c 4 * c 5 = (156 : R6) := by
  decide +kernel

theorem c_sym4 :
    c 0 * c 1 * c 2 * c 3 + c 0 * c 1 * c 2 * c 4 + c 0 * c 1 * c 2 * c 5 + c 0 * c 1 * c 3 * c
    4 + c 0 * c 1 * c 3 * c 5 + c 0 * c 1 * c 4 * c 5 + c 0 * c 2 * c 3 * c 4 + c 0 * c 2 * c 3
    * c 5 + c 0 * c 2 * c 4 * c 5 + c 0 * c 3 * c 4 * c 5 + c 1 * c 2 * c 3 * c 4 + c 1 * c 2 *
    c 3 * c 5 + c 1 * c 2 * c 4 * c 5 + c 1 * c 3 * c 4 * c 5 + c 2 * c 3 * c 4 * c 5 = (182 : R6) := by
  decide +kernel

theorem c_sym5 :
    c 0 * c 1 * c 2 * c 3 * c 4 + c 0 * c 1 * c 2 * c 3 * c 5 + c 0 * c 1 * c 2 * c 4 * c 5 + c
    0 * c 1 * c 3 * c 4 * c 5 + c 0 * c 2 * c 3 * c 4 * c 5 + c 1 * c 2 * c 3 * c 4 * c 5 = (91 : R6) := by
  decide +kernel

theorem c_sym6 :
    c 0 * c 1 * c 2 * c 3 * c 4 * c 5 = (13 : R6) := by
  decide +kernel

/-- The factorisation in any commutative ring, for six numbers with the symmetric functions
13, 65, 156, 182, 91, 13. -/
theorem factor_generic {R : Type*} [CommRing R] (x y a0 a1 a2 a3 a4 a5 : R)
    (h1 :
      a0 + a1 + a2 + a3 + a4 + a5 = 13)
    (h2 :
      a0 * a1 + a0 * a2 + a0 * a3 + a0 * a4 + a0 * a5 + a1 * a2 + a1 * a3 + a1 * a4 + a1 * a5 +
      a2 * a3 + a2 * a4 + a2 * a5 + a3 * a4 + a3 * a5 + a4 * a5 = 65)
    (h3 :
      a0 * a1 * a2 + a0 * a1 * a3 + a0 * a1 * a4 + a0 * a1 * a5 + a0 * a2 * a3 + a0 * a2 * a4 +
      a0 * a2 * a5 + a0 * a3 * a4 + a0 * a3 * a5 + a0 * a4 * a5 + a1 * a2 * a3 + a1 * a2 * a4 +
      a1 * a2 * a5 + a1 * a3 * a4 + a1 * a3 * a5 + a1 * a4 * a5 + a2 * a3 * a4 + a2 * a3 * a5 +
      a2 * a4 * a5 + a3 * a4 * a5 = 156)
    (h4 :
      a0 * a1 * a2 * a3 + a0 * a1 * a2 * a4 + a0 * a1 * a2 * a5 + a0 * a1 * a3 * a4 + a0 * a1 *
      a3 * a5 + a0 * a1 * a4 * a5 + a0 * a2 * a3 * a4 + a0 * a2 * a3 * a5 + a0 * a2 * a4 * a5 +
      a0 * a3 * a4 * a5 + a1 * a2 * a3 * a4 + a1 * a2 * a3 * a5 + a1 * a2 * a4 * a5 + a1 * a3 *
      a4 * a5 + a2 * a3 * a4 * a5 = 182)
    (h5 :
      a0 * a1 * a2 * a3 * a4 + a0 * a1 * a2 * a3 * a5 + a0 * a1 * a2 * a4 * a5 + a0 * a1 * a3 *
      a4 * a5 + a0 * a2 * a3 * a4 * a5 + a1 * a2 * a3 * a4 * a5 = 91)
    (h6 :
      a0 * a1 * a2 * a3 * a4 * a5 = 13) :
    x ^ 13 + y ^ 13 = (x + y) * (((x + y) ^ 2 - a0 * (x * y)) * ((x + y) ^ 2 - a1 * (x * y)) *
      ((x + y) ^ 2 - a2 * (x * y)) * ((x + y) ^ 2 - a3 * (x * y)) *
      ((x + y) ^ 2 - a4 * (x * y)) * ((x + y) ^ 2 - a5 * (x * y))) := by
  linear_combination (x + y) * ((x + y) ^ 2) ^ 5 * (x * y) * h1
    - (x + y) * ((x + y) ^ 2) ^ 4 * (x * y) ^ 2 * h2
    + (x + y) * ((x + y) ^ 2) ^ 3 * (x * y) ^ 3 * h3
    - (x + y) * ((x + y) ^ 2) ^ 2 * (x * y) ^ 4 * h4
    + (x + y) * (x + y) ^ 2 * (x * y) ^ 5 * h5
    - (x + y) * (x * y) ^ 6 * h6

/-- `x¹³ + y¹³ = (x + y)·∏ⱼ ((x + y)² − cⱼ·xy)`. -/
theorem factor (x y : R6) :
    x ^ 13 + y ^ 13 = (x + y) * ∏ j, ((x + y) ^ 2 - c j * (x * y)) := by
  rw [Fin.prod_univ_six]
  have h := factor_generic x y (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  linear_combination h

/-! ### Whole numbers modulo `μ` -/

/-- Every number is a whole number modulo `μ`: `t_k ≡ 2`, so `x ≡ 2·(x0 + … + x5)`. -/
theorem int_mod (x : R6) : ∃ k : ℤ, μ ∣ x - k := by
  refine ⟨2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5),
    ⟨x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5,
     x.x0 + 2 * x.x1 + 2 * x.x2 + 2 * x.x3 + 2 * x.x4 + 2 * x.x5,
     x.x0 + 2 * x.x1 + 4 * x.x2 + 4 * x.x3 + 3 * x.x4 + 4 * x.x5,
     x.x0 + 2 * x.x1 + 4 * x.x2 + 5 * x.x3 + 3 * x.x4 + 5 * x.x5,
     x.x0 + 2 * x.x1 + 3 * x.x2 + 3 * x.x3 + 3 * x.x4 + 3 * x.x5,
     x.x0 + 2 * x.x1 + 4 * x.x2 + 5 * x.x3 + 3 * x.x4 + 6 * x.x5⟩, ?_⟩
  unfold μ
  r6_ext <;> ring

/-- `μ` divides a whole number only if 13 does: take norms. -/
theorem int_dvd (k : ℤ) (h : μ ∣ (k : R6)) : (13 : ℤ) ∣ k := by
  have h13 : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h1 := Nm_dvd h
  rw [Nm_μ, Nm_intCast] at h1
  exact h13.dvd_of_dvd_pow h1

/-! ### The descent -/

/-- The sextuples satisfy what the real descent asks, with `p = 13`, six components, the prime
`μ = 2 − t₁` and the size `|Nm|`. -/
theorem realSetting : RealSetting 13 6 μ c (fun x => (Nm x).natAbs) where
  prime := by norm_num
  hn := by norm_num
  two_le := by norm_num
  mu_prime := mu_prime
  assoc := by
    rw [Nat.cast_ofNat]
    exact mu_pow_six
  c_assoc := c_assoc
  c_sub := c_sub
  factor := factor
  int_mod := int_mod
  int_dvd k h := by
    rw [Nat.cast_ofNat]
    exact int_dvd k h
  kummer u h := by
    rw [Nat.cast_ofNat] at h
    exact kummer u h
  N_mul a b := by
    simp only [Nm_mul, Int.natAbs_mul]
  N_ne_zero a ha := Int.natAbs_ne_zero.mpr (Nm_ne_zero ha)
  N_add x y := by
    have h := conj6.natAbs_N_add_pow_le (by norm_num) (by decide : Odd 13) x y
    simpa only [conj6_N] using h
  N_two := by
    simp only [Nm_two, Nm_μ]
    norm_num

/-- **Case II for the exponent 13**, by the descent on sextuples of whole numbers. -/
theorem caseII_thirteen_six : CaseII 13 := realSetting.caseII

/-- **Fermat's Last Theorem for the exponent 13**, from numbers built from whole numbers:
Case I by Sophie Germain's method, Case II by the descent on sextuples. -/
theorem fermatLastTheoremThirteen_six : FermatLastTheoremFor 13 :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII_thirteen_six

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.caseII_thirteen_six
#print axioms Fermat.Thirteen.Six.fermatLastTheoremThirteen_six
