import Fermat.Zeta5.Euclid
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.IntervalCases

/-!
# Consequences of division with remainder: common divisors, fifth powers, the number `λ`

Everything here follows from `Z5.div_rem` (`Fermat/Zeta5/Euclid.lean`) and explicit identities.
All of it is classical (Kummer, 1840s). The general statements about greatest common divisors are
taken from Mathlib's theory of Euclidean domains, applied to the instance built in `Euclid.lean`;
no ideal and no ring other than `Z5` and `ℤ` is used, in the statements or (by the audit,
`tools/Audit.lean`) in the proof terms: only the general algebra of divisibility.

## What is proved

* **Bézout** (`Z5.bezout`, `Z5.isCoprime_of_forall_dvd`): two numbers have a common divisor
  that is a combination of them; if every common divisor is a unit, some combination is `1`.
* **Coprime factors of a `k`-th power** (`Z5.exists_eq_unit_mul_pow`): if `αβ = γᵏ` and `α`, `β`
  are coprime, then `α = ε·δᵏ` with `ε` a unit. This is the lemma the descent needs.
* **The number `λ = 1 − ζ`**: `Nm λ = 5`; `λ⁴ = 5·(unit)` (`Z5.lam_pow_four`, `Z5.five_eq`);
  `λ ∣ α` exactly when `5` divides the sum `ev α` of the four components
  (`Z5.lam_dvd_iff`), so `λ` is prime (`Z5.prime_lam`) and **every number is congruent to an
  integer modulo `λ`** (`Z5.lam_dvd_sub_ev`).
* **Fifth powers modulo powers of `λ`**: `α⁵ − β⁵ = ∏ₖ (α − ζᵏβ)` (`Z5.pow_five_sub_pow_five`);
  if `α ≡ β (mod λ)` then `α⁵ ≡ β⁵ (mod λ⁵)` (`Z5.lam_pow_five_dvd`), and even modulo `λ⁶` when
  `λ ∤ β` (`Z5.lam_pow_six_dvd`). In particular **a fifth power is congruent to an integer modulo
  `λ⁵`** (`Z5.lam_pow_five_dvd_pow_sub_ev`).
* **The number 2 is prime** (`Z5.prime_two`): `2 ∣ α` exactly when `Nm α` is even
  (`Z5.two_dvd_iff_Nm`), by a look at the sixteen parity patterns of the components.
-/

namespace Fermat.Zeta5

namespace Z5

/-! ### Common divisors -/

noncomputable instance : GCDMonoid Z5 := EuclideanDomain.gcdMonoid Z5

/-- **Bézout.** Two numbers have a common divisor that is a combination of them. -/
theorem bezout (x y : Z5) : ∃ g u v : Z5, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y :=
  ⟨EuclideanDomain.gcd x y, EuclideanDomain.gcdA x y, EuclideanDomain.gcdB x y,
    EuclideanDomain.gcd_dvd_left x y, EuclideanDomain.gcd_dvd_right x y, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]; ring⟩

/-- If every common divisor of `x` and `y` is a unit, then `ux + vy = 1` for some `u`, `v`. -/
theorem isCoprime_of_forall_dvd {x y : Z5} (h : ∀ g : Z5, g ∣ x → g ∣ y → IsUnit g) :
    IsCoprime x y := by
  obtain ⟨g, u, v, hx, hy, hg⟩ := bezout x y
  obtain ⟨w, hw⟩ := (h g hx hy).exists_left_inv
  exact ⟨w * u, w * v, by rw [← hw, hg]; ring⟩

/-- A prime that does not divide `x` is coprime to `x`. -/
theorem isCoprime_of_prime_of_not_dvd {p x : Z5} (hp : Prime p) (h : ¬ p ∣ x) : IsCoprime p x := by
  apply isCoprime_of_forall_dvd
  rintro g ⟨t, ht⟩ hgx
  rcases hp.irreducible.isUnit_or_isUnit ht with hg | hunit
  · exact hg
  · exfalso
    obtain ⟨s, hs⟩ := hunit.exists_right_inv
    exact h (dvd_trans ⟨s, by rw [ht, mul_assoc, hs, mul_one]⟩ hgx)

/-- **Coprime factors of a `k`-th power are `k`-th powers up to units.** -/
theorem exists_eq_unit_mul_pow {x y z : Z5} {k : ℕ} (hxy : IsCoprime x y) (h : x * y = z ^ k) :
    ∃ u w : Z5, IsUnit u ∧ x = u * w ^ k := by
  have hu : IsUnit (gcd x y) := hxy.isUnit_of_dvd' (gcd_dvd_left x y) (gcd_dvd_right x y)
  obtain ⟨w, u, hw⟩ := exists_associated_pow_of_mul_eq_pow hu h
  exact ⟨u, w, u.isUnit, by rw [← hw]; ring⟩

/-! ### The value at `ζ = 1`, and the number `λ` -/

/-- The sum of the components: the value of `a + bζ + cζ² + dζ³` at `ζ = 1`. Modulo 5 it is
compatible with products. -/
def ev (x : Z5) : ℤ := x.a + x.b + x.c + x.d

theorem ev_add (x y : Z5) : ev (x + y) = ev x + ev y := by
  simp only [ev, add_a, add_b, add_c, add_d]; ring

theorem ev_sub (x y : Z5) : ev (x - y) = ev x - ev y := by
  simp only [ev, sub_a, sub_b, sub_c, sub_d]; ring

theorem ev_neg (x : Z5) : ev (-x) = -ev x := by
  simp only [ev, neg_a, neg_b, neg_c, neg_d]; ring

theorem ev_intCast (n : ℤ) : ev (n : Z5) = n := by
  simp only [ev, intCast_a, intCast_b, intCast_c, intCast_d]; ring

theorem ev_mul (x y : Z5) :
    ev (x * y) = ev x * ev y - 5 * (x.b * y.d + x.c * y.c + x.d * y.b) := by
  simp only [ev, mul_a, mul_b, mul_c, mul_d]; ring

theorem ev_conj (x : Z5) : ev (conj x) = ev x - 5 * x.b := by
  simp only [ev, conj_a, conj_b, conj_c, conj_d]; ring

theorem ev_one : ev 1 = 1 := by decide
theorem ev_ζ : ev ζ = 1 := by decide

theorem five_dvd_ev_mul_sub (x y : Z5) : (5 : ℤ) ∣ ev (x * y) - ev x * ev y :=
  ⟨-(x.b * y.d + x.c * y.c + x.d * y.b), by rw [ev_mul]; ring⟩

/-- **`λ ∣ α` exactly when 5 divides the sum of the components of `α`.** -/
theorem lam_dvd_iff {x : Z5} : lam ∣ x ↔ (5 : ℤ) ∣ ev x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.d, by simp only [ev, lam, mul_a, mul_b, mul_c, mul_d]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨x.a - k, x.a + x.b - 2 * k, x.a + x.b + x.c - 3 * k, k⟩, ?_⟩
    simp only [ev] at hk
    ext <;> simp only [lam, mul_a, mul_b, mul_c, mul_d] <;> linarith

/-- **`λ` is prime.** -/
theorem prime_lam : Prime lam := by
  refine ⟨by decide, fun h => ?_, fun x y h => ?_⟩
  · have := isUnit_iff.mp h
    rw [Nm_lam] at this
    omega
  · rw [lam_dvd_iff] at h ⊢
    rw [lam_dvd_iff]
    have h2 : (5 : ℤ) ∣ ev x * ev y := by
      have := dvd_sub h (five_dvd_ev_mul_sub x y)
      rwa [sub_sub_cancel] at this
    exact Fermat.Five.Plain.prime_five.dvd_or_dvd h2

/-- **Every number is congruent to an integer modulo `λ`**: to the sum of its components. -/
theorem lam_dvd_sub_ev (x : Z5) : lam ∣ x - (ev x : Z5) := by
  rw [lam_dvd_iff, ev_sub, ev_intCast, sub_self]
  exact dvd_zero _

theorem lam_dvd_intCast {n : ℤ} : lam ∣ (n : Z5) ↔ (5 : ℤ) ∣ n := by
  rw [lam_dvd_iff, ev_intCast]

theorem lam_dvd_conj {x : Z5} : lam ∣ conj x ↔ lam ∣ x := by
  rw [lam_dvd_iff, lam_dvd_iff, ev_conj]
  exact (dvd_sub_left (dvd_mul_right 5 x.b))

theorem not_lam_dvd_of_isUnit {x : Z5} (h : IsUnit x) : ¬ lam ∣ x := fun hd =>
  prime_lam.not_isUnit (isUnit_of_dvd_unit hd h)

/-- `λ⁴ = 5·(−ζ + ζ² − ζ³)`. -/
theorem lam_pow_four : lam ^ 4 = 5 * ⟨0, -1, 1, -1⟩ := by decide

/-- `5 = λ⁴·(−1 − ζ + ζ³)`. -/
theorem five_eq : (5 : Z5) = lam ^ 4 * ⟨-1, -1, 0, 1⟩ := by decide

theorem lam_pow_four_dvd_five : lam ^ 4 ∣ (5 : Z5) := ⟨_, five_eq⟩

theorem five_dvd_lam_pow_four : (5 : Z5) ∣ lam ^ 4 := ⟨_, lam_pow_four⟩

/-- `conj λ = −ζ⁴·λ`. -/
theorem conj_lam : conj lam = -ζ ^ 4 * lam := by decide

/-! ### Fifth powers modulo powers of `λ` -/

/-- `α⁵ − β⁵` is the product of the five numbers `α − ζᵏβ`. -/
theorem pow_five_sub_pow_five (x y : Z5) :
    x ^ 5 - y ^ 5 =
      (x - y) * (x - ζ * y) * (x - ζ ^ 2 * y) * (x - ζ ^ 3 * y) * (x - ζ ^ 4 * y) := by
  have h : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by decide
  linear_combination (y * x ^ 4 - y ^ 2 * (ζ ^ 3 + ζ) * x ^ 3 + y ^ 3 * (ζ ^ 5 + ζ ^ 3) * x ^ 2 -
    y ^ 4 * ζ ^ 6 * x - y ^ 5 * (-ζ ^ 6 + ζ ^ 5 - ζ + 1)) * h

/-- `1 − ζᵏ = λ·(1 + ζ + … + ζᵏ⁻¹)`, so `α − ζᵏβ = (α − β) + λ·(1 + … + ζᵏ⁻¹)·β`. -/
theorem sub_ζ_mul (x y : Z5) :
    x - ζ * y = (x - y) + lam * y ∧ x - ζ ^ 2 * y = (x - y) + lam * ((1 + ζ) * y) ∧
      x - ζ ^ 3 * y = (x - y) + lam * ((1 + ζ + ζ ^ 2) * y) ∧
      x - ζ ^ 4 * y = (x - y) + lam * ((1 + ζ + ζ ^ 2 + ζ ^ 3) * y) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ζ, lam] <;> z5

/-- If `α ≡ β (mod λ)` then `α⁵ ≡ β⁵ (mod λ⁵)`: each of the five factors is divisible by `λ`. -/
theorem lam_pow_five_dvd {x y : Z5} (h : lam ∣ x - y) : lam ^ 5 ∣ x ^ 5 - y ^ 5 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := sub_ζ_mul x y
  rw [pow_five_sub_pow_five, h1, h2, h3, h4, hm]
  exact ⟨m * (m + y) * (m + (1 + ζ) * y) * (m + (1 + ζ + ζ ^ 2) * y) *
    (m + (1 + ζ + ζ ^ 2 + ζ ^ 3) * y), by ring⟩

/-- **A fifth power is congruent to an integer modulo `λ⁵`.** -/
theorem lam_pow_five_dvd_pow_sub_ev (x : Z5) : lam ^ 5 ∣ x ^ 5 - ((ev x : ℤ) : Z5) ^ 5 :=
  lam_pow_five_dvd (lam_dvd_sub_ev x)

/-- If `α ≡ β (mod λ)` and `λ ∤ β`, then `α⁵ ≡ β⁵ (mod λ⁶)`: one of the five factors `α − ζᵏβ` is
divisible by `λ²`. -/
theorem lam_pow_six_dvd {x y : Z5} (hy : ¬ lam ∣ y) (h : lam ∣ x - y) :
    lam ^ 6 ∣ x ^ 5 - y ^ 5 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := sub_ζ_mul x y
  -- one of `m + c·y`, `c = 0, 1, 1 + ζ, …` (values `0, …, 4` at `ζ = 1`), is divisible by `λ`
  have key : lam ∣ m * (m + y) * (m + (1 + ζ) * y) * (m + (1 + ζ + ζ ^ 2) * y) *
      (m + (1 + ζ + ζ ^ 2 + ζ ^ 3) * y) := by
    rw [lam_dvd_iff] at hy
    have e1 : ev (m + y) = ev m + ev y := ev_add _ _
    have e2 : (5 : ℤ) ∣ ev (m + (1 + ζ) * y) - (ev m + 2 * ev y) := by
      have := five_dvd_ev_mul_sub (1 + ζ) y
      have e : ev (1 + ζ) = 2 := by decide
      rw [e] at this
      rw [ev_add, add_sub_add_left_eq_sub]
      exact this
    have e3 : (5 : ℤ) ∣ ev (m + (1 + ζ + ζ ^ 2) * y) - (ev m + 3 * ev y) := by
      have := five_dvd_ev_mul_sub (1 + ζ + ζ ^ 2) y
      have e : ev (1 + ζ + ζ ^ 2) = 3 := by decide
      rw [e] at this
      rw [ev_add, add_sub_add_left_eq_sub]
      exact this
    have e4 : (5 : ℤ) ∣ ev (m + (1 + ζ + ζ ^ 2 + ζ ^ 3) * y) - (ev m + 4 * ev y) := by
      have := five_dvd_ev_mul_sub (1 + ζ + ζ ^ 2 + ζ ^ 3) y
      have e : ev (1 + ζ + ζ ^ 2 + ζ ^ 3) = 4 := by decide
      rw [e] at this
      rw [ev_add, add_sub_add_left_eq_sub]
      exact this
    have hcase : (5 : ℤ) ∣ ev m ∨ (5 : ℤ) ∣ ev m + ev y ∨ (5 : ℤ) ∣ ev m + 2 * ev y ∨
        (5 : ℤ) ∣ ev m + 3 * ev y ∨ (5 : ℤ) ∣ ev m + 4 * ev y := by
      have a0 := Int.emod_add_mul_ediv (ev m) 5
      have a1 := Int.emod_nonneg (ev m) (by norm_num : (5 : ℤ) ≠ 0)
      have a2 := Int.emod_lt_of_pos (ev m) (by norm_num : (0 : ℤ) < 5)
      have b0 := Int.emod_add_mul_ediv (ev y) 5
      have b1 := Int.emod_nonneg (ev y) (by norm_num : (5 : ℤ) ≠ 0)
      have b2 := Int.emod_lt_of_pos (ev y) (by norm_num : (0 : ℤ) < 5)
      clear e1 e2 e3 e4
      generalize ev m % 5 = r at a0 a1 a2
      generalize ev y % 5 = s at b0 b1 b2
      interval_cases r <;> interval_cases s <;> omega
    rcases hcase with c | c | c | c | c
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (lam_dvd_iff.mpr c) _) _) _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (lam_dvd_iff.mpr (e1 ▸ c)) _) _) _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (lam_dvd_iff.mpr (by omega)) _) _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (lam_dvd_iff.mpr (by omega)) _) _
    · exact Dvd.dvd.mul_left (lam_dvd_iff.mpr (by omega)) _
  obtain ⟨t, ht⟩ := key
  rw [pow_five_sub_pow_five, h1, h2, h3, h4, hm]
  exact ⟨t, by linear_combination lam ^ 5 * ht⟩

/-! ### The number 2 is prime -/

/-- The norm modulo `n` depends only on the components modulo `n`. -/
theorem Nm_modEq {n a b c d a' b' c' d' : ℤ} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n])
    (hc : c ≡ c' [ZMOD n]) (hd : d ≡ d' [ZMOD n]) :
    Nm ⟨a, b, c, d⟩ ≡ Nm ⟨a', b', c', d'⟩ [ZMOD n] := by
  simp only [Nm, P, Q]
  gcongr

theorem two_dvd_iff {x : Z5} : (2 : Z5) ∣ x ↔ (2 : ℤ) ∣ x.a ∧ (2 : ℤ) ∣ x.b ∧ (2 : ℤ) ∣ x.c ∧
    (2 : ℤ) ∣ x.d :=
  intCast_dvd_iff (n := 2) (x := x)

/-- **`2 ∣ α` exactly when the norm of `α` is even.** -/
theorem two_dvd_iff_Nm {x : Z5} : (2 : Z5) ∣ x ↔ (2 : ℤ) ∣ Nm x := by
  constructor
  · intro h
    have := Nm_dvd h
    have e : Nm 2 = 16 := by decide
    rw [e] at this
    exact dvd_trans (by norm_num) this
  · intro h
    have key : ∀ e₁ e₂ e₃ e₄ : ℤ, (e₁ = 0 ∨ e₁ = 1) → (e₂ = 0 ∨ e₂ = 1) → (e₃ = 0 ∨ e₃ = 1) →
        (e₄ = 0 ∨ e₄ = 1) → Nm ⟨e₁, e₂, e₃, e₄⟩ % 2 = 0 →
        e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ e₄ = 0 := by
      rintro e₁ e₂ e₃ e₄ (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
    obtain ⟨a, b, c, d⟩ := x
    have hm : Nm ⟨a, b, c, d⟩ ≡ Nm ⟨a % 2, b % 2, c % 2, d % 2⟩ [ZMOD 2] :=
      Nm_modEq (Int.mod_modEq a 2).symm (Int.mod_modEq b 2).symm (Int.mod_modEq c 2).symm
        (Int.mod_modEq d 2).symm
    have h0 : Nm ⟨a % 2, b % 2, c % 2, d % 2⟩ % 2 = 0 := by
      rw [← hm]
      exact Int.emod_eq_zero_of_dvd h
    obtain ⟨h1, h2, h3, h4⟩ := key _ _ _ _ (Int.emod_two_eq_zero_or_one a)
      (Int.emod_two_eq_zero_or_one b) (Int.emod_two_eq_zero_or_one c)
      (Int.emod_two_eq_zero_or_one d) h0
    rw [two_dvd_iff]
    exact ⟨Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero h3,
      Int.dvd_of_emod_eq_zero h4⟩

/-- **The number 2 is prime.** -/
theorem prime_two : Prime (2 : Z5) := by
  refine ⟨by decide, fun h => ?_, fun x y h => ?_⟩
  · have := isUnit_iff.mp h
    have e : Nm 2 = 16 := by decide
    omega
  · rw [two_dvd_iff_Nm, Nm_mul] at h
    rw [two_dvd_iff_Nm, two_dvd_iff_Nm]
    exact Int.prime_two.dvd_or_dvd h

end Z5

end Fermat.Zeta5
