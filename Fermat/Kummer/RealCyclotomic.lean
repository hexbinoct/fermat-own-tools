import Fermat.Kummer.RealDescent

/-!
# The real descent, for the numbers built from `ζ + ζ⁻¹`

`Fermat/Kummer/RealDescent.lean` runs a descent for Case II that stays inside a number system
`R` satisfying the list `RealSetting`. This file checks that list for the real numbers built from
a `p`-th root of unity `ζ`: `R = 𝓞 K⁺`, the whole numbers of the maximal real subfield of the
`p`-th cyclotomic field `K`.

* General facts on `𝓞 K⁺ ⊆ 𝓞 K` for a CM field `K` (`realIncl_injective`,
  `mem_range_realIncl_iff`, `realIncl_dvd_iff`, `realIncl_associated_iff`), and the relative norm
  `realNorm x`, the real number `x · conj x`.
* `μ = (1 − ζ)(1 − ζ⁻¹)` (`realMu`) is a prime of `𝓞 K⁺` (`realMu_prime`); a real number is
  divisible by `1 − ζ` only if it is divisible by `μ` (`realMu_dvd_of_lam_dvd`).
* `x + y` is not larger than `x^p + y^p` allows, for a totally real field
  (`natAbs_norm_add_pow_le`), from the real inequality `|a + b|^p ≤ 2^(p−1)·|a^p + b^p|`.
* `realSetting_of_cyclotomic`: the list `RealSetting`, given the lemma on units for `𝓞 K`.
* `caseII_of_real`: Case II for `p ≥ 5`, given unique factorisation for `𝓞 K⁺` only, and the
  lemma on units.

All of this is classical (the arithmetic of the real cyclotomic field). The proofs are written
from scratch on top of Mathlib's `NumberField.IsCMField`.
-/

open NumberField Finset

namespace Fermat.Kummer

set_option linter.unusedSectionVars false

/-! ### The real inequality -/

/-- For real `a`, `b` and odd `p`: `|a + b|^p ≤ 2^(p−1)·|a^p + b^p|`. -/
theorem abs_add_pow_le_real {p : ℕ} (hp : Odd p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ (p - 1) * |a ^ p + b ^ p| := by
  have key : ∀ a b : ℝ, 0 ≤ a + b → b ≤ a → (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
    intro a b hab hba
    have ha : 0 ≤ a := by linarith
    rcases le_total 0 b with hb | hb
    · exact add_pow_le ha hb p
    · have h1 : (a + b) ^ p + (-b) ^ p ≤ a ^ p := by
        have := pow_add_pow_le hab (neg_nonneg.mpr hb) hp.pos.ne'
        simpa using this
      rw [hp.neg_pow] at h1
      have h2 : 0 ≤ a ^ p + b ^ p := by linarith [pow_nonneg hab p]
      have h3 : (1 : ℝ) ≤ 2 ^ (p - 1) := one_le_pow₀ (by norm_num)
      nlinarith
  have key2 : ∀ a b : ℝ, 0 ≤ a + b → |a + b| ^ p ≤ 2 ^ (p - 1) * |a ^ p + b ^ p| := by
    intro a b hab
    rw [abs_of_nonneg hab]
    rcases le_total b a with h | h
    · exact (key a b hab h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    · have := key b a (by linarith) h
      rw [add_comm a b, add_comm (a ^ p)]
      exact this.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rcases le_total 0 (a + b) with h | h
  · exact key2 a b h
  · have := key2 (-a) (-b) (by linarith)
    rwa [hp.neg_pow, hp.neg_pow, ← neg_add, ← neg_add, abs_neg, abs_neg] at this

/-! ### Totally real fields: the size of `x + y` against that of `x^p + y^p` -/

section TotallyReal

variable {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]

/-- In a totally real field the absolute value of the norm is the product of the absolute values
at the real places. -/
theorem natAbs_norm_eq_prod (a : 𝓞 F) :
    ((Algebra.norm ℤ a).natAbs : ℝ) = ∏ w : InfinitePlace F, w (a : F) := by
  have h := InfinitePlace.prod_eq_abs_norm (a : F)
  simp only [IsTotallyReal.mult_eq, pow_one] at h
  rw [h, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp

theorem place_add_pow_le {p : ℕ} (hp : Odd p) (w : InfinitePlace F) (x y : F) :
    w (x + y) ^ p ≤ w 2 ^ (p - 1) * w (x ^ p + y ^ p) := by
  have hw : w.IsReal := IsTotallyReal.isReal w
  simp only [← InfinitePlace.norm_embedding_of_isReal hw, map_add, map_pow, map_ofNat,
    Real.norm_eq_abs]
  simpa using abs_add_pow_le_real hp _ _

/-- The one inequality of the real descent, for the whole numbers of a totally real field. -/
theorem natAbs_norm_add_pow_le {p : ℕ} (hp : Odd p) (x y : 𝓞 F) :
    (Algebra.norm ℤ (x + y)).natAbs ^ p ≤
      (Algebra.norm ℤ (2 : 𝓞 F)).natAbs ^ (p - 1) * (Algebra.norm ℤ (x ^ p + y ^ p)).natAbs := by
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [natAbs_norm_eq_prod, natAbs_norm_eq_prod, natAbs_norm_eq_prod, ← Finset.prod_pow,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) (fun w _ => ?_)
  have h := place_add_pow_le hp w (x : F) (y : F)
  have e1 : ((x + y : 𝓞 F) : F) = (x : F) + y := map_add _ _ _
  have e2 : ((x ^ p + y ^ p : 𝓞 F) : F) = (x : F) ^ p + (y : F) ^ p := by simp
  have e3 : ((2 : 𝓞 F) : F) = 2 := map_ofNat _ 2
  rw [e1, e2, e3]
  exact h

end TotallyReal

/-! ### A CM field and its real subfield -/

section CM

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation "K⁺" => maximalRealSubfield K
local notation "ι" => algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
local notation "σ" => IsCMField.ringOfIntegersComplexConj K

/-- The real whole numbers sit inside the whole numbers of `K`. -/
theorem realIncl_injective : Function.Injective ι :=
  RingOfIntegers.algebraMap.injective K⁺ K

/-- A whole number of `K` is real exactly when complex conjugation fixes it. -/
theorem mem_range_realIncl_iff (x : 𝓞 K) : x ∈ Set.range ι ↔ σ x = x :=
  (IsCMField.ringOfIntegersComplexConj_eq_self_iff K x).symm

theorem conj_realIncl (a : 𝓞 K⁺) : σ (ι a) = ι a := AlgEquiv.commutes _ _

theorem conj_conj (x : 𝓞 K) : σ (σ x) = x :=
  RingOfIntegers.ext (IsCMField.complexConj_apply_apply K x)

/-- Divisibility between real numbers does not depend on whether the quotient is sought among
the real numbers or among all of `𝓞 K`. -/
theorem realIncl_dvd_iff {a b : 𝓞 K⁺} : ι a ∣ ι b ↔ a ∣ b := by
  refine ⟨fun h => ?_, fun h => map_dvd _ h⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, zero_dvd_iff, map_eq_zero_iff _ realIncl_injective] at h
    rw [h]
  obtain ⟨q, hq⟩ := h
  have hfix : σ q = q := by
    have := congrArg σ hq
    rw [map_mul, conj_realIncl, conj_realIncl, hq] at this
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ realIncl_injective).mpr ha) this).symm
  obtain ⟨q', rfl⟩ := (mem_range_realIncl_iff q).mpr hfix
  exact ⟨q', realIncl_injective (by rw [hq, map_mul])⟩

/-- Two real numbers that differ by a unit of `𝓞 K` differ by a real unit. -/
theorem realIncl_associated_iff {a b : 𝓞 K⁺} : Associated (ι a) (ι b) ↔ Associated a b :=
  ⟨fun h => associated_of_dvd_dvd (realIncl_dvd_iff.mp h.dvd) (realIncl_dvd_iff.mp h.symm.dvd),
    fun h => h.map _⟩

theorem exists_realIncl_eq_mul_conj (x : 𝓞 K) : ∃ a : 𝓞 K⁺, ι a = x * σ x :=
  (mem_range_realIncl_iff _).mpr (by rw [map_mul, conj_conj, mul_comm])

/-- The relative norm: the real number `x · conj x`. -/
noncomputable def realNorm (x : 𝓞 K) : 𝓞 K⁺ := (exists_realIncl_eq_mul_conj x).choose

theorem realIncl_realNorm (x : 𝓞 K) : ι (realNorm x) = x * σ x :=
  (exists_realIncl_eq_mul_conj x).choose_spec

/-- A root of unity times its conjugate is `1`. -/
theorem conj_mul_self_of_pow_eq_one {z : 𝓞 K} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) :
    σ z * z = 1 := by
  apply RingOfIntegers.ext
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  have h1 : (φ (z : K)) ^ m = 1 := by
    rw [← map_pow, ← map_pow, hz]; simp
  have h2 := Complex.norm_eq_one_of_pow_eq_one h1 hm
  change φ ((σ z : K) * (z : K)) = φ 1
  rw [IsCMField.coe_ringOfIntegersComplexConj, map_mul,
    IsCMField.complexEmbedding_complexConj, Complex.conj_mul', h2]
  simp

end CM

/-! ### Two general facts used below -/

/-- `xⁿ + yⁿ` as the product of the factors `x + ζᵏ·y`, `k < n`. -/
theorem pow_add_pow_eq_prod_range {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {z : R}
    (hodd : Odd n) (hz : IsPrimitiveRoot z n) (x y : R) :
    x ^ n + y ^ n = ∏ k ∈ range n, (x + z ^ k * y) := by
  classical
  rw [pow_add_pow_eq_prod hodd hz x y]
  have himg : (range n).image (z ^ ·) = Polynomial.nthRootsFinset n (1 : R) := by
    apply Finset.eq_of_subset_of_card_le
    · intro η hη
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hη
      rw [Polynomial.mem_nthRootsFinset hodd.pos]
      show (z ^ k) ^ n = 1
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    · rw [hz.card_nthRootsFinset, Finset.card_image_of_injOn hz.injOn_pow, card_range]
  rw [← himg, Finset.prod_image hz.injOn_pow]

/-- A product over `0, …, 2n`, with `k` and `2n + 1 − k` paired. -/
theorem prod_range_pair {M : Type*} [CommMonoid M] (f : ℕ → M) {p n : ℕ} (hn : p = 2 * n + 1) :
    ∏ k ∈ range p, f k = f 0 * ∏ j ∈ range n, (f (j + 1) * f (p - (j + 1))) := by
  subst hn
  rw [Finset.prod_range_succ', mul_comm, two_mul, Finset.prod_range_add, Finset.prod_mul_distrib]
  congr 2
  rw [← Finset.prod_range_reflect (fun x => f (n + x + 1)) n]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

section Norm

variable {F : Type*} [Field F] [NumberField F]

theorem natAbs_norm_natCast (m : ℕ) :
    (Algebra.norm ℤ (m : 𝓞 F)).natAbs = m ^ Module.finrank ℚ F := by
  have : (m : 𝓞 F) = algebraMap ℤ (𝓞 F) m := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

theorem natAbs_norm_eq_of_associated {a b : 𝓞 F} (h : Associated a b) :
    (Algebra.norm ℤ a).natAbs = (Algebra.norm ℤ b).natAbs := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ)),
    mul_one]

end Norm

/-! ### The real numbers built from a `p`-th root of unity -/

section Cyclotomic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

local notation "K⁺" => maximalRealSubfield K
local notation "ι" => algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
local notation "σ" => IsCMField.ringOfIntegersComplexConj K

/-- Every whole number of `K` is a rational whole number modulo `ζ − 1`. -/
theorem int_mod_lam (x : 𝓞 K) : ∃ k : ℤ, hζ.toInteger - 1 ∣ x - k := by
  obtain ⟨f, hf⟩ := hζ.integralPowerBasis.exists_eq_aeval' x
  rw [hζ.integralPowerBasis_gen] at hf
  refine ⟨f.eval 1, ?_⟩
  have := Polynomial.sub_dvd_eval_sub hζ.toInteger 1 (f.map (algebraMap ℤ (𝓞 K)))
  rwa [Polynomial.eval_map_algebraMap, ← hf, Polynomial.eval_map,
    Polynomial.eval₂_at_one, eq_intCast] at this

/-- `conj ζ · ζ = 1`. -/
theorem conj_zeta_mul : σ hζ.toInteger * hζ.toInteger = 1 :=
  conj_mul_self_of_pow_eq_one hp.out.ne_zero hζ.toInteger_isPrimitiveRoot.pow_eq_one

/-- `conj ζ = ζ^(p−1)`. -/
theorem conj_zeta : σ hζ.toInteger = hζ.toInteger ^ (p - 1) := by
  have hz := hζ.toInteger_isPrimitiveRoot
  have h1 : hζ.toInteger ^ (p - 1) * hζ.toInteger = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, hz.pow_eq_one]
  exact mul_right_cancel₀ (hz.ne_zero hp.out.ne_zero) ((conj_zeta_mul hζ).trans h1.symm)

theorem conj_zeta_pow_mul (k : ℕ) : σ (hζ.toInteger ^ k) * hζ.toInteger ^ k = 1 := by
  rw [map_pow, ← mul_pow, conj_zeta_mul, one_pow]

theorem zeta_pow_sub {k : ℕ} (hk : k ≤ p) :
    hζ.toInteger ^ (p - k) = σ (hζ.toInteger ^ k) := by
  have hz := hζ.toInteger_isPrimitiveRoot
  have h1 : hζ.toInteger ^ (p - k) * hζ.toInteger ^ k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, hz.pow_eq_one]
  exact mul_right_cancel₀ (pow_ne_zero k (hz.ne_zero hp.out.ne_zero))
    (h1.trans (conj_zeta_pow_mul hζ k).symm)

theorem associated_lam_pow_sub_one {k : ℕ} (hk : ¬p ∣ k) :
    Associated (hζ.toInteger - 1) (hζ.toInteger ^ k - 1) :=
  hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hk).symm

theorem associated_lam_conj_pow_sub_one {k : ℕ} (hk : ¬p ∣ k) :
    Associated (hζ.toInteger - 1) (σ (hζ.toInteger ^ k) - 1) := by
  rw [map_pow, conj_zeta, ← pow_mul]
  refine associated_lam_pow_sub_one hζ fun h => ?_
  rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) h
    have := hp.out.one_lt
    omega
  · exact hk h

/-- The real number `(ζᵏ − 1)(ζ⁻ᵏ − 1) = 2 − ζᵏ − ζ⁻ᵏ`. -/
noncomputable def realC (k : ℕ) : 𝓞 K⁺ := realNorm (hζ.toInteger ^ k - 1)

/-- The real prime above `p`: `μ = (ζ − 1)(ζ⁻¹ − 1) = 2 − ζ − ζ⁻¹`. -/
noncomputable def realMu : 𝓞 K⁺ := realNorm (hζ.toInteger - 1)

theorem realC_one : realC hζ 1 = realMu hζ := by rw [realC, realMu, pow_one]

theorem realIncl_realC (k : ℕ) :
    ι (realC hζ k) = (hζ.toInteger ^ k - 1) * (σ (hζ.toInteger ^ k) - 1) := by
  rw [realC, realIncl_realNorm, map_sub, map_one]

theorem realIncl_realC' {k : ℕ} (hk : k ≤ p) :
    ι (realC hζ k) = 2 - hζ.toInteger ^ k - hζ.toInteger ^ (p - k) := by
  rw [realIncl_realC, zeta_pow_sub hζ hk]
  linear_combination conj_zeta_pow_mul hζ k

theorem realIncl_realMu : ι (realMu hζ) = (hζ.toInteger - 1) * (σ hζ.toInteger - 1) := by
  rw [realMu, realIncl_realNorm, map_sub, map_one]

/-- The image of `μ` among all the numbers: `2 − ζ − ζ^(p−1)`. -/
theorem realIncl_realMu' : ι (realMu hζ) = 2 - hζ.toInteger - hζ.toInteger ^ (p - 1) := by
  have := realIncl_realC' hζ hp.out.one_le
  rwa [realC_one, pow_one] at this

theorem associated_sq_realIncl_realC {k : ℕ} (hk : ¬p ∣ k) :
    Associated ((hζ.toInteger - 1) ^ 2) (ι (realC hζ k)) := by
  rw [realIncl_realC, sq]
  exact (associated_lam_pow_sub_one hζ hk).mul_mul (associated_lam_conj_pow_sub_one hζ hk)

/-- `μ` is `(ζ − 1)²` up to a unit. -/
theorem associated_sq_realIncl_realMu :
    Associated ((hζ.toInteger - 1) ^ 2) (ι (realMu hζ)) := by
  rw [← realC_one]
  exact associated_sq_realIncl_realC hζ fun h => hp.out.ne_one (Nat.dvd_one.mp h)

theorem realMu_ne_zero : realMu hζ ≠ 0 := by
  intro h
  have := associated_sq_realIncl_realMu hζ
  rw [h, map_zero, associated_zero_iff_eq_zero] at this
  exact hζ.zeta_sub_one_prime'.ne_zero ((pow_eq_zero_iff two_ne_zero).mp this)

theorem lam_dvd_realIncl_realMu : hζ.toInteger - 1 ∣ ι (realMu hζ) :=
  (dvd_pow_self _ two_ne_zero).trans (associated_sq_realIncl_realMu hζ).dvd

/-- A real number divisible by `ζ − 1` is divisible by `μ`. -/
theorem realMu_dvd_of_lam_dvd (hodd : p ≠ 2) {y : 𝓞 K⁺} (h : hζ.toInteger - 1 ∣ ι y) :
    realMu hζ ∣ y := by
  have hl := hζ.zeta_sub_one_prime'
  have hσz := conj_zeta_mul hζ
  have hσl : σ (hζ.toInteger - 1) = -σ hζ.toInteger * (hζ.toInteger - 1) := by
    rw [map_sub, map_one]; linear_combination hσz
  obtain ⟨t, ht⟩ := h
  have ht' : t = -σ hζ.toInteger * σ t := by
    have := congrArg σ ht
    rw [conj_realIncl, map_mul, hσl, ht] at this
    exact mul_left_cancel₀ hl.ne_zero (by linear_combination this)
  obtain ⟨k, s, hs⟩ := int_mod_lam hζ t
  have hs' : σ t - k = -σ hζ.toInteger * (hζ.toInteger - 1) * σ s := by
    have := congrArg σ hs
    rwa [map_sub, map_intCast, map_mul, hσl] at this
  have h2k : hζ.toInteger - 1 ∣ ((2 * k : ℤ) : 𝓞 K) := by
    refine ⟨σ hζ.toInteger * k - s + σ hζ.toInteger ^ 2 * σ s, ?_⟩
    push_cast
    linear_combination (-1 : 𝓞 K) * hs - σ hζ.toInteger * hs' + ht' - (k : 𝓞 K) * hσz
  have hpk : (p : ℤ) ∣ k := by
    have h1 := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ).mp h2k
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h1 with h2 | h2
    · have := Int.le_of_dvd (by norm_num) h2
      have := hp.out.two_le
      omega
    · exact h2
  have hlk : hζ.toInteger - 1 ∣ t := by
    have h1 := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ).mpr hpk
    have : t = k + (hζ.toInteger - 1) * s := by linear_combination hs
    rw [this]
    exact dvd_add h1 (dvd_mul_right _ _)
  obtain ⟨t', rfl⟩ := hlk
  refine realIncl_dvd_iff.mp ((associated_sq_realIncl_realMu hζ).symm.dvd.trans ⟨t', ?_⟩)
  rw [ht]; ring

theorem lam_dvd_realIncl_iff (hodd : p ≠ 2) {y : 𝓞 K⁺} :
    hζ.toInteger - 1 ∣ ι y ↔ realMu hζ ∣ y :=
  ⟨realMu_dvd_of_lam_dvd hζ hodd, fun h => (lam_dvd_realIncl_realMu hζ).trans (map_dvd _ h)⟩

/-- `μ` is a prime of the real numbers. -/
theorem realMu_prime (hodd : p ≠ 2) : Prime (realMu hζ) := by
  have hl := hζ.zeta_sub_one_prime'
  refine ⟨realMu_ne_zero hζ, fun hu => ?_, fun a b hab => ?_⟩
  · exact hl.not_isUnit (isUnit_of_dvd_unit (lam_dvd_realIncl_realMu hζ) (hu.map _))
  · rw [← lam_dvd_realIncl_iff hζ hodd, map_mul] at hab
    rcases hl.dvd_or_dvd hab with h | h
    · exact Or.inl ((lam_dvd_realIncl_iff hζ hodd).mp h)
    · exact Or.inr ((lam_dvd_realIncl_iff hζ hodd).mp h)

/-- Every real number is a whole number modulo `μ`. -/
theorem realMu_int_mod (hodd : p ≠ 2) (x : 𝓞 K⁺) : ∃ k : ℤ, realMu hζ ∣ x - k := by
  obtain ⟨k, hk⟩ := int_mod_lam hζ (ι x)
  refine ⟨k, (lam_dvd_realIncl_iff hζ hodd).mp ?_⟩
  rwa [map_sub, map_intCast]

theorem realMu_int_dvd (k : ℤ) (h : realMu hζ ∣ (k : 𝓞 K⁺)) : (p : ℤ) ∣ k := by
  have := (lam_dvd_realIncl_realMu hζ).trans (map_dvd ι h)
  rw [map_intCast] at this
  exact (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ).mp this

/-- `μ^n` is `p` up to a unit, `p = 2n + 1`. -/
theorem realMu_pow_associated {n : ℕ} (hn : p = 2 * n + 1) :
    Associated (realMu hζ ^ n) (p : 𝓞 K⁺) := by
  rw [← realIncl_associated_iff, map_pow, map_natCast]
  have h1 := ((associated_sq_realIncl_realMu hζ).pow_pow (n := n)).symm
  rw [← pow_mul, show 2 * n = p - 1 by omega] at h1
  exact h1.trans (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ)

/-- `cₐ − c_b` is `μ` up to a unit, for `0 < a < b` with `a + b < p`. -/
theorem realC_sub_associated {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : a + b < p) :
    Associated (realMu hζ) (realC hζ a - realC hζ b) := by
  rw [← realIncl_associated_iff, map_sub]
  have hz := hζ.toInteger_isPrimitiveRoot
  have key : ι (realC hζ a) - ι (realC hζ b) = (-(hζ.toInteger ^ a)) *
      ((hζ.toInteger ^ (b - a) - 1) * (σ (hζ.toInteger ^ (a + b)) - 1)) := by
    rw [realIncl_realC, realIncl_realC]
    have e : hζ.toInteger ^ b = hζ.toInteger ^ a * hζ.toInteger ^ (b - a) := by
      rw [← pow_add]; congr 1; omega
    have e2 : σ (hζ.toInteger ^ (a + b)) = σ (hζ.toInteger ^ a) * σ (hζ.toInteger ^ b) := by
      rw [pow_add, map_mul]
    have h1 := conj_zeta_pow_mul hζ a
    have h2 := conj_zeta_pow_mul hζ b
    rw [e2]
    linear_combination (1 - σ (hζ.toInteger ^ b)) * h1 + (σ (hζ.toInteger ^ a) - 1) * h2 +
      (1 - σ (hζ.toInteger ^ a) * σ (hζ.toInteger ^ b)) * e
  rw [key]
  have h1 := associated_lam_pow_sub_one hζ (k := b - a)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h2 := associated_lam_conj_pow_sub_one hζ (k := a + b)
    (Nat.not_dvd_of_pos_of_lt (by omega) hb)
  have h3 : Associated ((hζ.toInteger - 1) ^ 2)
      ((hζ.toInteger ^ (b - a) - 1) * (σ (hζ.toInteger ^ (a + b)) - 1)) := by
    rw [sq]; exact h1.mul_mul h2
  have hu : IsUnit (-(hζ.toInteger ^ a)) := ((hz.isUnit hp.out.ne_zero).pow a).neg
  exact ((associated_sq_realIncl_realMu hζ).symm.trans h3).trans
    (associated_unit_mul_right _ _ hu)

/-- The factorisation of `x^p + y^p` over the real numbers. -/
theorem real_factor {n : ℕ} (hn : p = 2 * n + 1) (x y : 𝓞 K⁺) :
    x ^ p + y ^ p = (x + y) * ∏ j : Fin n, ((x + y) ^ 2 - realC hζ (j + 1) * (x * y)) := by
  apply realIncl_injective (K := K)
  have hz := hζ.toInteger_isPrimitiveRoot
  rw [map_add, map_pow, map_pow, pow_add_pow_eq_prod_range ⟨n, hn⟩ hz, map_mul, map_prod,
    prod_range_pair _ hn, pow_zero, one_mul, map_add, Finset.prod_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ p := by have := j.2; omega
  rw [map_sub, map_pow, map_add, map_mul, map_mul, realIncl_realC, zeta_pow_sub hζ hj]
  linear_combination (ι x * ι y + ι y ^ 2) * conj_zeta_pow_mul hζ (j + 1)

/-- The lemma on units comes down from `𝓞 K` to the real numbers. -/
theorem real_kummer {n : ℕ} (hn : p = 2 * n + 1)
    (kummer : ∀ u : (𝓞 K)ˣ, (∃ n : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - n) → ∃ v : (𝓞 K)ˣ, u = v ^ p)
    (u : (𝓞 K⁺)ˣ) (hu : ∃ k : ℤ, (p : 𝓞 K⁺) ∣ (u : 𝓞 K⁺) - k) : ∃ v : (𝓞 K⁺)ˣ, u = v ^ p := by
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ K) p :=
    IsCyclotomicExtension.zeta_spec p ℚ K
  have hz := hζ.toInteger_isPrimitiveRoot
  obtain ⟨k, hk⟩ := hu
  obtain ⟨v, hv⟩ := kummer (Units.map (ι : 𝓞 K⁺ →* 𝓞 K) u) ⟨k, by
    have := map_dvd ι hk
    simpa using this⟩
  have hv' : ι (u : 𝓞 K⁺) = (v : 𝓞 K) ^ p := by
    have := congrArg Units.val hv
    simpa using this
  have hσv : (σ (v : 𝓞 K)) ^ p = (v : 𝓞 K) ^ p := by
    rw [← map_pow, ← hv', conj_realIncl]
  have hξ : (σ (v : 𝓞 K) * ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) ^ p = 1 := by
    rw [mul_pow, hσv, ← mul_pow, Units.mul_inv, one_pow]
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hξ
  have hσv' : σ (v : 𝓞 K) = hζ.toInteger ^ i * v := by
    rw [hi, mul_assoc, Units.inv_mul, mul_one]
  have h2j : hζ.toInteger ^ i = hζ.toInteger ^ (i * (n + 1)) * hζ.toInteger ^ (i * (n + 1)) := by
    have : i * (n + 1) + i * (n + 1) = i + p * i := by rw [hn]; ring
    rw [← pow_add, this, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have hfix : σ (hζ.toInteger ^ (i * (n + 1)) * v) = hζ.toInteger ^ (i * (n + 1)) * v := by
    rw [map_mul, hσv', h2j]
    linear_combination (hζ.toInteger ^ (i * (n + 1)) * v) * conj_zeta_pow_mul hζ (i * (n + 1))
  obtain ⟨w, hw⟩ := (mem_range_realIncl_iff _).mpr hfix
  have hwp : w ^ p = u := by
    apply realIncl_injective (K := K)
    rw [map_pow, hw, mul_pow, hv', ← pow_mul, mul_comm _ p, pow_mul, hz.pow_eq_one, one_pow,
      one_mul]
  have hwu : IsUnit w := isUnit_of_dvd_unit (dvd_pow_self w hp.out.ne_zero) (hwp ▸ u.isUnit)
  exact ⟨hwu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hwp])⟩

variable (p K) in
/-- The real subfield has `(p − 1)/2` components. -/
theorem finrank_maximalRealSubfield : Module.finrank ℚ K⁺ = (p - 1) / 2 := by
  have h1 := Module.finrank_mul_finrank ℚ K⁺ K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K,
    IsCyclotomicExtension.Rat.finrank p K,
    Nat.totient_prime hp.out] at h1
  omega

/-- The norm of `μ` is `p`. -/
theorem natAbs_norm_realMu (hodd : p ≠ 2) : (Algebra.norm ℤ (realMu hζ)).natAbs = p := by
  have hn : p = 2 * ((p - 1) / 2) + 1 := by
    have := hp.out.eq_two_or_odd
    omega
  have h := natAbs_norm_eq_of_associated (realMu_pow_associated hζ hn)
  rw [map_pow, Int.natAbs_pow, natAbs_norm_natCast, finrank_maximalRealSubfield p K] at h
  exact Nat.pow_left_injective (by have := hp.out.two_le; omega) h

/-- The residue ring of `μ` has `p` elements. -/
theorem absNorm_span_realMu (hodd : p ≠ 2) : Ideal.absNorm (Ideal.span {realMu hζ}) = p := by
  rw [Ideal.absNorm_span_singleton, natAbs_norm_realMu hζ hodd]

/-- The real numbers built from a primitive `p`-th root of unity (`p ≥ 5`) satisfy the hypotheses
of the real descent, as soon as the lemma on units holds for the numbers built from `ζ`. Unique
factorisation of the real numbers is asked for separately, by `RealSetting.caseII`. -/
theorem realSetting_of_cyclotomic (hp5 : 5 ≤ p) {n : ℕ} (hn : p = 2 * n + 1)
    (kummer : ∀ u : (𝓞 K)ˣ, (∃ n : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - n) → ∃ v : (𝓞 K)ˣ, u = v ^ p) :
    RealSetting p n (realMu hζ) (fun j : Fin n => realC hζ (j + 1))
      (fun x => (Algebra.norm ℤ x).natAbs) where
  prime := hp.out
  hn := hn
  two_le := by omega
  mu_prime := realMu_prime hζ (by omega)
  assoc := realMu_pow_associated hζ hn
  c_assoc j := realIncl_associated_iff.mp ((associated_sq_realIncl_realMu hζ).symm.trans
    (associated_sq_realIncl_realC hζ
      (Nat.not_dvd_of_pos_of_lt (by omega) (by have := j.2; omega))))
  c_sub i j hij := by
    have hi := i.2
    have hj := j.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact realC_sub_associated hζ (by omega) (by omega) (by omega)
    · have := realC_sub_associated hζ (a := j + 1) (b := i + 1) (by omega) (by omega) (by omega)
      rw [← neg_sub]
      exact this.neg_right
  factor := real_factor hζ hn
  int_mod := realMu_int_mod hζ (by omega)
  int_dvd := realMu_int_dvd hζ
  kummer := real_kummer hn kummer
  N_mul a b := by simp only [map_mul, Int.natAbs_mul]
  N_ne_zero a ha := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr ha)
  N_add := natAbs_norm_add_pow_le ⟨n, hn⟩
  N_two := by
    have hd : (p - 1) / 2 = n := by omega
    have h2 : (2 : 𝓞 K⁺) = ((2 : ℕ) : 𝓞 K⁺) := by simp
    show (Algebra.norm ℤ (2 : 𝓞 K⁺)).natAbs ^ (p - 1) <
      (Algebra.norm ℤ (realMu hζ)).natAbs ^ (p * n)
    rw [natAbs_norm_realMu hζ (by omega), h2, natAbs_norm_natCast,
      finrank_maximalRealSubfield p K, hd, ← pow_mul]
    calc 2 ^ (n * (p - 1)) ≤ 2 ^ (p * n) :=
          Nat.pow_le_pow_right (by norm_num)
            (by rw [mul_comm]; exact Nat.mul_le_mul_right n (Nat.sub_le p 1))
      _ < p ^ (p * n) := Nat.pow_lt_pow_left (by omega) (Nat.mul_ne_zero (by omega) (by omega))

end Cyclotomic

/-- **Case II for a prime `p ≥ 5`**, given unique factorisation for the *real* numbers built from
a `p`-th root of unity, and the lemma on units. -/
theorem caseII_of_real {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    [IsPrincipalIdealRing (𝓞 (maximalRealSubfield K))]
    (kummer : ∀ u : (𝓞 K)ˣ, (∃ n : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - n) → ∃ v : (𝓞 K)ˣ, u = v ^ p) :
    CaseII p := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
  have hn : p = 2 * ((p - 1) / 2) + 1 := by
    have := hp.out.eq_two_or_odd
    omega
  exact (realSetting_of_cyclotomic (IsCyclotomicExtension.zeta_spec p ℚ K) hp5 hn kummer).caseII

end Fermat.Kummer

#print axioms Fermat.Kummer.realSetting_of_cyclotomic
#print axioms Fermat.Kummer.caseII_of_real
