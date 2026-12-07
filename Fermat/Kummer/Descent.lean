import Mathlib

/-!
# The descent with a full splitting of `x^p + y^p`

This is the second way of running the template of `RECONSTRUCTION.md` (its section 5): split
`x^p + y^p` into all `p` linear factors `x + μ·y`, one for each `p`-th root of unity `μ`.

The file is written for an arbitrary number system `R` and records, as the fields of
`Fermat.Kummer.Setting`, exactly what the argument uses:

* `R` has unique factorisation (it is a principal ideal domain);
* `ζ` is a primitive `p`-th root of unity in `R`, `λ = ζ − 1` is prime, and `λ^(p−1)` is `p`
  up to a unit;
* every element of `R` is congruent to a whole number modulo `λ`, and `λ` divides a whole
  number only if `p` does;
* the lemma on units: a unit congruent to a whole number modulo `p` is a `p`-th power.

From these the descent closes for every odd prime `p` (`Setting.no_solution`): the equation
`x^p + y^p = ε·(λ^m·z)^p` with `x, y` coprime, `λ ∤ z`, `ε` a unit and `m ≥ 1` has no solution.
The exponent `m` of `λ` goes down by one at each step, and it can never be `1`.

In outline this is Kummer's proof of 1847–1850 for regular primes, in the special case where
factorisation is unique. Nothing in this file is specific to one exponent.
-/

open Polynomial Finset

namespace Fermat.Kummer

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R]

/-- `(1 + y)^k = 1 + k·y + y²·(…)`. -/
lemma exists_one_add_pow_eq (y : R) (k : ℕ) : ∃ q, (1 + y) ^ k = 1 + k * y + y ^ 2 * q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q + k + y * q, by rw [pow_succ, hq]; push_cast; ring⟩

/-- `xⁿ + yⁿ` is the product of the `n` factors `x + μ·y`, `μ` running over the `n`-th roots of
unity (`n` odd). Both sides are polynomials in `x` of degree `n` with leading coefficient 1 and
they agree at the `n` values `x = −μ·y`. -/
theorem pow_add_pow_eq_prod {n : ℕ} {ζ : R} (hodd : Odd n) (h : IsPrimitiveRoot ζ n) (x y : R) :
    x ^ n + y ^ n = ∏ μ ∈ nthRootsFinset n (1 : R), (x + μ * y) := by
  classical
  have hpos : 0 < n := hodd.pos
  have hcard : (nthRootsFinset n (1 : R)).card = n := h.card_nthRootsFinset
  by_cases hy : y = 0
  · subst hy
    simp [zero_pow hpos.ne', hcard]
  have key : (X ^ n + C (y ^ n) : R[X]) = ∏ μ ∈ nthRootsFinset n (1 : R), (X + C (μ * y)) := by
    have hq : (∏ μ ∈ nthRootsFinset n (1 : R), (X + C (μ * y)) : R[X]).Monic :=
      monic_prod_of_monic _ _ fun μ _ => monic_X_add_C _
    have hdq : (∏ μ ∈ nthRootsFinset n (1 : R), (X + C (μ * y)) : R[X]).degree = n := by
      rw [degree_prod_of_monic _ _ fun μ _ => monic_X_add_C _]
      rw [Finset.sum_congr rfl fun μ _ => degree_X_add_C (μ * y)]
      simp [hcard]
    have hdp : (X ^ n + C (y ^ n) : R[X]).degree = n := degree_X_pow_add_C hpos _
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      ((nthRootsFinset n (1 : R)).image fun μ => -(μ * y)) ?_ ?_
    · rw [Finset.card_image_of_injective _ (fun a b hab => by simpa [hy] using hab), hcard]
      calc _ < (X ^ n + C (y ^ n) : R[X]).degree :=
            degree_sub_lt_left (hdp.trans hdq.symm) (monic_X_pow_add_C _ hpos.ne').ne_zero
              (by rw [(monic_X_pow_add_C _ hpos.ne').leadingCoeff, hq.leadingCoeff])
        _ = n := hdp
    · intro t ht
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp ht
      have hμn : μ ^ n = 1 := (mem_nthRootsFinset hpos 1).mp hμ
      rw [eval_prod, Finset.prod_eq_zero hμ (by simp)]
      simp [hodd.neg_pow, mul_pow, hμn]
  have := congrArg (eval x) key
  simpa [eval_prod] using this

/-- What the descent needs from the number system `R` and the exponent `p`. -/
structure Setting (p : ℕ) (ζ : R) : Prop where
  prime : p.Prime
  ne_two : p ≠ 2
  root : IsPrimitiveRoot ζ p
  lam_prime : Prime (ζ - 1)
  assoc : Associated ((ζ - 1) ^ (p - 1)) (p : R)
  /-- Every element is a whole number modulo `λ`. -/
  int_mod : ∀ x : R, ∃ n : ℤ, ζ - 1 ∣ x - n
  /-- `λ` divides a whole number only if `p` does. -/
  int_dvd : ∀ n : ℤ, ζ - 1 ∣ (n : R) → (p : ℤ) ∣ n
  /-- The lemma on units. -/
  kummer : ∀ u : Rˣ, (∃ n : ℤ, (p : R) ∣ (u : R) - n) → ∃ v : Rˣ, u = v ^ p

namespace Setting

variable {p : ℕ} {ζ : R} (S : Setting p ζ)
include S

lemma three_le : 3 ≤ p := by
  have := S.prime.two_le
  have := S.ne_two
  omega

lemma p_dvd_lam_pow {n : ℕ} (hn : p - 1 ≤ n) : (p : R) ∣ (ζ - 1) ^ n :=
  S.assoc.symm.dvd.trans (pow_dvd_pow _ hn)

lemma lam_sq_dvd_p : (ζ - 1) ^ 2 ∣ (p : R) :=
  (pow_dvd_pow _ (by have := S.three_le; omega)).trans S.assoc.dvd

lemma lam_dvd_p : ζ - 1 ∣ (p : R) := (dvd_pow_self _ two_ne_zero).trans S.lam_sq_dvd_p

lemma int_dvd_iff (n : ℤ) : ζ - 1 ∣ (n : R) ↔ (p : ℤ) ∣ n := by
  refine ⟨S.int_dvd n, fun h => S.lam_dvd_p.trans ?_⟩
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by push_cast; ring⟩

lemma zeta_pow : ζ ^ p = 1 := S.root.pow_eq_one

lemma zeta_isUnit : IsUnit ζ :=
  IsUnit.of_pow_eq_one S.zeta_pow S.prime.ne_zero

lemma assoc_sub {μ ν : R} (hμ : μ ∈ nthRootsFinset p (1 : R))
    (hν : ν ∈ nthRootsFinset p (1 : R)) (h : μ ≠ ν) : Associated (ζ - 1) (μ - ν) :=
  S.root.nthRootsFinset_pairwise_associated_sub_one_sub_of_prime S.prime
    (Finset.mem_coe.mpr hμ) (Finset.mem_coe.mpr hν) h

lemma one_mem : (1 : R) ∈ nthRootsFinset p (1 : R) := one_mem_nthRootsFinset S.prime.pos

lemma lam_dvd_sub_one {μ : R} (hμ : μ ∈ nthRootsFinset p (1 : R)) : ζ - 1 ∣ μ - 1 := by
  by_cases h : μ = 1
  · simp [h]
  · exact (S.assoc_sub hμ S.one_mem h).dvd

/-- `1 + ζ` is a unit. -/
lemma one_add_zeta_isUnit : IsUnit (1 + ζ) := by
  have h3 := S.three_le
  have hmem : ζ ^ 2 ∈ nthRootsFinset p (1 : R) := by
    rw [mem_nthRootsFinset S.prime.pos, ← pow_mul, mul_comm, pow_mul, S.zeta_pow, one_pow]
  have hne : ζ ^ 2 ≠ 1 := S.root.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨u, hu⟩ := S.assoc_sub hmem S.one_mem hne
  have : (1 + ζ : R) = u := by
    apply mul_left_cancel₀ S.lam_prime.ne_zero
    rw [hu]; ring
  rw [this]
  exact u.isUnit

/-- Every `p`-th power is a whole number modulo `p`. -/
lemma pow_prime_int (x : R) : ∃ n : ℤ, (p : R) ∣ x ^ p - n := by
  obtain ⟨n, t, ht⟩ := S.int_mod x
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq S.prime (n : R) ((ζ - 1) * t)
  obtain ⟨c, hc⟩ := S.p_dvd_lam_pow (n := p) (by omega)
  have hx : x = n + (ζ - 1) * t := by linear_combination ht
  refine ⟨n ^ p, (n : R) * ((ζ - 1) * t) * r + c * t ^ p, ?_⟩
  rw [hx, hr, mul_pow, hc]
  push_cast
  ring

/-- An element prime to `λ` becomes a whole number modulo `λ²` after multiplying by a suitable
power of `ζ`. -/
lemma exists_pow_mul_sub_int {x : R} (hx : ¬ζ - 1 ∣ x) :
    ∃ k : ℕ, ∃ a : ℤ, (ζ - 1) ^ 2 ∣ ζ ^ k * x - a := by
  obtain ⟨a₀, t, ht⟩ := S.int_mod x
  obtain ⟨a₁, s, hs⟩ := S.int_mod t
  have ha₀ : ¬(p : ℤ) ∣ a₀ := by
    intro h
    apply hx
    have h1 : ζ - 1 ∣ (a₀ : R) := (S.int_dvd_iff a₀).mpr h
    have h2 : ζ - 1 ∣ x - a₀ := ⟨t, ht⟩
    simpa using dvd_add h2 h1
  have := Fact.mk S.prime
  have hne : (a₀ : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ a₁ + (-(a₁ : ZMod p) * (a₀ : ZMod p)⁻¹).val * a₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  set k : ℕ := (-(a₁ : ZMod p) * (a₀ : ZMod p)⁻¹).val
  obtain ⟨q, hq⟩ := exists_one_add_pow_eq (ζ - 1) k
  rw [add_sub_cancel] at hq
  obtain ⟨d, hd⟩ := S.lam_sq_dvd_p
  have hcR : (a₁ : R) + k * a₀ = p * c := by exact_mod_cast congrArg (Int.cast : ℤ → R) hc
  refine ⟨k, a₀, (ζ - 1) * d * c + s + k * t + q * x, ?_⟩
  linear_combination x * hq + (1 + k * (ζ - 1)) * ht + (ζ - 1) * hs + (ζ - 1) * hcR +
    (ζ - 1) * c * hd

variable [IsPrincipalIdealRing R]

/-- **One step of the descent.** A solution with exponent `m` of `λ`, normalised so that `x`
and `y` are whole numbers modulo `λ²`, has `m ≥ 2` and yields a solution with exponent
`m − 1`. -/
theorem step {m : ℕ} {x y z : R} {ε : Rˣ} (hm : 1 ≤ m) (hxy : IsCoprime x y)
    (hz : ¬ζ - 1 ∣ z) (h : x ^ p + y ^ p = ε * ((ζ - 1) ^ m * z) ^ p)
    {a b : ℤ} (ha : (ζ - 1) ^ 2 ∣ x - a) (hb : (ζ - 1) ^ 2 ∣ y - b) :
    2 ≤ m ∧ ∃ (x' y' z' : R) (ε' : Rˣ), IsCoprime x' y' ∧ ¬ζ - 1 ∣ z' ∧
      x' ^ p + y' ^ p = ε' * ((ζ - 1) ^ (m - 1) * z') ^ p := by
  classical
  have hp3 := S.three_le
  have hpos := S.prime.pos
  have hl := S.lam_prime
  have hl0 : ζ - 1 ≠ 0 := hl.ne_zero
  have hodd : Odd p := S.prime.odd_of_ne_two S.ne_two
  -- `λ` divides neither `x` nor `y`
  have hsum : ζ - 1 ∣ x ^ p + y ^ p := by
    rw [h, mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by positivity)) _) _
  have hy : ¬ζ - 1 ∣ y := fun hy => by
    have hx : ζ - 1 ∣ x := by
      have : ζ - 1 ∣ x ^ p := by
        have := dvd_sub hsum (dvd_pow hy hpos.ne')
        simpa using this
      exact hl.dvd_of_dvd_pow this
    exact hl.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  -- the factorisation
  have hprod : x ^ p + y ^ p = ∏ μ ∈ nthRootsFinset p (1 : R), (x + μ * y) :=
    pow_add_pow_eq_prod hodd S.root x y
  -- `λ` divides `x + y`
  have hxy1 : ζ - 1 ∣ x + y := by
    rw [hprod, hl.dvd_finsetProd_iff] at hsum
    obtain ⟨μ, hμ, hd⟩ := hsum
    have := dvd_sub hd (dvd_mul_of_dvd_left (S.lam_dvd_sub_one hμ) y)
    convert this using 1
    ring
  -- `λ²` divides `x + y`
  have hxy2 : (ζ - 1) ^ 2 ∣ x + y := by
    have hab : (ζ - 1) ^ 2 ∣ x + y - ((a + b : ℤ) : R) := by
      convert dvd_add ha hb using 1
      push_cast
      ring
    have h1 : ζ - 1 ∣ ((a + b : ℤ) : R) := by
      have := dvd_sub hxy1 ((dvd_pow_self _ two_ne_zero).trans hab)
      simpa using this
    obtain ⟨c, hc⟩ := S.int_dvd _ h1
    have h2 : (ζ - 1) ^ 2 ∣ ((a + b : ℤ) : R) := by
      rw [hc]
      push_cast
      exact dvd_mul_of_dvd_left S.lam_sq_dvd_p _
    simpa using dvd_add hab h2
  -- every factor is divisible by `λ`
  have hfac : ∀ μ ∈ nthRootsFinset p (1 : R), ζ - 1 ∣ x + μ * y := fun μ hμ => by
    have := dvd_add hxy1 (dvd_mul_of_dvd_left (S.lam_dvd_sub_one hμ) y)
    convert this using 1
    ring
  -- and only the factor `x + y` by `λ²`
  have hfac2 : ∀ μ ∈ nthRootsFinset p (1 : R), μ ≠ 1 → ¬(ζ - 1) ^ 2 ∣ x + μ * y :=
    fun μ hμ hne hd => by
      obtain ⟨u, hu⟩ := S.assoc_sub hμ S.one_mem hne
      have h1 : (ζ - 1) ^ 2 ∣ (ζ - 1) * (u * y) := by
        have := dvd_sub hd hxy2
        convert this using 1
        rw [← mul_assoc, hu]
        ring
      rw [pow_two, mul_dvd_mul_iff_left hl0] at h1
      exact hy ((Units.dvd_mul_left).mp h1)
  -- the quotients `w μ = (x + μ y) / λ`
  have hex : ∀ μ, ∃ w, μ ∈ nthRootsFinset p (1 : R) → x + μ * y = (ζ - 1) * w := fun μ => by
    by_cases hμ : μ ∈ nthRootsFinset p (1 : R)
    · obtain ⟨w, hw⟩ := hfac μ hμ
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hμ⟩
  choose w hw using hex
  have hw1 : ∀ μ ∈ nthRootsFinset p (1 : R), μ ≠ 1 → ¬ζ - 1 ∣ w μ := fun μ hμ hne hd => by
    apply hfac2 μ hμ hne
    rw [hw μ hμ, pow_two]
    exact mul_dvd_mul_left _ hd
  -- their product
  have hwprod : ∏ μ ∈ nthRootsFinset p (1 : R), w μ = ε * ((ζ - 1) ^ (m - 1) * z) ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero p hl0)
    have e1 : ∏ μ ∈ nthRootsFinset p (1 : R), (x + μ * y)
        = (ζ - 1) ^ p * ∏ μ ∈ nthRootsFinset p (1 : R), w μ := by
      rw [Finset.prod_congr rfl hw, Finset.prod_mul_distrib, Finset.prod_const,
        S.root.card_nthRootsFinset]
    rw [← e1, ← hprod, h]
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ', mul_assoc, mul_pow (ζ - 1)]
    ring
  -- hence `m ≥ 2`
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m - 1 = 0 := by omega
    have h1 : ζ - 1 ∣ w 1 := by
      have := hw 1 S.one_mem
      rw [one_mul] at this
      rw [this, pow_two, mul_dvd_mul_iff_left hl0] at hxy2
      exact hxy2
    have h2 : ζ - 1 ∣ ∏ μ ∈ nthRootsFinset p (1 : R), w μ :=
      h1.trans (Finset.dvd_prod_of_mem w S.one_mem)
    rw [hwprod, hm1, pow_zero, one_mul] at h2
    exact hz (hl.dvd_of_dvd_pow ((Units.dvd_mul_left).mp h2))
  refine ⟨hm2, ?_⟩
  -- the quotients are pairwise coprime
  have hcop : ∀ μ ∈ nthRootsFinset p (1 : R), ∀ ν ∈ nthRootsFinset p (1 : R), μ ≠ ν →
      IsCoprime (w μ) (w ν) := fun μ hμ ν hν hne => by
    obtain ⟨u, hu⟩ := S.assoc_sub hμ hν hne
    obtain ⟨s, t, hst⟩ := hxy
    have e1 : w μ - w ν = u * y := by
      apply mul_left_cancel₀ hl0
      rw [mul_sub, ← hw μ hμ, ← hw ν hν, ← mul_assoc, hu]
      ring
    have e2 : ν * w μ - μ * w ν = -(u * x) := by
      apply mul_left_cancel₀ hl0
      have : (ζ - 1) * (ν * w μ - μ * w ν) = ν * (x + μ * y) - μ * (x + ν * y) := by
        rw [hw μ hμ, hw ν hν]
        ring
      rw [this, mul_neg, ← mul_assoc, hu]
      ring
    refine ⟨-(s * ↑u⁻¹ * ν) + t * ↑u⁻¹, s * ↑u⁻¹ * μ - t * ↑u⁻¹, ?_⟩
    have hu1 : (↑u⁻¹ : R) * u = 1 := Units.inv_mul u
    linear_combination hst + (-(s * ↑u⁻¹)) * e2 + (t * ↑u⁻¹) * e1 + (s * x + t * y) * hu1
  -- so each of them is a `p`-th power up to a unit
  have hpow : ∀ μ ∈ nthRootsFinset p (1 : R), ∃ d : R, Associated (d ^ p) (w μ) :=
    fun μ hμ => by
      refine exists_associated_pow_of_associated_pow_mul
        (b := ∏ ν ∈ (nthRootsFinset p (1 : R)).erase μ, w ν)
        (c := (ζ - 1) ^ (m - 1) * z)
        (IsCoprime.prod_right fun ν hν => hcop μ hμ ν (Finset.mem_of_mem_erase hν)
          (Finset.ne_of_mem_erase hν).symm) ?_
      rw [Finset.mul_prod_erase _ _ hμ, hwprod]
      exact ⟨ε, mul_comm _ _⟩
  -- the three roots `1`, `ζ`, `ζ⁻¹`
  set ζi : R := ζ ^ (p - 1) with hζi
  have hζζi : ζ * ζi = 1 := by
    rw [hζi, ← pow_succ', Nat.sub_add_cancel hpos, S.zeta_pow]
  have hζmem : ζ ∈ nthRootsFinset p (1 : R) := (mem_nthRootsFinset hpos 1).mpr S.zeta_pow
  have hζimem : ζi ∈ nthRootsFinset p (1 : R) := by
    rw [mem_nthRootsFinset hpos, hζi, ← pow_mul, mul_comm, pow_mul, S.zeta_pow, one_pow]
  have hζ1 : ζ ≠ 1 := S.root.ne_one (by omega)
  have hζi1 : ζi ≠ 1 := S.root.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hζζ : ζ ≠ ζi := fun e => by
    have h2 : ζ ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [e]; exact hζζi
    exact S.root.pow_ne_one_of_pos_of_lt (by norm_num) (by omega) h2
  obtain ⟨d₀, u₀, hd₀⟩ := hpow 1 S.one_mem
  obtain ⟨d₁, u₁, hd₁⟩ := hpow ζ hζmem
  obtain ⟨d₂, u₂, hd₂⟩ := hpow ζi hζimem
  -- the linear relation between the three factors
  have hrel : w ζ + ζ * w ζi = (1 + ζ) * w 1 := by
    apply mul_left_cancel₀ hl0
    have : (ζ - 1) * (w ζ + ζ * w ζi) = (x + ζ * y) + ζ * (x + ζi * y) := by
      rw [hw ζ hζmem, hw ζi hζimem]
      ring
    rw [this, ← mul_assoc, mul_comm (ζ - 1) (1 + ζ), mul_assoc, ← hw 1 S.one_mem]
    linear_combination y * hζζi
  -- `λ^(m-1)` divides `d₀` exactly
  have hnd : ¬ζ - 1 ∣ ∏ ν ∈ (nthRootsFinset p (1 : R)).erase 1, w ν := by
    rw [hl.dvd_finsetProd_iff]
    rintro ⟨ν, hν, hd⟩
    exact hw1 ν (Finset.mem_of_mem_erase hν) (Finset.ne_of_mem_erase hν) hd
  have hsplit := Finset.mul_prod_erase (nthRootsFinset p (1 : R)) w S.one_mem
  have hd₀dvd : (ζ - 1) ^ (m - 1) ∣ d₀ := by
    have h1 : ((ζ - 1) ^ (m - 1)) ^ p ∣ w 1 * ∏ ν ∈ (nthRootsFinset p (1 : R)).erase 1, w ν := by
      rw [hsplit, hwprod, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [← pow_mul] at h1
    have h2 := hl.pow_dvd_of_dvd_mul_right _ hnd h1
    rw [← hd₀, Units.dvd_mul_right, pow_mul] at h2
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hpos.ne').mp h2
  obtain ⟨t, ht⟩ := hd₀dvd
  have hlt : ¬ζ - 1 ∣ t := by
    rintro ⟨t', rfl⟩
    have h1 : ((ζ - 1) ^ m) ^ p ∣ ∏ μ ∈ nthRootsFinset p (1 : R), w μ := by
      rw [← hsplit, ← hd₀, ht]
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ⟨t', ?_⟩ p) _) _
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [hwprod, Units.dvd_mul_left, UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hpos.ne'] at h1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k hl0)] at h1
    exact hz h1
  -- the new unit, and why it is a whole number modulo `p`
  obtain ⟨ζu, hζu⟩ := S.zeta_isUnit
  obtain ⟨ou, hou⟩ := S.one_add_zeta_isUnit
  have hnew : d₁ ^ p + ((ζu * u₂ * u₁⁻¹ : Rˣ) : R) * d₂ ^ p
      = ((ou * u₀ * u₁⁻¹ : Rˣ) : R) * ((ζ - 1) ^ (m - 1) * t) ^ p := by
    have hu1 : (↑u₁⁻¹ : R) * u₁ = 1 := Units.inv_mul u₁
    push_cast
    rw [hζu, hou, ← ht]
    linear_combination (↑u₁⁻¹ : R) * hrel + (↑u₁⁻¹ : R) * hd₁ + (↑u₁⁻¹ : R) * ζ * hd₂
      - (↑u₁⁻¹ : R) * (1 + ζ) * hd₀ - d₁ ^ p * hu1
  have hpdvd : (p : R) ∣ d₁ ^ p + ((ζu * u₂ * u₁⁻¹ : Rˣ) : R) * d₂ ^ p := by
    rw [hnew, mul_pow, ← pow_mul]
    refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (S.p_dvd_lam_pow ?_) _) _
    calc p - 1 ≤ 1 * p := by omega
      _ ≤ (m - 1) * p := Nat.mul_le_mul_right p (by omega)
  obtain ⟨a₁, ha₁⟩ := S.pow_prime_int d₁
  obtain ⟨a₂, ha₂⟩ := S.pow_prime_int d₂
  have hd₂l : ¬ζ - 1 ∣ d₂ := fun hd => by
    apply hw1 ζi hζimem hζi1
    rw [← hd₂]
    exact dvd_mul_of_dvd_left (dvd_pow hd hpos.ne') _
  have ha₂p : ¬(p : ℤ) ∣ a₂ := fun hd => by
    apply hd₂l
    apply hl.dvd_of_dvd_pow (n := p)
    have h1 : ζ - 1 ∣ (a₂ : R) := (S.int_dvd_iff a₂).mpr hd
    have h2 : ζ - 1 ∣ d₂ ^ p - a₂ := S.lam_dvd_p.trans ha₂
    simpa using dvd_add h2 h1
  obtain ⟨c', c, hc⟩ :=
    ((Nat.prime_iff_prime_int.mp S.prime).coprime_iff_not_dvd).mpr ha₂p
  have hcR : (c' : R) * p + c * a₂ = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hc
  obtain ⟨v, hv⟩ := S.kummer (ζu * u₂ * u₁⁻¹) ⟨-(c * a₁), by
    obtain ⟨e₀, he₀⟩ := hpdvd
    obtain ⟨e₁, he₁⟩ := ha₁
    obtain ⟨e₂, he₂⟩ := ha₂
    set η : R := ((ζu * u₂ * u₁⁻¹ : Rˣ) : R)
    refine ⟨η * c' + c * (e₀ - e₁ - η * e₂), ?_⟩
    push_cast
    linear_combination (-η) * hcR + c * he₀ - c * he₁ - c * η * he₂⟩
  -- the smaller solution
  refine ⟨d₁, v * d₂, t, ou * u₀ * u₁⁻¹, ?_, hlt, ?_⟩
  · have h1 : IsCoprime (d₁ ^ p * u₁) (d₂ ^ p * u₂) := by
      rw [hd₁, hd₂]
      exact hcop ζ hζmem ζi hζimem hζζ
    have h2 : IsCoprime d₁ d₂ :=
      (IsCoprime.pow_iff hpos hpos).mp h1.of_mul_left_left.of_mul_right_left
    exact (isCoprime_mul_unit_left_right v.isUnit _ _).mpr h2
  · rw [← hnew, hv]
    push_cast
    ring

/-- **The descent.** With the hypotheses of `Setting`, the equation
`x^p + y^p = ε·(λ^m·z)^p` has no solution with `x, y` coprime, `λ ∤ z` and `m ≥ 1`. -/
theorem no_solution (m : ℕ) : ∀ (x y z : R) (ε : Rˣ), 1 ≤ m → IsCoprime x y → ¬ζ - 1 ∣ z →
    x ^ p + y ^ p ≠ ε * ((ζ - 1) ^ m * z) ^ p := by
  induction m with
  | zero => intro _ _ _ _ h; omega
  | succ m ih =>
    intro x y z ε _ hxy hz h
    have hl := S.lam_prime
    have hpos := S.prime.pos
    -- `λ` divides neither `x` nor `y`
    have hsum : ζ - 1 ∣ x ^ p + y ^ p := by
      rw [h, mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by positivity)) _) _
    have hy : ¬ζ - 1 ∣ y := fun hy => by
      have hx : ζ - 1 ∣ x := by
        have : ζ - 1 ∣ x ^ p := by
          have := dvd_sub hsum (dvd_pow hy hpos.ne')
          simpa using this
        exact hl.dvd_of_dvd_pow this
      exact hl.not_isUnit (hxy.isUnit_of_dvd' hx hy)
    have hx : ¬ζ - 1 ∣ x := fun hx => by
      have hy' : ζ - 1 ∣ y := by
        have : ζ - 1 ∣ y ^ p := by
          have := dvd_sub hsum (dvd_pow hx hpos.ne')
          simpa using this
        exact hl.dvd_of_dvd_pow this
      exact hy hy'
    -- normalise `x` and `y` by powers of `ζ`
    obtain ⟨i, a, ha⟩ := S.exists_pow_mul_sub_int hx
    obtain ⟨j, b, hb⟩ := S.exists_pow_mul_sub_int hy
    have hcop : IsCoprime (ζ ^ i * x) (ζ ^ j * y) :=
      (isCoprime_mul_unit_left_left (S.zeta_isUnit.pow i) _ _).mpr
        ((isCoprime_mul_unit_left_right (S.zeta_isUnit.pow j) _ _).mpr hxy)
    have heq : (ζ ^ i * x) ^ p + (ζ ^ j * y) ^ p = ε * ((ζ - 1) ^ (m + 1) * z) ^ p := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul,
        S.zeta_pow, one_pow, one_pow, one_mul, one_mul, h]
    obtain ⟨hm2, x', y', z', ε', hxy', hz', h'⟩ := S.step (by omega) hcop hz heq ha hb
    exact ih x' y' z' ε' (by omega) hxy' hz' h'

end Setting

end Fermat.Kummer
