import Fermat.Zeta5.Factor

/-!
# The units of the numbers with four components

A *unit* is a number with an inverse, that is, of norm 1 (`Z5.isUnit_iff`). There are infinitely
many: `±ζᵏ`, the golden number `η = −ζ² − ζ³` (inverse `η − 1`), and all their products.

> **Theorem** (`Z5.unit_eq`). Every unit is `±ζᵏ·ηⁿ` or `±ζᵏ·(η − 1)ⁿ` with `k < 5`.

> **Theorem** (`Z5.unit_eq_pow_five`, Kummer's lemma for the exponent 5). A unit that is
> congruent to an integer modulo `λ³` is the fifth power of a unit. (`Z5.unit_eq_pow_five'`: in
> particular a unit congruent to an integer modulo 5.)

Both are classical: the first is Kummer's "a unit is a root of unity times a real unit" (1840s)
together with the units of the golden numbers; the second is the case `p = 5` of Kummer's lemma
on units, which for 5 needs no theory at all, only a look at the 25 numbers `ζᵏηʳ`.

## The route

1. **Numbers of absolute value 1** (`Z5.eq_of_mul_conj_eq_one`): if `ω · conj ω = 1` then
   `ω = ±ζᵏ`. In components: the trace form of `ω` is 2, that is, the ten squared differences of
   the five numbers `a, b, c, d, 0` add up to 4. So four of the five are equal and the fifth
   differs by 1. (This replaces Kronecker's theorem on algebraic integers with all conjugates on
   the unit circle.)
2. **A unit is `ζʲ` times a real unit** (`Z5.exists_real_of_isUnit`): for a unit `ε`, the number
   `ε / conj ε` has absolute value 1, so `ε = ±ζᵏ·conj ε`; the sign is `+` because
   `ε ≡ conj ε (mod λ)` and `λ ∤ 2ε`; then `ζ²ᵏ·ε` is real.
3. **Real units** (`Z5.G_of_real_unit`): a real number is `p + qη` (`ofPair p q`), its norm is
   `(p² + pq − q²)²`, and a pair of value `±1` is `±η^n`, `n ∈ ℤ`, by the descent of
   `Fermat/Five/PlainForm.lean` (`Q_of_N`), repeated here for an arbitrary property of pairs
   (`unit_pair_induction`).
4. **Kummer's lemma**: write the unit as `±ζᵏ·θⁿ` with `θ = η` or `η − 1`, and `n = 5q + r`.
   Since `θ⁵ ≡ 3` or `−8 (mod 5)`, the unit is congruent to an integer multiple of `ζᵏθʳ`. Being
   congruent to an integer modulo `λ³` is two linear conditions modulo 5 on the components
   (`Z5.int_mod_lam_pow_three`), and among the 25 numbers `ζᵏθʳ` only `1` satisfies them.
-/

namespace Fermat.Zeta5

namespace Z5

open Fermat.Five.Plain (N)

/-! ### Numbers of absolute value 1 -/

theorem ζ_pow_mod (m : ℕ) : ζ ^ m = ζ ^ (m % 5) := by
  conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, ζ_pow_five, one_pow, one_mul]

/-- **If `ω · conj ω = 1`, then `ω` is one of the ten numbers `±ζᵏ`.** -/
theorem eq_of_mul_conj_eq_one {w : Z5} (h : w * conj w = 1) :
    ∃ k : ℕ, k < 5 ∧ (w = ζ ^ k ∨ w = -ζ ^ k) := by
  rw [mul_conj] at h
  have hP : P w = 1 := by
    have := congrArg Z5.a h
    simpa [add_a, mul_a, intCast_a, intCast_b, intCast_c, intCast_d, η, one_a] using this
  have hQ : Q w = 0 := by
    have := congrArg Z5.c h
    simpa [add_c, mul_c, intCast_a, intCast_b, intCast_c, intCast_d, η, one_c] using this
  have hT := two_Tr' w
  rw [Tr, hP, hQ] at hT
  obtain ⟨a, b, c, d⟩ := w
  simp only at hT
  have ha : a ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d), sq_nonneg c, sq_nonneg d]
  have hb : b ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (b - 2 * a), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d), sq_nonneg c, sq_nonneg d]
  have hc : c ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (c - 2 * a), sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d), sq_nonneg b, sq_nonneg d]
  have hd : d ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (d - 2 * a), sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d), sq_nonneg b, sq_nonneg c]
  have bd : ∀ t : ℤ, t ^ 2 ≤ 2 → -1 ≤ t ∧ t ≤ 1 := fun t ht => ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a1, a2⟩ := bd a ha
  obtain ⟨b1, b2⟩ := bd b hb
  obtain ⟨c1, c2⟩ := bd c hc
  obtain ⟨d1, d2⟩ := bd d hd
  clear ha hb hc hd bd h hP hQ
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first
      | (exfalso; revert hT; decide)
      | decide

/-! ### A unit is a power of `ζ` times a real unit -/

theorem lam_dvd_conj_sub (x : Z5) : lam ∣ conj x - x := by
  rw [lam_dvd_iff, ev_sub, ev_conj]
  exact ⟨-x.b, by ring⟩

theorem lam_dvd_ζ_pow_sub_one (k : ℕ) : lam ∣ ζ ^ k - 1 := by
  have h : ζ - 1 ∣ ζ ^ k - 1 ^ k := sub_dvd_pow_sub_pow ζ 1 k
  rw [one_pow] at h
  exact dvd_trans ⟨-1, by decide⟩ h

theorem not_lam_dvd_two : ¬ lam ∣ (2 : Z5) := by
  rw [lam_dvd_iff]
  decide

/-- If `x = −ζᵏ·conj x`, then `λ ∣ x`. -/
theorem lam_dvd_of_eq_neg {x : Z5} {k : ℕ} (h : x = -ζ ^ k * conj x) : lam ∣ x := by
  have h2 : lam ∣ 2 * x := by
    have e : 2 * x = -(conj x - x) - (ζ ^ k - 1) * conj x := by linear_combination h
    rw [e]
    exact dvd_sub (dvd_neg.mpr (lam_dvd_conj_sub x)) (Dvd.dvd.mul_right (lam_dvd_ζ_pow_sub_one k) _)
  exact (prime_lam.dvd_or_dvd h2).resolve_left not_lam_dvd_two

/-- **A unit is a power of `ζ` times a real unit**: `ζʲ·ε` is equal to its conjugate for
some `j`. -/
theorem exists_real_of_isUnit {ε : Z5} (hε : IsUnit ε) : ∃ j : ℕ, conj (ζ ^ j * ε) = ζ ^ j * ε := by
  obtain ⟨ε', hε'⟩ := hε.exists_right_inv
  have h1 : (ε * conj ε') * conj (ε * conj ε') = 1 := by
    rw [map_mul, conj_conj]
    have : conj ε * conj ε' = 1 := by rw [← map_mul, hε', map_one]
    linear_combination conj ε * conj ε' * hε' + this
  obtain ⟨k, hk, hw⟩ := eq_of_mul_conj_eq_one h1
  have h2 : ε * conj ε' * conj ε = ε := by
    have : conj ε * conj ε' = 1 := by rw [← map_mul, hε', map_one]
    linear_combination ε * this
  have hz : (ζ ^ 4) ^ (2 * k) = ζ ^ (2 * k) * ζ ^ k := by
    rw [← pow_mul, ← pow_add, show 4 * (2 * k) = 5 * k + (2 * k + k) by ring, pow_add, pow_mul,
      ζ_pow_five, one_pow, one_mul]
  rcases hw with hw | hw
  · refine ⟨2 * k, ?_⟩
    have h3 : ε = ζ ^ k * conj ε := by rw [← hw]; exact h2.symm
    rw [map_mul, map_pow, conj_ζ, hz]
    linear_combination (-ζ ^ (2 * k)) * h3
  · exfalso
    have h3 : ε = -ζ ^ k * conj ε := by rw [← hw]; exact h2.symm
    exact not_lam_dvd_of_isUnit hε (lam_dvd_of_eq_neg h3)

/-! ### Real numbers: pairs `p + qη` -/

/-- The real number `p + qη`. -/
def ofPair (p q : ℤ) : Z5 := ⟨p, 0, -q, -q⟩

theorem conj_eq_self_iff {x : Z5} : conj x = x ↔ x.b = 0 ∧ x.c = x.d := by
  constructor
  · intro h
    have h1 := congrArg Z5.b h
    have h2 := congrArg Z5.c h
    simp only [conj_b, conj_c] at h1 h2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    ext <;> simp only [conj_a, conj_b, conj_c, conj_d] <;> omega

theorem conj_ofPair (p q : ℤ) : conj (ofPair p q) = ofPair p q :=
  conj_eq_self_iff.mpr ⟨rfl, rfl⟩

/-- A number equal to its conjugate is `p + qη`. -/
theorem eq_ofPair_of_conj {x : Z5} (h : conj x = x) : x = ofPair x.a (-x.c) := by
  obtain ⟨h1, h2⟩ := conj_eq_self_iff.mp h
  ext <;> simp only [ofPair] <;> omega

theorem ofPair_eq (p q : ℤ) : ofPair p q = (p : Z5) + (q : Z5) * η := by
  simp only [ofPair, η]; z5

theorem Nm_ofPair (p q : ℤ) : Nm (ofPair p q) = N p q ^ 2 := by
  simp only [Nm, P, Q, ofPair, N]; ring

theorem ofPair_mul_η (p q : ℤ) : ofPair p q * η = ofPair q (p + q) := by
  simp only [ofPair, η]; z5

theorem ofPair_mul_ηinv (p q : ℤ) : ofPair p q * (η - 1) = ofPair (q - p) p := by
  simp only [ofPair, η]; z5

theorem ofPair_neg (p q : ℤ) : ofPair (-p) (-q) = -ofPair p q := by
  simp only [ofPair]; z5

theorem ofPair_one : ofPair 1 0 = 1 := by decide

theorem η_mul_ηinv : η * (η - 1) = 1 := by decide

theorem isUnit_η : IsUnit η := IsUnit.of_mul_eq_one _ η_mul_ηinv

theorem isUnit_ηinv : IsUnit (η - 1) := IsUnit.of_mul_eq_one η (by decide)

theorem isUnit_ζ : IsUnit ζ := IsUnit.of_mul_eq_one (ζ ^ 4) (by decide)

/-! ### Pairs of value `±1`

The descent of `Fermat.Five.Plain.Q_of_N`, for an arbitrary property `Q` of pairs that holds
for `(1, 0)` and is kept by `−`, by composing with `η` and by composing with `η⁻¹`. -/

section PairInduction

variable (Q : ℤ → ℤ → Prop) (one : Q 1 0) (neg : ∀ {A B : ℤ}, Q A B → Q (-A) (-B))
  (mul_η : ∀ {A B : ℤ}, Q A B → Q B (A + B)) (mul_ηinv : ∀ {A B : ℤ}, Q A B → Q (B - A) A)

include one mul_η in
theorem pair_nonneg : ∀ (n : ℕ) (a b : ℤ), 0 ≤ a → 0 ≤ b → a + b = n →
    (N a b = 1 ∨ N a b = -1) → Q a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hn hN
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · subst hb0
      have ha1 : a = 1 := by
        unfold N at hN
        rcases hN with h | h <;> nlinarith
      subst ha1
      exact one
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · subst ha0
      have hb1 : b = 1 := by
        unfold N at hN
        rcases hN with h | h <;> nlinarith
      subst hb1
      have := mul_η one
      rwa [add_zero] at this
    · have hab : a ≤ b := by
        unfold N at hN
        by_contra hlt
        rw [not_le] at hlt
        rcases hN with h | h <;> nlinarith
      have h1 : Q (b - a) a := by
        refine ih b.toNat (by omega) (b - a) a (by omega) ha (by omega) ?_
        unfold N at hN ⊢
        rcases hN with h | h
        · right; linarith
        · left; linarith
      have h2 := mul_η h1
      rwa [sub_add_cancel] at h2

include one neg mul_ηinv in
theorem pair_pos_neg : ∀ (n : ℕ) (a b : ℤ), 0 < a → b < 0 → a - b = n →
    (N a b = 1 ∨ N a b = -1) → Q a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hn hN
    have hab : 0 ≤ a + b := by
      unfold N at hN
      by_contra hlt
      rw [not_le] at hlt
      rcases hN with h | h <;> nlinarith
    have h1 : Q b (a + b) := by
      rcases eq_or_lt_of_le hab with h0 | hpos
      · obtain rfl : b = -a := by linarith
        have ha1 : a = 1 := by
          unfold N at hN
          rcases hN with h | h <;> nlinarith
        subst ha1
        have := neg one
        rwa [neg_zero, ← add_neg_cancel (1 : ℤ)] at this
      · have h2 : Q (-b) (-(a + b)) := by
          refine ih a.toNat (by omega) (-b) (-(a + b)) (by omega) (by omega) (by omega) ?_
          unfold N at hN ⊢
          rcases hN with h | h
          · right; linarith
          · left; linarith
        have h3 := neg h2
        rwa [neg_neg, neg_neg] at h3
    have h4 := mul_ηinv h1
    rwa [add_sub_cancel_right] at h4

include one neg mul_η mul_ηinv in
/-- A property of pairs that holds for `(1, 0)` and is kept by `−`, `η` and `η⁻¹` holds for
every pair of value `±1`. -/
theorem unit_pair_induction (a b : ℤ) (hN : N a b = 1 ∨ N a b = -1) : Q a b := by
  have hneg : Q (-a) (-b) → Q a b := fun h => by
    have := neg h
    rwa [neg_neg, neg_neg] at this
  have hN' : N (-a) (-b) = 1 ∨ N (-a) (-b) = -1 := by
    unfold N at hN ⊢
    rcases hN with h | h
    · left; linarith
    · right; linarith
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact pair_nonneg Q one mul_η (a + b).toNat a b ha hb (by omega) hN
  · rcases eq_or_lt_of_le ha with ha0 | hapos
    · exact hneg (pair_nonneg Q one mul_η (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN')
    · exact pair_pos_neg Q one neg mul_ηinv (a - b).toNat a b hapos hb (by omega) hN
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · exact hneg (pair_nonneg Q one mul_η (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN')
    · exact hneg (pair_pos_neg Q one neg mul_ηinv (-a - -b).toNat _ _ (by omega) (by omega)
        (by omega) hN')
  · exact hneg (pair_nonneg Q one mul_η (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN')

end PairInduction

/-! ### Real units -/

/-- `x` is `±ηⁿ` or `±(η − 1)ⁿ`, that is, `±η^n` with `n ∈ ℤ`. -/
def G (x : Z5) : Prop :=
  ∃ n : ℕ, x = η ^ n ∨ x = -η ^ n ∨ x = (η - 1) ^ n ∨ x = -(η - 1) ^ n

theorem G.neg {x : Z5} (h : G x) : G (-x) := by
  obtain ⟨n, h | h | h | h⟩ := h
  · exact ⟨n, Or.inr (Or.inl (by rw [h]))⟩
  · exact ⟨n, Or.inl (by rw [h, neg_neg])⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inr (by rw [h])))⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inl (by rw [h, neg_neg])))⟩

theorem G.mul_η {x : Z5} (h : G x) : G (x * η) := by
  obtain ⟨n, h | h | h | h⟩ := h
  · exact ⟨n + 1, Or.inl (by rw [h, pow_succ])⟩
  · exact ⟨n + 1, Or.inr (Or.inl (by rw [h, pow_succ]; ring))⟩
  · cases n with
    | zero => exact ⟨1, Or.inl (by rw [h]; ring)⟩
    | succ m =>
      have e : (η - 1) ^ (m + 1) * η = (η - 1) ^ m := by
        rw [pow_succ]; linear_combination (η - 1) ^ m * η_mul_ηinv
      exact ⟨m, Or.inr (Or.inr (Or.inl (by rw [h, e])))⟩
  · cases n with
    | zero => exact ⟨1, Or.inr (Or.inl (by rw [h]; ring))⟩
    | succ m =>
      have e : (η - 1) ^ (m + 1) * η = (η - 1) ^ m := by
        rw [pow_succ]; linear_combination (η - 1) ^ m * η_mul_ηinv
      exact ⟨m, Or.inr (Or.inr (Or.inr (by rw [h, neg_mul, e])))⟩

theorem G.mul_ηinv {x : Z5} (h : G x) : G (x * (η - 1)) := by
  obtain ⟨n, h | h | h | h⟩ := h
  · cases n with
    | zero => exact ⟨1, Or.inr (Or.inr (Or.inl (by rw [h]; ring)))⟩
    | succ m =>
      have e : η ^ (m + 1) * (η - 1) = η ^ m := by
        rw [pow_succ]; linear_combination η ^ m * η_mul_ηinv
      exact ⟨m, Or.inl (by rw [h, e])⟩
  · cases n with
    | zero => exact ⟨1, Or.inr (Or.inr (Or.inr (by rw [h]; ring)))⟩
    | succ m =>
      have e : η ^ (m + 1) * (η - 1) = η ^ m := by
        rw [pow_succ]; linear_combination η ^ m * η_mul_ηinv
      exact ⟨m, Or.inr (Or.inl (by rw [h, neg_mul, e]))⟩
  · exact ⟨n + 1, Or.inr (Or.inr (Or.inl (by rw [h, pow_succ])))⟩
  · exact ⟨n + 1, Or.inr (Or.inr (Or.inr (by rw [h, pow_succ]; ring)))⟩

/-- **A real unit is `±η^n`, `n ∈ ℤ`.** -/
theorem G_of_real_unit {x : Z5} (hx : IsUnit x) (hr : conj x = x) : G x := by
  rw [eq_ofPair_of_conj hr] at hx ⊢
  generalize x.a = p at hx ⊢
  generalize -x.c = q at hx ⊢
  have hN : N p q = 1 ∨ N p q = -1 := by
    have h1 := isUnit_iff.mp hx
    rw [Nm_ofPair] at h1
    have h2 : (N p q - 1) * (N p q + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · left; linarith
    · right; linarith
  refine unit_pair_induction (fun a b => G (ofPair a b)) ?_ ?_ ?_ ?_ p q hN
  · exact ⟨0, Or.inl (by rw [ofPair_one, pow_zero])⟩
  · intro A B h
    rw [ofPair_neg]
    exact h.neg
  · intro A B h
    rw [← ofPair_mul_η]
    exact h.mul_η
  · intro A B h
    rw [← ofPair_mul_ηinv]
    exact h.mul_ηinv

/-- **The units.** Every unit is `±ζᵏ·ηⁿ` or `±ζᵏ·(η − 1)ⁿ`, with `k < 5`. -/
theorem unit_eq {ε : Z5} (hε : IsUnit ε) :
    ∃ k n : ℕ, k < 5 ∧ (ε = ζ ^ k * η ^ n ∨ ε = -(ζ ^ k * η ^ n) ∨ ε = ζ ^ k * (η - 1) ^ n ∨
      ε = -(ζ ^ k * (η - 1) ^ n)) := by
  obtain ⟨j, hj⟩ := exists_real_of_isUnit hε
  have hu : IsUnit (ζ ^ j * ε) := (isUnit_ζ.pow j).mul hε
  obtain ⟨n, hn⟩ := G_of_real_unit hu hj
  have e : ε = ζ ^ ((4 * j) % 5) * (ζ ^ j * ε) := by
    rw [← ζ_pow_mod, ← mul_assoc, ← pow_add]
    have : ζ ^ (4 * j + j) = 1 := by
      rw [show 4 * j + j = 5 * j by ring, pow_mul, ζ_pow_five, one_pow]
    rw [this, one_mul]
  refine ⟨(4 * j) % 5, n, Nat.mod_lt _ (by norm_num), ?_⟩
  rcases hn with h | h | h | h
  · exact Or.inl (by rw [← h]; exact e)
  · exact Or.inr (Or.inl (by rw [← mul_neg, ← h]; exact e))
  · exact Or.inr (Or.inr (Or.inl (by rw [← h]; exact e)))
  · exact Or.inr (Or.inr (Or.inr (by rw [← mul_neg, ← h]; exact e)))

/-! ### Kummer's lemma for the exponent 5 -/

theorem intCast_mul_b (n : ℤ) (x : Z5) : ((n : Z5) * x).b = n * x.b := by
  simp only [mul_b, intCast_a, intCast_b, intCast_c, intCast_d]; ring

theorem intCast_mul_c (n : ℤ) (x : Z5) : ((n : Z5) * x).c = n * x.c := by
  simp only [mul_c, intCast_a, intCast_b, intCast_c, intCast_d]; ring

theorem intCast_mul_d (n : ℤ) (x : Z5) : ((n : Z5) * x).d = n * x.d := by
  simp only [mul_d, intCast_a, intCast_b, intCast_c, intCast_d]; ring

/-- Being congruent to an integer modulo `λ³` is two linear conditions on the components. -/
theorem int_mod_lam_pow_three {x : Z5} {c : ℤ} (h : lam ^ 3 ∣ x - (c : Z5)) :
    (5 : ℤ) ∣ x.b + 2 * x.c + 3 * x.d ∧ (5 : ℤ) ∣ x.c + 3 * x.d := by
  obtain ⟨y, hy⟩ := h
  have e : lam ^ 3 = ⟨1, -3, 3, -1⟩ := by decide
  rw [e] at hy
  have hb := congrArg Z5.b hy
  have hc := congrArg Z5.c hy
  have hd := congrArg Z5.d hy
  simp only [sub_b, sub_c, sub_d, mul_b, mul_c, mul_d, intCast_b, intCast_c, intCast_d] at hb hc hd
  constructor <;> omega

theorem lam_pow_three_dvd_five : lam ^ 3 ∣ (5 : Z5) :=
  dvd_trans (pow_dvd_pow lam (by norm_num)) lam_pow_four_dvd_five

/-- The finite check: among the numbers `ζᵏηʳ` and `ζᵏ(η − 1)ʳ` with `k, r < 5`, only `1` passes
the two linear conditions. -/
theorem finite_check : ∀ k < 5, ∀ r < 5,
    ((5 : ℤ) ∣ (ζ ^ k * η ^ r).b + 2 * (ζ ^ k * η ^ r).c + 3 * (ζ ^ k * η ^ r).d ∧
        (5 : ℤ) ∣ (ζ ^ k * η ^ r).c + 3 * (ζ ^ k * η ^ r).d → k = 0 ∧ r = 0) ∧
      ((5 : ℤ) ∣ (ζ ^ k * (η - 1) ^ r).b + 2 * (ζ ^ k * (η - 1) ^ r).c +
          3 * (ζ ^ k * (η - 1) ^ r).d ∧
        (5 : ℤ) ∣ (ζ ^ k * (η - 1) ^ r).c + 3 * (ζ ^ k * (η - 1) ^ r).d → k = 0 ∧ r = 0) := by
  decide

/-- The common part of Kummer's lemma for `θ = η` and `θ = η − 1`. -/
theorem pow_five_aux {θ : Z5} {t : ℤ} (hθ : IsUnit θ) (hθr : conj θ = θ)
    (h5 : (5 : Z5) ∣ θ ^ 5 - (t : Z5))
    (ht : ¬ (5 : ℤ) ∣ t)
    (hfin : ∀ k < 5, ∀ r < 5,
      (5 : ℤ) ∣ (ζ ^ k * θ ^ r).b + 2 * (ζ ^ k * θ ^ r).c + 3 * (ζ ^ k * θ ^ r).d ∧
        (5 : ℤ) ∣ (ζ ^ k * θ ^ r).c + 3 * (ζ ^ k * θ ^ r).d → k = 0 ∧ r = 0)
    {k n : ℕ} (hk : k < 5) {c : ℤ} (h : lam ^ 3 ∣ ζ ^ k * θ ^ n - (c : Z5)) :
    ∃ δ : Z5, IsUnit δ ∧ conj δ = δ ∧ ζ ^ k * θ ^ n = δ ^ 5 := by
  -- `θ^n = (θ⁵)^q · θ^r ≡ t^q · θ^r`
  have hn : θ ^ n = (θ ^ 5) ^ (n / 5) * θ ^ (n % 5) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h1 : lam ^ 3 ∣ (θ ^ 5) ^ (n / 5) - ((t ^ (n / 5) : ℤ) : Z5) := by
    have := sub_dvd_pow_sub_pow (θ ^ 5) (t : Z5) (n / 5)
    rw [Int.cast_pow]
    exact dvd_trans lam_pow_three_dvd_five (dvd_trans h5 this)
  have h2 : lam ^ 3 ∣ ((t ^ (n / 5) : ℤ) : Z5) * (ζ ^ k * θ ^ (n % 5)) - (c : Z5) := by
    have e : ((t ^ (n / 5) : ℤ) : Z5) * (ζ ^ k * θ ^ (n % 5)) - (c : Z5) =
        (ζ ^ k * θ ^ n - (c : Z5)) -
          ((θ ^ 5) ^ (n / 5) - ((t ^ (n / 5) : ℤ) : Z5)) * (ζ ^ k * θ ^ (n % 5)) := by
      rw [hn]; ring
    rw [e]
    exact dvd_sub h (Dvd.dvd.mul_right h1 _)
  obtain ⟨c1, c2⟩ := int_mod_lam_pow_three h2
  simp only [intCast_mul_b, intCast_mul_c, intCast_mul_d] at c1 c2
  have ht' : ¬ (5 : ℤ) ∣ t ^ (n / 5) := fun hd =>
    ht (Fermat.Five.Plain.prime_five.dvd_of_dvd_pow hd)
  generalize t ^ (n / 5) = T at c1 c2 ht'
  have hr : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have d1 : (5 : ℤ) ∣ T * ((ζ ^ k * θ ^ (n % 5)).b + 2 * (ζ ^ k * θ ^ (n % 5)).c +
      3 * (ζ ^ k * θ ^ (n % 5)).d) := by
    convert c1 using 1; ring
  have d2 : (5 : ℤ) ∣ T * ((ζ ^ k * θ ^ (n % 5)).c + 3 * (ζ ^ k * θ ^ (n % 5)).d) := by
    convert c2 using 1; ring
  obtain ⟨hk0, hr0⟩ := hfin k hk (n % 5) hr
    ⟨(Fermat.Five.Plain.prime_five.dvd_or_dvd d1).resolve_left ht',
      (Fermat.Five.Plain.prime_five.dvd_or_dvd d2).resolve_left ht'⟩
  refine ⟨θ ^ (n / 5), hθ.pow _, by rw [map_pow, hθr], ?_⟩
  rw [hn, hk0, hr0, pow_zero, pow_zero, one_mul, mul_one, ← pow_mul, ← pow_mul, mul_comm]

/-- **Kummer's lemma for the exponent 5.** A unit congruent to an integer modulo `λ³` is the
fifth power of a unit, and that unit can be taken real (equal to its conjugate). -/
theorem unit_eq_pow_five {ε : Z5} (hε : IsUnit ε) {c : ℤ} (h : lam ^ 3 ∣ ε - (c : Z5)) :
    ∃ δ : Z5, IsUnit δ ∧ conj δ = δ ∧ ε = δ ^ 5 := by
  have rη : conj η = η := by decide
  have rηinv : conj (η - 1) = η - 1 := by decide
  have hη5 : (5 : Z5) ∣ η ^ 5 - ((3 : ℤ) : Z5) := ⟨η, by decide⟩
  have hηinv5 : (5 : Z5) ∣ (η - 1) ^ 5 - ((-8 : ℤ) : Z5) := ⟨η, by decide⟩
  have hneg : lam ^ 3 ∣ -ε - ((-c : ℤ) : Z5) := by
    have e : -ε - ((-c : ℤ) : Z5) = -(ε - (c : Z5)) := by push_cast; ring
    rw [e]
    exact dvd_neg.mpr h
  obtain ⟨k, n, hk, h1 | h1 | h1 | h1⟩ := unit_eq hε
  · rw [h1] at h ⊢
    exact pow_five_aux isUnit_η rη hη5 (by norm_num)
      (fun k hk r hr => (finite_check k hk r hr).1) hk h
  · rw [h1, neg_neg] at hneg
    obtain ⟨δ, hδ, hr, e⟩ := pow_five_aux isUnit_η rη hη5 (by norm_num)
      (fun k hk r hr => (finite_check k hk r hr).1) hk hneg
    exact ⟨-δ, hδ.neg, by rw [map_neg, hr], by rw [h1, e]; ring⟩
  · rw [h1] at h ⊢
    exact pow_five_aux isUnit_ηinv rηinv hηinv5 (by norm_num)
      (fun k hk r hr => (finite_check k hk r hr).2) hk h
  · rw [h1, neg_neg] at hneg
    obtain ⟨δ, hδ, hr, e⟩ := pow_five_aux isUnit_ηinv rηinv hηinv5 (by norm_num)
      (fun k hk r hr => (finite_check k hk r hr).2) hk hneg
    exact ⟨-δ, hδ.neg, by rw [map_neg, hr], by rw [h1, e]; ring⟩

/-- A unit congruent to an integer modulo 5 is the fifth power of a unit. -/
theorem unit_eq_pow_five' {ε : Z5} (hε : IsUnit ε) {c : ℤ} (h : (5 : Z5) ∣ ε - (c : Z5)) :
    ∃ δ : Z5, IsUnit δ ∧ conj δ = δ ∧ ε = δ ^ 5 :=
  unit_eq_pow_five hε (dvd_trans lam_pow_three_dvd_five h)

end Z5

end Fermat.Zeta5
