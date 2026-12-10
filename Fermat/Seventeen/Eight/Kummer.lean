import Fermat.Seventeen.Eight.Units

/-!
# The lemma on units for the numbers with eight components

The numbers are the octuples of integers of `Fermat/Seventeen/Eight/Basic.lean`. Everything in
this file is built from whole numbers only: `ℤ`, `ℕ`, the octuples, and the group of octuples
that have an inverse. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 17, of `Fermat/Thirteen/Six/Kummer.lean` (six components,
exponent 13), and follows it step by step with the same names.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 17 is a
seventeenth power.**

This is classical: it is Kummer's lemma for the regular prime 17, usually proved with `p`-adic
logarithms or with Bernoulli numbers. The proof here is the classical one with a logarithm, with
the series of the logarithm cut after the seventh term and multiplied by 420, so that only whole
numbers appear.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 17, and `μ⁸ = 17·κ` for an octuple `κ`
(`μ_pow_eight`, in `Basic.lean`): modulo 17, a multiple of `μ⁸` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 17, so its sixteenth power is `1`
modulo 17 (Fermat's little theorem, `pow_sixteen_sub_one`): **`w¹⁶ ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_sixteen_sub_one`).

**The cut logarithm.** `Λ x = 420x − 210x² + 140x³ − 105x⁴ + 84x⁵ − 70x⁶ + 60x⁷`. Every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 8 (`Λ_add`, an identity that holds in
any commutative ring). So if `μ` divides `x` and `y`, the difference is a multiple of `μ⁸`, hence
of 17 (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1` modulo
`μ`, `ℓ` turns products into sums, modulo 17** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the
bookkeeping). In particular `ℓ(w¹⁷) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 17 (`Λ_dvd`).

**The seven vectors.** For the seven units `η₂, …, η₈` of `Units.lean`, `ℓ(η_a¹⁶)` is computed
modulo 17 (`logIs_η2` … `logIs_η8`): the seven octuples `V₂, …, V₈`. They are independent
modulo 17: whole numbers `r₂, …, r₈` between 0 and 16 with `Σ r_a·V_a ≡ 0` are all zero
(`rem_eq_zero`).

**The lemma on units.** By `unit_eq`, `u = ± z¹⁷ · η₂^r₂ ⋯ η₈^r₈` with `0 ≤ r_a < 17`. Then
`u¹⁶ = (z¹⁶)¹⁷ · Π (η_a¹⁶)^r_a`, all factors congruent to 1 modulo `μ`, so
`ℓ(u¹⁶) ≡ Σ r_a·V_a` modulo 17. On the other hand `u ≡ k` modulo 17 with `k` prime to 17, so
`u¹⁶ ≡ k¹⁶ ≡ 1` modulo 17 and `ℓ(u¹⁶) ≡ 0`. Hence every `r_a` is zero and `u = ± z¹⁷ = (± z)¹⁷`.

The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo 17 of the matrix of their
first seven components are printed by `experiments/path_x_log.py 17` (computed outside Lean;
every use of them is checked here).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Seventeen.Eight

/-! ### The number `μ` -/

/-- `μ` divides 17 (17 is `μ⁸` times a unit). -/
theorem μ_dvd_seventeen : μ ∣ (17 : R8) := by
  have h := (μ_dvd_intCast 17).mpr (dvd_refl 17)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 17**, by the sixteen cases. -/
theorem pow_sixteen_sub_one {c : ℤ} (h : ¬ (17 : ℤ) ∣ c) : (17 : ℤ) ∣ c ^ 16 - 1 := by
  have h0 : (17 : ℤ) ∣ c - c % 17 := ⟨c / 17, by omega⟩
  have h1 : (17 : ℤ) ∣ c ^ 16 - (c % 17) ^ 16 := h0.trans (sub_dvd_pow_sub_pow c (c % 17) 16)
  have h2 : c % 17 = 1 ∨ c % 17 = 2 ∨ c % 17 = 3 ∨ c % 17 = 4 ∨ c % 17 = 5 ∨ c % 17 = 6 ∨
      c % 17 = 7 ∨ c % 17 = 8 ∨ c % 17 = 9 ∨ c % 17 = 10 ∨ c % 17 = 11 ∨ c % 17 = 12 ∨
      c % 17 = 13 ∨ c % 17 = 14 ∨ c % 17 = 15 ∨ c % 17 = 16 := by
    omega
  have h3 : (17 : ℤ) ∣ (c % 17) ^ 16 - 1 := by
    rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 17 is divisible by 17 as an octuple. -/
theorem seventeen_dvd_intCast {n : ℤ} (h : (17 : ℤ) ∣ n) : (17 : R8) ∣ (n : R8) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R8), by push_cast; ring⟩

/-- **The sixteenth power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_sixteen_sub_one (w : R8ˣ) : μ ∣ (w : R8) ^ 16 - 1 := by
  have hc := μ_dvd_sub (w : R8)
  generalize 2 * sumc (w : R8) = c at hc
  have h17 : ¬ (17 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R8) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R8) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R8) ^ 16 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_sixteen_sub_one h17)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R8) ^ 16 - (c : R8) ^ 16 := hc.trans (sub_dvd_pow_sub_pow _ _ 16)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

/-- 420 times the series of `log (1 + x)`, cut after the seventh term. -/
def Λ (x : R8) : R8 :=
  420 * x - 210 * x ^ 2 + 140 * x ^ 3 - 105 * x ^ 4 + 84 * x ^ 5 - 70 * x ^ 6 + 60 * x ^ 7

/-- **The cut logarithm is additive up to terms of degree eight**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 8. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R8) :
    Λ (x + y + x * y) - Λ x - Λ y =
      420 * x * y ^ 7 + 1470 * x ^ 2 * y ^ 6 + 1260 * x ^ 2 * y ^ 7 + 2940 * x ^ 3 * y ^ 5 +
        4900 * x ^ 3 * y ^ 6 + 2100 * x ^ 3 * y ^ 7 + 3675 * x ^ 4 * y ^ 4 + 8820 * x ^ 4 * y ^ 5 +
        7350 * x ^ 4 * y ^ 6 + 2100 * x ^ 4 * y ^ 7 + 2940 * x ^ 5 * y ^ 3 + 8820 * x ^ 5 * y ^ 4 +
        10584 * x ^ 5 * y ^ 5 + 5880 * x ^ 5 * y ^ 6 + 1260 * x ^ 5 * y ^ 7 + 1470 * x ^ 6 * y ^ 2 +
        4900 * x ^ 6 * y ^ 3 + 7350 * x ^ 6 * y ^ 4 + 5880 * x ^ 6 * y ^ 5 + 2450 * x ^ 6 * y ^ 6 +
        420 * x ^ 6 * y ^ 7 + 420 * x ^ 7 * y + 1260 * x ^ 7 * y ^ 2 + 2100 * x ^ 7 * y ^ 3 +
        2100 * x ^ 7 * y ^ 4 + 1260 * x ^ 7 * y ^ 5 + 420 * x ^ 7 * y ^ 6 + 60 * x ^ 7 * y ^ 7 := by
  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 17: every term of the difference
is a multiple of `μ⁸ = 17·κ`. -/
theorem Λ_add_dvd {x y : R8} (hx : μ ∣ x) (hy : μ ∣ y) :
    (17 : R8) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨κ * (420 * a * b ^ 7 + 1470 * a ^ 2 * b ^ 6 + 1260 * μ * a ^ 2 * b ^ 7 +
    2940 * a ^ 3 * b ^ 5 + 4900 * μ * a ^ 3 * b ^ 6 + 2100 * μ ^ 2 * a ^ 3 * b ^ 7 +
    3675 * a ^ 4 * b ^ 4 + 8820 * μ * a ^ 4 * b ^ 5 + 7350 * μ ^ 2 * a ^ 4 * b ^ 6 +
    2100 * μ ^ 3 * a ^ 4 * b ^ 7 + 2940 * a ^ 5 * b ^ 3 + 8820 * μ * a ^ 5 * b ^ 4 +
    10584 * μ ^ 2 * a ^ 5 * b ^ 5 + 5880 * μ ^ 3 * a ^ 5 * b ^ 6 + 1260 * μ ^ 4 * a ^ 5 * b ^ 7 +
    1470 * a ^ 6 * b ^ 2 + 4900 * μ * a ^ 6 * b ^ 3 + 7350 * μ ^ 2 * a ^ 6 * b ^ 4 +
    5880 * μ ^ 3 * a ^ 6 * b ^ 5 + 2450 * μ ^ 4 * a ^ 6 * b ^ 6 + 420 * μ ^ 5 * a ^ 6 * b ^ 7 +
    420 * a ^ 7 * b + 1260 * μ * a ^ 7 * b ^ 2 + 2100 * μ ^ 2 * a ^ 7 * b ^ 3 +
    2100 * μ ^ 3 * a ^ 7 * b ^ 4 + 1260 * μ ^ 4 * a ^ 7 * b ^ 5 + 420 * μ ^ 5 * a ^ 7 * b ^ 6 +
    60 * μ ^ 6 * a ^ 7 * b ^ 7), ?_⟩
  rw [Λ_add]
  linear_combination (420 * a * b ^ 7 + 1470 * a ^ 2 * b ^ 6 + 1260 * μ * a ^ 2 * b ^ 7 +
    2940 * a ^ 3 * b ^ 5 + 4900 * μ * a ^ 3 * b ^ 6 + 2100 * μ ^ 2 * a ^ 3 * b ^ 7 +
    3675 * a ^ 4 * b ^ 4 + 8820 * μ * a ^ 4 * b ^ 5 + 7350 * μ ^ 2 * a ^ 4 * b ^ 6 +
    2100 * μ ^ 3 * a ^ 4 * b ^ 7 + 2940 * a ^ 5 * b ^ 3 + 8820 * μ * a ^ 5 * b ^ 4 +
    10584 * μ ^ 2 * a ^ 5 * b ^ 5 + 5880 * μ ^ 3 * a ^ 5 * b ^ 6 + 1260 * μ ^ 4 * a ^ 5 * b ^ 7 +
    1470 * a ^ 6 * b ^ 2 + 4900 * μ * a ^ 6 * b ^ 3 + 7350 * μ ^ 2 * a ^ 6 * b ^ 4 +
    5880 * μ ^ 3 * a ^ 6 * b ^ 5 + 2450 * μ ^ 4 * a ^ 6 * b ^ 6 + 420 * μ ^ 5 * a ^ 6 * b ^ 7 +
    420 * a ^ 7 * b + 1260 * μ * a ^ 7 * b ^ 2 + 2100 * μ ^ 2 * a ^ 7 * b ^ 3 +
    2100 * μ ^ 3 * a ^ 7 * b ^ 4 + 1260 * μ ^ 4 * a ^ 7 * b ^ 5 + 420 * μ ^ 5 * a ^ 7 * b ^ 6 +
    60 * μ ^ 6 * a ^ 7 * b ^ 7) *
    μ_pow_eight

/-- The cut logarithm of a multiple of 17 is a multiple of 17. -/
theorem Λ_dvd {x : R8} (h : (17 : R8) ∣ x) : (17 : R8) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨420 * t - 210 * 17 * t ^ 2 + 140 * 17 ^ 2 * t ^ 3 - 105 * 17 ^ 3 * t ^ 4 +
    84 * 17 ^ 4 * t ^ 5 - 70 * 17 ^ 5 * t ^ 6 + 60 * 17 ^ 6 * t ^ 7, ?_⟩
  simp only [Λ]
  ring

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R8) : R8 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R8} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 17.** -/
theorem ℓ_mul {w w' : R8} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (17 : R8) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 17. -/
def LogIs (w L : R8) : Prop := μ ∣ w - 1 ∧ (17 : R8) ∣ ℓ w - L

theorem LogIs.self {w : R8} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R8} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R8} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R8) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R8) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R8} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R8) * L = ((n : ℤ) : R8) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a seventeenth power is zero modulo 17. -/
theorem logIs_pow_seventeen {w : R8} (h : μ ∣ w - 1) : LogIs (w ^ 17) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 17
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 17) = A at ht ⊢
  linear_combination ht

/-! ### The seven vectors -/

/-- The cut logarithm of `η₂¹⁶` modulo 17. -/
def V2 : R8 := ⟨2, 1, 7, 6, 0, 15, 8, 12⟩
/-- The cut logarithm of `η₃¹⁶` modulo 17. -/
def V3 : R8 := ⟨6, 16, 16, 0, 10, 1, 16, 3⟩
/-- The cut logarithm of `η₄¹⁶` modulo 17. -/
def V4 : R8 := ⟨9, 7, 7, 4, 8, 10, 10, 13⟩
/-- The cut logarithm of `η₅¹⁶` modulo 17. -/
def V5 : R8 := ⟨2, 8, 6, 7, 14, 9, 9, 13⟩
/-- The cut logarithm of `η₆¹⁶` modulo 17. -/
def V6 : R8 := ⟨1, 1, 0, 7, 16, 1, 14, 11⟩
/-- The cut logarithm of `η₇¹⁶` modulo 17. -/
def V7 : R8 := ⟨8, 8, 4, 15, 9, 11, 10, 3⟩
/-- The cut logarithm of `η₈¹⁶` modulo 17. -/
def V8 : R8 := ⟨9, 5, 15, 16, 10, 11, 0, 2⟩

set_option Elab.async false

theorem logIs_η2 : LogIs (η2 ^ 16) V2 :=
  ⟨μ_dvd_pow_sixteen_sub_one H2, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η3 : LogIs (η3 ^ 16) V3 :=
  ⟨μ_dvd_pow_sixteen_sub_one H3, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η4 : LogIs (η4 ^ 16) V4 :=
  ⟨μ_dvd_pow_sixteen_sub_one H4, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η5 : LogIs (η5 ^ 16) V5 :=
  ⟨μ_dvd_pow_sixteen_sub_one H5, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η6 : LogIs (η6 ^ 16) V6 :=
  ⟨μ_dvd_pow_sixteen_sub_one H6, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η7 : LogIs (η7 ^ 16) V7 :=
  ⟨μ_dvd_pow_sixteen_sub_one H7, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η8 : LogIs (η8 ^ 16) V8 :=
  ⟨μ_dvd_pow_sixteen_sub_one H8, (seventeen_dvd_iff _).mpr (by decide +kernel)⟩

/-- **The seven vectors are independent modulo 17**: the matrix of their first seven components
is invertible modulo 17, so a combination with coefficients between 0 and 16 that vanishes
modulo 17 has all its coefficients zero. -/
theorem rem_eq_zero {r2 r3 r4 r5 r6 r7 r8 : ℕ} (h2 : r2 < 17) (h3 : r3 < 17) (h4 : r4 < 17)
    (h5 : r5 < 17) (h6 : r6 < 17) (h7 : r7 < 17) (h8 : r8 < 17)
    (h : (17 : R8) ∣ (r2 : ℤ) * V2 + (r3 : ℤ) * V3 + (r4 : ℤ) * V4 + (r5 : ℤ) * V5 +
      (r6 : ℤ) * V6 + (r7 : ℤ) * V7 + (r8 : ℤ) * V8) :
    r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 ∧ r6 = 0 ∧ r7 = 0 ∧ r8 = 0 := by
  obtain ⟨⟨k0, c0⟩, ⟨k1, c1⟩, ⟨k2, c2⟩, ⟨k3, c3⟩, ⟨k4, c4⟩, ⟨k5, c5⟩, ⟨k6, c6⟩, -⟩ :=
    (seventeen_dvd_iff _).mp h
  simp only [add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5,
    intCast_mul_x6, V2, V3, V4, V5, V6, V7, V8] at c0 c1 c2 c3 c4 c5 c6
  -- the columns of the inverse matrix modulo 17
  obtain ⟨m2, e2⟩ : ∃ m : ℤ, (r2 : ℤ) = 17 * m :=
    ⟨15 * k0 + 14 * k1 + 1 * k2 + 15 * k3 + 15 * k4 + 11 * k5 + 15 * k6 -
      (25 * r2 + 43 * r3 + 40 * r4 + 41 * r5 + 35 * r6 + 51 * r7 + 43 * r8), by
      linear_combination 15 * c0 + 14 * c1 + 1 * c2 + 15 * c3 + 15 * c4 + 11 * c5 + 15 * c6⟩
  obtain ⟨m3, e3⟩ : ∃ m : ℤ, (r3 : ℤ) = 17 * m :=
    ⟨13 * k0 + 0 * k1 + 2 * k2 + 0 * k3 + 16 * k4 + 3 * k5 + 0 * k6 -
      (5 * r2 + 16 * r3 + 17 * r4 + 17 * r5 + 16 * r6 + 17 * r7 + 20 * r8), by
      linear_combination 13 * c0 + 0 * c1 + 2 * c2 + 0 * c3 + 16 * c4 + 3 * c5 + 0 * c6⟩
  obtain ⟨m4, e4⟩ : ∃ m : ℤ, (r4 : ℤ) = 17 * m :=
    ⟨4 * k0 + 1 * k1 + 1 * k2 + 14 * k3 + 1 * k4 + 3 * k5 + 1 * k6 -
      (9 * r2 + 5 * r3 + 9 * r4 + 10 * r5 + 8 * r6 + 18 * r7 + 19 * r8), by
      linear_combination 4 * c0 + 1 * c1 + 1 * c2 + 14 * c3 + 1 * c4 + 3 * c5 + 1 * c6⟩
  obtain ⟨m5, e5⟩ : ∃ m : ℤ, (r5 : ℤ) = 17 * m :=
    ⟨16 * k0 + 3 * k1 + 0 * k2 + 0 * k3 + 13 * k4 + 0 * k5 + 2 * k6 -
      (3 * r2 + 18 * r3 + 17 * r4 + 15 * r5 + 15 * r6 + 17 * r7 + 17 * r8), by
      linear_combination 16 * c0 + 3 * c1 + 0 * c2 + 0 * c3 + 13 * c4 + 0 * c5 + 2 * c6⟩
  obtain ⟨m6, e6⟩ : ∃ m : ℤ, (r6 : ℤ) = 17 * m :=
    ⟨2 * k0 + 0 * k1 + 16 * k2 + 3 * k3 + 0 * k4 + 0 * k5 + 13 * k6 -
      (14 * r2 + 28 * r3 + 16 * r4 + 14 * r5 + 12 * r6 + 15 * r7 + 18 * r8), by
      linear_combination 2 * c0 + 0 * c1 + 16 * c2 + 3 * c3 + 0 * c4 + 0 * c5 + 13 * c6⟩
  obtain ⟨m7, e7⟩ : ∃ m : ℤ, (r7 : ℤ) = 17 * m :=
    ⟨14 * k0 + 14 * k1 + 10 * k2 + 14 * k3 + 16 * k4 + 14 * k5 + 13 * k6 -
      (30 * r2 + 50 * r3 + 44 * r4 + 45 * r5 + 34 * r6 + 53 * r7 + 52 * r8), by
      linear_combination 14 * c0 + 14 * c1 + 10 * c2 + 14 * c3 + 16 * c4 + 14 * c5 + 13 * c6⟩
  obtain ⟨m8, e8⟩ : ∃ m : ℤ, (r8 : ℤ) = 17 * m :=
    ⟨0 * k0 + 13 * k1 + 0 * k2 + 2 * k3 + 0 * k4 + 16 * k5 + 3 * k6 -
      (17 * r2 + 16 * r3 + 17 * r4 + 17 * r5 + 5 * r6 + 20 * r7 + 16 * r8), by
      linear_combination 0 * c0 + 13 * c1 + 0 * c2 + 2 * c3 + 0 * c4 + 16 * c5 + 3 * c6⟩
  clear h c0 c1 c2 c3 c4 c5 c6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The lemma on units -/

/-- Seventeen does not divide a unit. -/
theorem not_seventeen_dvd_unit (w : R8ˣ) : ¬ (17 : R8) ∣ (w : R8) := by
  intro h
  have h1 : IsUnit (17 : R8) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (17 : R8) = 6975757441 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 17: `m` is prime to 17. -/
theorem not_dvd_of_unit (w : R8ˣ) {m : ℤ} (h : (17 : R8) ∣ (w : R8) - m) : ¬ (17 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (seventeen_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_seventeen_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 17 ∧ a = q * 17 + r :=
  ⟨a / 17, (a % 17).toNat, by omega, by omega⟩

/-- Splitting the exponents of a word into multiples of 17 and remainders, in any commutative
group. -/
theorem word_split {G : Type*} [CommGroup G] (ε g2 g3 g4 g5 g6 g7 g8 : G)
    (q2 q3 q4 q5 q6 q7 q8 : ℤ) (r2 r3 r4 r5 r6 r7 r8 : ℕ) :
    ε * g2 ^ (q2 * 17 + (r2 : ℤ)) * g3 ^ (q3 * 17 + (r3 : ℤ)) * g4 ^ (q4 * 17 + (r4 : ℤ)) *
        g5 ^ (q5 * 17 + (r5 : ℤ)) * g6 ^ (q6 * 17 + (r6 : ℤ)) * g7 ^ (q7 * 17 + (r7 : ℤ)) *
        g8 ^ (q8 * 17 + (r8 : ℤ)) =
      ε * (g2 ^ q2 * g3 ^ q3 * g4 ^ q4 * g5 ^ q5 * g6 ^ q6 * g7 ^ q7 * g8 ^ q8) ^ 17 *
        (g2 ^ r2 * g3 ^ r3 * g4 ^ r4 * g5 ^ r5 * g6 ^ r6 * g7 ^ r7 * g8 ^ r8) := by
  simp only [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 17 is a
seventeenth power. -/
theorem kummer (u : R8ˣ) (h : ∃ k : ℤ, (17 : R8) ∣ (u : R8) - k) : ∃ v : R8ˣ, u = v ^ 17 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, hε, hu⟩ := unit_eq u
  obtain ⟨q2, r2, hr2, rfl⟩ := exists_quot_rem a2
  obtain ⟨q3, r3, hr3, rfl⟩ := exists_quot_rem a3
  obtain ⟨q4, r4, hr4, rfl⟩ := exists_quot_rem a4
  obtain ⟨q5, r5, hr5, rfl⟩ := exists_quot_rem a5
  obtain ⟨q6, r6, hr6, rfl⟩ := exists_quot_rem a6
  obtain ⟨q7, r7, hr7, rfl⟩ := exists_quot_rem a7
  obtain ⟨q8, r8, hr8, rfl⟩ := exists_quot_rem a8
  -- `u = ε · z¹⁷ · η₂^r₂ ⋯ η₈^r₈`
  obtain ⟨z, hz⟩ : ∃ z : R8ˣ,
      u = ε * z ^ 17 * (H2 ^ r2 * H3 ^ r3 * H4 ^ r4 * H5 ^ r5 * H6 ^ r6 * H7 ^ r7 * H8 ^ r8) :=
    ⟨H2 ^ q2 * H3 ^ q3 * H4 ^ q4 * H5 ^ q5 * H6 ^ q6 * H7 ^ q7 * H8 ^ q8, by rw [hu, word_split]⟩
  have hval : (u : R8) = (ε : R8) * (z : R8) ^ 17 *
      (η2 ^ r2 * η3 ^ r3 * η4 ^ r4 * η5 ^ r5 * η6 ^ r6 * η7 ^ r7 * η8 ^ r8) := by
    rw [hz]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_H2, val_H3, val_H4, val_H5, val_H6,
      val_H7, val_H8]
  -- `u¹⁶ = (z¹⁶)¹⁷ · Π (η_a¹⁶)^r_a` (the sign disappears)
  have hpow : (u : R8) ^ 16 = ((z : R8) ^ 16) ^ 17 *
      ((η2 ^ 16) ^ r2 * (η3 ^ 16) ^ r3 * (η4 ^ 16) ^ r4 * (η5 ^ 16) ^ r5 * (η6 ^ 16) ^ r6 *
        (η7 ^ 16) ^ r7 * (η8 ^ 16) ^ r8) := by
    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u¹⁶`, computed from the factors
  have L : LogIs ((u : R8) ^ 16) ((r2 : ℤ) * V2 + (r3 : ℤ) * V3 + (r4 : ℤ) * V4 +
      (r5 : ℤ) * V5 + (r6 : ℤ) * V6 + (r7 : ℤ) * V7 + (r8 : ℤ) * V8) := by
    rw [hpow]
    exact (logIs_pow_seventeen (μ_dvd_pow_sixteen_sub_one z)).mul_of_zero_left
      (((((((logIs_η2.pow r2).mul (logIs_η3.pow r3)).mul (logIs_η4.pow r4)).mul
        (logIs_η5.pow r5)).mul (logIs_η6.pow r6)).mul (logIs_η7.pow r7)).mul (logIs_η8.pow r8))
  -- and computed from `u ≡ k` modulo 17
  have hk17 : ¬ (17 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (17 : R8) ∣ (u : R8) ^ 16 - (k : R8) ^ 16 := hk.trans (sub_dvd_pow_sub_pow _ _ 16)
  have h2 : (17 : R8) ∣ (k : R8) ^ 16 - 1 := by
    have := seventeen_dvd_intCast (pow_sixteen_sub_one hk17)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (17 : R8) ∣ (u : R8) ^ 16 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (17 : R8) ∣ ℓ ((u : R8) ^ 16) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := rem_eq_zero hr2 hr3 hr4 hr5 hr6 hr7 hr8 h5
  have hε17 : ε ^ 17 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε17]

end Fermat.Seventeen.Eight

#print axioms Fermat.Seventeen.Eight.kummer
