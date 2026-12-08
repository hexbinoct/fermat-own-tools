import Fermat.Thirteen.Six.Units

/-!
# The lemma on units for the numbers with six components

The numbers are the sextuples of integers of `Fermat/Thirteen/Six/Basic.lean`. Everything in
this file is built from whole numbers only: `ℤ`, `ℕ`, the sextuples, and the group of sextuples
that have an inverse. No real numbers, no number fields, no polynomials.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 13 is a
thirteenth power.**

This is classical: it is Kummer's lemma for the regular prime 13. The proof is the classical
one with a logarithm, with the series of the logarithm cut after the fifth term and multiplied
by 60, so that only whole numbers appear.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 13, and `μ⁶ = 13·κ` for a sextuple `κ`
(`μ_pow_six`): modulo 13, a multiple of `μ⁶` is zero. Every number is congruent to a whole
number modulo `μ` (`exists_int_mod_μ`: each `t_k − 2` is a multiple of `μ`), and for a unit that
whole number is prime to 13, so its twelfth power is `1` modulo 13 (Fermat's little theorem,
`pow_twelve_sub_one`): **`w¹² ≡ 1` modulo `μ` for every unit `w`** (`μ_dvd_pow_twelve_sub_one`).

**The cut logarithm.** `Λ x = 60x − 30x² + 20x³ − 15x⁴ + 12x⁵`. Every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 6 (`Λ_add`, an identity that holds in
any commutative ring). So if `μ` divides `x` and `y`, the difference is a multiple of `μ⁶`, hence
of 13 (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1` modulo
`μ`, `ℓ` turns products into sums, modulo 13** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the
bookkeeping). In particular `ℓ(w¹³) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 13 (`Λ_dvd`).

**The five vectors.** For the five units `η₂, …, η₆` of `Units.lean`, `ℓ(η_a¹²)` is computed
modulo 13 (`logIs_η2` … `logIs_η6`): the five sextuples `V₂, …, V₆`. They are independent
modulo 13: whole numbers `r₂, …, r₆` between 0 and 12 with `Σ r_a·V_a ≡ 0` are all zero
(`rem_eq_zero`).

**The lemma on units.** By `unit_eq`, `u = ± z¹³ · η₂^r₂ ⋯ η₆^r₆` with `0 ≤ r_a < 13`. Then
`u¹² = (z¹²)¹³ · Π (η_a¹²)^r_a`, all factors congruent to 1 modulo `μ`, so
`ℓ(u¹²) ≡ Σ r_a·V_a` modulo 13. On the other hand `u ≡ k` modulo 13 with `k` prime to 13, so
`u¹² ≡ k¹² ≡ 1` modulo 13 and `ℓ(u¹²) ≡ 0`. Hence every `r_a` is zero and `u = ± z¹³ = (± z)¹³`.

The numbers `μ`, `κ`, the quotients `(2 − t_k)/μ` and the vectors `V_a` are printed by
`experiments/path_w_log.py`.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Thirteen.Six

/-! ### The number `μ` -/

/-- `μ = 2 − t₁`, of norm 13. -/
def μ : R6 := ⟨-3, -2, -2, -2, -2, -2⟩

/-- `μ⁶ / 13`. -/
def κ : R6 := ⟨-132, -33, -66, -72, -88, -71⟩

theorem μ_eq : μ = 2 - t1 := by decide

theorem Nm_μ : Nm μ = 13 := by decide +kernel

theorem μ_pow_six : μ ^ 6 = 13 * κ := by decide +kernel

/-- `μ` divides 13 (the other factor is the product of the five conjugates of `μ`). -/
theorem μ_dvd_thirteen : μ ∣ (13 : R6) := ⟨adj μ, by decide +kernel⟩

/-- **Every number is congruent to a whole number modulo `μ`**: `2 − t_k` is a multiple of `μ`
for each of the six basis numbers. -/
theorem exists_int_mod_μ (x : R6) : ∃ c : ℤ, μ ∣ x - c := by
  refine ⟨2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5),
    -((x.x0 : R6) * 1 + (x.x1 : R6) * ⟨-1, -2, -2, -2, -2, -2⟩ +
      (x.x2 : R6) * ⟨-1, -2, -4, -4, -3, -4⟩ + (x.x3 : R6) * ⟨-1, -2, -4, -5, -3, -5⟩ +
      (x.x4 : R6) * ⟨-1, -2, -3, -3, -3, -3⟩ + (x.x5 : R6) * ⟨-1, -2, -4, -5, -3, -6⟩), ?_⟩
  simp only [μ]
  r6

/-- **Fermat's little theorem for 13**, by the twelve cases. -/
theorem pow_twelve_sub_one {c : ℤ} (h : ¬ (13 : ℤ) ∣ c) : (13 : ℤ) ∣ c ^ 12 - 1 := by
  have h0 : (13 : ℤ) ∣ c - c % 13 := ⟨c / 13, by omega⟩
  have h1 : (13 : ℤ) ∣ c ^ 12 - (c % 13) ^ 12 := h0.trans (sub_dvd_pow_sub_pow c (c % 13) 12)
  have h2 : c % 13 = 1 ∨ c % 13 = 2 ∨ c % 13 = 3 ∨ c % 13 = 4 ∨ c % 13 = 5 ∨ c % 13 = 6 ∨
      c % 13 = 7 ∨ c % 13 = 8 ∨ c % 13 = 9 ∨ c % 13 = 10 ∨ c % 13 = 11 ∨ c % 13 = 12 := by
    omega
  have h3 : (13 : ℤ) ∣ (c % 13) ^ 12 - 1 := by
    rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 13 is divisible by 13 as a sextuple. -/
theorem thirteen_dvd_intCast {n : ℤ} (h : (13 : ℤ) ∣ n) : (13 : R6) ∣ (n : R6) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R6), by push_cast; ring⟩

/-- **The twelfth power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_twelve_sub_one (w : R6ˣ) : μ ∣ (w : R6) ^ 12 - 1 := by
  obtain ⟨c, hc⟩ := exists_int_mod_μ (w : R6)
  have h13 : ¬ (13 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R6) := μ_dvd_thirteen.trans (thirteen_dvd_intCast h)
    have h2 : μ ∣ (w : R6) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R6) ^ 12 - 1 := by
    have := μ_dvd_thirteen.trans (thirteen_dvd_intCast (pow_twelve_sub_one h13))
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R6) ^ 12 - (c : R6) ^ 12 := hc.trans (sub_dvd_pow_sub_pow _ _ 12)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

/-- Sixty times the series of `log (1 + x)`, cut after the fifth term. -/
def Λ (x : R6) : R6 := 60 * x - 30 * x ^ 2 + 20 * x ^ 3 - 15 * x ^ 4 + 12 * x ^ 5

/-- **The cut logarithm is additive up to terms of degree six**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 6. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R6) :
    Λ (x + y + x * y) - Λ x - Λ y =
      60 * x * y ^ 5 + 150 * x ^ 2 * y ^ 4 + 120 * x ^ 2 * y ^ 5 + 200 * x ^ 3 * y ^ 3 +
        300 * x ^ 3 * y ^ 4 + 120 * x ^ 3 * y ^ 5 + 150 * x ^ 4 * y ^ 2 + 300 * x ^ 4 * y ^ 3 +
        225 * x ^ 4 * y ^ 4 + 60 * x ^ 4 * y ^ 5 + 60 * x ^ 5 * y + 120 * x ^ 5 * y ^ 2 +
        120 * x ^ 5 * y ^ 3 + 60 * x ^ 5 * y ^ 4 + 12 * x ^ 5 * y ^ 5 := by
  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide

/-- For multiples of `μ` the cut logarithm is additive modulo 13: every term of the difference
is a multiple of `μ⁶ = 13·κ`. -/
theorem Λ_add_dvd {x y : R6} (hx : μ ∣ x) (hy : μ ∣ y) :
    (13 : R6) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨κ * (60 * a * b ^ 5 + 150 * a ^ 2 * b ^ 4 + 120 * μ * a ^ 2 * b ^ 5 +
    200 * a ^ 3 * b ^ 3 + 300 * μ * a ^ 3 * b ^ 4 + 120 * μ ^ 2 * a ^ 3 * b ^ 5 +
    150 * a ^ 4 * b ^ 2 + 300 * μ * a ^ 4 * b ^ 3 + 225 * μ ^ 2 * a ^ 4 * b ^ 4 +
    60 * μ ^ 3 * a ^ 4 * b ^ 5 + 60 * a ^ 5 * b + 120 * μ * a ^ 5 * b ^ 2 +
    120 * μ ^ 2 * a ^ 5 * b ^ 3 + 60 * μ ^ 3 * a ^ 5 * b ^ 4 + 12 * μ ^ 4 * a ^ 5 * b ^ 5), ?_⟩
  rw [Λ_add]
  linear_combination (60 * a * b ^ 5 + 150 * a ^ 2 * b ^ 4 + 120 * μ * a ^ 2 * b ^ 5 +
    200 * a ^ 3 * b ^ 3 + 300 * μ * a ^ 3 * b ^ 4 + 120 * μ ^ 2 * a ^ 3 * b ^ 5 +
    150 * a ^ 4 * b ^ 2 + 300 * μ * a ^ 4 * b ^ 3 + 225 * μ ^ 2 * a ^ 4 * b ^ 4 +
    60 * μ ^ 3 * a ^ 4 * b ^ 5 + 60 * a ^ 5 * b + 120 * μ * a ^ 5 * b ^ 2 +
    120 * μ ^ 2 * a ^ 5 * b ^ 3 + 60 * μ ^ 3 * a ^ 5 * b ^ 4 + 12 * μ ^ 4 * a ^ 5 * b ^ 5) *
    μ_pow_six

/-- The cut logarithm of a multiple of 13 is a multiple of 13. -/
theorem Λ_dvd {x : R6} (h : (13 : R6) ∣ x) : (13 : R6) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨60 * t - 30 * 13 * t ^ 2 + 20 * 13 ^ 2 * t ^ 3 - 15 * 13 ^ 3 * t ^ 4 +
    12 * 13 ^ 4 * t ^ 5, ?_⟩
  simp only [Λ]
  ring

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R6) : R6 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R6} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 13.** -/
theorem ℓ_mul {w w' : R6} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (13 : R6) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 13. -/
def LogIs (w L : R6) : Prop := μ ∣ w - 1 ∧ (13 : R6) ∣ ℓ w - L

theorem LogIs.self {w : R6} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R6} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R6} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R6) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R6) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R6} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R6) * L = ((n : ℤ) : R6) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a thirteenth power is zero modulo 13. -/
theorem logIs_pow_thirteen {w : R6} (h : μ ∣ w - 1) : LogIs (w ^ 13) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 13
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 13) = A at ht ⊢
  linear_combination ht

/-! ### The five vectors -/

/-- The cut logarithm of `η₂¹²` modulo 13. -/
def V2 : R6 := ⟨7, 11, 4, 3, 9, 5⟩
/-- The cut logarithm of `η₃¹²` modulo 13. -/
def V3 : R6 := ⟨11, 6, 1, 12, 1, 8⟩
/-- The cut logarithm of `η₄¹²` modulo 13. -/
def V4 : R6 := ⟨12, 5, 2, 7, 12, 1⟩
/-- The cut logarithm of `η₅¹²` modulo 13. -/
def V5 : R6 := ⟨8, 10, 9, 5, 3, 4⟩
/-- The cut logarithm of `η₆¹²` modulo 13. -/
def V6 : R6 := ⟨2, 9, 10, 4, 8, 6⟩

set_option Elab.async false

theorem logIs_η2 : LogIs (η2 ^ 12) V2 :=
  ⟨μ_dvd_pow_twelve_sub_one H2, (thirteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η3 : LogIs (η3 ^ 12) V3 :=
  ⟨μ_dvd_pow_twelve_sub_one H3, (thirteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η4 : LogIs (η4 ^ 12) V4 :=
  ⟨μ_dvd_pow_twelve_sub_one H4, (thirteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η5 : LogIs (η5 ^ 12) V5 :=
  ⟨μ_dvd_pow_twelve_sub_one H5, (thirteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η6 : LogIs (η6 ^ 12) V6 :=
  ⟨μ_dvd_pow_twelve_sub_one H6, (thirteen_dvd_iff _).mpr (by decide +kernel)⟩

/-- **The five vectors are independent modulo 13**: the matrix of their first five components
is invertible modulo 13, so a combination with coefficients between 0 and 12 that vanishes
modulo 13 has all its coefficients zero. -/
theorem rem_eq_zero {r2 r3 r4 r5 r6 : ℕ} (h2 : r2 < 13) (h3 : r3 < 13) (h4 : r4 < 13)
    (h5 : r5 < 13) (h6 : r6 < 13)
    (h : (13 : R6) ∣ (r2 : ℤ) * V2 + (r3 : ℤ) * V3 + (r4 : ℤ) * V4 + (r5 : ℤ) * V5 +
      (r6 : ℤ) * V6) :
    r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 ∧ r6 = 0 := by
  obtain ⟨⟨k0, c0⟩, ⟨k1, c1⟩, ⟨k2, c2⟩, ⟨k3, c3⟩, ⟨k4, c4⟩, -⟩ := (thirteen_dvd_iff _).mp h
  simp only [add_x0, add_x1, add_x2, add_x3, add_x4, intCast_mul_x0, intCast_mul_x1,
    intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, V2, V3, V4, V5, V6] at c0 c1 c2 c3 c4
  -- the columns of the inverse matrix modulo 13
  obtain ⟨m2, e2⟩ : ∃ m : ℤ, (r2 : ℤ) = 13 * m :=
    ⟨3 * k0 + 1 * k1 + 6 * k2 + 1 * k3 + 8 * k4 -
      (10 * r2 + 5 * r3 + 12 * r4 + 9 * r5 + 11 * r6), by
      linear_combination 3 * c0 + 1 * c1 + 6 * c2 + 1 * c3 + 8 * c4⟩
  obtain ⟨m3, e3⟩ : ∃ m : ℤ, (r3 : ℤ) = 13 * m :=
    ⟨8 * k0 + 2 * k1 + 7 * k2 + 10 * k3 + 8 * k4 -
      (16 * r2 + 18 * r3 + 22 * r4 + 17 * r5 + 16 * r6), by
      linear_combination 8 * c0 + 2 * c1 + 7 * c2 + 10 * c3 + 8 * c4⟩
  obtain ⟨m4, e4⟩ : ∃ m : ℤ, (r4 : ℤ) = 13 * m :=
    ⟨5 * k0 + 8 * k1 + 6 * k2 + 11 * k3 + 6 * k4 -
      (18 * r2 + 19 * r3 + 20 * r4 + 19 * r5 + 18 * r6), by
      linear_combination 5 * c0 + 8 * c1 + 6 * c2 + 11 * c3 + 6 * c4⟩
  obtain ⟨m5, e5⟩ : ∃ m : ℤ, (r5 : ℤ) = 13 * m :=
    ⟨7 * k0 + 12 * k1 + 2 * k2 + 0 * k3 + 5 * k4 -
      (18 * r2 + 12 * r3 + 16 * r4 + 16 * r5 + 14 * r6), by
      linear_combination 7 * c0 + 12 * c1 + 2 * c2 + 0 * c3 + 5 * c4⟩
  obtain ⟨m6, e6⟩ : ∃ m : ℤ, (r6 : ℤ) = 13 * m :=
    ⟨5 * k0 + 0 * k1 + 7 * k2 + 12 * k3 + 2 * k4 -
      (9 * r2 + 16 * r3 + 14 * r4 + 13 * r5 + 11 * r6), by
      linear_combination 5 * c0 + 0 * c1 + 7 * c2 + 12 * c3 + 2 * c4⟩
  clear h c0 c1 c2 c3 c4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The lemma on units -/

/-- Thirteen does not divide a unit. -/
theorem not_thirteen_dvd_unit (w : R6ˣ) : ¬ (13 : R6) ∣ (w : R6) := by
  intro h
  have h1 : IsUnit (13 : R6) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (13 : R6) = 4826809 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 13: `m` is prime to 13. -/
theorem not_dvd_of_unit (w : R6ˣ) {m : ℤ} (h : (13 : R6) ∣ (w : R6) - m) : ¬ (13 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (thirteen_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_thirteen_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 13 ∧ a = q * 13 + r :=
  ⟨a / 13, (a % 13).toNat, by omega, by omega⟩

/-- Splitting the exponents of a word into multiples of 13 and remainders, in any commutative
group. -/
theorem word_split {G : Type*} [CommGroup G] (ε g2 g3 g4 g5 g6 : G) (q2 q3 q4 q5 q6 : ℤ)
    (r2 r3 r4 r5 r6 : ℕ) :
    ε * g2 ^ (q2 * 13 + (r2 : ℤ)) * g3 ^ (q3 * 13 + (r3 : ℤ)) * g4 ^ (q4 * 13 + (r4 : ℤ)) *
        g5 ^ (q5 * 13 + (r5 : ℤ)) * g6 ^ (q6 * 13 + (r6 : ℤ)) =
      ε * (g2 ^ q2 * g3 ^ q3 * g4 ^ q4 * g5 ^ q5 * g6 ^ q6) ^ 13 *
        (g2 ^ r2 * g3 ^ r3 * g4 ^ r4 * g5 ^ r5 * g6 ^ r6) := by
  simp only [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 13 is a
thirteenth power. -/
theorem kummer (u : R6ˣ) (h : ∃ k : ℤ, (13 : R6) ∣ (u : R6) - k) : ∃ v : R6ˣ, u = v ^ 13 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ε, a, b, c, d, e, hε, hu⟩ := unit_eq u
  obtain ⟨q2, r2, hr2, rfl⟩ := exists_quot_rem a
  obtain ⟨q3, r3, hr3, rfl⟩ := exists_quot_rem b
  obtain ⟨q4, r4, hr4, rfl⟩ := exists_quot_rem c
  obtain ⟨q5, r5, hr5, rfl⟩ := exists_quot_rem d
  obtain ⟨q6, r6, hr6, rfl⟩ := exists_quot_rem e
  -- `u = ε · z¹³ · η₂^r₂ ⋯ η₆^r₆`
  obtain ⟨z, hz⟩ : ∃ z : R6ˣ,
      u = ε * z ^ 13 * (H2 ^ r2 * H3 ^ r3 * H4 ^ r4 * H5 ^ r5 * H6 ^ r6) :=
    ⟨H2 ^ q2 * H3 ^ q3 * H4 ^ q4 * H5 ^ q5 * H6 ^ q6, by rw [hu, word_split]⟩
  have hval : (u : R6) =
      (ε : R6) * (z : R6) ^ 13 * (η2 ^ r2 * η3 ^ r3 * η4 ^ r4 * η5 ^ r5 * η6 ^ r6) := by
    rw [hz]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_H2, val_H3, val_H4, val_H5, val_H6]
  -- `u¹² = (z¹²)¹³ · Π (η_a¹²)^r_a` (the sign disappears)
  have hpow : (u : R6) ^ 12 = ((z : R6) ^ 12) ^ 13 *
      ((η2 ^ 12) ^ r2 * (η3 ^ 12) ^ r3 * (η4 ^ 12) ^ r4 * (η5 ^ 12) ^ r5 * (η6 ^ 12) ^ r6) := by
    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u¹²`, computed from the factors
  have L : LogIs ((u : R6) ^ 12) ((r2 : ℤ) * V2 + (r3 : ℤ) * V3 + (r4 : ℤ) * V4 +
      (r5 : ℤ) * V5 + (r6 : ℤ) * V6) := by
    rw [hpow]
    exact (logIs_pow_thirteen (μ_dvd_pow_twelve_sub_one z)).mul_of_zero_left
      (((((logIs_η2.pow r2).mul (logIs_η3.pow r3)).mul (logIs_η4.pow r4)).mul
        (logIs_η5.pow r5)).mul (logIs_η6.pow r6))
  -- and computed from `u ≡ k` modulo 13
  have hk13 : ¬ (13 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (13 : R6) ∣ (u : R6) ^ 12 - (k : R6) ^ 12 := hk.trans (sub_dvd_pow_sub_pow _ _ 12)
  have h2 : (13 : R6) ∣ (k : R6) ^ 12 - 1 := by
    have := thirteen_dvd_intCast (pow_twelve_sub_one hk13)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (13 : R6) ∣ (u : R6) ^ 12 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (13 : R6) ∣ ℓ ((u : R6) ^ 12) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := rem_eq_zero hr2 hr3 hr4 hr5 hr6 h5
  have hε13 : ε ^ 13 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε13]

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.kummer
