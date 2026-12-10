import Fermat.Nineteen.Nine.Units

/-!
# The lemma on units for the numbers with nine components

The numbers are the nine-tuples of integers of `Fermat/Nineteen/Nine/Basic.lean`. Everything in
this file is built from whole numbers only: `ℤ`, `ℕ`, the nine-tuples, and the group of
nine-tuples that have an inverse. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 19, of `Fermat/Seventeen/Eight/Kummer.lean` (eight
components, exponent 17) and of `Fermat/Thirteen/Six/Kummer.lean` (six components, exponent 13),
and follows them step by step with the same names.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 19 is a
nineteenth power.**

This is classical: it is Kummer's lemma for the regular prime 19, usually proved with `p`-adic
logarithms or with Bernoulli numbers. The proof here is the classical one with a logarithm, with
the series of the logarithm cut after the eighth term and multiplied by 840, so that only whole
numbers appear.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 19, and `μ⁹ = 19·κ` for a nine-tuple `κ`
(`μ_pow_nine`, in `Basic.lean`): modulo 19, a multiple of `μ⁹` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 19, so its eighteenth power is `1`
modulo 19 (Fermat's little theorem, `pow_eighteen_sub_one`): **`w¹⁸ ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_eighteen_sub_one`).

**The cut logarithm.**
`Λ x = 840x − 420x² + 280x³ − 210x⁴ + 168x⁵ − 140x⁶ + 120x⁷ − 105x⁸`. Every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 9 (`Λ_add`, an identity that holds in
any commutative ring). So if `μ` divides `x` and `y`, the difference is a multiple of `μ⁹`, hence
of 19 (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1` modulo
`μ`, `ℓ` turns products into sums, modulo 19** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the
bookkeeping). In particular `ℓ(w¹⁹) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 19 (`Λ_dvd`).

**The eight vectors.** For the eight units `η₂, …, η₉` of `Units.lean`, `ℓ(η_a¹⁸)` is computed
modulo 19 (`logIs_η2` … `logIs_η9`): the eight nine-tuples `V₂, …, V₉`. They are independent
modulo 19: whole numbers `r₂, …, r₉` between 0 and 18 with `Σ r_a·V_a ≡ 0` are all zero
(`rem_eq_zero`).

**The lemma on units.** By `unit_eq`, `u = ± z¹⁹ · η₂^r₂ ⋯ η₉^r₉` with `0 ≤ r_a < 19`. Then
`u¹⁸ = (z¹⁸)¹⁹ · Π (η_a¹⁸)^r_a`, all factors congruent to 1 modulo `μ`, so
`ℓ(u¹⁸) ≡ Σ r_a·V_a` modulo 19. On the other hand `u ≡ k` modulo 19 with `k` prime to 19, so
`u¹⁸ ≡ k¹⁸ ≡ 1` modulo 19 and `ℓ(u¹⁸) ≡ 0`. Hence every `r_a` is zero and `u = ± z¹⁹ = (± z)¹⁹`.

The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo 19 of the matrix of their
first eight components are printed by `experiments/path_x_log.py 19` (computed outside Lean;
every use of them is checked here).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Nineteen.Nine

/-! ### The number `μ` -/

/-- `μ` divides 19 (19 is `μ⁹` times a unit). -/
theorem μ_dvd_nineteen : μ ∣ (19 : R9) := by
  have h := (μ_dvd_intCast 19).mpr (dvd_refl 19)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 19**, by the eighteen cases. -/
theorem pow_eighteen_sub_one {c : ℤ} (h : ¬ (19 : ℤ) ∣ c) : (19 : ℤ) ∣ c ^ 18 - 1 := by
  have h0 : (19 : ℤ) ∣ c - c % 19 := ⟨c / 19, by omega⟩
  have h1 : (19 : ℤ) ∣ c ^ 18 - (c % 19) ^ 18 := h0.trans (sub_dvd_pow_sub_pow c (c % 19) 18)
  have h2 : c % 19 = 1 ∨ c % 19 = 2 ∨ c % 19 = 3 ∨ c % 19 = 4 ∨ c % 19 = 5 ∨ c % 19 = 6 ∨
      c % 19 = 7 ∨ c % 19 = 8 ∨ c % 19 = 9 ∨ c % 19 = 10 ∨ c % 19 = 11 ∨ c % 19 = 12 ∨ c % 19 = 13 ∨
      c % 19 = 14 ∨ c % 19 = 15 ∨ c % 19 = 16 ∨ c % 19 = 17 ∨ c % 19 = 18 := by
    omega
  have h3 : (19 : ℤ) ∣ (c % 19) ^ 18 - 1 := by
    rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 19 is divisible by 19 as a nine-tuple. -/
theorem nineteen_dvd_intCast {n : ℤ} (h : (19 : ℤ) ∣ n) : (19 : R9) ∣ (n : R9) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R9), by push_cast; ring⟩

/-- **The eighteenth power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_eighteen_sub_one (w : R9ˣ) : μ ∣ (w : R9) ^ 18 - 1 := by
  have hc := μ_dvd_sub (w : R9)
  generalize 2 * sumc (w : R9) = c at hc
  have h19 : ¬ (19 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R9) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R9) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R9) ^ 18 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_eighteen_sub_one h19)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R9) ^ 18 - (c : R9) ^ 18 := hc.trans (sub_dvd_pow_sub_pow _ _ 18)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

/-- 840 times the series of `log (1 + x)`, cut after the eighth term. -/
def Λ (x : R9) : R9 :=
  840 * x - 420 * x ^ 2 + 280 * x ^ 3 - 210 * x ^ 4 + 168 * x ^ 5 - 140 * x ^ 6 + 120 * x ^ 7 -
    105 * x ^ 8

/-- **The cut logarithm is additive up to terms of degree nine**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 9. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R9) :
    Λ (x + y + x * y) - Λ x - Λ y =
      -(840 * x * y ^ 8 + 3360 * x ^ 2 * y ^ 7 + 2940 * x ^ 2 * y ^ 8 + 7840 * x ^ 3 * y ^ 6 +
        13440 * x ^ 3 * y ^ 7 + 5880 * x ^ 3 * y ^ 8 + 11760 * x ^ 4 * y ^ 5 +
        29400 * x ^ 4 * y ^ 6 + 25200 * x ^ 4 * y ^ 7 + 7350 * x ^ 4 * y ^ 8 +
        11760 * x ^ 5 * y ^ 4 + 37632 * x ^ 5 * y ^ 5 + 47040 * x ^ 5 * y ^ 6 +
        26880 * x ^ 5 * y ^ 7 + 5880 * x ^ 5 * y ^ 8 + 7840 * x ^ 6 * y ^ 3 +
        29400 * x ^ 6 * y ^ 4 + 47040 * x ^ 6 * y ^ 5 + 39200 * x ^ 6 * y ^ 6 +
        16800 * x ^ 6 * y ^ 7 + 2940 * x ^ 6 * y ^ 8 + 3360 * x ^ 7 * y ^ 2 +
        13440 * x ^ 7 * y ^ 3 + 25200 * x ^ 7 * y ^ 4 + 26880 * x ^ 7 * y ^ 5 +
        16800 * x ^ 7 * y ^ 6 + 5760 * x ^ 7 * y ^ 7 + 840 * x ^ 7 * y ^ 8 + 840 * x ^ 8 * y +
        2940 * x ^ 8 * y ^ 2 + 5880 * x ^ 8 * y ^ 3 + 7350 * x ^ 8 * y ^ 4 + 5880 * x ^ 8 * y ^ 5 +
        2940 * x ^ 8 * y ^ 6 + 840 * x ^ 8 * y ^ 7 + 105 * x ^ 8 * y ^ 8) := by
  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 19: every term of the difference
is a multiple of `μ⁹ = 19·κ`. -/
theorem Λ_add_dvd {x y : R9} (hx : μ ∣ x) (hy : μ ∣ y) :
    (19 : R9) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨κ * -(840 * a * b ^ 8 + 3360 * a ^ 2 * b ^ 7 + 2940 * μ * a ^ 2 * b ^ 8 +
    7840 * a ^ 3 * b ^ 6 + 13440 * μ * a ^ 3 * b ^ 7 + 5880 * μ ^ 2 * a ^ 3 * b ^ 8 +
    11760 * a ^ 4 * b ^ 5 + 29400 * μ * a ^ 4 * b ^ 6 + 25200 * μ ^ 2 * a ^ 4 * b ^ 7 +
    7350 * μ ^ 3 * a ^ 4 * b ^ 8 + 11760 * a ^ 5 * b ^ 4 + 37632 * μ * a ^ 5 * b ^ 5 +
    47040 * μ ^ 2 * a ^ 5 * b ^ 6 + 26880 * μ ^ 3 * a ^ 5 * b ^ 7 + 5880 * μ ^ 4 * a ^ 5 * b ^ 8 +
    7840 * a ^ 6 * b ^ 3 + 29400 * μ * a ^ 6 * b ^ 4 + 47040 * μ ^ 2 * a ^ 6 * b ^ 5 +
    39200 * μ ^ 3 * a ^ 6 * b ^ 6 + 16800 * μ ^ 4 * a ^ 6 * b ^ 7 + 2940 * μ ^ 5 * a ^ 6 * b ^ 8 +
    3360 * a ^ 7 * b ^ 2 + 13440 * μ * a ^ 7 * b ^ 3 + 25200 * μ ^ 2 * a ^ 7 * b ^ 4 +
    26880 * μ ^ 3 * a ^ 7 * b ^ 5 + 16800 * μ ^ 4 * a ^ 7 * b ^ 6 + 5760 * μ ^ 5 * a ^ 7 * b ^ 7 +
    840 * μ ^ 6 * a ^ 7 * b ^ 8 + 840 * a ^ 8 * b + 2940 * μ * a ^ 8 * b ^ 2 +
    5880 * μ ^ 2 * a ^ 8 * b ^ 3 + 7350 * μ ^ 3 * a ^ 8 * b ^ 4 + 5880 * μ ^ 4 * a ^ 8 * b ^ 5 +
    2940 * μ ^ 5 * a ^ 8 * b ^ 6 + 840 * μ ^ 6 * a ^ 8 * b ^ 7 + 105 * μ ^ 7 * a ^ 8 * b ^ 8), ?_⟩
  rw [Λ_add]
  linear_combination (-(840 * a * b ^ 8 + 3360 * a ^ 2 * b ^ 7 + 2940 * μ * a ^ 2 * b ^ 8 +
    7840 * a ^ 3 * b ^ 6 + 13440 * μ * a ^ 3 * b ^ 7 + 5880 * μ ^ 2 * a ^ 3 * b ^ 8 +
    11760 * a ^ 4 * b ^ 5 + 29400 * μ * a ^ 4 * b ^ 6 + 25200 * μ ^ 2 * a ^ 4 * b ^ 7 +
    7350 * μ ^ 3 * a ^ 4 * b ^ 8 + 11760 * a ^ 5 * b ^ 4 + 37632 * μ * a ^ 5 * b ^ 5 +
    47040 * μ ^ 2 * a ^ 5 * b ^ 6 + 26880 * μ ^ 3 * a ^ 5 * b ^ 7 + 5880 * μ ^ 4 * a ^ 5 * b ^ 8 +
    7840 * a ^ 6 * b ^ 3 + 29400 * μ * a ^ 6 * b ^ 4 + 47040 * μ ^ 2 * a ^ 6 * b ^ 5 +
    39200 * μ ^ 3 * a ^ 6 * b ^ 6 + 16800 * μ ^ 4 * a ^ 6 * b ^ 7 + 2940 * μ ^ 5 * a ^ 6 * b ^ 8 +
    3360 * a ^ 7 * b ^ 2 + 13440 * μ * a ^ 7 * b ^ 3 + 25200 * μ ^ 2 * a ^ 7 * b ^ 4 +
    26880 * μ ^ 3 * a ^ 7 * b ^ 5 + 16800 * μ ^ 4 * a ^ 7 * b ^ 6 + 5760 * μ ^ 5 * a ^ 7 * b ^ 7 +
    840 * μ ^ 6 * a ^ 7 * b ^ 8 + 840 * a ^ 8 * b + 2940 * μ * a ^ 8 * b ^ 2 +
    5880 * μ ^ 2 * a ^ 8 * b ^ 3 + 7350 * μ ^ 3 * a ^ 8 * b ^ 4 + 5880 * μ ^ 4 * a ^ 8 * b ^ 5 +
    2940 * μ ^ 5 * a ^ 8 * b ^ 6 + 840 * μ ^ 6 * a ^ 8 * b ^ 7 + 105 * μ ^ 7 * a ^ 8 * b ^ 8)) *
    μ_pow_nine

/-- The cut logarithm of a multiple of 19 is a multiple of 19. -/
theorem Λ_dvd {x : R9} (h : (19 : R9) ∣ x) : (19 : R9) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨840 * t - 420 * 19 * t ^ 2 + 280 * 19 ^ 2 * t ^ 3 - 210 * 19 ^ 3 * t ^ 4 +
    168 * 19 ^ 4 * t ^ 5 - 140 * 19 ^ 5 * t ^ 6 + 120 * 19 ^ 6 * t ^ 7 - 105 * 19 ^ 7 * t ^ 8, ?_⟩
  simp only [Λ]
  ring

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R9) : R9 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R9} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 19.** -/
theorem ℓ_mul {w w' : R9} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (19 : R9) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 19. -/
def LogIs (w L : R9) : Prop := μ ∣ w - 1 ∧ (19 : R9) ∣ ℓ w - L

theorem LogIs.self {w : R9} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R9} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R9} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R9) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R9) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R9} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R9) * L = ((n : ℤ) : R9) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a nineteenth power is zero modulo 19. -/
theorem logIs_pow_nineteen {w : R9} (h : μ ∣ w - 1) : LogIs (w ^ 19) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 19
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 19) = A at ht ⊢
  linear_combination ht

/-! ### The eight vectors -/

/-- The cut logarithm of `η₂¹⁸` modulo 19. -/
def V2 : R9 := ⟨11, 5, 8, 17, 12, 0, 1, 4, 18⟩
/-- The cut logarithm of `η₃¹⁸` modulo 19. -/
def V3 : R9 := ⟨15, 0, 4, 3, 4, 18, 11, 17, 4⟩
/-- The cut logarithm of `η₄¹⁸` modulo 19. -/
def V4 : R9 := ⟨10, 16, 13, 6, 10, 12, 1, 5, 3⟩
/-- The cut logarithm of `η₅¹⁸` modulo 19. -/
def V5 : R9 := ⟨6, 13, 9, 7, 18, 14, 16, 9, 3⟩
/-- The cut logarithm of `η₆¹⁸` modulo 19. -/
def V6 : R9 := ⟨15, 1, 8, 2, 15, 4, 0, 15, 16⟩
/-- The cut logarithm of `η₇¹⁸` modulo 19. -/
def V7 : R9 := ⟨8, 1, 9, 6, 14, 15, 5, 4, 14⟩
/-- The cut logarithm of `η₈¹⁸` modulo 19. -/
def V8 : R9 := ⟨14, 15, 5, 11, 18, 10, 13, 5, 4⟩
/-- The cut logarithm of `η₉¹⁸` modulo 19. -/
def V9 : R9 := ⟨14, 11, 2, 7, 0, 18, 15, 1, 8⟩

set_option Elab.async false

theorem logIs_η2 : LogIs (η2 ^ 18) V2 :=
  ⟨μ_dvd_pow_eighteen_sub_one H2, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η3 : LogIs (η3 ^ 18) V3 :=
  ⟨μ_dvd_pow_eighteen_sub_one H3, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η4 : LogIs (η4 ^ 18) V4 :=
  ⟨μ_dvd_pow_eighteen_sub_one H4, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η5 : LogIs (η5 ^ 18) V5 :=
  ⟨μ_dvd_pow_eighteen_sub_one H5, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η6 : LogIs (η6 ^ 18) V6 :=
  ⟨μ_dvd_pow_eighteen_sub_one H6, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η7 : LogIs (η7 ^ 18) V7 :=
  ⟨μ_dvd_pow_eighteen_sub_one H7, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η8 : LogIs (η8 ^ 18) V8 :=
  ⟨μ_dvd_pow_eighteen_sub_one H8, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

theorem logIs_η9 : LogIs (η9 ^ 18) V9 :=
  ⟨μ_dvd_pow_eighteen_sub_one H9, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩

/-- **The eight vectors are independent modulo 19**: the matrix of their first eight components
is invertible modulo 19, so a combination with coefficients between 0 and 18 that vanishes
modulo 19 has all its coefficients zero. -/
theorem rem_eq_zero {r2 r3 r4 r5 r6 r7 r8 r9 : ℕ} (h2 : r2 < 19) (h3 : r3 < 19) (h4 : r4 < 19)
    (h5 : r5 < 19) (h6 : r6 < 19) (h7 : r7 < 19) (h8 : r8 < 19) (h9 : r9 < 19)
    (h : (19 : R9) ∣ (r2 : ℤ) * V2 + (r3 : ℤ) * V3 + (r4 : ℤ) * V4 + (r5 : ℤ) * V5 + (r6 : ℤ) * V6 +
      (r7 : ℤ) * V7 + (r8 : ℤ) * V8 + (r9 : ℤ) * V9) :
    r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 ∧ r6 = 0 ∧ r7 = 0 ∧ r8 = 0 ∧ r9 = 0 := by
  obtain ⟨⟨k0, c0⟩, ⟨k1, c1⟩, ⟨k2, c2⟩, ⟨k3, c3⟩, ⟨k4, c4⟩, ⟨k5, c5⟩, ⟨k6, c6⟩, ⟨k7, c7⟩, -⟩ :=
    (nineteen_dvd_iff _).mp h
  simp only [add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5, intCast_mul_x6,
    intCast_mul_x7, V2, V3, V4, V5, V6, V7, V8, V9] at c0 c1 c2 c3 c4 c5 c6 c7
  -- the columns of the inverse matrix modulo 19
  obtain ⟨m2, e2⟩ : ∃ m : ℤ, (r2 : ℤ) = 19 * m :=
    ⟨9 * k0 + 3 * k1 + 3 * k2 + 3 * k3 + 4 * k4 + 3 * k5 + 18 * k6 + 3 * k7 -
      (14 * r2 + 25 * r3 + 16 * r4 + 30 * r5 + 15 * r6 + 17 * r7 + 30 * r8 + 27 * r9), by
      linear_combination 9 * c0 + 3 * c1 + 3 * c2 + 3 * c3 + 4 * c4 + 3 * c5 + 18 * c6 + 3 * c7⟩
  obtain ⟨m3, e3⟩ : ∃ m : ℤ, (r3 : ℤ) = 19 * m :=
    ⟨15 * k0 + 0 * k1 + 16 * k2 + 6 * k3 + 0 * k4 + 0 * k5 + 0 * k6 + 1 * k7 -
      (21 * r2 + 17 * r3 + 21 * r4 + 15 * r5 + 20 * r6 + 16 * r7 + 19 * r8 + 15 * r9), by
      linear_combination 15 * c0 + 0 * c1 + 16 * c2 + 6 * c3 + 0 * c4 + 0 * c5 + 0 * c6 + 1 * c7⟩
  obtain ⟨m4, e4⟩ : ∃ m : ℤ, (r4 : ℤ) = 19 * m :=
    ⟨16 * k0 + 6 * k1 + 0 * k2 + 0 * k3 + 0 * k4 + 1 * k5 + 0 * k6 + 15 * k7 -
      (14 * r2 + 27 * r3 + 18 * r4 + 17 * r5 + 25 * r6 + 11 * r7 + 21 * r8 + 17 * r9), by
      linear_combination 16 * c0 + 6 * c1 + 0 * c2 + 0 * c3 + 0 * c4 + 1 * c5 + 0 * c6 + 15 * c7⟩
  obtain ⟨m5, e5⟩ : ∃ m : ℤ, (r5 : ℤ) = 19 * m :=
    ⟨0 * k0 + 1 * k1 + 0 * k2 + 15 * k3 + 0 * k4 + 16 * k5 + 6 * k6 + 0 * k7 -
      (14 * r2 + 21 * r3 + 16 * r4 + 23 * r5 + 5 * r6 + 19 * r7 + 22 * r8 + 26 * r9), by
      linear_combination 0 * c0 + 1 * c1 + 0 * c2 + 15 * c3 + 0 * c4 + 16 * c5 + 6 * c6 + 0 * c7⟩
  obtain ⟨m6, e6⟩ : ∃ m : ℤ, (r6 : ℤ) = 19 * m :=
    ⟨18 * k0 + 14 * k1 + 18 * k2 + 15 * k3 + 5 * k4 + 18 * k5 + 18 * k6 + 18 * k7 -
      (43 * r2 + 65 * r3 + 58 * r4 + 71 * r5 + 46 * r6 + 48 * r7 + 69 * r8 + 61 * r9), by
      linear_combination 18 * c0 + 14 * c1 + 18 * c2 + 15 * c3 + 5 * c4 + 18 * c5 + 18 * c6 +
        18 * c7⟩
  obtain ⟨m7, e7⟩ : ∃ m : ℤ, (r7 : ℤ) = 19 * m :=
    ⟨1 * k0 + 0 * k1 + 15 * k2 + 0 * k3 + 16 * k4 + 6 * k5 + 0 * k6 + 0 * k7 -
      (17 * r2 + 13 * r3 + 23 * r4 + 27 * r5 + 21 * r6 + 24 * r7 + 23 * r8 + 8 * r9), by
      linear_combination 1 * c0 + 0 * c1 + 15 * c2 + 0 * c3 + 16 * c4 + 6 * c5 + 0 * c6 + 0 * c7⟩
  obtain ⟨m8, e8⟩ : ∃ m : ℤ, (r8 : ℤ) = 19 * m :=
    ⟨4 * k0 + 1 * k1 + 10 * k2 + 4 * k3 + 4 * k4 + 4 * k5 + 5 * k6 + 4 * k7 -
      (14 * r2 + 17 * r3 + 17 * r4 + 21 * r5 + 15 * r6 + 16 * r7 + 19 * r8 + 14 * r9), by
      linear_combination 4 * c0 + 1 * c1 + 10 * c2 + 4 * c3 + 4 * c4 + 4 * c5 + 5 * c6 + 4 * c7⟩
  obtain ⟨m9, e9⟩ : ∃ m : ℤ, (r9 : ℤ) = 19 * m :=
    ⟨0 * k0 + 0 * k1 + 1 * k2 + 0 * k3 + 15 * k4 + 0 * k5 + 16 * k6 + 6 * k7 -
      (12 * r2 + 18 * r3 + 11 * r4 + 31 * r5 + 17 * r6 + 17 * r7 + 27 * r8 + 13 * r9), by
      linear_combination 0 * c0 + 0 * c1 + 1 * c2 + 0 * c3 + 15 * c4 + 0 * c5 + 16 * c6 + 6 * c7⟩
  clear h c0 c1 c2 c3 c4 c5 c6 c7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The lemma on units -/

/-- Nineteen does not divide a unit. -/
theorem not_nineteen_dvd_unit (w : R9ˣ) : ¬ (19 : R9) ∣ (w : R9) := by
  intro h
  have h1 : IsUnit (19 : R9) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (19 : R9) = 322687697779 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 19: `m` is prime to 19. -/
theorem not_dvd_of_unit (w : R9ˣ) {m : ℤ} (h : (19 : R9) ∣ (w : R9) - m) : ¬ (19 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (nineteen_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_nineteen_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 19 ∧ a = q * 19 + r :=
  ⟨a / 19, (a % 19).toNat, by omega, by omega⟩

/-- Splitting the exponents of a word into multiples of 19 and remainders, in any commutative
group. -/
theorem word_split {G : Type*} [CommGroup G] (ε g2 g3 g4 g5 g6 g7 g8 g9 : G)
    (q2 q3 q4 q5 q6 q7 q8 q9 : ℤ) (r2 r3 r4 r5 r6 r7 r8 r9 : ℕ) :
    ε * g2 ^ (q2 * 19 + (r2 : ℤ)) * g3 ^ (q3 * 19 + (r3 : ℤ)) * g4 ^ (q4 * 19 + (r4 : ℤ)) *
        g5 ^ (q5 * 19 + (r5 : ℤ)) * g6 ^ (q6 * 19 + (r6 : ℤ)) * g7 ^ (q7 * 19 + (r7 : ℤ)) *
        g8 ^ (q8 * 19 + (r8 : ℤ)) * g9 ^ (q9 * 19 + (r9 : ℤ)) =
      ε * (g2 ^ q2 * g3 ^ q3 * g4 ^ q4 * g5 ^ q5 * g6 ^ q6 * g7 ^ q7 * g8 ^ q8 * g9 ^ q9) ^ 19 *
        (g2 ^ r2 * g3 ^ r3 * g4 ^ r4 * g5 ^ r5 * g6 ^ r6 * g7 ^ r7 * g8 ^ r8 * g9 ^ r9) := by
  simp only [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 19 is a
nineteenth power. -/
theorem kummer (u : R9ˣ) (h : ∃ k : ℤ, (19 : R9) ∣ (u : R9) - k) : ∃ v : R9ˣ, u = v ^ 19 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, a9, hε, hu⟩ := unit_eq u
  obtain ⟨q2, r2, hr2, rfl⟩ := exists_quot_rem a2
  obtain ⟨q3, r3, hr3, rfl⟩ := exists_quot_rem a3
  obtain ⟨q4, r4, hr4, rfl⟩ := exists_quot_rem a4
  obtain ⟨q5, r5, hr5, rfl⟩ := exists_quot_rem a5
  obtain ⟨q6, r6, hr6, rfl⟩ := exists_quot_rem a6
  obtain ⟨q7, r7, hr7, rfl⟩ := exists_quot_rem a7
  obtain ⟨q8, r8, hr8, rfl⟩ := exists_quot_rem a8
  obtain ⟨q9, r9, hr9, rfl⟩ := exists_quot_rem a9
  -- `u = ε · z¹⁹ · η₂^r₂ ⋯ η₉^r₉`
  obtain ⟨z, hz⟩ : ∃ z : R9ˣ,
      u = ε * z ^ 19 * (H2 ^ r2 * H3 ^ r3 * H4 ^ r4 * H5 ^ r5 * H6 ^ r6 * H7 ^ r7 * H8 ^ r8 *
        H9 ^ r9) :=
    ⟨H2 ^ q2 * H3 ^ q3 * H4 ^ q4 * H5 ^ q5 * H6 ^ q6 * H7 ^ q7 * H8 ^ q8 * H9 ^ q9,
      by rw [hu, word_split]⟩
  have hval : (u : R9) = (ε : R9) * (z : R9) ^ 19 *
      (η2 ^ r2 * η3 ^ r3 * η4 ^ r4 * η5 ^ r5 * η6 ^ r6 * η7 ^ r7 * η8 ^ r8 * η9 ^ r9) := by
    rw [hz]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_H2, val_H3, val_H4, val_H5, val_H6,
      val_H7, val_H8, val_H9]
  -- `u¹⁸ = (z¹⁸)¹⁹ · Π (η_a¹⁸)^r_a` (the sign disappears)
  have hpow : (u : R9) ^ 18 = ((z : R9) ^ 18) ^ 19 *
      ((η2 ^ 18) ^ r2 * (η3 ^ 18) ^ r3 * (η4 ^ 18) ^ r4 * (η5 ^ 18) ^ r5 * (η6 ^ 18) ^ r6 *
        (η7 ^ 18) ^ r7 * (η8 ^ 18) ^ r8 * (η9 ^ 18) ^ r9) := by
    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u¹⁸`, computed from the factors
  have L : LogIs ((u : R9) ^ 18) ((r2 : ℤ) * V2 + (r3 : ℤ) * V3 + (r4 : ℤ) * V4 + (r5 : ℤ) * V5 +
      (r6 : ℤ) * V6 + (r7 : ℤ) * V7 + (r8 : ℤ) * V8 + (r9 : ℤ) * V9) := by
    rw [hpow]
    exact (logIs_pow_nineteen (μ_dvd_pow_eighteen_sub_one z)).mul_of_zero_left
      ((((((((logIs_η2.pow r2).mul (logIs_η3.pow r3)).mul (logIs_η4.pow r4)).mul
        (logIs_η5.pow r5)).mul (logIs_η6.pow r6)).mul (logIs_η7.pow r7)).mul (logIs_η8.pow r8)).mul
        (logIs_η9.pow r9))
  -- and computed from `u ≡ k` modulo 19
  have hk19 : ¬ (19 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (19 : R9) ∣ (u : R9) ^ 18 - (k : R9) ^ 18 := hk.trans (sub_dvd_pow_sub_pow _ _ 18)
  have h2 : (19 : R9) ∣ (k : R9) ^ 18 - 1 := by
    have := nineteen_dvd_intCast (pow_eighteen_sub_one hk19)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (19 : R9) ∣ (u : R9) ^ 18 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (19 : R9) ∣ ℓ ((u : R9) ^ 18) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    rem_eq_zero hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 h5
  have hε19 : ε ^ 19 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε19]

end Fermat.Nineteen.Nine

#print axioms Fermat.Nineteen.Nine.kummer
