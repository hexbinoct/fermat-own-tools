import Fermat.Seven.Triple.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# The units of the numbers with three components, and the lemma on units

The numbers are the triples of integers of `Fermat/Seven/Triple/Basic.lean`
(`(a, b, c) = a·t₁ + b·t₂ + c·t₃`, with `1 = (−1, −1, −1)`). Everything in this file is built
from whole numbers only: `ℤ`, `ℕ`, the triples, and the group of triples that have an inverse.
No real numbers, no number fields, no polynomials, no logarithms.

## What is proved

* **`unit_eq`: every number with an inverse is `± t₁^a · t₂^b`** with integers `a`, `b`.
* **`kummer` (the lemma on units): a unit that is a whole number modulo 7 is a seventh power.**

Both are classical. In the usual language the first says that `t₁, t₂` are fundamental units of
the real cubic field of conductor 7 (Dirichlet's unit theorem plus the determination of the
fundamental units), and the second is Kummer's lemma for the regular prime 7. Neither theorem
is used; the proofs below are finite.

## How

**The reduction identity** (`reduction_identity`). With the three units
`s₀ = (0, 1, 1) = t₂⁻¹`, `s₁ = (1, 0, 1) = t₁t₂`, `s₂ = (1, 1, 0) = t₁⁻¹` (the three conjugates
of one number) and the trace form `T` of `Basic.lean`, for all triples `u`, `y`:

    T(u)·T(y) + Σ_j [T(u·s_j) − T(u)]·T(s_j·y) = 21·T(u·y).

It is an identity between integer polynomials in six variables, proved by `ring`. It was found
by computation (`experiments/path_u_three.py`, item 5), on the model of the identity with
multiplier 64000 for five components (`Fermat/Zeta11/RealUnits.lean`).

**Reduced units are small** (`T_mul_T_le`, `small_or_small`). If `u·v = 1` and none of the
three `s_j` lowers `T(u)`, every term on the left with `y = v` is `≥ 0`, and `T(1) = 3`, so
`T(u)·T(v) ≤ 63`: one of `T(u)`, `T(v)` is at most 7.

**The list** (`small_mem`). `T(x) ≥ a² + b² + c²`, so `T(x) ≤ 7` leaves 125 triples, and a
finite check (`small_table`, by `decide`) leaves, apart from zero, the fourteen triples
`±1, ±t₁, ±t₂, ±t₃, ±s₀, ±s₁, ±s₂`, each visibly `± t₁^a t₂^b`.

**All units** (`unit_eq`). Induction on `T(u)`: if some `s_j` lowers `T`, multiply by it and
use the induction hypothesis; otherwise `u` or `u⁻¹` is on the list.

**The lemma on units** (`kummer`). Write `u = ± w⁷ · t₁^r · t₂^s` with `0 ≤ r, s < 7`.
A seventh power is a whole number modulo 7 (`pow_seven_int`: `(X + Y)⁷ − X⁷ − Y⁷` is `7` times
an explicit expression, and `t_i⁷ ≡ 2`), and that whole number is prime to 7 when the base is
a unit (`not_dvd_of_unit`). So `t₁^r · t₂^s` is a whole number modulo 7 as well, that is, its
three components are congruent modulo 7; among the 49 products that happens only for
`r = s = 0` (`pow_table`, by `decide`). Hence `u = ± w⁷ = (± w)⁷`.
-/

namespace Fermat.Seven.Triple

/-! ### The reduction identity -/

/-- The unit `t₁t₃ = t₂⁻¹`. -/
def s0 : R3 := ⟨0, 1, 1⟩
/-- The unit `t₁t₂`, the conjugate of `s0`. -/
def s1 : R3 := ⟨1, 0, 1⟩
/-- The unit `t₂t₃ = t₁⁻¹`, the second conjugate of `s0`. -/
def s2 : R3 := ⟨1, 1, 0⟩

theorem sh_s0 : sh s0 = s1 := by decide
theorem sh_s1 : sh s1 = s2 := by decide
theorem sh_s2 : sh s2 = s0 := by decide
theorem t1_mul_s2 : t1 * s2 = 1 := by decide
theorem t2_mul_s0 : t2 * s0 = 1 := by decide
theorem s1_eq : s1 = t1 * t2 := by decide
theorem T_s0 : T s0 = 6 := by decide

/-- **The reduction identity**, with multiplier 21: an identity between integer polynomials in
the six components of `u` and `y`. -/
theorem reduction_identity (u y : R3) :
    T u * T y + (T (u * s0) - T u) * T (s0 * y) + (T (u * s1) - T u) * T (s1 * y) +
      (T (u * s2) - T u) * T (s2 * y) = 21 * T (u * y) := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨d, e, f⟩ := y
  simp only [T, s0, s1, s2, mul_a, mul_b, mul_c]
  ring

/-- **Reduced units are small**: if none of the three units `s_j` lowers `T u`, then
`T u · T u⁻¹ ≤ 63`. -/
theorem T_mul_T_le {u v : R3} (huv : u * v = 1) (h0 : T u ≤ T (u * s0))
    (h1 : T u ≤ T (u * s1)) (h2 : T u ≤ T (u * s2)) : T u * T v ≤ 63 := by
  have h := reduction_identity u v
  rw [huv, T_one] at h
  have a0 := mul_nonneg (sub_nonneg.2 h0) (T_nonneg (s0 * v))
  have a1 := mul_nonneg (sub_nonneg.2 h1) (T_nonneg (s1 * v))
  have a2 := mul_nonneg (sub_nonneg.2 h2) (T_nonneg (s2 * v))
  linarith

/-- So one of `T u`, `T u⁻¹` is at most 7. -/
theorem small_or_small {u v : R3} (huv : u * v = 1) (h0 : T u ≤ T (u * s0))
    (h1 : T u ≤ T (u * s1)) (h2 : T u ≤ T (u * s2)) : T u ≤ 7 ∨ T v ≤ 7 := by
  have h := T_mul_T_le huv h0 h1 h2
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  nlinarith [hcon.1, hcon.2]

/-! ### The numbers with `T ≤ 7` -/

/-- Up to sign, the numbers with `0 < T ≤ 7`. -/
def smallList : List R3 := [1, t1, t2, t3, s0, s1, s2]

/-- The 125 triples with components between `−2` and `2`. -/
theorem small_table : ∀ i j k : Fin 5,
    T ⟨(i : ℤ) - 2, (j : ℤ) - 2, (k : ℤ) - 2⟩ ≤ 7 →
      (⟨(i : ℤ) - 2, (j : ℤ) - 2, (k : ℤ) - 2⟩ : R3) = 0 ∨
      (⟨(i : ℤ) - 2, (j : ℤ) - 2, (k : ℤ) - 2⟩ : R3) ∈ smallList ∨
      -(⟨(i : ℤ) - 2, (j : ℤ) - 2, (k : ℤ) - 2⟩ : R3) ∈ smallList := by
  decide +kernel

theorem exists_fin_five {a : ℤ} (h : a ^ 2 ≤ 7) : ∃ i : Fin 5, a = (i : ℤ) - 2 := by
  have h1 : -2 ≤ a := by nlinarith
  have h2 : a ≤ 2 := by nlinarith
  exact ⟨⟨(a + 2).toNat, by omega⟩, by simp only; omega⟩

/-- **The list**: a number with `0 < T ≤ 7` is, up to sign, one of
`1, t₁, t₂, t₃, s₀, s₁, s₂`. -/
theorem small_mem {x : R3} (h : T x ≤ 7) (hx : x ≠ 0) : x ∈ smallList ∨ -x ∈ smallList := by
  have e := T_eq x
  obtain ⟨i, hi⟩ := exists_fin_five (a := x.a) (by
    nlinarith [sq_nonneg x.b, sq_nonneg x.c, sq_nonneg (x.a - x.b), sq_nonneg (x.b - x.c),
      sq_nonneg (x.c - x.a)])
  obtain ⟨j, hj⟩ := exists_fin_five (a := x.b) (by
    nlinarith [sq_nonneg x.a, sq_nonneg x.c, sq_nonneg (x.a - x.b), sq_nonneg (x.b - x.c),
      sq_nonneg (x.c - x.a)])
  obtain ⟨k, hk⟩ := exists_fin_five (a := x.c) (by
    nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg (x.a - x.b), sq_nonneg (x.b - x.c),
      sq_nonneg (x.c - x.a)])
  obtain ⟨a, b, c⟩ := x
  simp only at hi hj hk
  subst hi hj hk
  exact (small_table i j k h).resolve_left hx

/-! ### The group of units -/

/-- The unit `t₁`, with inverse `s₂`. -/
def τ₁ : R3ˣ := ⟨t1, s2, by decide, by decide⟩
/-- The unit `t₂`, with inverse `s₀`. -/
def τ₂ : R3ˣ := ⟨t2, s0, by decide, by decide⟩

@[simp] theorem val_τ₁ : (τ₁ : R3) = t1 := rfl
@[simp] theorem val_τ₂ : (τ₂ : R3) = t2 := rfl

/-- A unit of the form `± t₁^a · t₂^b`. -/
def IsStd (u : R3ˣ) : Prop :=
  ∃ (ε : R3ˣ) (a b : ℤ), (ε = 1 ∨ ε = -1) ∧ u = ε * τ₁ ^ a * τ₂ ^ b

theorem isStd_one : IsStd 1 := ⟨1, 0, 0, Or.inl rfl, by simp⟩

theorem isStd_neg_one : IsStd (-1) := ⟨-1, 0, 0, Or.inr rfl, by simp⟩

theorem isStd_τ₁ : IsStd τ₁ := ⟨1, 1, 0, Or.inl rfl, by simp⟩

theorem isStd_τ₂ : IsStd τ₂ := ⟨1, 0, 1, Or.inl rfl, by simp⟩

theorem sign_mul_sign {ε ε' : R3ˣ} (h : ε = 1 ∨ ε = -1) (h' : ε' = 1 ∨ ε' = -1) :
    ε * ε' = 1 ∨ ε * ε' = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

theorem isStd_mul {u v : R3ˣ} (hu : IsStd u) (hv : IsStd v) : IsStd (u * v) := by
  obtain ⟨ε, a, b, hε, rfl⟩ := hu
  obtain ⟨ε', a', b', hε', rfl⟩ := hv
  refine ⟨ε * ε', a + a', b + b', sign_mul_sign hε hε', ?_⟩
  rw [zpow_add, zpow_add, mul_mul_mul_comm, mul_mul_mul_comm ε]

theorem isStd_inv {u : R3ˣ} (hu : IsStd u) : IsStd u⁻¹ := by
  obtain ⟨ε, a, b, hε, rfl⟩ := hu
  have hεε : ε⁻¹ = ε := by
    rcases hε with rfl | rfl <;> simp
  refine ⟨ε, -a, -b, hε, ?_⟩
  rw [mul_inv, mul_inv, zpow_neg, zpow_neg, hεε]

theorem isStd_neg {u : R3ˣ} (hu : IsStd u) : IsStd (-u) := by
  have h := isStd_mul isStd_neg_one hu
  rwa [neg_one_mul] at h

/-- Each number of the list is `t₁^a · t₂^b`. -/
theorem isStd_of_mem {u : R3ˣ} (h : (u : R3) ∈ smallList) : IsStd u := by
  simp only [smallList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · have e : u = 1 := Units.ext h
    rw [e]; exact isStd_one
  · have e : u = τ₁ := Units.ext h
    rw [e]; exact isStd_τ₁
  · have e : u = τ₂ := Units.ext h
    rw [e]; exact isStd_τ₂
  · have e : u = (τ₁ * τ₂)⁻¹ := Units.ext (h.trans (by decide))
    rw [e]; exact isStd_inv (isStd_mul isStd_τ₁ isStd_τ₂)
  · have e : u = τ₂⁻¹ := Units.ext h
    rw [e]; exact isStd_inv isStd_τ₂
  · have e : u = τ₁ * τ₂ := Units.ext (h.trans (by decide))
    rw [e]; exact isStd_mul isStd_τ₁ isStd_τ₂
  · have e : u = τ₁⁻¹ := Units.ext h
    rw [e]; exact isStd_inv isStd_τ₁

/-- A unit with `T ≤ 7` is `± t₁^a · t₂^b`. -/
theorem isStd_of_small {u : R3ˣ} (h : T (u : R3) ≤ 7) : IsStd u := by
  rcases small_mem h u.ne_zero with h1 | h1
  · exact isStd_of_mem h1
  · have h2 : IsStd (-u) := isStd_of_mem (u := -u) h1
    have h3 := isStd_neg h2
    rwa [neg_neg] at h3

/-- The induction: units with `T ≤ n`. -/
theorem isStd_aux (n : ℕ) : ∀ u : R3ˣ, T (u : R3) ≤ n → IsStd u := by
  induction n with
  | zero =>
    intro u h
    exact isStd_of_small (h.trans (by norm_num))
  | succ n ih =>
    intro u h
    push_cast at h
    by_cases h0 : T ((u : R3) * s0) < T (u : R3)
    · have h' : IsStd (u * τ₂⁻¹) := ih (u * τ₂⁻¹) (by
        have e : ((u * τ₂⁻¹ : R3ˣ) : R3) = (u : R3) * s0 := rfl
        rw [e]; omega)
      have e : u = u * τ₂⁻¹ * τ₂ := (inv_mul_cancel_right u τ₂).symm
      rw [e]; exact isStd_mul h' isStd_τ₂
    by_cases h1 : T ((u : R3) * s1) < T (u : R3)
    · have h' : IsStd (u * (τ₁ * τ₂)) := ih (u * (τ₁ * τ₂)) (by
        have e : ((u * (τ₁ * τ₂) : R3ˣ) : R3) = (u : R3) * s1 := by
          rw [s1_eq]; rfl
        rw [e]; omega)
      have e : u = u * (τ₁ * τ₂) * (τ₁ * τ₂)⁻¹ := (mul_inv_cancel_right u (τ₁ * τ₂)).symm
      rw [e]; exact isStd_mul h' (isStd_inv (isStd_mul isStd_τ₁ isStd_τ₂))
    by_cases h2 : T ((u : R3) * s2) < T (u : R3)
    · have h' : IsStd (u * τ₁⁻¹) := ih (u * τ₁⁻¹) (by
        have e : ((u * τ₁⁻¹ : R3ˣ) : R3) = (u : R3) * s2 := rfl
        rw [e]; omega)
      have e : u = u * τ₁⁻¹ * τ₁ := (inv_mul_cancel_right u τ₁).symm
      rw [e]; exact isStd_mul h' isStd_τ₁
    rcases small_or_small (u.mul_inv) (not_lt.mp h0) (not_lt.mp h1) (not_lt.mp h2) with hs | hs
    · exact isStd_of_small hs
    · have h3 := isStd_inv (isStd_of_small (u := u⁻¹) hs)
      rwa [inv_inv] at h3

/-- **Every number with an inverse is `± t₁^a · t₂^b`.** -/
theorem unit_eq (u : R3ˣ) :
    ∃ (ε : R3ˣ) (a b : ℤ), (ε = 1 ∨ ε = -1) ∧ u = ε * τ₁ ^ a * τ₂ ^ b :=
  isStd_aux (T (u : R3)).toNat u (by have := T_nonneg (u : R3); omega)

/-! ### Seventh powers modulo 7 -/

/-- In any commutative ring, `(X + Y)⁷ − X⁷ − Y⁷` is `7` times an explicit expression. -/
theorem add_pow_seven {R : Type*} [CommRing R] (X Y : R) :
    (X + Y) ^ 7 = X ^ 7 + Y ^ 7 + 7 * (X * Y * (X + Y) * (X ^ 2 + X * Y + Y ^ 2) ^ 2) := by
  ring

theorem pow_seven_int_add {x y : R3} (hx : ∃ m : ℤ, (7 : R3) ∣ x ^ 7 - m)
    (hy : ∃ m : ℤ, (7 : R3) ∣ y ^ 7 - m) : ∃ m : ℤ, (7 : R3) ∣ (x + y) ^ 7 - m := by
  obtain ⟨m, d, hd⟩ := hx
  obtain ⟨m', d', hd'⟩ := hy
  refine ⟨m + m', d + d' + x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2, ?_⟩
  rw [add_pow_seven]
  push_cast
  linear_combination hd + hd'

theorem t1_pow_seven : (7 : R3) ∣ t1 ^ 7 - 2 := (seven_dvd_iff _).mpr (by decide +kernel)
theorem t2_pow_seven : (7 : R3) ∣ t2 ^ 7 - 2 := (seven_dvd_iff _).mpr (by decide +kernel)
theorem t3_pow_seven : (7 : R3) ∣ t3 ^ 7 - 2 := (seven_dvd_iff _).mpr (by decide +kernel)

theorem pow_seven_int_mul (n : ℤ) {t : R3} (ht : (7 : R3) ∣ t ^ 7 - 2) :
    ∃ m : ℤ, (7 : R3) ∣ ((n : R3) * t) ^ 7 - m := by
  obtain ⟨d, hd⟩ := ht
  refine ⟨2 * n ^ 7, (n : R3) ^ 7 * d, ?_⟩
  push_cast
  linear_combination (n : R3) ^ 7 * hd

/-- **A seventh power is a whole number modulo 7.** -/
theorem pow_seven_int (x : R3) : ∃ m : ℤ, (7 : R3) ∣ x ^ 7 - m := by
  have h := pow_seven_int_add (pow_seven_int_add (pow_seven_int_mul x.a t1_pow_seven)
    (pow_seven_int_mul x.b t2_pow_seven)) (pow_seven_int_mul x.c t3_pow_seven)
  rwa [← eq_components x] at h

/-- Seven does not divide a unit. -/
theorem not_seven_dvd_unit (w : R3ˣ) : ¬ (7 : R3) ∣ (w : R3) := by
  intro h
  have h1 : IsUnit (7 : R3) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (7 : R3) = 343 := by decide
  omega

/-- A unit that is congruent to the whole number `m` modulo 7: `m` is prime to 7. -/
theorem not_dvd_of_unit (w : R3ˣ) {m : ℤ} (h : (7 : R3) ∣ (w : R3) - m) : ¬ (7 : ℤ) ∣ m := by
  rintro ⟨q, rfl⟩
  obtain ⟨d, hd⟩ := h
  refine not_seven_dvd_unit w ⟨d + q, ?_⟩
  push_cast at hd
  linear_combination hd

/-- The 49 products `t₁^r · t₂^s`, `0 ≤ r, s < 7`: the three components are congruent modulo 7
only for `r = s = 0`. -/
theorem pow_table : ∀ r < 7, ∀ s < 7,
    (7 : ℤ) ∣ (t1 ^ r * t2 ^ s).a - (t1 ^ r * t2 ^ s).b →
    (7 : ℤ) ∣ (t1 ^ r * t2 ^ s).b - (t1 ^ r * t2 ^ s).c → r = 0 ∧ s = 0 := by
  decide +kernel

/-- A number that is a whole number modulo 7 has three congruent components. -/
theorem components_of_int_mod {m k : ℤ} {z : R3} (hm : ¬ (7 : ℤ) ∣ m)
    (h : (7 : R3) ∣ (m : R3) * z - k) : (7 : ℤ) ∣ z.a - z.b ∧ (7 : ℤ) ∣ z.b - z.c := by
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  obtain ⟨ha, hb, hc⟩ := (seven_dvd_iff _).mp h
  simp only [sub_a, sub_b, sub_c, intCast_mul_a, intCast_mul_b, intCast_mul_c, intCast_a,
    intCast_b, intCast_c] at ha hb hc
  constructor
  · have h1 := dvd_sub ha hb
    have e : m * z.a - -k - (m * z.b - -k) = m * (z.a - z.b) := by ring
    rw [e] at h1
    exact (h7.dvd_or_dvd h1).resolve_left hm
  · have h1 := dvd_sub hb hc
    have e : m * z.b - -k - (m * z.c - -k) = m * (z.b - z.c) := by ring
    rw [e] at h1
    exact (h7.dvd_or_dvd h1).resolve_left hm

/-! ### The lemma on units -/

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 7 ∧ a = q * 7 + r :=
  ⟨a / 7, (a % 7).toNat, by omega, by omega⟩

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 7 is a seventh
power. -/
theorem kummer (u : R3ˣ) (h : ∃ k : ℤ, (7 : R3) ∣ (u : R3) - k) : ∃ v : R3ˣ, u = v ^ 7 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ε, a, b, hε, rfl⟩ := unit_eq u
  obtain ⟨q, r, hr, rfl⟩ := exists_quot_rem a
  obtain ⟨q', s, hs, rfl⟩ := exists_quot_rem b
  -- `u = ε · w⁷ · t₁^r · t₂^s`
  obtain ⟨w, e⟩ : ∃ w : R3ˣ, ε * τ₁ ^ (q * 7 + (r : ℤ)) * τ₂ ^ (q' * 7 + (s : ℤ)) =
      ε * w ^ 7 * (τ₁ ^ r * τ₂ ^ s) := by
    refine ⟨τ₁ ^ q * τ₂ ^ q', ?_⟩
    rw [zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_ofNat,
      zpow_ofNat, mul_pow, mul_assoc ε, mul_assoc ε, mul_mul_mul_comm]
  rw [e] at hk ⊢
  have hval : ((ε * w ^ 7 * (τ₁ ^ r * τ₂ ^ s) : R3ˣ) : R3) =
      (ε : R3) * (w : R3) ^ 7 * (t1 ^ r * t2 ^ s) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_τ₁, val_τ₂]
  rw [hval] at hk
  -- `w⁷` is a whole number `m` modulo 7, prime to 7
  obtain ⟨m, hm⟩ := pow_seven_int (w : R3)
  have hm7 : ¬ (7 : ℤ) ∣ m := by
    have := not_dvd_of_unit (w ^ 7) (m := m) (by rwa [Units.val_pow_eq_pow_val])
    exact this
  -- so `± m · t₁^r t₂^s` is a whole number modulo 7
  obtain ⟨m', hm', key⟩ : ∃ m' : ℤ, ¬ (7 : ℤ) ∣ m' ∧
      (7 : R3) ∣ (m' : R3) * (t1 ^ r * t2 ^ s) - k := by
    obtain ⟨d, hd⟩ := hm
    obtain ⟨d', hd'⟩ := hk
    rcases hε with rfl | rfl
    · refine ⟨m, hm7, d' - d * (t1 ^ r * t2 ^ s), ?_⟩
      rw [Units.val_one] at hd'
      linear_combination hd' - (t1 ^ r * t2 ^ s) * hd
    · refine ⟨-m, by rwa [Int.dvd_neg], d' + d * (t1 ^ r * t2 ^ s), ?_⟩
      rw [Units.val_neg, Units.val_one] at hd'
      push_cast
      linear_combination hd' + (t1 ^ r * t2 ^ s) * hd
  obtain ⟨c1, c2⟩ := components_of_int_mod hm' key
  obtain ⟨rfl, rfl⟩ := pow_table r hr s hs c1 c2
  refine ⟨ε * w, ?_⟩
  have hε7 : ε ^ 7 = ε := by
    rcases hε with rfl | rfl
    · simp
    · exact Odd.neg_one_pow (by decide)
  rw [mul_pow, hε7]
  simp

end Fermat.Seven.Triple

#print axioms Fermat.Seven.Triple.unit_eq
#print axioms Fermat.Seven.Triple.kummer
