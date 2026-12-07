import Fermat.Five.PlainDescent

/-!
# `x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z`, with whole numbers only

`Fermat/Other/FiveTwo.lean` proves that `x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z` forces `z = 0`, and from
it settles the factors 4 and 16 and half of the factor 2. It stands on the first exponent 5 proof
of this project (`Fermat/Five/Golden.lean`), where a pair of integers is an element of a ring
from Mathlib, and it takes remainders in `ZMod`. Here the same statements are proved again on
`Fermat/Five/PlainForm.lean`, where a pair is two integers and nothing else. The proofs are the
same proofs (classical: the descent of Dirichlet and Legendre, 1825, with a power of 2 carried
along); what changes is what the checked proof terms refer to.

## What is proved

* **The case `5 ∣ z`, for every power of 2 at once** (`FiveTwo.z_eq_zero_of_five_dvd`): if `x`,
  `y` have no common factor and `x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z`, then `z = 0`. The form
  `a² + ab − b²` is odd on a pair without common factor, so the powers of 2 never reach the factor
  the key lemma is applied to. The descent runs on "`2^k·5⁴·b·M(a, b)` is a fifth power"
  (`FiveTwo.T`); each step doubles `k` and shrinks `b`.
* **The factors 4 and 16** (`five_add_five_eq_four_five_iff`, `five_add_five_eq_sixteen_five`):
  only `z = 0`. Remainders modulo 25 force `5 ∣ z`.
* **The factor 2**: a solution without common factor and with `z ≠ 0` has `5 ∤ z`
  (`five_not_dvd_of_five_add_five_eq_two_five`), and the full answer follows from the case
  `5 ∤ z` (`FiveTwo.FirstCase`, `five_add_five_eq_two_five_iff_of_firstCase`). That case is
  `Fermat.Zeta5.Z5.first_case`; the two are put together in `Fermat/Zeta5/FiveTwoPlain.lean`.

## What the proof terms refer to

Remainders are taken in `ℤ` with `%`; there is no `ZMod`. "Coprime factors of a fifth power are
fifth powers" is taken from Mathlib in the form that goes through greatest common divisors
(`FiveTwo.eq_pow_five_left`), not the one that goes through ideals. "A prime not dividing `x`
has no common factor with `x`" is needed for 2 and 5 only and is written out as a combination
(`FiveTwo.isCoprime_two_of_not_dvd`, `FiveTwo.isCoprime_five_of_not_dvd`); Mathlib's general
lemma is stated for principal ideal rings. `tools/Audit.lean` reports nothing foreign and nothing
in the reported tier for the theorems of this file.
-/

namespace Fermat.Other.Plain

open Fermat.Five.Plain

namespace FiveTwo

/-! ### Coprime factors of a fifth power -/

/-- If `a`, `b` have no common factor and `a·b` is a fifth power, then `a` is a fifth power.
(Mathlib's `Int.eq_pow_of_mul_eq_pow_odd_left` says the same and passes through ideals.) -/
theorem eq_pow_five_left {a b c : ℤ} (hab : IsCoprime a b) (h : a * b = c ^ 5) :
    ∃ d : ℤ, a = d ^ 5 := by
  have h' : IsUnit (GCDMonoid.gcd a b) := by
    rw [← Int.coe_gcd, Int.isCoprime_iff_gcd_eq_one.mp hab, Int.ofNat_one]
    exact isUnit_one
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow h' h
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨d, by rw [← hu]; simp⟩
  · exact ⟨-d, by rw [← hu, Odd.neg_pow (by decide)]; simp⟩

theorem eq_pow_five_right {a b c : ℤ} (hab : IsCoprime a b) (h : a * b = c ^ 5) :
    ∃ d : ℤ, b = d ^ 5 :=
  eq_pow_five_left hab.symm (by rw [mul_comm]; exact h)

/-! ### No common factor with 2 or with 5, by an explicit combination -/

/-- An odd number has no common factor with 2. (Mathlib's `Prime.coprime_iff_not_dvd` says this
for every prime of a principal ideal ring; here the combination is written out.) -/
theorem isCoprime_two_of_not_dvd {x : ℤ} (h : ¬ (2 : ℤ) ∣ x) : IsCoprime (2 : ℤ) x :=
  ⟨-(x / 2), 1, by omega⟩

/-- A number not divisible by 5 has no common factor with 5. -/
theorem isCoprime_five_of_not_dvd {x : ℤ} (h : ¬ (5 : ℤ) ∣ x) : IsCoprime (5 : ℤ) x := by
  have h5 : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h5 with h1 | h1 | h1 | h1
  · exact ⟨-(x / 5), 1, by omega⟩
  · exact ⟨-(3 * (x / 5) + 1), 3, by omega⟩
  · exact ⟨-(2 * (x / 5) + 1), 2, by omega⟩
  · exact ⟨-(4 * (x / 5) + 3), 4, by omega⟩

/-! ### Bookkeeping on the form `N` and the quartic `M` -/

/-- The form `a² + ab − b²` is odd on a pair without common factor. -/
theorem isCoprime_two_N {A B : ℤ} (h : IsCoprime A B) : IsCoprime (2 : ℤ) (N A B) := by
  apply isCoprime_two_of_not_dvd
  rintro ⟨c, hc⟩
  unfold N at hc
  rcases Int.even_or_odd' A with ⟨a, rfl | rfl⟩ <;> rcases Int.even_or_odd' B with ⟨b, rfl | rfl⟩
  · have := h.isUnit_of_dvd' (dvd_mul_right 2 a) (dvd_mul_right 2 b)
    rw [Int.isUnit_iff] at this
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t - 1 = 2 * c :=
      ⟨2 * a ^ 2 + a * (2 * b + 1) - 2 * b ^ 2 - 2 * b, by linear_combination hc⟩
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t + 1 = 2 * c :=
      ⟨2 * a ^ 2 + 2 * a + (2 * a + 1) * b - 2 * b ^ 2, by linear_combination hc⟩
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t + 1 = 2 * c :=
      ⟨2 * a ^ 2 + 2 * a + 2 * a * b + a + b - 2 * b ^ 2 - 2 * b, by linear_combination hc⟩
    omega

theorem isCoprime_sq_aux {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (a ^ 2 + a * b + b ^ 2) (b ^ 2) := by
  have h1 : IsCoprime (a ^ 2 + b * (a + b)) b := (hab.pow_left).add_mul_left_left _
  have h2 := h1.pow_right (n := 2)
  convert h2 using 1
  ring

/-- The quartic `M` is odd on a pair without common factor. -/
theorem isCoprime_two_M {a b : ℤ} (hab : IsCoprime a b) : IsCoprime (2 : ℤ) (M a b) := by
  rw [M_eq_N]
  exact isCoprime_two_N (isCoprime_sq_aux hab)

theorem isCoprime_right_M {a b : ℤ} (hab : IsCoprime a b) : IsCoprime b (M a b) := by
  have : IsCoprime (a ^ 4 + b * (2 * a ^ 3 + 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3)) b :=
    (hab.pow_left).add_mul_left_left _
  have h' : IsCoprime (M a b) b := by
    convert this using 1
    unfold M
    ring
  exact h'.symm

/-- Size: if `b² = 5·b'·M(a', b')` with `b ≠ 0`, then `0 < |b'| < |b|`. -/
theorem natAbs_lt_of_sq_eq {b a' b' : ℤ} (hb0 : b ≠ 0) (hB : b ^ 2 = 5 * b' * M a' b') :
    b' ≠ 0 ∧ b'.natAbs < b.natAbs := by
  have hbsq : 0 < b ^ 2 := by positivity
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul] at hB
    omega
  refine ⟨hb'0, ?_⟩
  have h16 := sixteen_M a' b'
  have t1 : (0 : ℤ) ≤ (2 * a' + b') ^ 4 := by positivity
  have t2 : (0 : ℤ) ≤ 10 * (2 * a' + b') ^ 2 * b' ^ 2 := by positivity
  have hb'4 : (0 : ℤ) < b' ^ 4 := by positivity
  have hMpos : 0 < M a' b' := by linarith
  have hb'pos : 0 < b' := by
    by_contra hneg
    rw [not_lt] at hneg
    have hlt : b' < 0 := lt_of_le_of_ne hneg hb'0
    have : 5 * b' * M a' b' < 0 := by nlinarith
    omega
  rw [Int.natAbs_lt_iff_sq_lt]
  by_contra hc
  rw [not_lt] at hc
  have hM5 : 5 * b' ^ 4 ≤ 16 * M a' b' := by linarith
  have h25 : 25 * b' ^ 5 ≤ 16 * b ^ 2 := by
    calc 25 * b' ^ 5 = 5 * b' * (5 * b' ^ 4) := by ring
      _ ≤ 5 * b' * (16 * M a' b') := mul_le_mul_of_nonneg_left hM5 (by positivity)
      _ = 16 * b ^ 2 := by rw [hB]; ring
  have hpow : b' ^ 2 ≤ b' ^ 5 := pow_le_pow_right₀ (by omega) (by norm_num)
  have hb'2 : 0 < b' ^ 2 := by positivity
  linarith

/-! ### The descent, for the whole family `x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z` -/

/-- The statement the descent runs on: `2^k·5⁴·b·M(a, b)` is a fifth power, for some `k`.
For `k = 0` it is `Fermat.Five.Plain.D`. -/
def T (a b : ℤ) : Prop :=
  IsCoprime a b ∧ b ≠ 0 ∧ IsCoprime (5 : ℤ) (M a b) ∧
    ∃ (k : ℕ) (g : ℤ), 2 ^ k * (5 ^ 4 * b) * M a b = g ^ 5

/-- The two factors are separately fifth powers. -/
theorem T.split {a b : ℤ} (h : T a b) :
    ∃ (k : ℕ) (e f : ℤ), 2 ^ k * b = 5 * e ^ 5 ∧ M a b = f ^ 5 := by
  obtain ⟨hab, -, h5M, k, g, hg⟩ := h
  have hcop : IsCoprime (2 ^ k * (5 ^ 4 * b)) (M a b) :=
    ((isCoprime_two_M hab).pow_left).mul_left ((h5M.pow_left).mul_left (isCoprime_right_M hab))
  obtain ⟨e, he⟩ := eq_pow_five_left hcop hg
  obtain ⟨f, hf⟩ := eq_pow_five_right hcop hg
  have h5e : (5 : ℤ) ∣ e := by
    apply prime_five.dvd_of_dvd_pow (n := 5)
    rw [← he]
    exact ⟨2 ^ k * (5 ^ 3 * b), by ring⟩
  obtain ⟨e1, rfl⟩ := h5e
  refine ⟨k, e1, f, ?_, hf⟩
  have : (5 : ℤ) ^ 4 * (2 ^ k * b) = 5 ^ 4 * (5 * e1 ^ 5) := by linear_combination he
  exact mul_left_cancel₀ (by norm_num) this

/-- **The descent step.** The exponent of 2 doubles; the second entry shrinks. -/
theorem T.descend {a b : ℤ} (h : T a b) : ∃ a' b' : ℤ, T a' b' ∧ b'.natAbs < b.natAbs := by
  obtain ⟨k, e, f, he, hf⟩ := h.split
  obtain ⟨hab, hb0, h5M, -⟩ := h
  have h5b : (5 : ℤ) ∣ b := by
    have h1 : (5 : ℤ) ∣ 2 ^ k * b := ⟨e ^ 5, he⟩
    rcases prime_five.dvd_mul.mp h1 with h2 | h2
    · have h3 := prime_five.dvd_of_dvd_pow h2
      omega
    · exact h2
  obtain ⟨a', b', -, hB, hNf, hab'⟩ :=
    key_lemma (isCoprime_sq_aux hab) (dvd_pow h5b two_ne_zero) (by rw [← M_eq_N, hf])
  obtain ⟨hb'0, hlt⟩ := natAbs_lt_of_sq_eq hb0 hB
  have h5M' : IsCoprime (5 : ℤ) (M a' b') := by
    apply isCoprime_five_M
    rw [hNf]
    rw [hf] at h5M
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h5M
  have hsq : (2 ^ k * b) ^ 2 = (5 * e ^ 5) ^ 2 := by rw [he]
  refine ⟨a', b', ⟨hab', hb'0, h5M', 2 * k, 5 * e ^ 2, ?_⟩, hlt⟩
  linear_combination 125 * hsq - 125 * (2 ^ k) ^ 2 * hB

/-- **There is nothing to descend from.** -/
theorem not_T (a b : ℤ) : ¬ T a b := by
  suffices H : ∀ (n : ℕ) (a b : ℤ), b.natAbs = n → ¬ T a b from H _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn h
    obtain ⟨a', b', h', hlt⟩ := h.descend
    exact ih _ (hn ▸ hlt) a' b' rfl h'

/-- The little theorem, as far as it is needed: if `5 ∣ z` then `5 ∣ x + y`. -/
theorem five_dvd_add {x y z : ℤ} {k : ℕ} (h : x ^ 5 + y ^ 5 = 2 ^ k * z ^ 5)
    (h5 : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x + y := by
  obtain ⟨w, rfl⟩ := h5
  obtain ⟨t, ht⟩ : ∃ t : ℤ, x ^ 5 + y ^ 5 = 25 * t := ⟨2 ^ k * (125 * w ^ 5), by rw [h]; ring⟩
  have h1 := pow5_emod x
  have h2 := pow5_emod y
  omega

/-- **The case `5 ∣ z`, for every power of 2.** If `x`, `y` have no common factor and
`x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z`, then `z = 0`. -/
theorem z_eq_zero_of_five_dvd {x y z : ℤ} {k : ℕ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = 2 ^ k * z ^ 5) (h5 : (5 : ℤ) ∣ z) : z = 0 := by
  by_contra hz
  obtain ⟨r, hr⟩ := five_dvd_add h h5
  have hy : y = 5 * r - x := by linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hz
    have h0 : 2 ^ k * z ^ 5 = 0 := by
      rw [← h, hy]
      ring
    have : z ^ 5 = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (by positivity)
      · exact h1
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  -- x⁵ + y⁵ = 25 r · N(A, B)
  have hid : x ^ 5 + y ^ 5 = 25 * r * N (10 * r ^ 2 - x * y) (5 * r ^ 2) := by
    rw [hy]
    unfold N
    ring
  -- coprimality bookkeeping
  have h5x : IsCoprime (5 : ℤ) x := by
    apply isCoprime_five_of_not_dvd
    intro hx
    have hy' : (5 : ℤ) ∣ y := (dvd_add_right hx).mp ⟨r, hr⟩
    have := hxy.isUnit_of_dvd' hx hy'
    rw [Int.isUnit_iff] at this
    omega
  have h5y : IsCoprime (5 : ℤ) y := by
    apply isCoprime_five_of_not_dvd
    intro hy'
    have hx : (5 : ℤ) ∣ x := (dvd_add_left hy').mp ⟨r, hr⟩
    have := hxy.isUnit_of_dvd' hx hy'
    rw [Int.isUnit_iff] at this
    omega
  have hrx : IsCoprime r x := by
    have h1 : IsCoprime (y + x * 1) x := hxy.symm.add_mul_left_left 1
    rw [mul_one, add_comm, hr] at h1
    exact h1.of_mul_left_right
  have hry : IsCoprime r y := by
    have h1 : IsCoprime (x + y * 1) y := hxy.add_mul_left_left 1
    rw [mul_one, hr] at h1
    exact h1.of_mul_left_right
  have h5xy' : IsCoprime (5 : ℤ) (x * y) := h5x.mul_right h5y
  have hrxy : IsCoprime r (x * y) := hrx.mul_right hry
  have hcopN : IsCoprime (25 * r) (N (10 * r ^ 2 - x * y) (5 * r ^ 2)) := by
    have h25 : IsCoprime ((5 : ℤ) ^ 2 * r) ((x * y) ^ 2) :=
      ((h5xy'.pow_left).mul_left hrxy).pow_right
    have := h25.add_mul_left_right (r * (5 * r ^ 2 - x * y))
    convert this using 1
    · norm_num
    · unfold N
      ring
  have hAB : IsCoprime (10 * r ^ 2 - x * y) (5 * r ^ 2) := by
    have h1 : IsCoprime (x * y) (5 * r ^ 2) := (h5xy'.mul_left (hrxy.pow_left)).symm
    have h2 := h1.neg_left.add_mul_left_left 2
    convert h2 using 1
    ring
  -- the powers of 2 go with the first factor, because the form is odd
  have hcop : IsCoprime (2 ^ (4 * k) * (25 * r)) (N (10 * r ^ 2 - x * y) (5 * r ^ 2)) :=
    ((isCoprime_two_N hAB).pow_left).mul_left hcopN
  have hprod : 2 ^ (4 * k) * (25 * r) * N (10 * r ^ 2 - x * y) (5 * r ^ 2) = (2 ^ k * z) ^ 5 := by
    linear_combination 2 ^ (4 * k) * h - 2 ^ (4 * k) * hid
  obtain ⟨e, he⟩ := eq_pow_five_left hcop hprod
  obtain ⟨f, hf⟩ := eq_pow_five_right hcop hprod
  obtain ⟨a, b, -, hB, hNf, hab⟩ := key_lemma hAB ⟨r ^ 2, rfl⟩ hf
  have hr2 : r ^ 2 = b * M a b := by linarith
  have hrsq : 0 < r ^ 2 := by positivity
  refine not_T a b ⟨hab, ?_, ?_, 8 * k, e ^ 2, ?_⟩
  · rintro rfl
    rw [zero_mul] at hr2
    omega
  · apply isCoprime_five_M
    rw [hNf]
    have h5N : IsCoprime (5 : ℤ) (N (10 * r ^ 2 - x * y) (5 * r ^ 2)) := by
      have : IsCoprime ((5 : ℤ) * (5 * r)) (N (10 * r ^ 2 - x * y) (5 * r ^ 2)) := by
        convert hcopN using 1
        ring
      exact this.of_mul_left_left
    rw [hf] at h5N
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h5N
  · linear_combination (2 ^ (4 * k) * (25 * r) + e ^ 5) * he - 2 ^ (8 * k) * 625 * hr2

/-! ### Modulo 25 -/

/-- If `5 ∤ z`, the equation with the factor 2 forces `x ≡ y (mod 5)`: nothing more. This is why
the case `5 ∤ z` cannot be dismissed by a congruence, as it is for Fermat's own equation. -/
theorem five_dvd_sub_of_not_dvd {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 2 * z ^ 5)
    (h5 : ¬ (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x - y := by
  have hx := pow5_emod x
  have hy := pow5_emod y
  have hz := pow5_emod z
  omega

/-- With the factor 4 the congruence decides: `5 ∣ z`. -/
theorem five_dvd_of_four {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 4 * z ^ 5) : (5 : ℤ) ∣ z := by
  have hx := pow5_emod x
  have hy := pow5_emod y
  have hz := pow5_emod z
  omega

/-- With the factor 16 the congruence decides: `5 ∣ z`. -/
theorem five_dvd_of_sixteen {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 16 * z ^ 5) : (5 : ℤ) ∣ z := by
  have hx := pow5_emod x
  have hy := pow5_emod y
  have hz := pow5_emod z
  omega

/-! ### Dividing out the common factor -/

/-- A solution of `x⁵ + y⁵ = A z⁵`, `A ∈ {2, 4, 8, 16}`, is a multiple of one in which `x`, `y`
have no common factor. -/
theorem exists_coprime_solution {A c x y z : ℤ} (hA : A * c = 32) (hc : (2 : ℤ) ∣ c)
    (h : x ^ 5 + y ^ 5 = A * z ^ 5) (h0 : ¬ (x = 0 ∧ y = 0)) :
    ∃ d x' y' z' : ℤ, x = d * x' ∧ y = d * y' ∧ z = d * z' ∧ IsCoprime x' y' ∧
      x' ^ 5 + y' ^ 5 = A * z' ^ 5 := by
  have hg : 0 < Int.gcd x y := Int.gcd_pos_iff.mpr (by tauto)
  obtain ⟨x', y', hcop, hx, hy⟩ := Int.exists_gcd_one hg
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact_mod_cast hg.ne'
  rw [← hd] at hx hy
  have hcop' : IsCoprime x' y' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have e1 : d ^ 5 * (x' ^ 5 + y' ^ 5) = A * z ^ 5 := by rw [← h, hx, hy]; ring
  have hdz : d ∣ 2 * z := by
    apply (Int.pow_dvd_pow_iff (n := 5) (by norm_num)).mp
    exact ⟨c * (x' ^ 5 + y' ^ 5), by linear_combination (-c) * e1 - z ^ 5 * hA⟩
  obtain ⟨w, hw⟩ := hdz
  have e2 : c * (x' ^ 5 + y' ^ 5) = w ^ 5 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hd0)
    have e : (2 * z) ^ 5 = (d * w) ^ 5 := by rw [hw]
    linear_combination c * e1 + e + z ^ 5 * hA
  obtain ⟨w', rfl⟩ : (2 : ℤ) ∣ w :=
    Int.prime_two.dvd_of_dvd_pow (n := 5) (by rw [← e2]; exact Dvd.dvd.mul_right hc _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hA
  refine ⟨d, x', y', w', by rw [hx]; ring, by rw [hy]; ring, by linarith, hcop', ?_⟩
  apply mul_left_cancel₀ hc0
  linear_combination e2 - w' ^ 5 * hA

/-- **The case of the factor 2 that pairs of integers do not reach**: `x`, `y` without common
factor and `5 ∤ z`. It is proved in `Fermat/Zeta5/Descent.lean` (`Fermat.Zeta5.Z5.first_case`). -/
def FirstCase : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x ^ 5 + y ^ 5 = 2 * z ^ 5 → ¬ (5 : ℤ) ∣ z → x = y

end FiveTwo

open FiveTwo

/-! ### Results for the factors 4 and 16 (complete) -/

/-- **`x⁵ + y⁵ = 4z⁵` only for `z = 0`** (and then `x = −y`). -/
theorem five_add_five_eq_four_five {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 4 * z ^ 5) : z = 0 := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1, h0.2] at h
    have : z ^ 5 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨d, x', y', z', -, -, hz, hcop, h'⟩ :=
    exists_coprime_solution (A := 4) (c := 8) (by norm_num) (by norm_num) h h0
  have : z' = 0 := z_eq_zero_of_five_dvd (k := 2) hcop (by rw [h']; norm_num) (five_dvd_of_four h')
  rw [hz, this, mul_zero]

/-- **`x⁵ + y⁵ = 16z⁵` only for `z = 0`** (and then `x = −y`). -/
theorem five_add_five_eq_sixteen_five {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 16 * z ^ 5) : z = 0 := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1, h0.2] at h
    have : z ^ 5 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨d, x', y', z', -, -, hz, hcop, h'⟩ :=
    exists_coprime_solution (A := 16) (c := 2) (by norm_num) (by norm_num) h h0
  have : z' = 0 :=
    z_eq_zero_of_five_dvd (k := 4) hcop (by rw [h']; norm_num) (five_dvd_of_sixteen h')
  rw [hz, this, mul_zero]

/-- All solutions of `x⁵ + y⁵ = 4z⁵`. -/
theorem five_add_five_eq_four_five_iff {x y z : ℤ} :
    x ^ 5 + y ^ 5 = 4 * z ^ 5 ↔ x = -y ∧ z = 0 := by
  have hinj := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 5)).injective
  constructor
  · intro h
    obtain rfl := five_add_five_eq_four_five h
    exact ⟨hinj (by show x ^ 5 = (-y) ^ 5; linear_combination h), rfl⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- All solutions of `x⁵ + y⁵ = 16z⁵`. -/
theorem five_add_five_eq_sixteen_five_iff {x y z : ℤ} :
    x ^ 5 + y ^ 5 = 16 * z ^ 5 ↔ x = -y ∧ z = 0 := by
  have hinj := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 5)).injective
  constructor
  · intro h
    obtain rfl := five_add_five_eq_sixteen_five h
    exact ⟨hinj (by show x ^ 5 = (-y) ^ 5; linear_combination h), rfl⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-! ### The factor 2 -/

/-- **In a solution without common factor, `5 ∤ z`** (unless `z = 0`). -/
theorem five_not_dvd_of_five_add_five_eq_two_five {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = 2 * z ^ 5) (hz : z ≠ 0) : ¬ (5 : ℤ) ∣ z := fun h5 =>
  hz (z_eq_zero_of_five_dvd (k := 1) hxy (by rw [h]; norm_num) h5)

/-- **`x⁵ + y⁵ = 2z⁵` has only the obvious solutions, given the case `5 ∤ z`.** -/
theorem eq_of_five_add_five_eq_two_five_of_firstCase (H : FirstCase) {x y z : ℤ}
    (h : x ^ 5 + y ^ 5 = 2 * z ^ 5) : x = y ∨ z = 0 := by
  by_cases h0 : x = 0 ∧ y = 0
  · left
    rw [h0.1, h0.2]
  obtain ⟨d, x', y', z', hx, hy, hz, hcop, h'⟩ :=
    exists_coprime_solution (A := 2) (c := 16) (by norm_num) (by norm_num) h h0
  by_cases h5 : (5 : ℤ) ∣ z'
  · right
    have : z' = 0 := z_eq_zero_of_five_dvd (k := 1) hcop (by rw [h']; norm_num) h5
    rw [hz, this, mul_zero]
  · left
    rw [hx, hy, H x' y' z' hcop h' h5]

/-- All solutions of `x⁵ + y⁵ = 2z⁵`, given the case `5 ∤ z`: either `x = y = z`, or `x = −y`
and `z = 0`. -/
theorem five_add_five_eq_two_five_iff_of_firstCase (H : FirstCase) {x y z : ℤ} :
    x ^ 5 + y ^ 5 = 2 * z ^ 5 ↔ (x = z ∧ y = z) ∨ (x = -y ∧ z = 0) := by
  have hinj := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 5)).injective
  constructor
  · intro h
    rcases eq_of_five_add_five_eq_two_five_of_firstCase H h with rfl | rfl
    · left
      have : x = z := hinj (by show x ^ 5 = z ^ 5; linarith)
      exact ⟨this, this⟩
    · right
      exact ⟨hinj (by show x ^ 5 = (-y) ^ 5; linear_combination h), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

end Fermat.Other.Plain
