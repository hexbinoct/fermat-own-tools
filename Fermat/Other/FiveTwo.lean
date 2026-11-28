import Fermat.Five.Descent

namespace Fermat.Other

open Fermat.Five

/-! ### Bookkeeping on the form `N` and the quartic `M` -/

/-- The form `a² + ab − b²` is odd on a pair without common factor. -/
theorem isCoprime_two_N {A B : ℤ} (h : IsCoprime A B) : IsCoprime (2 : ℤ) (N A B) := by
  rw [Int.prime_two.coprime_iff_not_dvd]
  intro h2
  have key : ∀ a b : ZMod 2, a ^ 2 + a * b - b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hc : ((N A B : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  unfold N at hc
  push_cast at hc
  obtain ⟨hA, hB⟩ := key _ _ hc
  have hA' := (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp hA
  have hB' := (ZMod.intCast_zmod_eq_zero_iff_dvd B 2).mp hB
  have := h.isUnit_of_dvd' hA' hB'
  rw [Int.isUnit_iff] at this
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

/-- The statement the descent runs on: `2^k·5⁴·b·M(a, b)` is a fifth power, for some `k`. -/
def T (a b : ℤ) : Prop :=
  IsCoprime a b ∧ b ≠ 0 ∧ IsCoprime (5 : ℤ) (M a b) ∧
    ∃ (k : ℕ) (g : ℤ), 2 ^ k * (5 ^ 4 * b) * M a b = g ^ 5

/-- The two factors are separately fifth powers. -/
theorem T.split {a b : ℤ} (h : T a b) :
    ∃ (k : ℕ) (e f : ℤ), 2 ^ k * b = 5 * e ^ 5 ∧ M a b = f ^ 5 := by
  obtain ⟨hab, -, h5M, k, g, hg⟩ := h
  have hcop : IsCoprime (2 ^ k * (5 ^ 4 * b)) (M a b) :=
    ((isCoprime_two_M hab).pow_left).mul_left ((h5M.pow_left).mul_left (isCoprime_right_M hab))
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hg
  obtain ⟨f, hf⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hg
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
      norm_num at h3
    · exact h2
  obtain ⟨a', b', hB, hNf, hab'⟩ :=
    key_lemma' (isCoprime_sq_aux hab) (dvd_pow h5b two_ne_zero) (by rw [← M_eq_N, hf])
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

/-- **The case `5 ∣ z`, for every power of 2.** If `x`, `y` have no common factor and
`x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z`, then `z = 0`. -/
theorem z_eq_zero_of_five_dvd {x y z : ℤ} {k : ℕ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = 2 ^ k * z ^ 5) (h5 : (5 : ℤ) ∣ z) : z = 0 := by
  by_contra hz
  -- the little theorem: 5 ∣ x + y
  have h5xy : (5 : ℤ) ∣ x + y := by
    have hz0 : (z : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mpr h5
    have hc := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at hc
    rw [hz0] at hc
    have key : ∀ u v : ZMod 5, u ^ 5 + v ^ 5 = 0 → u + v = 0 := by decide
    have := key _ _ (by rw [hc]; simp)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 5).mp (by push_cast; exact this)
  obtain ⟨r, hr⟩ := h5xy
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
    rw [prime_five.coprime_iff_not_dvd]
    intro hx
    have hy' : (5 : ℤ) ∣ y := (dvd_add_right hx).mp ⟨r, hr⟩
    have := hxy.isUnit_of_dvd' hx hy'
    rw [Int.isUnit_iff] at this
    omega
  have h5y : IsCoprime (5 : ℤ) y := by
    rw [prime_five.coprime_iff_not_dvd]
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
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod
  obtain ⟨f, hf⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hprod
  obtain ⟨a, b, hB, hNf, hab⟩ := key_lemma' hAB ⟨r ^ 2, rfl⟩ hf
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

end Fermat.Other
