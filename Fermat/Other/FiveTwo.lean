import Fermat.Five.Descent

/-!
# Two fifth powers that add up to twice a fifth power: `x⁵ + y⁵ = 2z⁵`

Said with a picture: three fifth powers `x⁵, z⁵, y⁵` in arithmetic progression. The expected
truth is that only the obvious solutions exist: `x = y = z`, and `x = −y` with `z = 0`. A search
over all pairs without common factor up to 3000 finds no other
(`experiments/path_m_fivetwo_brute.py`). The statement is classical; it is **not fully proved
here**. This file proves the part that the tools of the exponent 5 reach, and pins down the part
they do not.

## What is proved

Everything below uses whole numbers and pairs `(a, b)` with the form `a² + ab − b²` only: the key
lemma of `Fermat/Five/Golden.lean` and the descent of `Fermat/Five/Descent.lean`.

* **The case `5 ∣ z`, for every power of 2 at once** (`FiveTwo.z_eq_zero_of_five_dvd`): if `x`, `y`
  have no common factor and `x⁵ + y⁵ = 2^k z⁵` with `5 ∣ z`, then `z = 0`. The descent of the
  exponent 5 runs as it stands. The reason is one line: the form `a² + ab − b²` is odd on a pair
  without common factor, so the powers of 2 never reach the factor that the key lemma is applied
  to. The statement the descent runs on becomes "`2^k·5⁴·b·M(a, b)` is a fifth power"; each step
  doubles `k` and shrinks `b`. For `k = 0` this is the case `5 ∣ z` of Fermat's own equation.
* **The factors 4 and 16, completely** (`five_add_five_eq_four_five`,
  `five_add_five_eq_sixteen_five`): `x⁵ + y⁵ = 4z⁵` and `x⁵ + y⁵ = 16z⁵` only for `z = 0`.
  Here a count modulo 25 forces `5 ∣ z`.
* **The factor 2, up to one case** (`eq_of_five_add_five_eq_two_five_of_firstCase`): the expected
  statement follows from the case "`x`, `y` without common factor, `5 ∤ z`" (`FiveTwo.FirstCase`).
  Unconditionally: in a solution without common factor and with `z ≠ 0`, `5 ∤ z`
  (`five_not_dvd_of_five_add_five_eq_two_five`).
* **What one application of the key lemma gives in that case** (`FiveTwo.firstCase_structure`),
  and the remaining gap as a statement about one pair (`FiveTwo.FirstCaseSystem`,
  `FiveTwo.firstCase_of_system`).

## What is not proved, and where the descent stops

The case `5 ∤ z` of the factor 2. (For the factor 8 the case `5 ∤ z` is open too; there
`5 ∤ x − y`, so the key lemma does not even apply.)

1. No congruence can remove it, because the obvious solution `x = y = z = 1` lives in it.
   Modulo 25 the equation only says `x ≡ y (mod 5)` (`FiveTwo.five_dvd_sub_of_not_dvd`).
2. Write `x = u + v`, `y = u − v`. Then `u·(u⁴ + 10u²v² + 5v⁴) = z⁵`, the factors have no common
   factor, `u = e⁵`, and the cofactor is the value of the form at `(u² + 3v², 4v²)`. Since `5 ∣ v`
   the key lemma applies: this pair is the fifth power of a pair `(a, b)`.
3. In Fermat's equation the second entry of that fifth power was `5r²`, with `r` the very number
   the first factor makes a fifth power; so `b·M(a, b)` was a fifth power again and the step
   repeated. Here the second entry is `4v²`, and `v = (x − y)/2` is the *free* number: the result
   is `M(a, b) = w²` with `b = 20s²`, **a square, not a fifth power**. The fifth power `e⁵` sits in
   the first entry, mixed with `v`: `e¹⁰ + 75s²w² = R(a, b)`, that is `4e¹⁰ = F(a, b)` with
   `F = 4a⁵ − 15a⁴b + 10a³b² − 20a²b³ − 5ab⁴ − 3b⁵`.
4. Neither relation can be descended on with pairs (computed,
   `experiments/path_m_fivetwo_curve.gp`):
   * `M(a, b) = w²` is a curve with infinitely many points (rank 1); the condition `b = 20s²` asks
     for a term of an elliptic sequence to be ten times a square. None among the first 30 points,
     but that is a search, not a descent.
   * `F` does not factor, neither over the whole numbers nor over the pairs (its group has order
     20), so there is no factor to which a "fifth power" lemma could be applied. Behind this is a
     unit: `F` is the trace of `η³·(conjugate of (a, b))⁵`, and `η³` is not a fifth power. In the
     case `5 ∣ z` the corresponding expression is `5·b·M(a, b)`, which splits.

So the smaller object the step produces is not a solution of this equation, nor of a companion
`x⁵ + y⁵ = 2^a 5^b z⁵` in whole numbers.

A route that should close the case, derived on paper only and not formalised: numbers with
*four* whole-number components (fifth roots of unity). There `u + v·τ = α⁵` with
`τ = (1 − ζ)/(1 + ζ)`, hence `α⁵ + ᾱ⁵ = 2e⁵`: the same equation one level up, and the descent runs
on the power of 5 in `x − y`, over the pairs instead of the whole numbers. The identities and
local facts it uses are checked in `experiments/path_m_fivetwo_zeta.gp`.

## Classical sources (recalled, not checked against the texts)

The case `5 ∣ z` and the factors 4, 16 are of the kind treated by Dirichlet (1825–1828) and
Lebesgue (1843) for `x⁵ + y⁵ = A z⁵`. The complete statement for the factor 2 is 20th-century
(Dénes 1952, by Kummer's methods; Darmon and Merel 1997 for all exponents).
-/

-- Without this, `NoZeroDivisors ℤ` is found through the norm on ℤ, whose values are real
-- numbers, and the proof terms then refer to ℝ for no mathematical reason (`tools/Audit.lean`).
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Other

open Fermat.Five

namespace FiveTwo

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

/-! ### Modulo 25 -/

/-- A fifth power modulo 25 depends only on the root modulo 5. -/
theorem pow_five_emod (x : ℤ) : x ^ 5 % 25 = (x % 5) ^ 5 % 25 := by
  obtain ⟨q, hq⟩ : ∃ q, x = x % 5 + 5 * q := ⟨x / 5, (Int.emod_add_mul_ediv x 5).symm⟩
  have h : x ^ 5 = (x % 5) ^ 5 + 25 * (q * (x % 5) ^ 4 + 10 * q ^ 2 * (x % 5) ^ 3 +
      50 * q ^ 3 * (x % 5) ^ 2 + 125 * q ^ 4 * (x % 5) + 125 * q ^ 5) := by
    generalize x % 5 = r at hq
    rw [hq]
    ring
  rw [h, Int.add_mul_emod_self_left]

/-- The table of fifth powers modulo 25: `0, 1, 7, −7, −1`. -/
theorem pow_five_emod_cases (x : ℤ) :
    (x % 5 = 0 ∧ x ^ 5 % 25 = 0) ∨ (x % 5 = 1 ∧ x ^ 5 % 25 = 1) ∨ (x % 5 = 2 ∧ x ^ 5 % 25 = 7) ∨
      (x % 5 = 3 ∧ x ^ 5 % 25 = 18) ∨ (x % 5 = 4 ∧ x ^ 5 % 25 = 24) := by
  have h := pow_five_emod x
  have h5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h5 with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h <;> norm_num at h <;> omega

/-- If `5 ∤ z`, the equation with the factor 2 forces `x ≡ y (mod 5)`: nothing more. This is why
the case `5 ∤ z` cannot be dismissed by a congruence, as it is for Fermat's own equation. -/
theorem five_dvd_sub_of_not_dvd {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 2 * z ^ 5)
    (h5 : ¬ (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x - y := by
  have hz5 : z % 5 ≠ 0 := fun h0 => h5 (Int.dvd_of_emod_eq_zero h0)
  rcases pow_five_emod_cases x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases pow_five_emod_cases y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases pow_five_emod_cases z with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  omega

/-- With the factor 4 the congruence decides: `5 ∣ z`. -/
theorem five_dvd_of_four {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 4 * z ^ 5) : (5 : ℤ) ∣ z := by
  rcases pow_five_emod_cases x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases pow_five_emod_cases y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases pow_five_emod_cases z with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  omega

/-- With the factor 16 the congruence decides: `5 ∣ z`. -/
theorem five_dvd_of_sixteen {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 16 * z ^ 5) : (5 : ℤ) ∣ z := by
  rcases pow_five_emod_cases x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases pow_five_emod_cases y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases pow_five_emod_cases z with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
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

namespace FiveTwo

/-! ### The factor 2: what the method gives when `5 ∤ z` -/

/-- A fifth power has the parity of its root. -/
theorem pow_five_emod_two (x : ℤ) : x ^ 5 % 2 = x % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, x ^ 5 = x + 2 * k := by
    obtain ⟨i, hi⟩ := Int.even_mul_pred_self x
    exact ⟨i * (x ^ 3 + x ^ 2 + x + 1), by linear_combination (x ^ 3 + x ^ 2 + x + 1) * hi⟩
  omega

/-- The first coordinate of the fifth power of a pair. -/
def R (a b : ℤ) : ℤ :=
  a ^ 5 + 10 * a ^ 3 * b ^ 2 + 10 * a ^ 2 * b ^ 3 + 10 * a * b ^ 4 + 3 * b ^ 5

theorem pow5_re (z : G) : (z ^ 5).re = R z.re z.im := by
  have : z ^ 5 = z * z * z * z * z := by ring
  rw [this]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, R]
  ring

/-- **What one application of the key lemma gives when `5 ∤ z`.** The first factor `(x + y)/2`
is a fifth power `e⁵`; the cofactor is the fifth power of the value `f` of the form at a pair
`(a, b)`; `b = 20s²`; `x − y = 10·s·w`; and two relations hold, a *square* and a *tenth power*:

  `M(a, 20s²) = w²`,   `e¹⁰ + 75 s² w² = R(a, 20s²)`.

The obvious solution `x = y = 1` is `e = f = a = w = 1`, `s = 0`. -/
theorem firstCase_structure {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 5 + y ^ 5 = 2 * z ^ 5)
    (h5 : ¬ (5 : ℤ) ∣ z) :
    ∃ e f a s w : ℤ, x + y = 2 * e ^ 5 ∧ x - y = 10 * s * w ∧ z = e * f ∧
      IsCoprime a (20 * s ^ 2) ∧ N a (20 * s ^ 2) = f ∧ M a (20 * s ^ 2) = w ^ 2 ∧
      e ^ 10 + 75 * s ^ 2 * w ^ 2 = R a (20 * s ^ 2) := by
  -- `x`, `y` are odd
  have hx5 := pow_five_emod_two x
  have hy5 := pow_five_emod_two y
  have hxodd : x % 2 = 1 := by
    by_contra hx
    have hx0 : x % 2 = 0 := by omega
    have hy0 : y % 2 = 0 := by omega
    have h2 : IsUnit (2 : ℤ) :=
      hxy.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx0) (Int.dvd_of_emod_eq_zero hy0)
    rw [Int.isUnit_iff] at h2
    omega
  have hyodd : y % 2 = 1 := by omega
  have h5v2 := five_dvd_sub_of_not_dvd h h5
  -- `x = u + v`, `y = u − v`
  obtain ⟨u, hu⟩ : ∃ u, x + y = 2 * u := ⟨(x + y) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, x - y = 2 * v := ⟨(x - y) / 2, by omega⟩
  obtain rfl : x = u + v := by linarith
  obtain rfl : y = u - v := by linarith
  have huv : IsCoprime u v := by
    obtain ⟨a, b, hab⟩ := hxy
    exact ⟨a + b, a - b, by linear_combination hab⟩
  have hprod : u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) = z ^ 5 :=
    mul_left_cancel₀ two_ne_zero (by linear_combination h)
  -- 5 does not divide `u`, so the two factors have no common factor
  have h5u : IsCoprime u 5 := by
    rw [isCoprime_comm, prime_five.coprime_iff_not_dvd]
    intro hd
    apply h5
    apply prime_five.dvd_of_dvd_pow (n := 5)
    rw [← hprod]
    exact Dvd.dvd.mul_right hd _
  have hcop : IsCoprime u (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by
    have := (h5u.mul_right (huv.pow_right (n := 4))).add_mul_left_right (u ^ 3 + 10 * u * v ^ 2)
    convert this using 1
    ring
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod
  obtain ⟨f, hf⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hprod
  have hz : z = e * f := by
    apply (Odd.strictMono_pow (by decide : Odd 5)).injective
    show z ^ 5 = (e * f) ^ 5
    rw [mul_pow, ← he, ← hf, hprod]
  -- 5 divides `v`
  have h5v : (5 : ℤ) ∣ v := by
    have h2 : (5 : ℤ) ∣ 2 * v := by
      convert h5v2 using 1
      ring
    exact (prime_five.dvd_mul.mp h2).resolve_left (by norm_num)
  -- the cofactor is a value of the form, at a pair whose second entry is divisible by 5
  have hQ : u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 = N (u ^ 2 + 3 * v ^ 2) (4 * v ^ 2) := by
    unfold N
    ring
  have hAB : IsCoprime (u ^ 2 + 3 * v ^ 2) (4 * v ^ 2) := by
    have c1 : IsCoprime (u ^ 2 + 3 * v ^ 2) (v ^ 2) := by
      have := (huv.pow (m := 2) (n := 2)).add_mul_left_left 3
      convert this using 1
      ring
    have c2 : IsCoprime (u ^ 2 + 3 * v ^ 2) 2 := by
      rw [isCoprime_comm, Int.prime_two.coprime_iff_not_dvd]
      intro hd
      have h2 : (2 : ℤ) ∣ (u + v) ^ 2 := by
        have e : (u + v) ^ 2 = (u ^ 2 + 3 * v ^ 2) - 2 * (v ^ 2 - u * v) := by ring
        rw [e]
        exact dvd_sub hd (dvd_mul_right 2 _)
      have := Int.prime_two.dvd_of_dvd_pow h2
      omega
    have := (c2.mul_right c2).mul_right c1
    convert this using 1
    ring
  obtain ⟨a, b, hab5⟩ :=
    key_lemma hAB (Dvd.dvd.mul_left (dvd_pow h5v two_ne_zero) 4) (by rw [← hQ, hf])
  have hre : u ^ 2 + 3 * v ^ 2 = R a b := by
    have := pow5_re (⟨a, b⟩ : G)
    rw [hab5] at this
    exact this
  have him : 4 * v ^ 2 = 5 * b * M a b := by
    have := pow5_im (⟨a, b⟩ : G)
    rw [hab5] at this
    exact this
  have hNab : N a b = f := by
    have := congrArg QuadraticAlgebra.norm hab5
    rw [map_pow, norm_eq, norm_eq] at this
    apply (Odd.strictMono_pow (by decide : Odd 5)).injective
    show N a b ^ 5 = f ^ 5
    rw [this, ← hQ, hf]
  have hab : IsCoprime a b := by
    have h1 : IsCoprime (N a b ^ 5) (b * (5 * M a b)) := by
      have := isCoprime_N_right hAB
      rw [← hQ, hf, ← hNab, him] at this
      convert this using 1
      ring
    have h2 : IsCoprime (N a b) b :=
      ((IsCoprime.pow_left_iff (by norm_num)).mp h1).of_mul_right_left
    have h3 : IsCoprime (a ^ 2 + b * (a - b)) b := by
      convert h2 using 1
      unfold N
      ring
    exact (IsCoprime.pow_left_iff (by norm_num)).mp h3.of_add_mul_left_left
  -- 5 divides `b`, because 5 does not divide `M(a, b)`
  have h5M : IsCoprime (5 : ℤ) (M a b) := by
    apply isCoprime_five_M
    rw [hNab, prime_five.coprime_iff_not_dvd]
    intro hd
    exact h5 (hz ▸ Dvd.dvd.mul_left hd e)
  obtain ⟨v1, rfl⟩ := h5v
  have hbM : b * M a b = 20 * v1 ^ 2 := by linarith
  have h5b : (5 : ℤ) ∣ b := by
    have h1 : (5 : ℤ) ∣ b * M a b := ⟨4 * v1 ^ 2, by rw [hbM]; ring⟩
    rcases prime_five.dvd_mul.mp h1 with h2 | h2
    · exact h2
    · exfalso
      have := h5M.isUnit_of_dvd' (dvd_refl 5) h2
      rw [Int.isUnit_iff] at this
      omega
  obtain ⟨b1, rfl⟩ := h5b
  -- `b₁ · M = (2v₁)²` with factors without common factor: both are squares
  have hb1M : M a (5 * b1) * b1 = (2 * v1) ^ 2 := by linarith
  have hcopM : IsCoprime (M a (5 * b1)) b1 := (isCoprime_right_M hab).symm.of_mul_right_right
  have hMnn : 0 ≤ M a (5 * b1) := by
    have h16 := sixteen_M a (5 * b1)
    have t1 : (0 : ℤ) ≤ (2 * a + 5 * b1) ^ 4 := by positivity
    have t2 : (0 : ℤ) ≤ 10 * (2 * a + 5 * b1) ^ 2 * (5 * b1) ^ 2 := by positivity
    have t3 : (0 : ℤ) ≤ 5 * (5 * b1) ^ 4 := by positivity
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℤ, M a (5 * b1) = w ^ 2 := by
    obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime hcopM hb1M
    · exact ⟨w, hw⟩
    · exact ⟨w, by nlinarith [sq_nonneg w]⟩
  have h2w : ¬ (2 : ℤ) ∣ w := by
    intro hd
    have h2M := isCoprime_two_M hab
    rw [hw, Int.prime_two.coprime_iff_not_dvd] at h2M
    exact h2M (dvd_pow hd two_ne_zero)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact h2w (dvd_zero 2)
  have hwv : w ∣ 2 * v1 := by
    apply (Int.pow_dvd_pow_iff (n := 2) (by norm_num)).mp
    exact ⟨b1, by rw [← hw, hb1M]⟩
  obtain ⟨t, ht⟩ := hwv
  have hb1 : b1 = t ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hw0)
    have e2 : (2 * v1) ^ 2 = (w * t) ^ 2 := by rw [ht]
    rw [hw] at hb1M
    linear_combination hb1M + e2
  have h2t : (2 : ℤ) ∣ t := by
    have h1 : (2 : ℤ) ∣ w * t := ⟨v1, ht.symm⟩
    exact (Int.prime_two.dvd_mul.mp h1).resolve_left h2w
  obtain ⟨s, rfl⟩ := h2t
  have hv1 : v1 = w * s := by linarith
  have hb : 5 * b1 = 20 * s ^ 2 := by rw [hb1]; ring
  rw [hb] at hab hNab hw hre
  refine ⟨e, f, a, s, w, ?_, ?_, hz, hab, hNab, hw, ?_⟩
  · rw [he]; ring
  · rw [hv1]; ring
  · rw [← hre, he, hv1]; ring

/-! ### The factor 2: the result, and the exact gap -/

/-- **The case that is not proved here**: `x`, `y` without common factor and `5 ∤ z`. -/
def FirstCase : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x ^ 5 + y ^ 5 = 2 * z ^ 5 → ¬ (5 : ℤ) ∣ z → x = y

/-- The same gap after one application of the key lemma: a statement about one pair `(a, 20s²)`
and two further whole numbers. -/
def FirstCaseSystem : Prop :=
  ∀ e a s w : ℤ, IsCoprime a (20 * s ^ 2) → M a (20 * s ^ 2) = w ^ 2 →
    e ^ 10 + 75 * s ^ 2 * w ^ 2 = R a (20 * s ^ 2) → s = 0

theorem firstCase_of_system (H : FirstCaseSystem) : FirstCase := by
  intro x y z hxy h h5
  obtain ⟨e, f, a, s, w, -, hv, -, hab, -, hM, hR⟩ := firstCase_structure hxy h h5
  have hs := H e a s w hab hM hR
  rw [hs] at hv
  linarith

end FiveTwo

/-- **In a solution without common factor, `5 ∤ z`** (unless `z = 0`). Unconditional. -/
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

end Fermat.Other
