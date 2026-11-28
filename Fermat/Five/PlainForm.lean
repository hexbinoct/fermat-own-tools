import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The form `a² + ab − b²` and the one lemma the exponent 5 needs, with whole numbers only

`Fermat/Five/Golden.lean` proves the key lemma of the exponent 5 by reading a pair `(a, b)` as
the number `a + b·η`, `η² = η + 1`, in a ring that Mathlib provides, with Euclid's algorithm in
that ring. Here the same lemma is proved again without any such ring: a pair is two integers, and
everything said about pairs is an explicit polynomial identity between integers.

> **Key lemma** (`key_lemma`). If `A`, `B` have no common factor, `5 ∣ B`, and
> `N(A, B) = A² + AB − B²` is a fifth power `f⁵`, then there are `a`, `b` with
> `A = R(a, b)`, `B = 5·b·M(a, b)`, `N(a, b) = f`, and `a`, `b` without common factor.

Read with `η`, the pair `(R(a, b), 5·b·M(a, b))` is the fifth power of `(a, b)`.

The lemma is classical (in outline Dirichlet and Legendre, 1825; the statement "a value of the
form that is a fifth power comes from a fifth power" is the arithmetic of `ℤ[(1+√5)/2]`). What is
done here is a formal proof inside the integers, on the model of `Fermat/Three/Form.lean`.

## The route

1. **Composition** (`N_comp`): `N(a, b)·N(c, d) = N(ac + bd, ad + bc + bd)`. The pair
   `(c + d, −d)` (the *conjugate* of `(c, d)`) has the same value, and `(b, a + b)`
   (the pair `(a, b)` composed with `η = (0, 1)`) has the opposite value: the form takes both
   signs, which is the one real difference from `a² + 3b²`.
2. **`N(a, b) = 0` only for `a = b = 0`** (`N_eq_zero`): `x² = 5y²` has no solution but zero, by
   descent.
3. **Every prime factor of a value is a value** (`prime_eq_form`): if a prime `p` divides
   `N(a, b)` and not both of `a`, `b`, then `p = N(c, d)`. Descent on the cofactor, as for
   `a² + 3b²`, but simpler: the remainders of least absolute value always give a smaller
   cofactor, so no prime needs separate treatment; and a negative cofactor is made positive by
   composing with `η`.
4. **Division by a prime value** (`div_form`): if the prime `P = N(c, d)` divides `N(a, b)`, then
   `(a, b)` is `(c, d)` or its conjugate, composed with a pair `(e, f)`.
5. **Units** (`Q_of_N`): a pair of value `±1` is `±η^k`. Stated in the only form used: it is
   `η^k`, `k < 5`, composed with the fifth power of a pair (predicate `Q`). Descent on the size
   of the pair.
6. **Unwinding a fifth power** (`key_aux`): by induction on `f`, a pair without common factor
   whose value is `f⁵` satisfies `Q`. A prime `p` dividing `f` is a value `N(c, d)`; divide five
   times; the conjugate cannot come out after `(c, d)` did, or `p` would divide both coordinates.
   The infinite group of units, which has no counterpart for `a² + 3b²`, is handled by letting
   the statement of the induction be `Q` ("a fifth power up to `η^k`") and not "a fifth power".
7. **The key lemma**: with `5 ∣ B`, only `k = 0` is possible, because the second coordinate of a
   fifth power is divisible by 5.

No constant these proofs depend on comes from a quadratic ring, the rationals, or anything
beyond the integers and the general algebra of commutative rings (`tools/Audit.lean`).
-/

namespace Fermat.Five.Plain

/-- The form. -/
def N (a b : ℤ) : ℤ := a ^ 2 + a * b - b ^ 2

/-- The quartic in the second coordinate of a fifth power. -/
def M (a b : ℤ) : ℤ := a ^ 4 + 2 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 3 * a * b ^ 3 + b ^ 4

/-- First coordinate of the fifth power of the pair `(a, b)`. -/
def R (a b : ℤ) : ℤ := a ^ 5 + 10 * a ^ 3 * b ^ 2 + 10 * a ^ 2 * b ^ 3 + 10 * a * b ^ 4 + 3 * b ^ 5

/-- Second coordinate of the fifth power of the pair `(a, b)`. -/
def S (a b : ℤ) : ℤ := 5 * b * M a b

/-! ### Composition -/

/-- The composition rule of the form. -/
theorem N_comp (a b c d : ℤ) : N (a * c + b * d) (a * d + b * c + b * d) = N a b * N c d := by
  unfold N; ring

/-- The conjugate pair has the same value. -/
theorem N_conj (a b : ℤ) : N (a + b) (-b) = N a b := by
  unfold N; ring

/-- Composing with `η = (0, 1)` changes the sign of the value. -/
theorem N_eta (a b : ℤ) : N b (a + b) = -N a b := by
  unfold N; ring

/-- The value of a fifth power. -/
theorem N_pow5 (a b : ℤ) : N (R a b) (S a b) = N a b ^ 5 := by
  unfold N R S M; ring

/-- The fifth power of a composition, first coordinate. -/
theorem R_comp (a b c d : ℤ) :
    R (a * c + b * d) (a * d + b * c + b * d) = R a b * R c d + S a b * S c d := by
  unfold R S M; ring

/-- The fifth power of a composition, second coordinate. -/
theorem S_comp (a b c d : ℤ) :
    S (a * c + b * d) (a * d + b * c + b * d) = R a b * S c d + S a b * R c d + S a b * S c d := by
  unfold R S M; ring

/-! ### The form vanishes only at zero -/

theorem prime_five : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_five

/-- `x² = 5y²` only for `y = 0`: both sides are divisible by 5, then by 25, and so on down. -/
theorem sq_eq_five_mul_sq : ∀ (n : ℕ) (x y : ℤ), y.natAbs = n → x ^ 2 = 5 * y ^ 2 → y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h
    by_contra hy
    obtain ⟨x', rfl⟩ : (5 : ℤ) ∣ x := prime_five.dvd_of_dvd_pow (n := 2) ⟨y ^ 2, h⟩
    have h' : y ^ 2 = 5 * x' ^ 2 :=
      mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) (by linear_combination -h)
    obtain ⟨y', rfl⟩ : (5 : ℤ) ∣ y := prime_five.dvd_of_dvd_pow (n := 2) ⟨x' ^ 2, h'⟩
    have h'' : x' ^ 2 = 5 * y' ^ 2 :=
      mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) (by linear_combination -h')
    have hy' : y' = 0 := ih y'.natAbs (by omega) x' y' rfl h''
    exact hy (by rw [hy', mul_zero])

theorem N_eq_zero {a b : ℤ} (h : N a b = 0) : a = 0 ∧ b = 0 := by
  unfold N at h
  have hb : b = 0 := sq_eq_five_mul_sq _ (2 * a + b) b rfl (by linear_combination 4 * h)
  subst hb
  have h2 : a ^ 2 = 0 := by linear_combination h
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h2, rfl⟩

/-! ### Every prime factor of a value is a value -/

/-- Division with the remainder of least absolute value. -/
theorem exists_balanced (a : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ k r : ℤ, a = m * k + r ∧ -m ≤ 2 * r ∧ 2 * r ≤ m := by
  obtain ⟨q, r₀, h1, h2, h3⟩ : ∃ q r₀ : ℤ, a = m * q + r₀ ∧ 0 ≤ r₀ ∧ r₀ < m :=
    ⟨a / m, a % m, (Int.mul_ediv_add_emod a m).symm, Int.emod_nonneg a hm.ne',
      Int.emod_lt_of_pos a hm⟩
  by_cases h : 2 * r₀ ≤ m
  · exact ⟨q, r₀, h1, by linarith, h⟩
  · exact ⟨q + 1, r₀ - m, by linarith, by omega, by linarith⟩

/-- The value at a pair of small numbers is small. -/
theorem N_bound {e1 e2 m : ℤ} (h1 : -m ≤ 2 * e1) (h1' : 2 * e1 ≤ m) (h2 : -m ≤ 2 * e2)
    (h2' : 2 * e2 ≤ m) : -(m ^ 2) ≤ 2 * N e1 e2 ∧ 2 * N e1 e2 ≤ m ^ 2 := by
  have a1 := mul_nonneg (sub_nonneg.mpr h1') (by linarith : (0 : ℤ) ≤ m + 2 * e1)
  have a2 := mul_nonneg (sub_nonneg.mpr h2') (by linarith : (0 : ℤ) ≤ m + 2 * e2)
  have a3 := mul_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr h2')
  have a4 := mul_nonneg (by linarith : (0 : ℤ) ≤ m + 2 * e1) (by linarith : (0 : ℤ) ≤ m + 2 * e2)
  have a5 := mul_nonneg (sub_nonneg.mpr h1') (by linarith : (0 : ℤ) ≤ m + 2 * e2)
  have a6 := mul_nonneg (by linarith : (0 : ℤ) ≤ m + 2 * e1) (sub_nonneg.mpr h2')
  unfold N
  constructor <;> nlinarith [sq_nonneg e1, sq_nonneg e2]

/-- The descent on the cofactor: if `p·m` is a value with `0 < m < p`, so is `p`. -/
theorem prime_eq_form_aux {p : ℤ} (hp : Prime p) :
    ∀ (n : ℕ) (m a b : ℤ), m.toNat = n → 0 < m → m < p → N a b = p * m →
      ∃ c d : ℤ, p = N c d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m a b hn hm0 hmp h
    by_cases h1 : m = 1
    · exact ⟨a, b, by rw [h, h1, mul_one]⟩
    -- reduce `a`, `b` modulo `m`
    obtain ⟨k₁, a', ha, ha1, ha2⟩ := exists_balanced a hm0
    obtain ⟨k₂, b', hb, hb1, hb2⟩ := exists_balanced b hm0
    obtain rfl : a' = a - m * k₁ := by linarith
    obtain rfl : b' = b - m * k₂ := by linarith
    obtain ⟨m', hm'⟩ :
        ∃ m', m' = p - (2 * a * k₁ + a * k₂ + b * k₁ - 2 * b * k₂) + m * N k₁ k₂ := ⟨_, rfl⟩
    have e1 : N (a - m * k₁) (b - m * k₂) = m * m' := by
      rw [hm']; unfold N at h ⊢; linear_combination h
    -- `(a, b)` composed with the conjugate of the reduced pair, divided by `m`
    have e2 : N (p - a * k₁ - a * k₂ + b * k₂) (a * k₂ - b * k₁) = p * m' := by
      rw [hm']; unfold N at h ⊢; linear_combination (k₁ ^ 2 + k₁ * k₂ - k₂ ^ 2) * h
    obtain ⟨c1, c2⟩ := N_bound ha1 ha2 hb1 hb2
    rw [e1] at c1 c2
    have hlt : m' < m := by nlinarith
    have hgt : -m < m' := by nlinarith
    rcases lt_trichotomy m' 0 with hneg | hzero | hpos
    · -- negative cofactor: compose with `η`
      refine ih (-m').toNat (by omega) (-m') (a * k₂ - b * k₁)
        (p - a * k₁ - a * k₂ + b * k₂ + (a * k₂ - b * k₁)) rfl (by omega) (by omega) ?_
      rw [N_eta, e2]; ring
    · -- the reduced pair is zero: then `m ∣ p`
      rw [hzero, mul_zero] at e1
      obtain ⟨t2, t3⟩ := N_eq_zero e1
      have t4 : a = m * k₁ := by linarith
      have t5 : b = m * k₂ := by linarith
      have t6 : p = m * N k₁ k₂ := by
        apply mul_left_cancel₀ hm0.ne'
        rw [t4, t5] at h
        unfold N at h ⊢
        linear_combination -h
      rcases hp.dvd_or_dvd ⟨1, (by rw [mul_one]; exact t6.symm : m * N k₁ k₂ = p * 1)⟩ with
        h2 | h2
      · have := Int.le_of_dvd hm0 h2
        omega
      · obtain ⟨j, hj⟩ := h2
        have t7 : m * j = 1 := by
          apply mul_left_cancel₀ hp.ne_zero
          rw [hj] at t6
          linear_combination -t6
        exact absurd (Int.eq_one_of_mul_eq_one_right hm0.le t7) h1
    · exact ih m'.toNat (by omega) m' _ _ rfl hpos (by linarith) e2

/-- **Every prime factor of a value of the form is a value of the form**, when it does not
divide both numbers of the pair. -/
theorem prime_eq_form {p : ℤ} (hp : Prime p) (hp0 : 0 < p) {a b : ℤ}
    (hdvd : p ∣ N a b) (hab : ¬ (p ∣ a ∧ p ∣ b)) : ∃ c d : ℤ, p = N c d := by
  obtain ⟨k₁, a', ha, ha1, ha2⟩ := exists_balanced a hp0
  obtain ⟨k₂, b', hb, hb1, hb2⟩ := exists_balanced b hp0
  have hdvd' : p ∣ N a' b' := by
    have e1 : N a' b' = N a b - p * (2 * k₁ * a' + p * k₁ ^ 2 + k₁ * b' + k₂ * a' +
        p * k₁ * k₂ - 2 * k₂ * b' - p * k₂ ^ 2) := by
      rw [ha, hb]; unfold N; ring
    rw [e1]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hdvd'
  obtain ⟨c1, c2⟩ := N_bound ha1 ha2 hb1 hb2
  rw [hm] at c1 c2
  have hlt : m < p := by nlinarith
  have hgt : -p < m := by nlinarith
  rcases lt_trichotomy m 0 with hneg | hzero | hpos
  · refine prime_eq_form_aux hp (-m).toNat (-m) b' (a' + b') rfl (by omega) (by omega) ?_
    rw [N_eta, hm]; ring
  · rw [hzero, mul_zero] at hm
    obtain ⟨t2, t3⟩ := N_eq_zero hm
    exact absurd ⟨⟨k₁, by rw [ha, t2, add_zero]⟩, ⟨k₂, by rw [hb, t3, add_zero]⟩⟩ hab
  · exact prime_eq_form_aux hp m.toNat m a' b' rfl hpos hlt hm

/-! ### Division by a prime value -/

/-- **Division by a prime of the form.** If the prime `P = N(c, d)` divides `N(a, b)`, then
`(a, b)` is `(c, d)` or its conjugate `(c + d, −d)`, composed with some pair `(e, f)`. The
reason: `P` divides `(bc − ad)(ad + bc + bd)`, so it divides one of the two factors. -/
theorem div_form {P c d a b : ℤ} (hP : Prime P) (hPcd : P = N c d) (h : P ∣ N a b) :
    (∃ e f : ℤ, a = c * e + d * f ∧ b = c * f + d * e + d * f) ∨
      (∃ e f : ℤ, a = (c + d) * e - d * f ∧ b = (c + d) * f - d * e - d * f) := by
  unfold N at hPcd h
  have h1 : P ∣ (b * c - a * d) * (a * d + b * c + b * d) := by
    have e1 : (b * c - a * d) * (a * d + b * c + b * d) =
        b ^ 2 * P - d ^ 2 * (a ^ 2 + a * b - b ^ 2) := by
      rw [hPcd]; ring
    rw [e1]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
  have hP0 : P ≠ 0 := hP.ne_zero
  rcases hP.dvd_or_dvd h1 with h2 | h2
  · left
    obtain ⟨f, hf⟩ := h2
    have h3 : P ∣ (a * c + a * d - b * d) ^ 2 := by
      have e2 : (a * c + a * d - b * d) ^ 2 =
          (a ^ 2 + a * b - b ^ 2) * P - P * (f * (a * c + a * d - b * d) - P * f ^ 2) := by
        linear_combination (-(a ^ 2 + a * b - b ^ 2)) * hPcd +
          (-(a * c + a * d - b * d) + (b * c - a * d) + P * f) * hf
      rw [e2]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    obtain ⟨e, he⟩ := hP.dvd_of_dvd_pow h3
    refine ⟨e, f, mul_left_cancel₀ hP0 ?_, mul_left_cancel₀ hP0 ?_⟩
    · linear_combination a * hPcd + c * he + d * hf
    · linear_combination b * hPcd + c * hf + d * he + d * hf
  · right
    obtain ⟨f, hf⟩ := h2
    have h3 : P ∣ (a * c + b * d) ^ 2 := by
      have e2 : (a * c + b * d) ^ 2 =
          (a ^ 2 + a * b - b ^ 2) * P - P * (f * (a * c + b * d) - P * f ^ 2) := by
        linear_combination (-(a ^ 2 + a * b - b ^ 2)) * hPcd +
          (-(a * c + b * d) + (a * d + b * c + b * d) + P * f) * hf
      rw [e2]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    obtain ⟨e, he⟩ := hP.dvd_of_dvd_pow h3
    refine ⟨e, f, mul_left_cancel₀ hP0 ?_, mul_left_cancel₀ hP0 ?_⟩
    · linear_combination a * hPcd + (c + d) * he - d * hf
    · linear_combination b * hPcd + c * hf - d * he

/-- The value of the quotient. -/
theorem quot_N {p c d a b e f K : ℤ} (hp0 : p ≠ 0) (hpcd : p = N c d) (ha : a = c * e + d * f)
    (hb : b = c * f + d * e + d * f) (hN : N a b = p * K) : N e f = K := by
  apply mul_left_cancel₀ hp0
  rw [← hN, ha, hb, N_comp, ← hpcd]

/-- Dividing a second time by the same prime pair: the conjugate cannot come out, or `p` would
divide both numbers of the original pair. -/
theorem div_same {p c d : ℤ} (hp : Prime p) (hpcd : p = N c d) {a b e f : ℤ}
    (hab : ¬ (p ∣ a ∧ p ∣ b)) (ha : a = c * e + d * f) (hb : b = c * f + d * e + d * f)
    (h : p ∣ N e f) :
    ∃ g k : ℤ, e = c * g + d * k ∧ f = c * k + d * g + d * k ∧ ¬ (p ∣ e ∧ p ∣ f) := by
  have hef : ¬ (p ∣ e ∧ p ∣ f) := fun ⟨h1, h2⟩ => hab
    ⟨by rw [ha]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _),
     by rw [hb]; exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _))
          (dvd_mul_of_dvd_right h2 _)⟩
  rcases div_form hp hpcd h with ⟨g, k, h1, h2⟩ | ⟨g, k, h1, h2⟩
  · exact ⟨g, k, h1, h2, hef⟩
  · exact absurd ⟨⟨g, by rw [ha, h1, h2, hpcd]; unfold N; ring⟩,
      ⟨k, by rw [hb, h1, h2, hpcd]; unfold N; ring⟩⟩ hab

/-- **Dividing five times.** If `p⁵` divides `N(A, B)`, the prime `p` is a value of the form and
does not divide both `A` and `B`, then `(A, B)` is the fifth power of a pair `(c, d)` of value
`p`, composed with a pair `(i, j)`. -/
theorem div_pow5 {p : ℤ} (hp : Prime p) {c₀ d₀ : ℤ} (hpcd₀ : p = N c₀ d₀) {A B F : ℤ}
    (hAB : ¬ (p ∣ A ∧ p ∣ B)) (hN : N A B = p ^ 5 * F) :
    ∃ c d i j : ℤ, p = N c d ∧ A = R c d * i + S c d * j ∧
      B = R c d * j + S c d * i + S c d * j ∧ N i j = F := by
  have hp0 := hp.ne_zero
  have n0 : N A B = p * (p * (p * (p * (p * F)))) := by rw [hN]; ring
  -- the first division decides between the pair and its conjugate
  obtain ⟨c, d, hpcd, e₁, f₁, hA1, hB1⟩ : ∃ c d : ℤ, p = N c d ∧
      ∃ e f : ℤ, A = c * e + d * f ∧ B = c * f + d * e + d * f := by
    rcases div_form hp hpcd₀ ⟨_, n0⟩ with ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩
    · exact ⟨c₀, d₀, hpcd₀, e, f, h1, h2⟩
    · exact ⟨c₀ + d₀, -d₀, by rw [N_conj]; exact hpcd₀, e, f, by rw [h1]; ring, by rw [h2]; ring⟩
  have n1 := quot_N hp0 hpcd hA1 hB1 n0
  obtain ⟨e₂, f₂, hA2, hB2, hab1⟩ := div_same hp hpcd hAB hA1 hB1 ⟨_, n1⟩
  have n2 := quot_N hp0 hpcd hA2 hB2 n1
  obtain ⟨e₃, f₃, hA3, hB3, hab2⟩ := div_same hp hpcd hab1 hA2 hB2 ⟨_, n2⟩
  have n3 := quot_N hp0 hpcd hA3 hB3 n2
  obtain ⟨e₄, f₄, hA4, hB4, hab3⟩ := div_same hp hpcd hab2 hA3 hB3 ⟨_, n3⟩
  have n4 := quot_N hp0 hpcd hA4 hB4 n3
  obtain ⟨e₅, f₅, hA5, hB5, -⟩ := div_same hp hpcd hab3 hA4 hB4 ⟨_, n4⟩
  have n5 := quot_N hp0 hpcd hA5 hB5 n4
  refine ⟨c, d, e₅, f₅, hpcd, ?_, ?_, n5⟩
  · rw [hA1, hA2, hB2, hA3, hB3, hA4, hB4, hA5, hB5]; unfold R S M; ring
  · rw [hB1, hA2, hB2, hA3, hB3, hA4, hB4, hA5, hB5]; unfold R S M; ring

/-! ### Units: a pair of value `±1` is `±η^k`

Stated in the only form needed: it is `η^k`, `k < 5`, composed with a fifth power. The five pairs
`(u, v)` below are `η⁰, …, η⁴`, and `(u, v)` composed with `(X, Y)` is `(uX + vY, vX + (u+v)Y)`. -/

/-- `(A, B)` is a power of `η` composed with the fifth power of a pair. -/
def Q (A B : ℤ) : Prop :=
  ∃ u v s t : ℤ,
    ((u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)) ∧
      A = u * R s t + v * S s t ∧ B = v * R s t + (u + v) * S s t

theorem Q_one : Q 1 0 :=
  ⟨1, 0, 1, 0, Or.inl ⟨rfl, rfl⟩, by norm_num [R, S, M], by norm_num [R, S, M]⟩

theorem Q_eta : Q 0 1 :=
  ⟨0, 1, 1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), by norm_num [R, S, M], by norm_num [R, S, M]⟩

theorem Q.neg {A B : ℤ} (h : Q A B) : Q (-A) (-B) := by
  obtain ⟨u, v, s, t, huv, hA, hB⟩ := h
  exact ⟨u, v, -s, -t, huv, by rw [hA]; unfold R S M; ring, by rw [hB]; unfold R S M; ring⟩

/-- Composition with `η`: `(A, B) ↦ (B, A + B)`. Past `η⁴` the fifth power absorbs `η⁵`. -/
theorem Q.mul_η {A B : ℤ} (h : Q A B) : Q B (A + B) := by
  obtain ⟨u, v, s, t, huv, hA, hB⟩ := h
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, 1, s, t, by norm_num, by rw [hB]; ring, by rw [hA, hB]; ring⟩
  · exact ⟨1, 1, s, t, by norm_num, by rw [hB]; ring, by rw [hA, hB]; ring⟩
  · exact ⟨1, 2, s, t, by norm_num, by rw [hB]; ring, by rw [hA, hB]; ring⟩
  · exact ⟨2, 3, s, t, by norm_num, by rw [hB]; ring, by rw [hA, hB]; ring⟩
  · exact ⟨1, 0, t, s + t, by norm_num, by rw [hB]; unfold R S M; ring,
      by rw [hA, hB]; unfold R S M; ring⟩

/-- Composition with `η⁻¹ = (−1, 1)`: `(A, B) ↦ (B − A, A)`. -/
theorem Q.mul_ηinv {A B : ℤ} (h : Q A B) : Q (B - A) A := by
  obtain ⟨u, v, s, t, huv, hA, hB⟩ := h
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨2, 3, t - s, s, by norm_num, by rw [hA, hB]; unfold R S M; ring,
      by rw [hA]; unfold R S M; ring⟩
  · exact ⟨1, 0, s, t, by norm_num, by rw [hA, hB]; ring, by rw [hA]; ring⟩
  · exact ⟨0, 1, s, t, by norm_num, by rw [hA, hB]; ring, by rw [hA]; ring⟩
  · exact ⟨1, 1, s, t, by norm_num, by rw [hA, hB]; ring, by rw [hA]; ring⟩
  · exact ⟨1, 2, s, t, by norm_num, by rw [hA, hB]; ring, by rw [hA]; ring⟩

/-- Descent on a pair of non-negative numbers: `(a, b) = (b − a, a)` composed with `η`. -/
theorem Q_nonneg : ∀ (n : ℕ) (a b : ℤ), 0 ≤ a → 0 ≤ b → a + b = n →
    (N a b = 1 ∨ N a b = -1) → Q a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hn hN
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · -- b = 0, so a = 1
      subst hb0
      have ha1 : a = 1 := by
        unfold N at hN
        rcases hN with h | h <;> nlinarith
      subst ha1
      exact Q_one
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · -- a = 0, so b = 1
      subst ha0
      have hb1 : b = 1 := by
        unfold N at hN
        rcases hN with h | h <;> nlinarith
      subst hb1
      exact Q_eta
    · -- a, b > 0: then a ≤ b and we step down
      have hab : a ≤ b := by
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
      have h2 := h1.mul_η
      rwa [sub_add_cancel] at h2

/-- Descent on a pair with `a > 0 > b`: `(a, b) = −(−b, −a − b)` composed with `η⁻¹`. -/
theorem Q_pos_neg : ∀ (n : ℕ) (a b : ℤ), 0 < a → b < 0 → a - b = n →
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
      · -- b = −a, so a = 1
        obtain rfl : b = -a := by linarith
        have ha1 : a = 1 := by
          unfold N at hN
          rcases hN with h | h <;> nlinarith
        subst ha1
        have := Q_one.neg
        rwa [neg_zero, ← add_neg_cancel (1 : ℤ)] at this
      · have h2 : Q (-b) (-(a + b)) := by
          refine ih a.toNat (by omega) (-b) (-(a + b)) (by omega) (by omega) (by omega) ?_
          unfold N at hN ⊢
          rcases hN with h | h
          · right; linarith
          · left; linarith
        have h3 := h2.neg
        rwa [neg_neg, neg_neg] at h3
    have h4 := h1.mul_ηinv
    rwa [add_sub_cancel_right] at h4

/-- **Every pair of value `±1` is a power of `η` up to sign**, in the form `Q`. -/
theorem Q_of_N (a b : ℤ) (hN : N a b = 1 ∨ N a b = -1) : Q a b := by
  have hneg : Q (-a) (-b) → Q a b := fun h => by
    have := h.neg
    rwa [neg_neg, neg_neg] at this
  have hN' : N (-a) (-b) = 1 ∨ N (-a) (-b) = -1 := by
    unfold N at hN ⊢
    rcases hN with h | h
    · left; linarith
    · right; linarith
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact Q_nonneg (a + b).toNat a b ha hb (by omega) hN
  · rcases eq_or_lt_of_le ha with ha0 | hapos
    · exact hneg (Q_nonneg (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN')
    · exact Q_pos_neg (a - b).toNat a b hapos hb (by omega) hN
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · exact hneg (Q_nonneg (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN')
    · exact hneg (Q_pos_neg (-a - -b).toNat _ _ (by omega) (by omega) (by omega) hN')
  · exact hneg (Q_nonneg (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN')

/-! ### The key lemma -/

/-- A pair without common factor whose value is a fifth power is a fifth power up to a power of
`η`. Induction on `f`, one prime at a time. -/
theorem key_aux : ∀ (n : ℕ) (f A B : ℤ), f.natAbs = n → IsCoprime A B → N A B = f ^ 5 →
    Q A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f A B hn hcop hN
    by_cases hf1 : f.natAbs = 1
    · -- the value is `±1`
      refine Q_of_N A B ?_
      rw [hN]
      rcases Int.natAbs_eq f with h | h <;> rw [h, hf1]
      · left; norm_num
      · right; norm_num
    -- a prime factor `p` of `f`
    obtain ⟨p, hp, hpf⟩ := Nat.exists_prime_and_dvd hf1
    have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨f', hf'⟩ : (p : ℤ) ∣ f := Int.natCast_dvd.mpr hpf
    have hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) := fun ⟨h1, h2⟩ =>
      hpP.not_isUnit (hcop.isUnit_of_dvd' h1 h2)
    have hN' : N A B = (p : ℤ) ^ 5 * f' ^ 5 := by rw [hN, hf']; ring
    have hpdvd : (p : ℤ) ∣ N A B := ⟨p ^ 4 * f' ^ 5, by rw [hN']; ring⟩
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    obtain ⟨c₀, d₀, hcd₀⟩ := prime_eq_form hpP (by linarith) hpdvd hAB
    obtain ⟨c, d, i, j, -, hA, hB, hNij⟩ := div_pow5 hpP hcd₀ hAB hN'
    have hcop' : IsCoprime i j := by
      obtain ⟨u, v, huv⟩ := hcop
      exact ⟨u * R c d + v * S c d, u * S c d + v * R c d + v * S c d,
        by rw [hA, hB] at huv; linear_combination huv⟩
    have hlt : f'.natAbs < n := by
      have h0 : f ≠ 0 := by
        rintro rfl
        rw [zero_pow (by norm_num)] at hN
        obtain ⟨rfl, rfl⟩ := N_eq_zero hN
        obtain ⟨u, v, huv⟩ := hcop
        omega
      have h1 : f.natAbs = p * f'.natAbs := by rw [hf', Int.natAbs_mul, Int.natAbs_natCast]
      have h2 : 0 < f'.natAbs := by
        rw [Int.natAbs_pos]
        rintro rfl
        exact h0 (by rw [hf', mul_zero])
      have h3 := hp.two_le
      rw [← hn, h1]
      nlinarith
    obtain ⟨u, v, s, t, huv, hi, hj⟩ := ih _ hlt f' i j rfl hcop' hNij
    refine ⟨u, v, c * s + d * t, c * t + d * s + d * t, huv, ?_, ?_⟩
    · rw [hA, hi, hj, R_comp, S_comp]; ring
    · rw [hB, hi, hj, R_comp, S_comp]; ring

/-- **Key lemma.** If `A`, `B` have no common factor, `5 ∣ B`, and `N(A, B) = f⁵`, then `(A, B)`
is the fifth power of a pair `(a, b)`: `A = R(a, b)`, `B = 5·b·M(a, b)`. Moreover `N(a, b) = f`,
and `a`, `b` have no common factor. -/
theorem key_lemma {A B f : ℤ} (hcop : IsCoprime A B) (h5 : (5 : ℤ) ∣ B) (hN : N A B = f ^ 5) :
    ∃ a b : ℤ, A = R a b ∧ B = 5 * b * M a b ∧ N a b = f ∧ IsCoprime a b := by
  obtain ⟨u, v, a, b, huv, hA, hB⟩ := key_aux _ f A B rfl hcop hN
  have hA5 : ¬ (5 : ℤ) ∣ A := fun hA5 => by
    have := hcop.isUnit_of_dvd' hA5 h5
    rw [Int.isUnit_iff] at this
    omega
  -- only `η⁰` is compatible with `5 ∣ B`
  obtain ⟨rfl, rfl⟩ : u = 1 ∧ v = 0 := by
    obtain ⟨y, hy⟩ : ∃ y, S a b = 5 * y := ⟨b * M a b, by unfold S; ring⟩
    obtain ⟨k, hk⟩ := h5
    rw [hy] at hA hB
    rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    all_goals
      exfalso
      apply hA5
      omega
  have hA' : A = R a b := by rw [hA]; ring
  have hB' : B = S a b := by rw [hB]; ring
  refine ⟨a, b, hA', hB', ?_, ?_⟩
  · apply (Odd.strictMono_pow (by decide : Odd 5)).injective
    show N a b ^ 5 = f ^ 5
    rw [← hN, hA', hB', N_pow5]
  · obtain ⟨x, y, hxy⟩ := hcop
    exact ⟨x * (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 10 * a * b ^ 3 + 10 * b ^ 4),
      x * (3 * b ^ 4) + y * (5 * M a b), by
        rw [hA', hB'] at hxy
        unfold R S at hxy
        linear_combination hxy⟩

end Fermat.Five.Plain
