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
# The form `a² + 3b²` and the one lemma the exponent 3 needs

Fermat studied the numbers `a² + 3b²` himself: he stated that every prime which exceeds a
multiple of 3 by one is of this form (recalled, not checked here against the primary text).
Euler's proof of the cube case of Fermat's Last Theorem (*Algebra*, 1770) rests on one statement
about this form:

> **Key lemma** (`cube_form`). If `a`, `b` have no common factor and `a² + 3b²` is a cube `r³`,
> then there are `s`, `t` with
> `a = s³ − 9 s t²`, `b = 3 s² t − 3 t³`, and `r = s² + 3t²`.

(The cube is then necessarily odd, that is, `a` and `b` are of opposite parity:
`odd_of_form_eq_cube`.)

Read with `√−3` this says "`a + b√−3` is the cube of `s + t√−3`". Euler argued exactly so, as if
the numbers `s + t√−3` had unique factorisation. They do not (`4 = 2·2 = (1 + √−3)(1 − √−3)`), and
this gap in his proof is well known; so is the repair, which is what is formalised here. Nothing
below leaves the whole numbers: there is no `√−3`, only pairs and the rule by which they compose.

Everything in this file is classical (Euler 1770 for the lemma; the gap and its repair are
textbook material). What is done here is a formal proof with integers only.

## The route

1. **Composition** (`comp_form`): `(a² + 3b²)(c² + 3d²) = (ac − 3bd)² + 3(ad + bc)²`.
2. **Division by a prime of the form** (`div_form`): if a prime `P = c² + 3d²` divides
   `a² + 3b²`, then `(a, b)` is `(c, d)` or `(c, −d)` composed with a pair `(e, f)`. The reason:
   `P` divides `(bc − ad)(bc + ad)`, so it divides one of the two factors.
3. **The even case** (`exists_quarter`): an even `a² + 3b²` is four times a number of the same
   form. This is how the bad prime 2 is handled: it only ever enters as `4 = 1² + 3·1²`.
4. **Every odd prime factor is of the form** (`prime_eq_form`): if an odd prime `p` divides
   `a² + 3b²` and does not divide `b`, then `p = c² + 3d²`. This is the step missing from
   Euler's argument. The proof is a descent on the cofactor `m` in `a² + 3b² = p·m`: reduce
   `a`, `b` modulo `m` to get `a'² + 3b'² = m·m'` with `m' < m`, and compose `(a, b)` with
   `(a', −b')`; both coordinates of the result are divisible by `m`, which leaves `p·m'` of the
   form. The reduction needs `|a'|, |b'| < m/2` strictly, which fails for even `m`; then step 3
   replaces `m` by `m/4`.
5. **The key lemma** (`cube_form`), by induction on the odd number `r`. Take a prime `p`
   dividing `r`; it is `c² + 3d²` by step 4. Divide `(a, b)` by it three times (step 2). Each
   time the same sign of `d` must occur, for otherwise `(c, d)` and `(c, −d)` would both come
   out and `p` would divide both `a` and `b`. So `(a, b) = (c, d)³ ∘ (i, j)` with
   `i² + 3j² = (r/p)³`, and the induction hypothesis applies to `(i, j)`.

The last section collects small facts about parity, coprimality and size used by the two
descents built on this lemma (`Fermat/Three/Descent.lean`, `Fermat/Other/CubeTwo.lean`).

A note on the imports. They are kept narrow on purpose. With `import Mathlib.Tactic` (or
`import Mathlib`) in scope the same proofs check, but the automation then finds the ring structure
of `ℤ` through `Int.instNormedCommRing`, and the checked proof terms refer to the real numbers.
With the imports below no constant these proofs depend on comes from analysis, topology, the real
or complex numbers, fields, or any quadratic or cyclotomic ring.
-/

namespace Fermat.Three

/-! ### Composition and division -/

/-- The composition rule of the form `a² + 3b²`. -/
theorem comp_form (a b c d : ℤ) :
    (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) =
      (a * c - 3 * b * d) ^ 2 + 3 * (a * d + b * c) ^ 2 := by
  ring

/-- The same with the other sign. -/
theorem comp_form' (a b c d : ℤ) :
    (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) =
      (a * c + 3 * b * d) ^ 2 + 3 * (a * d - b * c) ^ 2 := by
  ring

/-- **Division by a prime of the form.** If the prime `P = c² + 3d²` divides `a² + 3b²`, then
`(a, b)` is `(c, d)` or `(c, −d)` composed with some pair `(e, f)`. -/
theorem div_form {P c d a b : ℤ} (hP : Prime P) (hPcd : P = c ^ 2 + 3 * d ^ 2)
    (h : P ∣ a ^ 2 + 3 * b ^ 2) :
    (∃ e f : ℤ, a = c * e - 3 * d * f ∧ b = c * f + d * e) ∨
      (∃ e f : ℤ, a = c * e + 3 * d * f ∧ b = c * f - d * e) := by
  have h1 : P ∣ (b * c - a * d) * (b * c + a * d) := by
    have e1 : (b * c - a * d) * (b * c + a * d) = b ^ 2 * P - d ^ 2 * (a ^ 2 + 3 * b ^ 2) := by
      rw [hPcd]; ring
    rw [e1]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
  have hP0 : P ≠ 0 := hP.ne_zero
  rcases hP.dvd_or_dvd h1 with h2 | h2
  · left
    obtain ⟨f, hf⟩ := h2
    have h3 : P ∣ (a * c + 3 * b * d) ^ 2 := by
      have e2 : (a * c + 3 * b * d) ^ 2 = (a ^ 2 + 3 * b ^ 2) * P - P * (3 * P * f ^ 2) := by
        linear_combination -(a ^ 2 + 3 * b ^ 2) * hPcd - 3 * (b * c - a * d + P * f) * hf
      rw [e2]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    obtain ⟨e, he⟩ := hP.dvd_of_dvd_pow h3
    refine ⟨e, f, mul_left_cancel₀ hP0 ?_, mul_left_cancel₀ hP0 ?_⟩
    · linear_combination a * hPcd + c * he - 3 * d * hf
    · linear_combination b * hPcd + c * hf + d * he
  · right
    obtain ⟨f, hf⟩ := h2
    have h3 : P ∣ (a * c - 3 * b * d) ^ 2 := by
      have e2 : (a * c - 3 * b * d) ^ 2 = (a ^ 2 + 3 * b ^ 2) * P - P * (3 * P * f ^ 2) := by
        linear_combination -(a ^ 2 + 3 * b ^ 2) * hPcd - 3 * (b * c + a * d + P * f) * hf
      rw [e2]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    obtain ⟨e, he⟩ := hP.dvd_of_dvd_pow h3
    refine ⟨e, f, mul_left_cancel₀ hP0 ?_, mul_left_cancel₀ hP0 ?_⟩
    · linear_combination a * hPcd + c * he + 3 * d * hf
    · linear_combination b * hPcd + c * hf - d * he

/-! ### The prime 2 -/

/-- `a² + 3b²` has the parity of `a + b`. -/
theorem form_emod_two (a b : ℤ) : (a ^ 2 + 3 * b ^ 2) % 2 = (a + b) % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, a ^ 2 + 3 * b ^ 2 = (a + b) + 2 * k := by
    obtain ⟨i, hi⟩ := Int.even_mul_pred_self a
    obtain ⟨j, hj⟩ := Int.even_mul_pred_self b
    exact ⟨i + 3 * j + b, by linear_combination hi + 3 * hj⟩
  omega

/-- A cube has the parity of its root. -/
theorem cube_emod_two (x : ℤ) : x ^ 3 % 2 = x % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, x ^ 3 = x + 2 * k := by
    obtain ⟨i, hi⟩ := Int.even_mul_pred_self x
    exact ⟨i * (x + 1), by linear_combination (x + 1) * hi⟩
  omega

/-- **The even case.** An even value of the form is four times a value of the form: if `a`, `b`
are both odd, then `(a, b)` is `(1, 1)` or `(1, −1)` composed with a pair `(e, f)`. -/
theorem exists_quarter {a b : ℤ} (h : (a ^ 2 + 3 * b ^ 2) % 2 = 0) :
    ∃ e f : ℤ, a ^ 2 + 3 * b ^ 2 = 4 * (e ^ 2 + 3 * f ^ 2) := by
  rw [form_emod_two] at h
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · -- both even
    obtain ⟨a₁, rfl⟩ : ∃ a₁, a = 2 * a₁ := ⟨a / 2, by omega⟩
    obtain ⟨b₁, rfl⟩ : ∃ b₁, b = 2 * b₁ := ⟨b / 2, by omega⟩
    exact ⟨a₁, b₁, by ring⟩
  · -- both odd: 4 divides a − b or a + b
    rcases Int.emod_two_eq_zero_or_one ((a - b) / 2) with hk | hk
    · obtain ⟨k, rfl⟩ : ∃ k, a = b + 4 * k := ⟨(a - b) / 4, by omega⟩
      exact ⟨b + k, -k, by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k - b := ⟨(a + b) / 4, by omega⟩
      exact ⟨k - b, k, by ring⟩

/-! ### Every odd prime factor is of the form -/

/-- Division with the remainder of least absolute value, by an odd number. -/
theorem exists_balanced (a : ℤ) {m : ℤ} (hm : 0 < m) (hodd : m % 2 = 1) :
    ∃ k r : ℤ, a = m * k + r ∧ -m < 2 * r ∧ 2 * r < m := by
  obtain ⟨q, r₀, h1, h2, h3⟩ : ∃ q r₀ : ℤ, a = m * q + r₀ ∧ 0 ≤ r₀ ∧ r₀ < m :=
    ⟨a / m, a % m, (Int.mul_ediv_add_emod a m).symm, Int.emod_nonneg a hm.ne',
      Int.emod_lt_of_pos a hm⟩
  by_cases h : 2 * r₀ < m
  · exact ⟨q, r₀, h1, by linarith, h⟩
  · exact ⟨q + 1, r₀ - m, by linarith, by omega, by linarith⟩

/-- The descent on the cofactor: if `p·m` is of the form with `0 < m < p`, so is `p`. -/
theorem prime_eq_form_aux {p : ℤ} (hp : Prime p) (hp0 : 0 < p) :
    ∀ (n : ℕ) (m a b : ℤ), m.toNat = n → 0 < m → m < p → a ^ 2 + 3 * b ^ 2 = p * m →
      ∃ c d : ℤ, p = c ^ 2 + 3 * d ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m a b hn hm0 hmp h
    by_cases h1 : m = 1
    · exact ⟨a, b, by rw [h, h1, mul_one]⟩
    rcases Int.emod_two_eq_zero_or_one m with hev | hodd
    · -- `m` even: `p` is odd, so `4 ∣ m`, and the form is divisible by 4
      obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      obtain ⟨e, f, hef⟩ := exists_quarter (a := a) (b := b)
        (by rw [h]; exact Int.emod_eq_zero_of_dvd ⟨p * k, by ring⟩)
      have hpodd : p % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one p with h0 | h0
        · exfalso
          obtain ⟨j, hj⟩ : ∃ j, p = 2 * j := ⟨p / 2, by omega⟩
          rcases hp.dvd_or_dvd ⟨1, (by rw [mul_one]; exact hj.symm : 2 * j = p * 1)⟩ with h2 | h2
          · have := Int.le_of_dvd (by norm_num) h2
            omega
          · have := Int.le_of_dvd (by omega) h2
            omega
        · exact h0
      obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨e ^ 2 + 3 * f ^ 2 - q * k, by
        rw [hq] at h; linarith⟩
      exact ih j.toNat (by omega) j e f rfl (by omega) (by omega) (by linarith)
    · -- `m` odd: reduce `a`, `b` modulo `m`
      obtain ⟨k₁, a', ha, ha1, ha2⟩ := exists_balanced a hm0 hodd
      obtain ⟨k₂, b', hb, hb1, hb2⟩ := exists_balanced b hm0 hodd
      obtain rfl : a' = a - m * k₁ := by linarith
      obtain rfl : b' = b - m * k₂ := by linarith
      obtain ⟨m', hm'⟩ :
          ∃ m', m' = p - 2 * (a * k₁ + 3 * b * k₂) + m * (k₁ ^ 2 + 3 * k₂ ^ 2) := ⟨_, rfl⟩
      have e1 : (a - m * k₁) ^ 2 + 3 * (b - m * k₂) ^ 2 = m * m' := by
        rw [hm']; linear_combination h
      have e2 : (p - (a * k₁ + 3 * b * k₂)) ^ 2 + 3 * (a * k₂ - b * k₁) ^ 2 = p * m' := by
        rw [hm']; linear_combination (k₁ ^ 2 + 3 * k₂ ^ 2) * h
      have hlt : m' < m := by
        have s1 : (2 * (a - m * k₁)) ^ 2 < m ^ 2 := by nlinarith
        have s2 : (2 * (b - m * k₂)) ^ 2 < m ^ 2 := by nlinarith
        have s3 : m * m' < m * m := by nlinarith
        exact lt_of_mul_lt_mul_left s3 hm0.le
      have hpos : 0 < m' := by
        by_contra hneg
        rw [not_lt] at hneg
        have t1 : m * m' ≤ 0 := by nlinarith
        have t2 : (a - m * k₁) ^ 2 = 0 := by
          nlinarith [sq_nonneg (a - m * k₁), sq_nonneg (b - m * k₂)]
        have t3 : (b - m * k₂) ^ 2 = 0 := by
          nlinarith [sq_nonneg (a - m * k₁), sq_nonneg (b - m * k₂)]
        have t4 : a = m * k₁ := by
          have := pow_eq_zero_iff (two_ne_zero) |>.mp t2
          linarith
        have t5 : b = m * k₂ := by
          have := pow_eq_zero_iff (two_ne_zero) |>.mp t3
          linarith
        -- then `m ∣ p`
        have t6 : p = m * (k₁ ^ 2 + 3 * k₂ ^ 2) := by
          apply mul_left_cancel₀ hm0.ne'
          rw [t4, t5] at h
          linear_combination -h
        rcases hp.dvd_or_dvd ⟨1, (by rw [mul_one]; exact t6.symm :
            m * (k₁ ^ 2 + 3 * k₂ ^ 2) = p * 1)⟩ with h2 | h2
        · have := Int.le_of_dvd hm0 h2
          omega
        · obtain ⟨j, hj⟩ := h2
          have t7 : m * j = 1 := by
            apply mul_left_cancel₀ hp.ne_zero
            rw [hj] at t6
            linear_combination -t6
          exact h1 (Int.eq_one_of_mul_eq_one_right hm0.le t7)
      exact ih m'.toNat (by omega) m' _ _ rfl hpos (by linarith) e2

/-- **Every odd prime factor of `a² + 3b²` is of the form** (when it does not divide `b`). -/
theorem prime_eq_form {p : ℤ} (hp : Prime p) (hp0 : 0 < p) (hodd : p % 2 = 1) {a b : ℤ}
    (hdvd : p ∣ a ^ 2 + 3 * b ^ 2) (hb : ¬ p ∣ b) : ∃ c d : ℤ, p = c ^ 2 + 3 * d ^ 2 := by
  obtain ⟨k₁, a', ha, ha1, ha2⟩ := exists_balanced a hp0 hodd
  obtain ⟨k₂, b', hb', hb1, hb2⟩ := exists_balanced b hp0 hodd
  have hdvd' : p ∣ a' ^ 2 + 3 * b' ^ 2 := by
    have e1 : a' ^ 2 + 3 * b' ^ 2 =
        (a ^ 2 + 3 * b ^ 2) - p * (2 * k₁ * a' + p * k₁ ^ 2 + 3 * (2 * k₂ * b' + p * k₂ ^ 2)) := by
      rw [ha, hb']; ring
    rw [e1]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hdvd'
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    exact hb ⟨k₂, by rw [hb']; ring⟩
  have hm0 : 0 < m := by
    by_contra hneg
    rw [not_lt] at hneg
    have t1 : 0 < b' ^ 2 := by positivity
    nlinarith [sq_nonneg a']
  have hmp : m < p := by
    have s1 : (2 * a') ^ 2 < p ^ 2 := by nlinarith
    have s2 : (2 * b') ^ 2 < p ^ 2 := by nlinarith
    have s3 : p * m < p * p := by nlinarith
    exact lt_of_mul_lt_mul_left s3 hp0.le
  exact prime_eq_form_aux hp hp0 m.toNat m a' b' rfl hm0 hmp hm

/-! ### The key lemma -/

theorem cube_form_aux : ∀ (n : ℕ) (r a b : ℤ), r.toNat = n → 0 < r → r % 2 = 1 → IsCoprime a b →
    a ^ 2 + 3 * b ^ 2 = r ^ 3 →
    ∃ s t : ℤ, a = s ^ 3 - 9 * s * t ^ 2 ∧ b = 3 * s ^ 2 * t - 3 * t ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r a b hn hr0 hodd hab h
    by_cases hr1 : r = 1
    · -- `a² + 3b² = 1`: the pair is `(±1, 0)`
      subst hr1
      have hb : b = 0 := by
        by_contra hb
        have : 0 < b ^ 2 := by positivity
        nlinarith [sq_nonneg a]
      subst hb
      have ha : a ^ 2 = 1 := by linarith
      exact ⟨a, 0, by linear_combination (-a) * ha, by ring⟩
    -- a prime factor `p` of `r`
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (n := r.toNat) (by omega)
    have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨r', hr'⟩ : (p : ℤ) ∣ r := by
      have := Int.natCast_dvd_natCast.mpr hpr
      rwa [Int.toNat_of_nonneg hr0.le] at this
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hr'0 : 0 < r' := by
      by_contra hneg
      rw [not_lt] at hneg
      nlinarith
    have hpodd : (p : ℤ) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one (p : ℤ) with h0 | h0
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j, (p : ℤ) = 2 * j := ⟨p / 2, by omega⟩
        have : r = 2 * (j * r') := by rw [hr', hj]; ring
        omega
      · exact h0
    have hr'odd : r' % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one r' with h0 | h0
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j, r' = 2 * j := ⟨r' / 2, by omega⟩
        have : r = 2 * (p * j) := by rw [hr', hj]; ring
        omega
      · exact h0
    have hpb : ¬ (p : ℤ) ∣ b := by
      intro hb
      have ha : (p : ℤ) ∣ a := by
        apply hpP.dvd_of_dvd_pow (n := 2)
        have e1 : a ^ 2 = r ^ 3 - 3 * b ^ 2 := by linarith
        rw [e1]
        exact dvd_sub (dvd_pow ⟨r', hr'⟩ (by norm_num))
          (dvd_mul_of_dvd_right (dvd_pow hb (by norm_num)) _)
      exact hpP.not_isUnit (hab.isUnit_of_dvd' ha hb)
    have hpdvd : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := ⟨p ^ 2 * r' ^ 3, by rw [h, hr']; ring⟩
    obtain ⟨c₀, d₀, hcd₀⟩ := prime_eq_form hpP (by linarith) hpodd hpdvd hpb
    -- first division; fix the sign of `d` by it
    obtain ⟨c, d, hcd, e, f, hae, hbf⟩ : ∃ c d : ℤ, (p : ℤ) = c ^ 2 + 3 * d ^ 2 ∧
        ∃ e f : ℤ, a = c * e - 3 * d * f ∧ b = c * f + d * e := by
      rcases div_form hpP hcd₀ hpdvd with ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩
      · exact ⟨c₀, d₀, hcd₀, e, f, h1, h2⟩
      · exact ⟨c₀, -d₀, by rw [hcd₀]; ring, e, f, by rw [h1]; ring, by rw [h2]; ring⟩
    have hef : e ^ 2 + 3 * f ^ 2 = p * (p * r' ^ 3) := by
      apply mul_left_cancel₀ hpP.ne_zero
      calc (p : ℤ) * (e ^ 2 + 3 * f ^ 2) = a ^ 2 + 3 * b ^ 2 := by rw [hae, hbf, hcd]; ring
        _ = p * (p * (p * r' ^ 3)) := by rw [h, hr']; ring
    -- second division: the other sign would put `p` into `b`
    rcases div_form hpP hcd (a := e) (b := f) ⟨p * r' ^ 3, hef⟩ with
      ⟨g, k, h1, h2⟩ | ⟨g, k, h1, h2⟩
    swap
    · exact absurd ⟨k, by rw [hbf, h1, h2, hcd]; ring⟩ hpb
    have hgk : g ^ 2 + 3 * k ^ 2 = p * r' ^ 3 := by
      apply mul_left_cancel₀ hpP.ne_zero
      calc (p : ℤ) * (g ^ 2 + 3 * k ^ 2) = e ^ 2 + 3 * f ^ 2 := by rw [h1, h2, hcd]; ring
        _ = p * (p * r' ^ 3) := hef
    -- third division
    rcases div_form hpP hcd (a := g) (b := k) ⟨r' ^ 3, hgk⟩ with ⟨i, j, h3, h4⟩ | ⟨i, j, h3, h4⟩
    swap
    · exact absurd ⟨c * j + d * i, by rw [hbf, h1, h2, h3, h4, hcd]; ring⟩ hpb
    have hij : i ^ 2 + 3 * j ^ 2 = r' ^ 3 := by
      apply mul_left_cancel₀ hpP.ne_zero
      calc (p : ℤ) * (i ^ 2 + 3 * j ^ 2) = g ^ 2 + 3 * k ^ 2 := by rw [h3, h4, hcd]; ring
        _ = p * r' ^ 3 := hgk
    -- `(a, b) = (c, d)³ ∘ (i, j)`
    have ha' : a = (c ^ 3 - 9 * c * d ^ 2) * i - 3 * (3 * c ^ 2 * d - 3 * d ^ 3) * j := by
      rw [hae, h1, h2, h3, h4]; ring
    have hb' : b = (c ^ 3 - 9 * c * d ^ 2) * j + (3 * c ^ 2 * d - 3 * d ^ 3) * i := by
      rw [hbf, h1, h2, h3, h4]; ring
    have hcop : IsCoprime i j := by
      obtain ⟨u, v, huv⟩ := hab
      exact ⟨u * (c ^ 3 - 9 * c * d ^ 2) + v * (3 * c ^ 2 * d - 3 * d ^ 3),
        -3 * u * (3 * c ^ 2 * d - 3 * d ^ 3) + v * (c ^ 3 - 9 * c * d ^ 2),
        by linear_combination huv - u * ha' - v * hb'⟩
    have hlt : r'.toNat < n := by
      have : r' < r := by nlinarith
      omega
    obtain ⟨s, t, hs, ht⟩ := ih r'.toNat hlt r' i j rfl hr'0 hr'odd hcop hij
    refine ⟨c * s - 3 * d * t, c * t + d * s, ?_, ?_⟩
    · rw [ha', hs, ht]; ring
    · rw [hb', hs, ht]; ring

/-- The key lemma for an odd `r`; `cube_form` below removes the hypothesis. -/
theorem cube_form_of_odd {a b r : ℤ} (hab : IsCoprime a b) (hodd : r % 2 = 1)
    (h : a ^ 2 + 3 * b ^ 2 = r ^ 3) :
    ∃ s t : ℤ, a = s ^ 3 - 9 * s * t ^ 2 ∧ b = 3 * s ^ 2 * t - 3 * t ^ 3 ∧
      r = s ^ 2 + 3 * t ^ 2 ∧ IsCoprime s t := by
  have hr0 : 0 < r := by
    by_contra hneg
    rw [not_lt] at hneg
    have hr : r < 0 := lt_of_le_of_ne hneg (by omega)
    have : r ^ 3 < 0 := Odd.pow_neg (by decide) hr
    nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨s, t, hs, ht⟩ := cube_form_aux r.toNat r a b rfl hr0 hodd hab h
  refine ⟨s, t, hs, ht, ?_, ?_⟩
  · apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    show r ^ 3 = (s ^ 2 + 3 * t ^ 2) ^ 3
    rw [← h, hs, ht]; ring
  · have h1 : IsCoprime (s * (s ^ 2 - 9 * t ^ 2)) (t * (3 * s ^ 2 - 3 * t ^ 2)) := by
      convert hab using 1
      · rw [hs]; ring
      · rw [ht]; ring
    exact h1.of_mul_left_left.of_mul_right_left

/-- If `a`, `b` have no common factor and `a² + 3b²` is a cube, the cube is odd: were it even,
`a` and `b` would both be odd, and then `a² + 3b²` leaves the remainder 4 on division by 8. -/
theorem odd_of_form_eq_cube {a b r : ℤ} (hab : IsCoprime a b) (h : a ^ 2 + 3 * b ^ 2 = r ^ 3) :
    r % 2 = 1 := by
  by_contra hr
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = 2 * r₁ := ⟨r / 2, by omega⟩
  have hsum : (a + b) % 2 = 0 := by
    have := cube_emod_two (2 * r₁)
    rw [← form_emod_two, h]
    omega
  have ha : a % 2 = 1 := by
    by_contra ha
    have h2 : IsUnit (2 : ℤ) := hab.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero (by omega))
      (Int.dvd_of_emod_eq_zero (by omega))
    rw [Int.isUnit_iff] at h2
    omega
  obtain ⟨a₁, rfl⟩ : ∃ a₁, a = 2 * a₁ + 1 := ⟨a / 2, by omega⟩
  obtain ⟨b₁, rfl⟩ : ∃ b₁, b = 2 * b₁ + 1 := ⟨b / 2, by omega⟩
  obtain ⟨i, hi⟩ := Int.even_mul_succ_self a₁
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self b₁
  have e : 8 * r₁ ^ 3 = 8 * (i + 3 * j) + 4 := by linear_combination -h + 4 * hi + 12 * hj
  omega

/-- **The key lemma** (Euler). If `a`, `b` have no common factor and `a² + 3b²` is a cube `r³`,
then `(a, b)` is the cube of a pair `(s, t)`: `a = s³ − 9st²`, `b = 3s²t − 3t³`. Moreover
`r = s² + 3t²`, and `s`, `t` have no common factor. (Here `r` is odd and `a`, `b` are of opposite
parity; that need not be assumed, by `odd_of_form_eq_cube`.) -/
theorem cube_form {a b r : ℤ} (hab : IsCoprime a b) (h : a ^ 2 + 3 * b ^ 2 = r ^ 3) :
    ∃ s t : ℤ, a = s ^ 3 - 9 * s * t ^ 2 ∧ b = 3 * s ^ 2 * t - 3 * t ^ 3 ∧
      r = s ^ 2 + 3 * t ^ 2 ∧ IsCoprime s t :=
  cube_form_of_odd hab (odd_of_form_eq_cube hab h) h

/-- The converse, for the record: the cube of a pair has the cube of its value as value. -/
theorem form_cube (s t : ℤ) :
    (s ^ 3 - 9 * s * t ^ 2) ^ 2 + 3 * (3 * s ^ 2 * t - 3 * t ^ 3) ^ 2 =
      (s ^ 2 + 3 * t ^ 2) ^ 3 := by
  ring

/-! ### Small facts for the descents -/

/-- If `s`, `t` have no common factor and `s + t` is odd, then `s − t`, `s + t` have none. -/
theorem isCoprime_sub_add {s t : ℤ} (hst : IsCoprime s t) (hodd : (s + t) % 2 = 1) :
    IsCoprime (s - t) (s + t) := by
  obtain ⟨u, v, huv⟩ := hst
  obtain ⟨m, hm⟩ : ∃ m, s + t = 2 * m + 1 := ⟨(s + t) / 2, by omega⟩
  exact ⟨-m * (u - v), 1 - m * (u + v), by linear_combination hm - 2 * m * huv⟩

/-- An odd number has no common factor with 2. -/
theorem isCoprime_two_of_odd {n : ℤ} (hodd : n % 2 = 1) : IsCoprime 2 n := by
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  exact ⟨-m, 1, by linarith⟩

/-- Three numbers, pairwise without common factor, whose product is a cube, are cubes. -/
theorem cubes_of_mul_eq_cube {x y z w : ℤ} (hxy : IsCoprime x y) (hxz : IsCoprime x z)
    (hyz : IsCoprime y z) (h : x * y * z = w ^ 3) :
    ∃ A B C : ℤ, x = A ^ 3 ∧ y = B ^ 3 ∧ z = C ^ 3 := by
  have h1 : IsCoprime (x * y) z := hxz.mul_left hyz
  obtain ⟨D, hD⟩ := Int.eq_pow_of_mul_eq_pow_odd_left h1 (by decide) h
  obtain ⟨C, hC⟩ := Int.eq_pow_of_mul_eq_pow_odd_right h1 (by decide) h
  obtain ⟨A, hA⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hxy (by decide) hD
  obtain ⟨B, hB⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hxy (by decide) hD
  exact ⟨A, B, C, hA, hB, hC⟩

/-- The factors `s − t`, `s + t` of the second coordinate of a cube, with `t` or `2t`. -/
theorem isCoprime_factors_im {s t : ℤ} (hst : IsCoprime s t) (hodd : (s + t) % 2 = 1) :
    IsCoprime t (s - t) ∧ IsCoprime t (s + t) ∧ IsCoprime (s - t) (s + t) ∧
      IsCoprime (2 * t) (s - t) ∧ IsCoprime (2 * t) (s + t) := by
  have h1 : IsCoprime t (s - t) := by
    have := hst.symm.add_mul_left_right (-1)
    convert this using 1
    ring
  have h2 : IsCoprime t (s + t) := by
    have := hst.symm.add_mul_left_right 1
    convert this using 1
    ring
  exact ⟨h1, h2, isCoprime_sub_add hst hodd, (isCoprime_two_of_odd (by omega)).mul_left h1,
    (isCoprime_two_of_odd hodd).mul_left h2⟩

/-- The factors `s − 3t`, `s + 3t` of the first coordinate of a cube, with `s` or `2s`,
when 3 does not divide `s`. -/
theorem isCoprime_factors_re {s t : ℤ} (hst : IsCoprime s t) (hodd : (s + t) % 2 = 1)
    (h3 : ¬ (3 : ℤ) ∣ s) :
    IsCoprime s (s - 3 * t) ∧ IsCoprime s (s + 3 * t) ∧ IsCoprime (s - 3 * t) (s + 3 * t) ∧
      IsCoprime (2 * s) (s - 3 * t) ∧ IsCoprime (2 * s) (s + 3 * t) := by
  have h3s : IsCoprime s 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hs3t : IsCoprime s (3 * t) := h3s.mul_right hst
  have h1 : IsCoprime s (s - 3 * t) := by
    have := hs3t.neg_right.add_mul_left_right 1
    convert this using 1
    ring
  have h2 : IsCoprime s (s + 3 * t) := by
    have := hs3t.add_mul_left_right 1
    convert this using 1
    ring
  exact ⟨h1, h2, isCoprime_sub_add hs3t (by omega),
    (isCoprime_two_of_odd (by omega)).mul_left h1, (isCoprime_two_of_odd (by omega)).mul_left h2⟩

/-- Comparing sizes through cubes: if `A³ = m` and `z³ = m·k·N` with `m, k ≠ 0` and `N > 1`,
then `|A| < |z|`. -/
theorem natAbs_lt_of_cube {A z m k N : ℤ} (hA : A ^ 3 = m) (hz : z ^ 3 = m * k * N)
    (hm : m ≠ 0) (hk : k ≠ 0) (hN : 1 < N) : A.natAbs < z.natAbs := by
  have a1 : 1 ≤ |m| := Int.one_le_abs hm
  have a2 : 1 ≤ |k| := Int.one_le_abs hk
  have a3 : |N| = N := abs_of_pos (by linarith)
  have h1 : |A| ^ 3 < |z| ^ 3 := by
    rw [← abs_pow, ← abs_pow, hA, hz, abs_mul, abs_mul, a3]
    have b1 : |m| ≤ |m| * |k| := le_mul_of_one_le_right (abs_nonneg m) a2
    have b2 : |m| * |k| * 2 ≤ |m| * |k| * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h2 : |A| < |z| := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg z) h1
  exact Int.natAbs_lt_iff_sq_lt.mpr (sq_lt_sq.mpr h2)

end Fermat.Three
