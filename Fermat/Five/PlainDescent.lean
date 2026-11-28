import Fermat.Five.PlainForm
import Mathlib.NumberTheory.FLT.Basic

/-!
# Exponent 5 with whole numbers only: the descent

Fermat's Last Theorem for fifth powers, a second time. `Fermat/Five/Descent.lean` proves it on top
of `Fermat/Five/Golden.lean`, where pairs of integers are elements of a ring from Mathlib. Here
the same descent stands on `Fermat/Five/PlainForm.lean`, where a pair is two integers and nothing
else. The proof is the same proof (in outline the one of 1825, Dirichlet and Legendre; classical);
what changes is what the checked proof terms refer to.

## How it goes

* **No number divisible by 5** (`caseI`): a fifth power not divisible by 5 leaves the remainder
  1, 7, 18 or 24 on division by 25, and no three of these add up to a multiple of 25.
* **`5 ∣ z`** (`caseII_aux`): then `5 ∣ x + y`, say `x + y = 5r`, and
  `x⁵ + y⁵ = 25r · N(A, B)` for the pair `(A, B) = (10r² − xy, 5r²)`. The two factors have no
  common factor, so `N(A, B)` is a fifth power, and the key lemma gives `(A, B) = (a, b)⁵`, whose
  second coordinate is `5·b·M(a, b)`. Hence `r² = b·M(a, b)`, and `M(a, b)` is a fifth power.
  But `M(a, b) = N(a² + ab + b², b²)`, a pair whose second coordinate is a square again. So the
  step repeats with a smaller `b` (`D.descend`), which cannot go on (`not_D`).

The passage from natural numbers to integers and to three numbers without common factor is done
by hand, as in `Fermat/Three/Descent.lean`: Mathlib's own lemma for it goes through the rational
numbers. Remainders are taken in `ℤ` with `%`; there is no `ZMod`.
-/

namespace Fermat.Five.Plain

/-! ### Remainders of fifth powers modulo 25 -/

theorem pow5_expand (q r : ℤ) : (5 * q + r) ^ 5 =
    r ^ 5 + 25 * (q * r ^ 4 + 10 * q ^ 2 * r ^ 3 + 50 * q ^ 3 * r ^ 2 + 125 * q ^ 4 * r +
      125 * q ^ 5) := by
  ring

/-- The remainder of `x⁵` modulo 25 is determined by the remainder of `x` modulo 5. -/
theorem pow5_emod (x : ℤ) :
    (x % 5 = 0 ∧ x ^ 5 % 25 = 0) ∨ (x % 5 = 1 ∧ x ^ 5 % 25 = 1) ∨ (x % 5 = 2 ∧ x ^ 5 % 25 = 7) ∨
      (x % 5 = 3 ∧ x ^ 5 % 25 = 18) ∨ (x % 5 = 4 ∧ x ^ 5 % 25 = 24) := by
  obtain ⟨q, r, hx, hr0, hr5⟩ : ∃ q r : ℤ, x = 5 * q + r ∧ 0 ≤ r ∧ r < 5 :=
    ⟨x / 5, x % 5, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, x ^ 5 = r ^ 5 + 25 * k := ⟨_, by rw [hx]; exact pow5_expand q r⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num at hk <;> omega

/-- **No solution in which none of the three numbers is divisible by 5.** -/
theorem caseI {x y z : ℤ} (h : x ^ 5 + y ^ 5 + z ^ 5 = 0) (hx : ¬ (5 : ℤ) ∣ x)
    (hy : ¬ (5 : ℤ) ∣ y) (hz : ¬ (5 : ℤ) ∣ z) : False := by
  have h1 := pow5_emod x
  have h2 := pow5_emod y
  have h3 := pow5_emod z
  omega

/-- The little theorem, as far as it is needed: if `5 ∣ z` then `5 ∣ x + y`. -/
theorem five_dvd_add {x y z : ℤ} (h : x ^ 5 + y ^ 5 + z ^ 5 = 0) (hz : (5 : ℤ) ∣ z) :
    (5 : ℤ) ∣ x + y := by
  have h1 := pow5_emod x
  have h2 := pow5_emod y
  have h3 := pow5_emod z
  omega

/-! ### The descent -/

theorem M_eq_N_sq (a b : ℤ) : M a b = N a b ^ 2 + 5 * (a * b ^ 2 * (a + b)) := by
  unfold M N; ring

theorem M_eq_N (a b : ℤ) : M a b = N (a ^ 2 + a * b + b ^ 2) (b ^ 2) := by
  unfold M N; ring

theorem sixteen_M (a b : ℤ) :
    16 * M a b = (2 * a + b) ^ 4 + 10 * (2 * a + b) ^ 2 * b ^ 2 + 5 * b ^ 4 := by
  unfold M; ring

theorem isCoprime_five_M {a b : ℤ} (h : IsCoprime (5 : ℤ) (N a b)) :
    IsCoprime (5 : ℤ) (M a b) := by
  rw [M_eq_N_sq]
  exact (h.pow_right).add_mul_left_right _

/-- The statement the descent runs on: `5⁴·b·M(a, b)` is a fifth power. -/
def D (a b : ℤ) : Prop :=
  IsCoprime a b ∧ b ≠ 0 ∧ IsCoprime (5 : ℤ) (M a b) ∧ ∃ g : ℤ, 5 ^ 4 * b * M a b = g ^ 5

/-- The two coprime factors are separately fifth powers, and `5 ∣ b`. -/
theorem D.split {a b : ℤ} (h : D a b) :
    ∃ e f : ℤ, 5 ^ 4 * b = (5 * e) ^ 5 ∧ M a b = f ^ 5 ∧ (5 : ℤ) ∣ b := by
  obtain ⟨hab, -, h5M, g, hg⟩ := h
  have hbM : IsCoprime b (M a b) := by
    have : IsCoprime (a ^ 4 + b * (2 * a ^ 3 + 4 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3)) b :=
      (hab.pow_left).add_mul_left_left _
    have h' : IsCoprime (M a b) b := by
      convert this using 1
      unfold M
      ring
    exact h'.symm
  have hcop : IsCoprime (5 ^ 4 * b) (M a b) := (h5M.pow_left).mul_left hbM
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hg
  obtain ⟨f, hf⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hg
  have h5e : (5 : ℤ) ∣ e := by
    apply prime_five.dvd_of_dvd_pow (n := 5)
    rw [← he]
    exact ⟨5 ^ 3 * b, by ring⟩
  obtain ⟨e1, rfl⟩ := h5e
  refine ⟨e1, f, he, hf, e1 ^ 5, ?_⟩
  have : (5 : ℤ) ^ 4 * b = 5 ^ 4 * (5 * e1 ^ 5) := by rw [he]; ring
  exact mul_left_cancel₀ (by norm_num) this

/-- **The descent step.** -/
theorem D.descend {a b : ℤ} (h : D a b) : ∃ a' b' : ℤ, D a' b' ∧ b'.natAbs < b.natAbs := by
  obtain ⟨e, f, he, hf, h5b⟩ := h.split
  obtain ⟨hab, hb0, h5M, -⟩ := h
  have hcop : IsCoprime (a ^ 2 + a * b + b ^ 2) (b ^ 2) := by
    have h1 : IsCoprime (a ^ 2 + b * (a + b)) b := (hab.pow_left).add_mul_left_left _
    have h2 := h1.pow_right (n := 2)
    convert h2 using 1
    ring
  have h5 : (5 : ℤ) ∣ b ^ 2 := dvd_pow h5b two_ne_zero
  obtain ⟨a', b', -, hB, hNf, hab'⟩ := key_lemma hcop h5 (by rw [← M_eq_N, hf])
  have hbsq : 0 < b ^ 2 := by positivity
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul] at hB
    omega
  have h5M' : IsCoprime (5 : ℤ) (M a' b') := by
    apply isCoprime_five_M
    rw [hNf]
    rw [hf] at h5M
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h5M
  have hg : ∃ g : ℤ, 5 ^ 4 * b' * M a' b' = g ^ 5 := by
    refine ⟨5 * e ^ 2, ?_⟩
    have hsq : (5 ^ 4 * b) ^ 2 = ((5 * e) ^ 5) ^ 2 := by rw [he]
    have h2 : (5 : ℤ) ^ 5 * (5 ^ 4 * b' * M a' b') = 5 ^ 5 * (5 * e ^ 2) ^ 5 := by
      linear_combination hsq - 5 ^ 8 * hB
    exact mul_left_cancel₀ (by norm_num) h2
  refine ⟨a', b', ⟨hab', hb'0, h5M', hg⟩, ?_⟩
  -- size: b² = 5 b' M(a', b') and 16 M(a', b') ≥ 5 b'⁴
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

/-- **There is nothing to descend from.** -/
theorem not_D (a b : ℤ) : ¬ D a b := by
  suffices H : ∀ (n : ℕ) (a b : ℤ), b.natAbs = n → ¬ D a b from H _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn h
    obtain ⟨a', b', h', hlt⟩ := h.descend
    exact ih _ (hn ▸ hlt) a' b' rfl h'

/-- **No solution with `5 ∣ z`**: from a solution of Fermat's equation to an instance of `D`. -/
theorem caseII_aux {x y z : ℤ} (h : x ^ 5 + y ^ 5 + z ^ 5 = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h5 : (5 : ℤ) ∣ z) (hz : z ≠ 0) : False := by
  obtain ⟨r, hr⟩ := five_dvd_add h h5
  have hy : y = 5 * r - x := by linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hz
    have : z ^ 5 = 0 := by
      rw [hy] at h
      linear_combination h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  -- x⁵ + y⁵ = 25 r · N(A, B)
  have hid : x ^ 5 + y ^ 5 = 25 * r * N (10 * r ^ 2 - x * y) (5 * r ^ 2) := by
    rw [hy]
    unfold N
    ring
  have hprod : 25 * r * N (10 * r ^ 2 - x * y) (5 * r ^ 2) = (-z) ^ 5 := by
    rw [← hid, Odd.neg_pow (by decide)]
    linarith
  -- coprimality bookkeeping
  have h5x : IsCoprime (5 : ℤ) x := by
    obtain ⟨k, rfl⟩ := h5
    exact hzx.of_mul_left_left
  have h5y : IsCoprime (5 : ℤ) y := by
    obtain ⟨k, rfl⟩ := h5
    exact hyz.symm.of_mul_left_left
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
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcopN (by decide) hprod
  obtain ⟨f, hf⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcopN (by decide) hprod
  have hAB : IsCoprime (10 * r ^ 2 - x * y) (5 * r ^ 2) := by
    have h1 : IsCoprime (x * y) (5 * r ^ 2) := (h5xy'.mul_left (hrxy.pow_left)).symm
    have h2 := h1.neg_left.add_mul_left_left 2
    convert h2 using 1
    ring
  obtain ⟨a, b, -, hB, hNf, hab⟩ := key_lemma hAB ⟨r ^ 2, rfl⟩ hf
  have hr2 : r ^ 2 = b * M a b := by linarith
  have hrsq : 0 < r ^ 2 := by positivity
  refine not_D a b ⟨hab, ?_, ?_, e ^ 2, ?_⟩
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
  · linear_combination (-625) * hr2 + (25 * r + e ^ 5) * he

/-- The fifth-power case for integers: `a⁵ + b⁵ = c⁵` has no solution in non-zero integers. -/
theorem fermatLastTheoremWith_int_five : FermatLastTheoremWith ℤ 5 := by
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hgcd heq
  have h0 : a ^ 5 + b ^ 5 + (-c) ^ 5 = 0 := by linear_combination heq
  -- no common factor, pairwise
  have cab : IsCoprime a b := by
    refine isCoprime_of_prime_dvd (by rintro ⟨rfl, -⟩; exact ha rfl)
      fun r hr hra hrb => hr.not_dvd_one ?_
    have hrc : r ∣ c := hr.dvd_of_dvd_pow (n := 5)
      (heq ▸ dvd_add (dvd_pow hra (by norm_num)) (dvd_pow hrb (by norm_num)))
    rw [← hgcd]
    refine Finset.dvd_gcd fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have cbc : IsCoprime b c := by
    have h1 : IsCoprime b (a ^ 5 + b * b ^ 4) := (cab.symm.pow_right).add_mul_left_right _
    have e : a ^ 5 + b * b ^ 4 = c ^ 5 := by rw [← heq]; ring
    rw [e] at h1
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h1
  have cac : IsCoprime a c := by
    have h1 : IsCoprime a (b ^ 5 + a * a ^ 4) := (cab.pow_right).add_mul_left_right _
    have e : b ^ 5 + a * a ^ 4 = c ^ 5 := by rw [← heq]; ring
    rw [e] at h1
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h1
  -- which of the three is divisible by 5, if any; put it last
  by_cases h5c : (5 : ℤ) ∣ c
  · exact caseII_aux h0 cab cbc.neg_right cac.neg_right.symm (dvd_neg.mpr h5c)
      (neg_ne_zero.mpr hc)
  by_cases h5a : (5 : ℤ) ∣ a
  · exact caseII_aux (x := b) (y := -c) (z := a) (by linear_combination h0) cbc.neg_right
      cac.neg_right.symm cab h5a ha
  by_cases h5b : (5 : ℤ) ∣ b
  · exact caseII_aux (x := -c) (y := a) (z := b) (by linear_combination h0) cac.neg_right.symm
      cab cbc.neg_right h5b hb
  · exact caseI h0 h5a h5b (fun h => h5c (dvd_neg.mp h))

end Fermat.Five.Plain

namespace Fermat.Five

/-- **Fermat's Last Theorem for the exponent 5**, with whole numbers only: no quadratic ring,
no rational numbers, no `ZMod`. -/
theorem fermatLastTheoremFive' : FermatLastTheoremFor 5 := by
  intro a b c ha hb hc h
  exact Plain.fermatLastTheoremWith_int_five a b c (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast h)

end Fermat.Five
