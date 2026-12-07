import Fermat.Five.Golden
import Fermat.Scoreboard

/-!
# Exponent 5: the descent

How one finds it. With `x + y = 5 r`, the cofactor of `x + y` in `x⁵ + y⁵` is `5·N(A, B)` for the
pair `(A, B) = (10 r² − x y, 5 r²)`. Its second coordinate is `5 r²`: *a square of the very
quantity `r` that the first factor forces to be (almost) a fifth power*. The key lemma writes
`(A, B) = (a, b)⁵`, whose second coordinate is `5·b·M(a, b)`. Hence `r² = b·M(a, b)` with coprime
factors, so `M(a, b)` is a fifth power. But `M(a, b) = N(a² + a b + b², b²)`: second coordinate a
square again. So the step repeats, with a strictly smaller `b`.

The descent therefore does not run on Fermat's equation but on the statement `S a b` below.
-/

-- Without this, `NoZeroDivisors ℤ` is found through the norm on ℤ, whose values are real
-- numbers, and the proof terms then refer to ℝ for no mathematical reason (`tools/Audit.lean`).
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Five

theorem M_eq_N_sq (a b : ℤ) : M a b = N a b ^ 2 + 5 * (a * b ^ 2 * (a + b)) := by
  unfold M N; ring

theorem M_eq_N (a b : ℤ) : M a b = N (a ^ 2 + a * b + b ^ 2) (b ^ 2) := by
  unfold M N; ring

theorem sixteen_M (a b : ℤ) :
    16 * M a b = (2 * a + b) ^ 4 + 10 * (2 * a + b) ^ 2 * b ^ 2 + 5 * b ^ 4 := by
  unfold M; ring

theorem isCoprime_five_M {a b : ℤ} (h : IsCoprime (5 : ℤ) (N a b)) : IsCoprime (5 : ℤ) (M a b) := by
  rw [M_eq_N_sq]
  exact (h.pow_right).add_mul_left_right _

theorem prime_five : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The statement the descent runs on: `5⁴·b·M(a, b)` is a fifth power. -/
def S (a b : ℤ) : Prop :=
  IsCoprime a b ∧ b ≠ 0 ∧ IsCoprime (5 : ℤ) (M a b) ∧ ∃ g : ℤ, 5 ^ 4 * b * M a b = g ^ 5

/-- The two coprime factors are separately fifth powers, and `5 ∣ b`. -/
theorem S.split {a b : ℤ} (h : S a b) :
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
theorem S.descend {a b : ℤ} (h : S a b) : ∃ a' b' : ℤ, S a' b' ∧ b'.natAbs < b.natAbs := by
  obtain ⟨e, f, he, hf, h5b⟩ := h.split
  obtain ⟨hab, hb0, h5M, -⟩ := h
  have hcop : IsCoprime (a ^ 2 + a * b + b ^ 2) (b ^ 2) := by
    have h1 : IsCoprime (a ^ 2 + b * (a + b)) b := (hab.pow_left).add_mul_left_left _
    have h2 := h1.pow_right (n := 2)
    convert h2 using 1
    ring
  have h5 : (5 : ℤ) ∣ b ^ 2 := dvd_pow h5b two_ne_zero
  obtain ⟨a', b', hB, hNf, hab'⟩ := key_lemma' hcop h5 (by rw [← M_eq_N, hf])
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
theorem not_S (a b : ℤ) : ¬ S a b := by
  suffices H : ∀ (n : ℕ) (a b : ℤ), b.natAbs = n → ¬ S a b from H _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn h
    obtain ⟨a', b', h', hlt⟩ := h.descend
    exact ih _ (hn ▸ hlt) a' b' rfl h'

/-- From a solution of Fermat's equation with `5 ∣ z` to an instance of `S`. -/
theorem caseII_aux {x y z : ℤ} (h : x ^ 5 + y ^ 5 + z ^ 5 = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h5 : (5 : ℤ) ∣ z) (hz : z ≠ 0) : False := by
  -- the little theorem: 5 ∣ x + y
  have h5xy : (5 : ℤ) ∣ x + y := by
    have hz0 : (z : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mpr h5
    have hc := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at hc
    rw [hz0] at hc
    have key : ∀ u v : ZMod 5, u ^ 5 + v ^ 5 + 0 ^ 5 = 0 → u + v = 0 := by decide
    have := key _ _ hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 5).mp (by push_cast; exact this)
  obtain ⟨r, hr⟩ := h5xy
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
  obtain ⟨a, b, hB, hNf, hab⟩ := key_lemma' hAB ⟨r ^ 2, rfl⟩ hf
  have hr2 : r ^ 2 = b * M a b := by linarith
  have hrsq : 0 < r ^ 2 := by positivity
  refine not_S a b ⟨hab, ?_, ?_, e ^ 2, ?_⟩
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

/-- **Case II for the exponent 5.** -/
theorem caseII_five : CaseII 5 := by
  intro x y z h hxy hyz hzx hdvd
  by_contra hne
  have hx : x ≠ 0 := fun h0 => hne (by simp [h0])
  have hy : y ≠ 0 := fun h0 => hne (by simp [h0])
  have hz : z ≠ 0 := fun h0 => hne (by simp [h0])
  have hdvd' : (5 : ℤ) ∣ x * y * z := by exact_mod_cast hdvd
  rcases prime_five.dvd_mul.mp hdvd' with h1 | h1
  · rcases prime_five.dvd_mul.mp h1 with h2 | h2
    · exact caseII_aux (x := y) (y := z) (z := x) (by linarith) hyz hzx hxy h2 hx
    · exact caseII_aux (x := z) (y := x) (z := y) (by linarith) hzx hxy hyz h2 hy
  · exact caseII_aux h hxy hyz hzx h1 hz

/-- **Fermat's Last Theorem for the exponent 5.** -/
theorem fermatLastTheoremFive : FermatLastTheoremFor 5 :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII_five

end Fermat.Five

#print axioms Fermat.Five.fermatLastTheoremFive
