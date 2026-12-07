import Mathlib

/-!
# The golden integers and the one lemma the exponent 5 needs

`G` is the set of pairs `(a, b)`, read `a + b·η` with `η² = 1 + η`, multiplied by the
composition rule of the form `N(a, b) = a² + a b − b²`:
`(a, b)·(c, d) = (a c + b d, a d + b c + b d)`.

Three facts are proved, all by elementary means:

1. Euclid's algorithm works on these pairs (`rem_lt`), hence unique factorisation;
2. every pair of norm `±1` is `± η^k` (`P_of_N`), by Fermat's descent on the size of the pair;
3. **the key lemma** (`key_lemma'`): if `gcd(A, B) = 1`, `5 ∣ B` and `N(A, B)` is a fifth power,
   then `(A, B)` is the fifth power of a pair `(a, b)`. In particular `B = 5·b·M(a, b)`.
-/

open QuadraticAlgebra

-- Without this, `NoZeroDivisors ℤ` is found through the norm on ℤ, whose values are real
-- numbers, and the proof terms then refer to ℝ for no mathematical reason (`tools/Audit.lean`).
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Five

/-- The golden integers `ℤ[η]`, `η² = 1 + η`. -/
abbrev G := QuadraticAlgebra ℤ 1 1

/-- The norm form. -/
def N (a b : ℤ) : ℤ := a ^ 2 + a * b - b ^ 2

/-- The quartic that appears in the `η`-coordinate of a fifth power. -/
def M (a b : ℤ) : ℤ := a ^ 4 + 2 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 3 * a * b ^ 3 + b ^ 4

theorem norm_eq (z : G) : norm z = N z.re z.im := by
  rw [norm_def, N]; ring

theorem pow5_im (z : G) : (z ^ 5).im = 5 * z.im * M z.re z.im := by
  have : z ^ 5 = z * z * z * z * z := by ring
  rw [this]
  simp only [re_mul, im_mul, M]
  ring

/-! ### Euclid's algorithm -/

theorem five_ne_sq (n : ℤ) : (5 : ℤ) ≠ n * n := by
  intro h
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

theorem N_eq_zero {a b : ℤ} (h : N a b = 0) : a = 0 ∧ b = 0 := by
  have h0 : (⟨2 * a + b, b⟩ : ℤ√5).norm = 0 := by
    simp only [Zsqrtd.norm]
    unfold N at h
    linear_combination 4 * h
  have := (Zsqrtd.norm_eq_zero five_ne_sq _).mp h0
  have h1 := congrArg Zsqrtd.re this
  have h2 := congrArg Zsqrtd.im this
  simp at h1 h2
  omega

theorem norm_ne_zero {y : G} (hy : y ≠ 0) : norm y ≠ 0 := by
  intro h
  rw [norm_eq] at h
  obtain ⟨h1, h2⟩ := N_eq_zero h
  exact hy (QuadraticAlgebra.ext h1 h2)

/-- Nearest-pair quotient of `p / n` (coordinatewise balanced division by `n²` of `n·p`). -/
def quoAux (n : ℤ) (p : G) : G :=
  ⟨Int.bdiv (n * p.re) (n.natAbs * n.natAbs), Int.bdiv (n * p.im) (n.natAbs * n.natAbs)⟩

def quo (x y : G) : G := quoAux (norm y) (x * star y)

theorem quoAux_spec (n : ℤ) (p : G) :
    (n : G) * p - (n : G) * (n : G) * quoAux n p =
      ⟨Int.bmod (n * p.re) (n.natAbs * n.natAbs), Int.bmod (n * p.im) (n.natAbs * n.natAbs)⟩ := by
  have hmn : ((n.natAbs * n.natAbs : ℕ) : ℤ) = n * n := by
    rw [Nat.cast_mul]
    exact Int.natAbs_mul_self' n
  have h1 := Int.bdiv_add_bmod (n * p.re) (n.natAbs * n.natAbs)
  have h2 := Int.bdiv_add_bmod (n * p.im) (n.natAbs * n.natAbs)
  rw [hmn] at h1 h2
  ext
  · simp [quoAux]
    linarith
  · simp [quoAux]
    linarith

theorem rem_mul (x y : G) :
    (x - y * quo x y) * star y * ((norm y : ℤ) : G) =
      ⟨Int.bmod (norm y * (x * star y).re) ((norm y).natAbs * (norm y).natAbs),
       Int.bmod (norm y * (x * star y).im) ((norm y).natAbs * (norm y).natAbs)⟩ := by
  have hyy : y * star y = ((norm y : ℤ) : G) := by
    rw [← algebraMap_norm_eq_mul_star]
    rfl
  rw [← quoAux_spec, quo]
  linear_combination (-(quoAux (norm y) (x * star y) * ((norm y : ℤ) : G))) * hyy

theorem rem_norm (x y : G) :
    norm (x - y * quo x y) * norm y * norm y ^ 2 =
      N (Int.bmod (norm y * (x * star y).re) ((norm y).natAbs * (norm y).natAbs))
        (Int.bmod (norm y * (x * star y).im) ((norm y).natAbs * (norm y).natAbs)) := by
  have h := congrArg QuadraticAlgebra.norm (rem_mul x y)
  rw [map_mul, map_mul, QuadraticAlgebra.norm_star, QuadraticAlgebra.norm_intCast] at h
  exact h.trans (norm_eq _)

theorem bmod_bound (t : ℤ) {m : ℕ} (hm : 0 < m) :
    -(m : ℤ) ≤ 2 * Int.bmod t m ∧ 2 * Int.bmod t m ≤ m := by
  have h1 := Int.le_bmod (x := t) hm
  have h2 := Int.bmod_lt (x := t) hm
  omega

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

/-- The remainder has strictly smaller norm: Euclid's algorithm terminates. -/
theorem rem_lt (x : G) {y : G} (hy : y ≠ 0) :
    (norm (x - y * quo x y)).natAbs < (norm y).natAbs := by
  have hn0 := norm_ne_zero hy
  have hm : 0 < (norm y).natAbs * (norm y).natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr hn0) (Int.natAbs_pos.mpr hn0)
  have hmn : (((norm y).natAbs * (norm y).natAbs : ℕ) : ℤ) = norm y * norm y := by
    rw [Nat.cast_mul]
    exact Int.natAbs_mul_self' _
  have h := rem_norm x y
  obtain ⟨b1, b1'⟩ := bmod_bound (norm y * (x * star y).re) hm
  obtain ⟨b2, b2'⟩ := bmod_bound (norm y * (x * star y).im) hm
  obtain ⟨c1, c2⟩ := N_bound b1 b1' b2 b2'
  rw [← h, hmn] at c1 c2
  rw [Int.natAbs_lt_iff_sq_lt]
  generalize norm (x - y * quo x y) = ν at *
  generalize norm y = n at *
  have hsq : (2 * (ν * n * n ^ 2)) ^ 2 ≤ ((n * n) ^ 2) ^ 2 := sq_le_sq' c1 c2
  have hn6 : 0 < n ^ 6 := by positivity
  have hn8 : 0 < n ^ 8 := by positivity
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_le_mul_of_nonneg_right hc hn6.le]

theorem quo_zero (x : G) : quo x 0 = 0 := by
  ext <;> simp [quo, quoAux]

instance : EuclideanDomain G :=
  { (inferInstance : CommRing G), (inferInstance : Nontrivial G) with
    quotient := quo
    quotient_zero := quo_zero
    remainder := fun x y => x - y * quo x y
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => (norm x).natAbs < (norm y).natAbs
    r_wellFounded := (measure fun x : G => (norm x).natAbs).wf
    remainder_lt := fun x _ hy => rem_lt x hy
    mul_left_not_lt := fun a b hb => by
      rw [map_mul, Int.natAbs_mul, not_lt]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_ne_zero hb)) }

/-! ### Units: every pair of norm `±1` is `± η^k`

Stated in the only form needed later: every unit is `η^i · δ⁵` with `i < 5`. -/

/-- `η = (0, 1)`. -/
def η : G := ⟨0, 1⟩

/-- `η⁻¹ = η − 1 = (−1, 1)`. -/
def ηinv : G := ⟨-1, 1⟩

theorem η_mul_ηinv : η * ηinv = 1 := by
  ext <;> simp [η, ηinv]

/-- `ε` is a power of `η` up to a fifth power. -/
def P (ε : G) : Prop := ∃ i : ℕ, i < 5 ∧ ∃ δ : G, ε = η ^ i * δ ^ 5

theorem P_one : P 1 := ⟨0, by norm_num, 1, by simp⟩

theorem P.neg {ε : G} (h : P ε) : P (-ε) := by
  obtain ⟨i, hi, δ, rfl⟩ := h
  exact ⟨i, hi, -δ, by ring⟩

theorem P.mul_η {ε : G} (h : P ε) : P (ε * η) := by
  obtain ⟨i, hi, δ, rfl⟩ := h
  by_cases h4 : i = 4
  · subst h4
    exact ⟨0, by norm_num, η * δ, by ring⟩
  · exact ⟨i + 1, by omega, δ, by ring⟩

theorem P.mul_ηinv {ε : G} (h : P ε) : P (ε * ηinv) := by
  obtain ⟨i, hi, δ, rfl⟩ := h
  rcases i with _ | k
  · refine ⟨4, by norm_num, ηinv * δ, ?_⟩
    linear_combination
      (-(ηinv * δ ^ 5) * ((η * ηinv) ^ 3 + (η * ηinv) ^ 2 + η * ηinv + 1)) * η_mul_ηinv
  · refine ⟨k, by omega, δ, ?_⟩
    linear_combination (η ^ k * δ ^ 5) * η_mul_ηinv

theorem P.mul_neg_ηinv_pow {ε : G} (h : P ε) (n : ℕ) : P (ε * (-ηinv) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ k ih =>
    have := ih.mul_ηinv.neg
    convert this using 1
    ring

theorem P.conj {ε : G} (h : P ε) : P (Star.star ε) := by
  obtain ⟨i, hi, δ, rfl⟩ := h
  have hη : Star.star η = -ηinv := by ext <;> simp [η, ηinv]
  have h0 : P ((Star.star δ) ^ 5) := ⟨0, by norm_num, Star.star δ, by simp⟩
  have := h0.mul_neg_ηinv_pow i
  convert this using 1
  rw [star_mul, star_pow, star_pow, hη]

/-- Descent on a pair with nonnegative entries: `(a, b) = (b − a, a)·η`. -/
theorem P_nonneg : ∀ (n : ℕ) (a b : ℤ), 0 ≤ a → 0 ≤ b → a + b = n →
    (N a b = 1 ∨ N a b = -1) → P ⟨a, b⟩ := by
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
      exact P_one
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · -- a = 0, so b = 1
      subst ha0
      have hb1 : b = 1 := by
        unfold N at hN
        rcases hN with h | h <;> nlinarith
      subst hb1
      exact ⟨1, by norm_num, 1, by simp [η]⟩
    · -- a, b > 0: then a ≤ b and we step down
      have hab : a ≤ b := by
        unfold N at hN
        by_contra hlt
        rw [not_le] at hlt
        rcases hN with h | h <;> nlinarith
      have hstep : (⟨a, b⟩ : G) = ⟨b - a, a⟩ * η := by
        ext <;> simp [η]
      rw [hstep]
      refine (ih b.toNat (by omega) (b - a) a (by omega) ha (by omega) ?_).mul_η
      unfold N at hN ⊢
      rcases hN with h | h
      · right; linarith
      · left; linarith

/-- A pair with `a > 0 > b` and norm `±1` has a conjugate with nonnegative entries. -/
theorem P_pos_neg {a b : ℤ} (ha : 0 < a) (hb : b < 0) (hN : N a b = 1 ∨ N a b = -1) :
    P ⟨a, b⟩ := by
  have hab : 0 ≤ a + b := by
    unfold N at hN
    by_contra hlt
    rw [not_le] at hlt
    rcases hN with h | h <;> nlinarith
  have h1 : P (⟨a + b, -b⟩ : G) := by
    refine P_nonneg (a + b + -b).toNat _ _ hab (by omega) (by omega) ?_
    unfold N at hN ⊢
    rcases hN with h | h
    · left; linarith
    · right; linarith
  have := h1.conj
  convert this using 1
  ext <;> simp

theorem P_of_N (a b : ℤ) (hN : N a b = 1 ∨ N a b = -1) : P ⟨a, b⟩ := by
  have hneg : (⟨a, b⟩ : G) = -⟨-a, -b⟩ := by ext <;> simp
  have hN' : N (-a) (-b) = 1 ∨ N (-a) (-b) = -1 := by
    unfold N at hN ⊢
    rcases hN with h | h
    · left; linarith
    · right; linarith
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact P_nonneg (a + b).toNat a b ha hb (by omega) hN
  · rcases eq_or_lt_of_le ha with ha0 | hapos
    · rw [hneg]
      exact (P_nonneg (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN').neg
    · exact P_pos_neg hapos hb hN
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · rw [hneg]
      exact (P_nonneg (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN').neg
    · rw [hneg]
      exact (P_pos_neg (by omega) (by omega) hN').neg
  · rw [hneg]
    exact (P_nonneg (-a + -b).toNat _ _ (by omega) (by omega) (by omega) hN').neg

theorem P_unit (u : Gˣ) : P (u : G) := by
  have h : IsUnit (QuadraticAlgebra.norm (u : G)) := u.isUnit.map QuadraticAlgebra.norm
  rw [Int.isUnit_iff, norm_eq] at h
  exact P_of_N _ _ h

/-! ### The key lemma -/

theorem isCoprime_N_right {A B : ℤ} (hcop : IsCoprime A B) : IsCoprime (N A B) B := by
  have : IsCoprime (A ^ 2 + B * (A - B)) B := (hcop.pow_left).add_mul_left_left _
  convert this using 1
  unfold N
  ring

theorem isCoprime_N_five {A B : ℤ} (hcop : IsCoprime A B) (h5 : (5 : ℤ) ∣ B) :
    IsCoprime (N A B) 5 := by
  obtain ⟨k, rfl⟩ := h5
  have h5A : IsCoprime A 5 := hcop.of_mul_right_left
  have : IsCoprime (A ^ 2 + 5 * (k * (A - 5 * k))) 5 := (h5A.pow_left).add_mul_left_left _
  convert this using 1
  unfold N
  ring

/-- **Key lemma**, ring form. -/
theorem key_lemma {A B f : ℤ} (hcop : IsCoprime A B) (h5 : (5 : ℤ) ∣ B) (hN : N A B = f ^ 5) :
    ∃ a b : ℤ, (⟨a, b⟩ : G) ^ 5 = ⟨A, B⟩ := by
  have hNτ : (⟨A, B⟩ : G) * star ⟨A, B⟩ = ((N A B : ℤ) : G) := by
    rw [← algebraMap_norm_eq_mul_star, norm_eq]
    rfl
  have hprod : (⟨A, B⟩ : G) * star ⟨A, B⟩ = (f : G) ^ 5 := by
    rw [hNτ, hN]
    push_cast
    rfl
  -- the pair and its conjugate have no common factor
  have hcop' : IsCoprime (⟨A, B⟩ : G) (star ⟨A, B⟩) := by
    obtain ⟨l, m, hlm⟩ := (isCoprime_N_five hcop h5).mul_right (isCoprime_N_right hcop)
    have e2 : (2 * η - 1) * ((⟨A, B⟩ : G) - star ⟨A, B⟩) = ((5 * B : ℤ) : G) := by
      ext <;> simp [η] <;> ring
    have e3 : ((l * N A B + m * (5 * B) : ℤ) : G) = 1 := by
      rw [hlm]
      simp
    push_cast at e2 e3
    refine ⟨(l : G) * star ⟨A, B⟩ + (m : G) * (2 * η - 1), -(m : G) * (2 * η - 1), ?_⟩
    linear_combination (l : G) * hNτ + (m : G) * e2 + e3
  obtain ⟨β, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop' hprod
  obtain ⟨i, hi, δ, hδ⟩ := P_unit u
  have hτγ : (⟨A, B⟩ : G) = η ^ i * (β * δ) ^ 5 := by
    rw [← hu, hδ]
    ring
  obtain ⟨X, Y, hXY⟩ : ∃ X Y : ℤ, (β * δ) ^ 5 = (⟨X, Y⟩ : G) := ⟨_, _, rfl⟩
  have hY : (5 : ℤ) ∣ Y := by
    have h1 := pow5_im (β * δ)
    rw [hXY] at h1
    have h2 : Y = 5 * (β * δ).im * M (β * δ).re (β * δ).im := h1
    exact ⟨(β * δ).im * M (β * δ).re (β * δ).im, by rw [h2]; ring⟩
  have hA5 : ¬ (5 : ℤ) ∣ A := by
    intro hA
    have h5A : IsCoprime A 5 := by
      obtain ⟨k, rfl⟩ := h5
      exact hcop.of_mul_right_left
    have := h5A.isUnit_of_dvd' hA (dvd_refl 5)
    rw [Int.isUnit_iff] at this
    omega
  interval_cases i
  · exact ⟨(β * δ).re, (β * δ).im, by rw [hτγ, pow_zero, one_mul]⟩
  all_goals
    exfalso
    rw [hXY] at hτγ
    have hre := congrArg QuadraticAlgebra.re hτγ
    have him := congrArg QuadraticAlgebra.im hτγ
    simp [η, pow_succ] at hre him
    obtain ⟨y, hy⟩ := hY
    obtain ⟨k, hk⟩ := h5
    apply hA5
    omega

/-- **Key lemma**, in the form the descent uses. -/
theorem key_lemma' {A B f : ℤ} (hcop : IsCoprime A B) (h5 : (5 : ℤ) ∣ B) (hN : N A B = f ^ 5) :
    ∃ a b : ℤ, B = 5 * b * M a b ∧ N a b = f ∧ IsCoprime a b := by
  obtain ⟨a, b, hab⟩ := key_lemma hcop h5 hN
  have hB : B = 5 * b * M a b := by
    have := pow5_im (⟨a, b⟩ : G)
    rw [hab] at this
    exact this
  have hNab : N a b ^ 5 = f ^ 5 := by
    have := congrArg QuadraticAlgebra.norm hab
    rw [map_pow, norm_eq, norm_eq] at this
    rw [← hN]
    exact this
  refine ⟨a, b, hB, (Odd.strictMono_pow (by decide : Odd 5)).injective hNab, ?_⟩
  have h1 : IsCoprime (N a b ^ 5) (b * (5 * M a b)) := by
    have := isCoprime_N_right hcop
    rw [hN, ← hNab, hB] at this
    convert this using 1
    ring
  have h2 : IsCoprime (N a b) b := ((IsCoprime.pow_left_iff (by norm_num)).mp h1).of_mul_right_left
  have h3 : IsCoprime (a ^ 2 + b * (a - b)) b := by
    convert h2 using 1
    unfold N
    ring
  exact (IsCoprime.pow_left_iff (by norm_num)).mp h3.of_add_mul_left_left

end Fermat.Five
