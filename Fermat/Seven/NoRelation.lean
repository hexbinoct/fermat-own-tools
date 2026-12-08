import Mathlib

/-!
# At 7 the two-factor quantities satisfy no relation of Fermat's shape

The template of `RECONSTRUCTION.md` splits `x⁷ + y⁷` into `x + y` and two conjugate cubic
factors `P`, `P̄` (over the numbers `a + b√−7`; `P·P̄` is the pair form `Y² + 7Z²`). Its lemmas
turn three quantities into seventh powers: `x + y`, `P`, `P̄`. A descent of Fermat's shape
needs a *linear relation between three seventh powers*, that is, a relation

    c₁·M₁ + c₂·M₂ + c₃·M₃ = 0

where the `Mₜ` are three different products of powers of `x + y`, `P`, `P̄`, of the same degree
in `x, y`, and the `cₜ` are nonzero constants. (Any product of the three quantities is again
a seventh power, so this is the most general thing the template can offer.)

At 3 and at 5 such a relation exists, and it is the descent: the three factors are forms in
a two-dimensional space (linear forms at 3; forms in `(x + y)²`, `xy` at 5), so they are
linearly dependent. **At 7 there is none** (`no_relation`). This is the precise sense, as far
as it is proved here, in which the two-factor descent cannot close at 7.

The proof is elementary. With `y = 1`: `s = x + 1`, and `Q = 2P`, `Qb = 2P̄` are explicit
cubics with a parameter `r`, `r² = −7`.

* The three are pairwise without common factor, so after removing common factors each of
  them occurs in at most one of the three terms (`at_most_one`).
* `Q` and `Qb` take the same value 2 at `x = 0` and at `x = 1` (there `Z = 0`), while `s` takes
  the values 1 and 2. Subtracting the two evaluations kills everything except the term that
  contains `s`, which must therefore vanish.

What this does not exclude: a descent that is not of this shape (the proof of 7 in
`Fermat/Seven/Quartic.lean` is one, through the symmetry among `x, y, z`), or one that uses
further quantities. With the three real factors `(x + y)² − c·xy` in place of `P`, `P̄` there
*are* relations (`Fermat.Seven.three_factor_relation`), and the descent closes
(`Fermat/Kummer/RealDescent.lean`; at 7 on triples of whole numbers,
`Fermat/Seven/Triple/Main.lean`). For other primes see `experiments/path_v_trinomial.gp` and
`JOURNAL.md`, entry 35: a relation exists exactly for 3 and 5 among the primes up to 43
(computed); the proof below works on paper for every prime `p ≡ 3 (mod 4)` from 7 on and
every `p ≡ 1 (mod 8)`.
-/

namespace Fermat.Seven

open Polynomial

variable {k : Type*} [Field k]

/-- `x + y` at `y = 1`. -/
noncomputable def sP (k : Type*) [Field k] : k[X] := X + 1

/-- Twice the cubic factor `P` of `(x⁷ + 1)/(x + 1)`, for `r² = −7`. -/
noncomputable def qP (r : k) : k[X] := 2 * X ^ 3 - (C r + 1) * X ^ 2 + (C r - 1) * X + 2

/-- Twice the conjugate factor. -/
noncomputable def qbP (r : k) : k[X] := 2 * X ^ 3 + (C r - 1) * X ^ 2 - (C r + 1) * X + 2

/-- The three quantities are the factors of `x⁷ + 1`. -/
theorem four_mul_eq (r : k) (hr : r ^ 2 = -7) : 4 * (X ^ 7 + 1) = sP k * qP r * qbP r := by
  have hC : (C r : k[X]) ^ 2 = -7 := by
    rw [← C_pow, hr, map_neg, map_ofNat]
  unfold sP qP qbP
  linear_combination ((X + 1) * (X ^ 2 - X) ^ 2 : k[X]) * hC

theorem eval_sP (x : k) : (sP k).eval x = x + 1 := by simp [sP]

theorem eval_qP (r x : k) :
    (qP r).eval x = 2 * x ^ 3 - (r + 1) * x ^ 2 + (r - 1) * x + 2 := by simp [qP]

theorem eval_qbP (r x : k) :
    (qbP r).eval x = 2 * x ^ 3 + (r - 1) * x ^ 2 - (r + 1) * x + 2 := by simp [qbP]

/-- A polynomial taking two different values is not a unit. -/
theorem not_isUnit_of_eval_ne {f : k[X]} {x y : k} (h : f.eval x ≠ f.eval y) : ¬IsUnit f := by
  intro hu
  obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
  simp at h

/-- Anything is without common factor with a unit. -/
theorem isCoprime_of_isUnit_right {R : Type*} [CommRing R] {x u : R} (hu : IsUnit u) :
    IsCoprime x u := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  exact ⟨0, v, by rw [zero_mul, zero_add, hv]⟩

/-- A linear polynomial `x − c` has no common factor with `f` when `f(c) ≠ 0`. -/
theorem isCoprime_X_sub_C {f : k[X]} {c : k} (h : f.eval c ≠ 0) : IsCoprime (X - C c) f :=
  (irreducible_X_sub_C c).coprime_iff_not_dvd.mpr (fun hd => h (dvd_iff_isRoot.mp hd))

section CharZero

set_option linter.unusedSectionVars false

variable [CharZero k]

theorem r_ne_zero {r : k} (hr : r ^ 2 = -7) : r ≠ 0 := by
  rintro rfl
  norm_num at hr

theorem sP_eq : sP k = X - C (-1) := by simp [sP]

theorem isCoprime_sP_qP {r : k} (hr : r ^ 2 = -7) : IsCoprime (sP k) (qP r) := by
  rw [sP_eq]
  refine isCoprime_X_sub_C ?_
  rw [eval_qP]
  have := r_ne_zero hr
  intro h
  apply this
  linear_combination (-1 / 2 : k) * h

theorem isCoprime_sP_qbP {r : k} (hr : r ^ 2 = -7) : IsCoprime (sP k) (qbP r) := by
  rw [sP_eq]
  refine isCoprime_X_sub_C ?_
  rw [eval_qbP]
  have := r_ne_zero hr
  intro h
  apply this
  linear_combination (1 / 2 : k) * h

theorem isCoprime_qP_qbP {r : k} (hr : r ^ 2 = -7) : IsCoprime (qP r) (qbP r) := by
  have h0 : IsCoprime (X - C (0 : k)) (qP r) := isCoprime_X_sub_C (by rw [eval_qP]; norm_num)
  have h1 : IsCoprime (X - C (1 : k)) (qP r) := isCoprime_X_sub_C (by
    rw [eval_qP]
    intro h
    have h2 : (2 : k) = 0 := by linear_combination h
    norm_num at h2)
  have hu : IsUnit (C (2 * r) : k[X]) :=
    isUnit_C.mpr (mul_ne_zero two_ne_zero (r_ne_zero hr)).isUnit
  have h2 : IsCoprime (qP r) (C (2 * r) * ((X - C (0 : k)) * (X - C (1 : k)))) :=
    (isCoprime_of_isUnit_right hu).mul_right (h0.symm.mul_right h1.symm)
  have e : qbP r = C (2 * r) * ((X - C (0 : k)) * (X - C (1 : k))) + qP r * 1 := by
    simp only [qP, qbP, map_mul, map_ofNat, map_zero, map_one]
    ring
  rw [e]
  exact h2.add_mul_left_right 1

theorem not_isUnit_sP : ¬IsUnit (sP k) :=
  not_isUnit_of_eval_ne (x := 0) (y := -1) (by rw [eval_sP, eval_sP]; norm_num)

theorem not_isUnit_qP {r : k} (hr : r ^ 2 = -7) : ¬IsUnit (qP r) := by
  refine not_isUnit_of_eval_ne (x := 0) (y := -1) ?_
  rw [eval_qP, eval_qP]
  intro h
  have h2 : r = -1 := by linear_combination (1 / 2 : k) * h
  rw [h2] at hr
  norm_num at hr

theorem not_isUnit_qbP {r : k} (hr : r ^ 2 = -7) : ¬IsUnit (qbP r) := by
  refine not_isUnit_of_eval_ne (x := 0) (y := -1) ?_
  rw [eval_qbP, eval_qbP]
  intro h
  have h2 : r = 1 := by linear_combination (-1 / 2 : k) * h
  rw [h2] at hr
  norm_num at hr

/-- One of the three terms: a constant times a product of powers of `s`, `Q`, `Qb`. -/
noncomputable def term (r c : k) (i j l : ℕ) : k[X] := C c * (sP k ^ i * qP r ^ j * qbP r ^ l)

theorem eval_term_zero (r c : k) (i j l : ℕ) : (term r c i j l).eval 0 = c * 2 ^ (j + l) := by
  simp only [term, eval_mul, eval_C, eval_pow, eval_sP, eval_qP, eval_qbP]
  ring

theorem eval_term_one (r c : k) (i j l : ℕ) :
    (term r c i j l).eval 1 = c * 2 ^ (j + l) * 2 ^ i := by
  simp only [term, eval_mul, eval_C, eval_pow, eval_sP, eval_qP, eval_qbP]
  ring

theorem sP_dvd_term (r c : k) {i : ℕ} (j l : ℕ) (hi : 0 < i) : sP k ∣ term r c i j l :=
  Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self _ hi.ne') _) _) _

theorem qP_dvd_term (r c : k) (i : ℕ) {j : ℕ} (l : ℕ) (hj : 0 < j) : qP r ∣ term r c i j l :=
  Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ hj.ne') _) _) _

theorem qbP_dvd_term (r c : k) (i j : ℕ) {l : ℕ} (hl : 0 < l) : qbP r ∣ term r c i j l :=
  Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow_self _ hl.ne') _) _

theorem isCoprime_sP_term {r : k} (hr : r ^ 2 = -7) {c : k} (hc : c ≠ 0) (j l : ℕ) :
    IsCoprime (sP k) (term r c 0 j l) := by
  rw [term, pow_zero, one_mul]
  exact (isCoprime_of_isUnit_right (isUnit_C.mpr hc.isUnit)).mul_right
    (((isCoprime_sP_qP hr).pow_right).mul_right ((isCoprime_sP_qbP hr).pow_right))

theorem isCoprime_qP_term {r : k} (hr : r ^ 2 = -7) {c : k} (hc : c ≠ 0) (i l : ℕ) :
    IsCoprime (qP r) (term r c i 0 l) := by
  rw [term, pow_zero, mul_one]
  exact (isCoprime_of_isUnit_right (isUnit_C.mpr hc.isUnit)).mul_right
    (((isCoprime_sP_qP hr).symm.pow_right).mul_right ((isCoprime_qP_qbP hr).pow_right))

theorem isCoprime_qbP_term {r : k} (hr : r ^ 2 = -7) {c : k} (hc : c ≠ 0) (i j : ℕ) :
    IsCoprime (qbP r) (term r c i j 0) := by
  rw [term, pow_zero, mul_one]
  exact (isCoprime_of_isUnit_right (isUnit_C.mpr hc.isUnit)).mul_right
    (((isCoprime_sP_qbP hr).symm.pow_right).mul_right ((isCoprime_qP_qbP hr).symm.pow_right))

/-- If three terms add up to zero and `p` divides two of them, it divides the third. So when
the least of the three exponents of `p` is zero, at most one of them is positive. -/
theorem at_most_one {p T₁ T₂ T₃ : k[X]} (hp : ¬IsUnit p) {e₁ e₂ e₃ : ℕ}
    (d₁ : 0 < e₁ → p ∣ T₁) (d₂ : 0 < e₂ → p ∣ T₂) (d₃ : 0 < e₃ → p ∣ T₃)
    (c₁ : e₁ = 0 → IsCoprime p T₁) (c₂ : e₂ = 0 → IsCoprime p T₂)
    (c₃ : e₃ = 0 → IsCoprime p T₃)
    (hmin : e₁ = 0 ∨ e₂ = 0 ∨ e₃ = 0) (h : T₁ + T₂ + T₃ = 0) :
    (e₁ = 0 ∨ e₂ = 0) ∧ (e₁ = 0 ∨ e₃ = 0) ∧ (e₂ = 0 ∨ e₃ = 0) := by
  have key : ∀ {a b c : k[X]}, p ∣ a → p ∣ b → IsCoprime p c → a + b + c = 0 → False := by
    intro a b c ha hb hc habc
    have hdc : p ∣ c := by
      have : c = -(a + b) := by linear_combination habc
      rw [this]
      exact (dvd_add ha hb).neg_right
    exact hp (hc.isUnit_of_dvd' dvd_rfl hdc)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    have h3 : e₃ = 0 := by omega
    exact key (d₁ (by omega)) (d₂ (by omega)) (c₃ h3) h
  · by_contra hcon
    rw [not_or] at hcon
    have h2 : e₂ = 0 := by omega
    exact key (d₁ (by omega)) (d₃ (by omega)) (c₂ h2) (by linear_combination h)
  · by_contra hcon
    rw [not_or] at hcon
    have h1 : e₁ = 0 := by omega
    exact key (d₂ (by omega)) (d₃ (by omega)) (c₁ h1) (by linear_combination h)

/-- Counting: three different terms of equal degree cannot all be free of `s` when `Q` and
`Qb` each occur in at most one of them. -/
theorem comb_zero {j₁ l₁ j₂ l₂ j₃ l₃ : ℕ} (w₁₂ : 3 * j₁ + 3 * l₁ = 3 * j₂ + 3 * l₂)
    (w₂₃ : 3 * j₂ + 3 * l₂ = 3 * j₃ + 3 * l₃)
    (d₁₂ : ¬(j₁ = j₂ ∧ l₁ = l₂)) (d₁₃ : ¬(j₁ = j₃ ∧ l₁ = l₃)) (d₂₃ : ¬(j₂ = j₃ ∧ l₂ = l₃))
    (b₁ : j₁ = 0 ∨ j₂ = 0) (b₂ : j₁ = 0 ∨ j₃ = 0) (b₃ : j₂ = 0 ∨ j₃ = 0)
    (g₁ : l₁ = 0 ∨ l₂ = 0) (g₂ : l₁ = 0 ∨ l₃ = 0) (g₃ : l₂ = 0 ∨ l₃ = 0) : False := by
  rcases b₁ with h | h <;> rcases b₂ with h' | h' <;> rcases b₃ with h'' | h'' <;>
    rcases g₁ with e | e <;> rcases g₂ with e' | e' <;> rcases g₃ with e'' | e'' <;>
    subst_vars <;> omega

theorem comb_one {i₁ i₂ i₃ : ℕ} (a₁ : i₁ = 0 ∨ i₂ = 0) (a₂ : i₁ = 0 ∨ i₃ = 0)
    (a₃ : i₂ = 0 ∨ i₃ = 0) (h0 : ¬(i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 0)) :
    (0 < i₁ ∧ i₂ = 0 ∧ i₃ = 0) ∨ (0 < i₂ ∧ i₁ = 0 ∧ i₃ = 0) ∨ (0 < i₃ ∧ i₁ = 0 ∧ i₂ = 0) := by
  omega

/-- The statement when no factor is common to all three terms. -/
theorem no_relation_aux {r : k} (hr : r ^ 2 = -7) {c₁ c₂ c₃ : k} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (h₃ : c₃ ≠ 0) {i₁ j₁ l₁ i₂ j₂ l₂ i₃ j₃ l₃ : ℕ}
    (hw₁₂ : i₁ + 3 * j₁ + 3 * l₁ = i₂ + 3 * j₂ + 3 * l₂)
    (hw₂₃ : i₂ + 3 * j₂ + 3 * l₂ = i₃ + 3 * j₃ + 3 * l₃)
    (d₁₂ : ¬(i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂)) (d₁₃ : ¬(i₁ = i₃ ∧ j₁ = j₃ ∧ l₁ = l₃))
    (d₂₃ : ¬(i₂ = i₃ ∧ j₂ = j₃ ∧ l₂ = l₃))
    (mi : i₁ = 0 ∨ i₂ = 0 ∨ i₃ = 0) (mj : j₁ = 0 ∨ j₂ = 0 ∨ j₃ = 0)
    (ml : l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0) :
    term r c₁ i₁ j₁ l₁ + term r c₂ i₂ j₂ l₂ + term r c₃ i₃ j₃ l₃ ≠ 0 := by
  intro h
  -- each of `s`, `Q`, `Qb` occurs in at most one term
  obtain ⟨a₁, a₂, a₃⟩ := at_most_one (not_isUnit_sP (k := k))
    (sP_dvd_term r c₁ j₁ l₁) (sP_dvd_term r c₂ j₂ l₂) (sP_dvd_term r c₃ j₃ l₃)
    (fun e => e ▸ isCoprime_sP_term hr h₁ j₁ l₁) (fun e => e ▸ isCoprime_sP_term hr h₂ j₂ l₂)
    (fun e => e ▸ isCoprime_sP_term hr h₃ j₃ l₃) mi h
  obtain ⟨b₁, b₂, b₃⟩ := at_most_one (not_isUnit_qP hr)
    (qP_dvd_term r c₁ i₁ l₁) (qP_dvd_term r c₂ i₂ l₂) (qP_dvd_term r c₃ i₃ l₃)
    (fun e => e ▸ isCoprime_qP_term hr h₁ i₁ l₁) (fun e => e ▸ isCoprime_qP_term hr h₂ i₂ l₂)
    (fun e => e ▸ isCoprime_qP_term hr h₃ i₃ l₃) mj h
  obtain ⟨g₁, g₂, g₃⟩ := at_most_one (not_isUnit_qbP hr)
    (qbP_dvd_term r c₁ i₁ j₁) (qbP_dvd_term r c₂ i₂ j₂) (qbP_dvd_term r c₃ i₃ j₃)
    (fun e => e ▸ isCoprime_qbP_term hr h₁ i₁ j₁) (fun e => e ▸ isCoprime_qbP_term hr h₂ i₂ j₂)
    (fun e => e ▸ isCoprime_qbP_term hr h₃ i₃ j₃) ml h
  -- the values at 0 and at 1
  have e0 := congrArg (eval 0) h
  have e1 := congrArg (eval 1) h
  simp only [eval_add, eval_term_zero, eval_term_one, eval_zero] at e0 e1
  have E : c₁ * 2 ^ (j₁ + l₁) * (2 ^ i₁ - 1) + c₂ * 2 ^ (j₂ + l₂) * (2 ^ i₂ - 1)
      + c₃ * 2 ^ (j₃ + l₃) * (2 ^ i₃ - 1) = 0 := by linear_combination e1 - e0
  have hpow : ∀ i : ℕ, 0 < i → (2 : k) ^ i - 1 ≠ 0 := by
    intro i hi hzero
    have h2 : ((2 ^ i : ℕ) : k) = ((1 : ℕ) : k) := by
      push_cast
      linear_combination hzero
    have h3 : 2 ^ i = 1 := Nat.cast_injective h2
    have h4 : 1 < 2 ^ i := Nat.one_lt_two_pow hi.ne'
    omega
  have hcoef : ∀ (c : k) (m : ℕ), c ≠ 0 → c * 2 ^ m ≠ 0 :=
    fun c m hc => mul_ne_zero hc (pow_ne_zero m two_ne_zero)
  -- not all three terms are free of `s`
  have hi0 : ¬(i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact comb_zero (by omega) (by omega) (fun hh => d₁₂ ⟨rfl, hh⟩) (fun hh => d₁₃ ⟨rfl, hh⟩)
      (fun hh => d₂₃ ⟨rfl, hh⟩) b₁ b₂ b₃ g₁ g₂ g₃
  have hcases := comb_one a₁ a₂ a₃ hi0
  rcases hcases with ⟨hpos, rfl, rfl⟩ | ⟨hpos, rfl, rfl⟩ | ⟨hpos, rfl, rfl⟩
  · simp only [pow_zero, sub_self, mul_zero, add_zero] at E
    exact (mul_ne_zero (hcoef c₁ _ h₁) (hpow _ hpos)) E
  · simp only [pow_zero, sub_self, mul_zero, add_zero, zero_add] at E
    exact (mul_ne_zero (hcoef c₂ _ h₂) (hpow _ hpos)) E
  · simp only [pow_zero, sub_self, mul_zero, zero_add] at E
    exact (mul_ne_zero (hcoef c₃ _ h₃) (hpow _ hpos)) E

/-- **At 7 the two-factor quantities satisfy no relation of Fermat's shape.** `s = x + 1` and
`Q`, `Qb` are `x + y` and twice the two conjugate cubic factors of `x⁷ + y⁷`, at `y = 1`
(`four_mul_eq`). For three different products of powers `s^i·Q^j·Qb^l` of the same degree
`i + 3j + 3l` and nonzero constants `c₁, c₂, c₃`, the sum
`c₁·M₁ + c₂·M₂ + c₃·M₃` is not zero. -/
theorem no_relation {r : k} (hr : r ^ 2 = -7) {c₁ c₂ c₃ : k} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (h₃ : c₃ ≠ 0) (i₁ j₁ l₁ i₂ j₂ l₂ i₃ j₃ l₃ : ℕ)
    (hw₁₂ : i₁ + 3 * j₁ + 3 * l₁ = i₂ + 3 * j₂ + 3 * l₂)
    (hw₂₃ : i₂ + 3 * j₂ + 3 * l₂ = i₃ + 3 * j₃ + 3 * l₃)
    (d₁₂ : ¬(i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂)) (d₁₃ : ¬(i₁ = i₃ ∧ j₁ = j₃ ∧ l₁ = l₃))
    (d₂₃ : ¬(i₂ = i₃ ∧ j₂ = j₃ ∧ l₂ = l₃)) :
    term r c₁ i₁ j₁ l₁ + term r c₂ i₂ j₂ l₂ + term r c₃ i₃ j₃ l₃ ≠ 0 := by
  -- remove common factors: induction on the sum of all exponents
  induction' hN : i₁ + j₁ + l₁ + i₂ + j₂ + l₂ + i₃ + j₃ + l₃ using Nat.strong_induction_on
    with N ih generalizing i₁ j₁ l₁ i₂ j₂ l₂ i₃ j₃ l₃
  have hs0 : sP k ≠ 0 := fun h0 =>
    absurd (congrArg (eval (0 : k)) h0) (by rw [eval_sP]; norm_num)
  have hq0 : qP r ≠ 0 := fun h0 =>
    absurd (congrArg (eval (0 : k)) h0) (by rw [eval_qP]; norm_num)
  have hqb0 : qbP r ≠ 0 := fun h0 =>
    absurd (congrArg (eval (0 : k)) h0) (by rw [eval_qbP]; norm_num)
  by_cases mi : i₁ = 0 ∨ i₂ = 0 ∨ i₃ = 0
  · by_cases mj : j₁ = 0 ∨ j₂ = 0 ∨ j₃ = 0
    · by_cases ml : l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0
      · exact no_relation_aux hr h₁ h₂ h₃ hw₁₂ hw₂₃ d₁₂ d₁₃ d₂₃ mi mj ml
      · obtain ⟨a₁, rfl⟩ : ∃ a, l₁ = a + 1 := ⟨l₁ - 1, by omega⟩
        obtain ⟨a₂, rfl⟩ : ∃ a, l₂ = a + 1 := ⟨l₂ - 1, by omega⟩
        obtain ⟨a₃, rfl⟩ : ∃ a, l₃ = a + 1 := ⟨l₃ - 1, by omega⟩
        intro h
        refine ih _ (by omega) i₁ j₁ a₁ i₂ j₂ a₂ i₃ j₃ a₃ (by omega) (by omega) (by omega)
          (by omega) (by omega) rfl ?_
        have : qbP r * (term r c₁ i₁ j₁ a₁ + term r c₂ i₂ j₂ a₂ + term r c₃ i₃ j₃ a₃) = 0 := by
          rw [← h]
          simp only [term]
          ring
        exact (mul_eq_zero.mp this).resolve_left hqb0
    · obtain ⟨a₁, rfl⟩ : ∃ a, j₁ = a + 1 := ⟨j₁ - 1, by omega⟩
      obtain ⟨a₂, rfl⟩ : ∃ a, j₂ = a + 1 := ⟨j₂ - 1, by omega⟩
      obtain ⟨a₃, rfl⟩ : ∃ a, j₃ = a + 1 := ⟨j₃ - 1, by omega⟩
      intro h
      refine ih _ (by omega) i₁ a₁ l₁ i₂ a₂ l₂ i₃ a₃ l₃ (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl ?_
      have : qP r * (term r c₁ i₁ a₁ l₁ + term r c₂ i₂ a₂ l₂ + term r c₃ i₃ a₃ l₃) = 0 := by
        rw [← h]
        simp only [term]
        ring
      exact (mul_eq_zero.mp this).resolve_left hq0
  · obtain ⟨a₁, rfl⟩ : ∃ a, i₁ = a + 1 := ⟨i₁ - 1, by omega⟩
    obtain ⟨a₂, rfl⟩ : ∃ a, i₂ = a + 1 := ⟨i₂ - 1, by omega⟩
    obtain ⟨a₃, rfl⟩ : ∃ a, i₃ = a + 1 := ⟨i₃ - 1, by omega⟩
    intro h
    refine ih _ (by omega) a₁ j₁ l₁ a₂ j₂ l₂ a₃ j₃ l₃ (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl ?_
    have : sP k * (term r c₁ a₁ j₁ l₁ + term r c₂ a₂ j₂ l₂ + term r c₃ a₃ j₃ l₃) = 0 := by
      rw [← h]
      simp only [term]
      ring
    exact (mul_eq_zero.mp this).resolve_left hs0

end CharZero

end Fermat.Seven

#print axioms Fermat.Seven.no_relation
