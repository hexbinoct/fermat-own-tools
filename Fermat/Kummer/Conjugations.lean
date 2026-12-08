import Mathlib

/-!
# The size inequality of the real descent, without real numbers

The descent of `Fermat/Kummer/RealDescent.lean` needs one inequality between sizes
(`RealSetting.N_add`): for odd `p`,

    |N(x + y)|^p ≤ |N(2)|^(p−1) · |N(x^p + y^p)|,

where `N` is the norm. For a totally real number field it was proved with the real embeddings.
This file proves it in any commutative ring of characteristic zero that has

* `n` *conjugations* `σ i : R →+* R`,
* a whole-number norm `N` with `N a = ∏ i, σ i a`, and
* a trace form that is nonnegative on squares: `∑ i, σ i (x * x)` is a whole number `≥ 0`.

That is the structure `Conjugations`. The result is `Conjugations.natAbs_N_add_pow_le`.

The proof is elementary: there are no real numbers in this file. What the real embeddings gave
was positivity of each conjugate of a square. Here it is replaced by one statement about whole
numbers: *a whole number that is a sum of squares in `R` is nonnegative*
(`Conjugations.intCast_nonneg_of_isSumSq`), because its trace is `n` times itself and the trace
of a sum of squares is `≥ 0`. From it:

* `N a ≤ N (a + b)` for sums of squares `a`, `b` (`Conjugations.N_le_N_add`): the difference
  `∏ (σ i a + σ i b) − ∏ σ i a` is a sum of products of conjugates of `a` and `b`, hence a sum
  of squares, and it is a whole number;
* `2^(p−1)·(x^p + y^p) = (x + y)·((x + y)^(p−1) + r)` with `r` a sum of squares
  (`exists_isSumSq_two_pow_mul`), an identity in any commutative ring, proved by induction from
  `4(x^(m+2) ± y^(m+2)) = (s² + δ²)(x^m ± y^m) + 2sδ(x^m ∓ y^m)` with `s = x + y`, `δ = x − y`;
* so `N(2)^(p−1)·N(x^p + y^p) = N(s)·N(s^(p−1) + r)` and `N(s^(p−1) + r) ≥ N(s^(p−1)) ≥ 0`.

The statement is classical (it is the power-mean inequality applied to every conjugate); only
the route, which avoids the real numbers, was worked out for this project. It is meant to be
applied to number systems built from tuples of whole numbers.
-/

namespace Fermat.Kummer

/-- A number system with `n` conjugations: ring homomorphisms `σ i : R →+* R`, a whole-number norm
`N` that is the product of the conjugates, and a trace form that is nonnegative on squares. -/
structure Conjugations (R : Type*) [CommRing R] (n : ℕ) where
  σ : Fin n → R →+* R
  N : R → ℤ
  norm_eq : ∀ a : R, ((N a : ℤ) : R) = ∏ i, σ i a
  tr_sq_nonneg : ∀ x : R, ∃ t : ℤ, 0 ≤ t ∧ ∑ i, σ i (x * x) = (t : R)

/-! ### Sums of squares -/

/-- The image of a sum of squares under a ring homomorphism is a sum of squares. -/
theorem isSumSq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {a : R}
    (h : IsSumSq a) : IsSumSq (f a) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | sq_add a _ ih => rw [map_add, map_mul]; exact .sq_add _ ih

/-- A product of sums `f i + g i` of sums of squares is the product of the `f i` plus a sum of
squares. -/
theorem exists_isSumSq_prod_add {R ι : Type*} [CommSemiring R] (s : Finset ι) (f g : ι → R)
    (hf : ∀ i ∈ s, IsSumSq (f i)) (hg : ∀ i ∈ s, IsSumSq (g i)) :
    ∃ r : R, IsSumSq r ∧ ∏ i ∈ s, (f i + g i) = ∏ i ∈ s, f i + r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, .zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, e⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hg a (Finset.mem_insert_self a s)
    have hP : IsSumSq (∏ i ∈ s, f i) :=
      IsSumSq.prod (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨f a * r + g a * (∏ i ∈ s, f i + r), (hfa.mul hr).add (hga.mul (hP.add hr)), ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, e]
    ring

/-- The induction behind `exists_isSumSq_two_pow_mul`, for the exponent `2k + 1`, carrying the
difference `x^(2k+1) − y^(2k+1)` along with the sum. -/
theorem exists_isSumSq_two_pow_mul_aux {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    ∃ A B : R, IsSumSq A ∧ IsSumSq B ∧
      2 ^ (2 * k) * (x ^ (2 * k + 1) + y ^ (2 * k + 1)) = (x + y) * ((x + y) ^ (2 * k) + A) ∧
      2 ^ (2 * k) * (x ^ (2 * k + 1) - y ^ (2 * k + 1)) = (x - y) * B := by
  induction k with
  | zero => exact ⟨0, 1, .zero, .one, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨A, B, hA, hB, e1, e2⟩ := ih
    have hs : IsSumSq ((x + y) * (x + y)) := .mul_self _
    have hd : IsSumSq ((x - y) * (x - y)) := .mul_self _
    have hpow : IsSumSq ((x + y) ^ (2 * k)) := by
      have : (x + y) ^ (2 * k) = (x + y) ^ k * (x + y) ^ k := by ring
      rw [this]
      exact .mul_self _
    have hC : IsSumSq ((x + y) ^ (2 * k) + A) := hpow.add hA
    refine ⟨(x + y) * (x + y) * A + ((x - y) * (x - y) * ((x + y) ^ (2 * k) + A) +
        ((x - y) * (x - y) * B + (x - y) * (x - y) * B)),
      (x + y) * (x + y) * B + ((x - y) * (x - y) * B +
        ((x + y) * (x + y) * ((x + y) ^ (2 * k) + A) +
          (x + y) * (x + y) * ((x + y) ^ (2 * k) + A))),
      (hs.mul hA).add ((hd.mul hC).add ((hd.mul hB).add (hd.mul hB))),
      (hs.mul hB).add ((hd.mul hB).add ((hs.mul hC).add (hs.mul hC))), ?_, ?_⟩
    · linear_combination ((x + y) * (x + y) + (x - y) * (x - y)) * e1 +
        2 * (x + y) * (x - y) * e2
    · linear_combination ((x + y) * (x + y) + (x - y) * (x - y)) * e2 +
        2 * (x + y) * (x - y) * e1

/-- For odd `p`, in any commutative ring: `2^(p−1)·(x^p + y^p)` is `x + y` times
`(x + y)^(p−1)` plus a sum of squares. -/
theorem exists_isSumSq_two_pow_mul {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p) (x y : R) :
    ∃ r : R, IsSumSq r ∧
      2 ^ (p - 1) * (x ^ p + y ^ p) = (x + y) * ((x + y) ^ (p - 1) + r) := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨A, -, hA, -, e, -⟩ := exists_isSumSq_two_pow_mul_aux x y k
  exact ⟨A, hA, by rw [Nat.add_sub_cancel]; exact e⟩

namespace Conjugations

/-! ### The trace of a sum of squares -/

section Trace

variable {R : Type*} [CommRing R] {n : ℕ} (C : Conjugations R n)

/-- The trace of a sum of squares is a nonnegative whole number. -/
theorem tr_nonneg_of_isSumSq {a : R} (h : IsSumSq a) :
    ∃ t : ℤ, 0 ≤ t ∧ ∑ i, C.σ i a = (t : R) := by
  induction h with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨t₁, h₁, e₁⟩ := C.tr_sq_nonneg a
    obtain ⟨t₂, h₂, e₂⟩ := ih
    exact ⟨t₁ + t₂, add_nonneg h₁ h₂, by
      simp only [map_add, Finset.sum_add_distrib, e₁, e₂, Int.cast_add]⟩

end Trace

variable {R : Type*} [CommRing R] [CharZero R] {n : ℕ}

/-! ### The norm -/

section Norm

variable (C : Conjugations R n)

theorem N_mul (a b : R) : C.N (a * b) = C.N a * C.N b := by
  have h : ((C.N (a * b) : ℤ) : R) = ((C.N a * C.N b : ℤ) : R) := by
    rw [Int.cast_mul, C.norm_eq, C.norm_eq, C.norm_eq, ← Finset.prod_mul_distrib]
    simp only [map_mul]
  exact Int.cast_injective h

theorem N_one : C.N 1 = 1 := by
  have h : ((C.N 1 : ℤ) : R) = ((1 : ℤ) : R) := by
    rw [C.norm_eq]
    simp
  exact Int.cast_injective h

theorem N_zero (hn : 0 < n) : C.N 0 = 0 := by
  have h : ((C.N 0 : ℤ) : R) = ((0 : ℤ) : R) := by
    rw [C.norm_eq, Int.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (map_zero _)
  exact Int.cast_injective h

theorem N_pow (a : R) (k : ℕ) : C.N (a ^ k) = C.N a ^ k := by
  have h : ((C.N (a ^ k) : ℤ) : R) = ((C.N a ^ k : ℤ) : R) := by
    rw [Int.cast_pow, C.norm_eq, C.norm_eq, ← Finset.prod_pow]
    simp only [map_pow]
  exact Int.cast_injective h

theorem N_intCast (m : ℤ) : C.N (m : R) = m ^ n := by
  have h : ((C.N (m : R) : ℤ) : R) = ((m ^ n : ℤ) : R) := by
    rw [C.norm_eq]
    simp
  exact Int.cast_injective h

theorem N_natCast (m : ℕ) : C.N (m : R) = (m : ℤ) ^ n := by
  rw [← C.N_intCast, Int.cast_natCast]

theorem N_two : C.N 2 = 2 ^ n := by
  have h := C.N_natCast 2
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

end Norm

/-! ### Positivity -/

/-- A whole number that is a sum of squares in `R` is nonnegative: its trace is `n` times
itself, and the trace of a sum of squares is nonnegative. This is the only place where
positivity enters. -/
theorem intCast_nonneg_of_isSumSq (C : Conjugations R n) (hn : 0 < n) {m : ℤ}
    (h : IsSumSq ((m : ℤ) : R)) : 0 ≤ m := by
  obtain ⟨t, ht, e⟩ := C.tr_nonneg_of_isSumSq h
  have h1 : (((n : ℤ) * m : ℤ) : R) = (t : R) := by
    rw [← e]
    simp
  have h2 : (n : ℤ) * m = t := Int.cast_injective h1
  have h3 : (0 : ℤ) < n := by exact_mod_cast hn
  exact nonneg_of_mul_nonneg_right (h2 ▸ ht) h3

variable (C : Conjugations R n)

/-- Adding a sum of squares to a sum of squares does not decrease the norm. -/
theorem N_le_N_add (hn : 0 < n) {a b : R} (ha : IsSumSq a) (hb : IsSumSq b) :
    C.N a ≤ C.N (a + b) := by
  obtain ⟨r, hr, e⟩ := exists_isSumSq_prod_add Finset.univ (fun i => C.σ i a)
    (fun i => C.σ i b) (fun i _ => isSumSq_map _ ha) (fun i _ => isSumSq_map _ hb)
  have e' : ∏ i, (C.σ i a + C.σ i b) = ∏ i, C.σ i a + r := e
  have h : ((C.N (a + b) - C.N a : ℤ) : R) = r := by
    rw [Int.cast_sub, C.norm_eq, C.norm_eq]
    simp only [map_add]
    rw [e']
    ring
  have h0 : 0 ≤ C.N (a + b) - C.N a :=
    C.intCast_nonneg_of_isSumSq hn (by rw [h]; exact hr)
  exact sub_nonneg.mp h0

/-- The norm of a sum of squares is nonnegative. -/
theorem N_nonneg_of_isSumSq (hn : 0 < n) {a : R} (ha : IsSumSq a) : 0 ≤ C.N a := by
  have h := C.N_le_N_add hn .zero ha
  rwa [zero_add, C.N_zero hn] at h

/-! ### The inequality -/

/-- The size inequality of the real descent: for odd `p`,
`|N(x + y)|^p ≤ |N(2)|^(p−1) · |N(x^p + y^p)|`. -/
theorem natAbs_N_add_pow_le (hn : 0 < n) {p : ℕ} (hp : Odd p) (x y : R) :
    (C.N (x + y)).natAbs ^ p ≤ (C.N 2).natAbs ^ (p - 1) * (C.N (x ^ p + y ^ p)).natAbs := by
  obtain ⟨r, hr, e⟩ := exists_isSumSq_two_pow_mul hp x y
  obtain ⟨k, rfl⟩ := hp
  rw [Nat.add_sub_cancel] at e ⊢
  have hsq : IsSumSq ((x + y) ^ (2 * k)) := by
    have : (x + y) ^ (2 * k) = (x + y) ^ k * (x + y) ^ k := by ring
    rw [this]
    exact .mul_self _
  have h0 : 0 ≤ C.N ((x + y) ^ (2 * k)) := C.N_nonneg_of_isSumSq hn hsq
  have h1 : C.N ((x + y) ^ (2 * k)) ≤ C.N ((x + y) ^ (2 * k) + r) := C.N_le_N_add hn hsq hr
  have h2 : (C.N ((x + y) ^ (2 * k))).natAbs ≤ (C.N ((x + y) ^ (2 * k) + r)).natAbs :=
    by omega
  have h3 : C.N 2 ^ (2 * k) * C.N (x ^ (2 * k + 1) + y ^ (2 * k + 1)) =
      C.N (x + y) * C.N ((x + y) ^ (2 * k) + r) := by
    rw [← C.N_pow, ← C.N_mul, e, C.N_mul]
  calc (C.N (x + y)).natAbs ^ (2 * k + 1)
      = (C.N (x + y)).natAbs * (C.N ((x + y) ^ (2 * k))).natAbs := by
        rw [C.N_pow, Int.natAbs_pow, pow_succ']
    _ ≤ (C.N (x + y)).natAbs * (C.N ((x + y) ^ (2 * k) + r)).natAbs :=
        Nat.mul_le_mul_left _ h2
    _ = (C.N 2).natAbs ^ (2 * k) * (C.N (x ^ (2 * k + 1) + y ^ (2 * k + 1))).natAbs := by
        rw [← Int.natAbs_pow, ← Int.natAbs_mul, ← Int.natAbs_mul, h3]

/-! ### A check: the whole numbers -/

/-- The whole numbers with one conjugation, the identity. -/
def int : Conjugations ℤ 1 where
  σ := fun _ => RingHom.id ℤ
  N := id
  norm_eq := fun a => by simp
  tr_sq_nonneg := fun x => ⟨x * x, mul_self_nonneg x, by simp⟩

example (x y : ℤ) : (x + y).natAbs ^ 7 ≤ 2 ^ 6 * (x ^ 7 + y ^ 7).natAbs := by
  have h := Conjugations.int.natAbs_N_add_pow_le Nat.one_pos (p := 7) (by decide) x y
  simpa [Conjugations.int] using h

end Conjugations

end Fermat.Kummer

#print axioms Fermat.Kummer.Conjugations.natAbs_N_add_pow_le
