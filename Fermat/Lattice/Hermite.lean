import Mathlib

/-!
# Hermite's inequality for integer matrices

A symmetric matrix `A` of whole numbers, of size `n ≥ 1`, whose quadratic form
`Q(v) = vᵀ A v` is positive on every nonzero integer vector, takes a positive value
`m = Q(v)` with

  `m ^ n ≤ (4/3) ^ (n (n − 1) / 2) · det A`        (`Fermat.Lattice.hermite`).

This is classical: Hermite, 1850 (letters to Jacobi).  It does the work that Minkowski's
bound does in the usual proof that a ring of integers has finitely many ideal classes, with a
worse constant, but its proof is a descent on whole numbers: no real numbers, no volumes, no
convex bodies.  Nothing here uses anything but `ℤ`, finite sums and determinants.

## The proof

Induction on the size.  Call a vector *primitive* (`Prim`) if it is the first column of an
integer matrix of determinant `1`.  The statement proved by induction (`hermite_prim`) is that
the value can be taken at a primitive vector.

* Size `1`: `v = e₀`, `Q(e₀) = A₀₀ = det A`.
* From size `n + 1` to size `n + 2`.  Let `v₁ = U e₀` be a primitive vector at which `Q` is
  least among primitive vectors (`exists_min_prim`).  Replace `A` by `Uᵀ A U`: the same
  determinant, the same values at primitive vectors, and now `v₁ = e₀`, `a = A₀₀`.  Write
  `r_i = A₀ᵢ`, `C_ij = A_ij` (`i, j ≥ 1`) and let `A' = a C − rᵀ r` (`red A`, of size `n + 1`).
  1. Completing the square (`complete_square`): for `v = (c, w)`,
     `a · Q(v) = (a c + r·w)² + Q'(w)`.
  2. `A'` is symmetric and positive (`red_pos`): take `v = (−r·w, a w)`.
  3. `a · det A' = a ^ (n + 1) · det A` (`det_red`): multiply `A` on the left by the lower
     triangular matrix with first column `(1, −r)` and `a` on the rest of the diagonal; the
     product has first column `(a, 0)` and lower right block `A'`.

  By induction there is a primitive `w` with `Q'(w) ^ (n+1) · 3 ^ … ≤ 4 ^ … · det A'`.  Choose
  the whole number `c` with `|2 (a c + r·w)| ≤ a` (`exists_near`).  The vector `v = (c, w)` is
  primitive (`Prim.cons`), so `a ≤ Q(v)`, and `4 a Q(v) ≤ a² + 4 Q'(w)` by 1, hence
  `3 a² ≤ 4 Q'(w)`.  Raise to the power `n + 1`, multiply by `a`, use 3 and cancel
  `a ^ (n + 1)` (`step`).

The point of working with primitive vectors (the orbit of `e₀` under matrices of determinant
`1`) instead of all nonzero vectors is that no vector has to be completed to a basis: the
least value over the orbit is attained at a vector that comes with its basis.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Lattice

open Matrix

/-! ### Primitive vectors -/

/-- A vector is primitive if it is the first column of an integer matrix of determinant 1. -/
def Prim {n : ℕ} (v : Fin (n + 1) → ℤ) : Prop :=
  ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, U.det = 1 ∧ U *ᵥ Pi.single 0 1 = v

theorem prim_single {n : ℕ} : Prim (Pi.single 0 1 : Fin (n + 1) → ℤ) :=
  ⟨1, det_one, one_mulVec _⟩

theorem Prim.ne_zero {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : Prim v) : v ≠ 0 := by
  obtain ⟨U, hU, rfl⟩ := hv
  intro h
  have h0 : (Pi.single 0 1 : Fin (n + 1) → ℤ) = 0 :=
    eq_zero_of_mulVec_eq_zero (by rw [hU]; exact one_ne_zero) h
  have := congrFun h0 0
  simp at this

theorem Prim.mulVec {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : Prim v)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hU : U.det = 1) : Prim (U *ᵥ v) := by
  obtain ⟨V, hV, rfl⟩ := hv
  exact ⟨U * V, by rw [det_mul, hU, hV, one_mul], by rw [mulVec_mulVec]⟩

/-- The matrix `diag(1, W)`. -/
def border {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (W i))

theorem border_mulVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (y : Fin n → ℤ) :
    border W *ᵥ (Fin.cons c y : Fin (n + 1) → ℤ) = Fin.cons c (W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [border, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [border, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem det_border {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : (border W).det = W.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h : (border W).submatrix Fin.succ Fin.succ = W := by
    ext i j
    simp [border]
  simp [h]
  simp [border]

/-- A matrix of determinant 1 with first column `(c, 1, 0, …, 0)`. -/
theorem exists_det_one_col (n : ℕ) (c : ℤ) :
    ∃ E : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ, E.det = 1 ∧
      E *ᵥ Pi.single 0 1 = Fin.cons c (Pi.single 0 1) := by
  refine ⟨transvection 0 1 (c - 1) * transvection 1 0 1, ?_, ?_⟩
  · rw [det_mul, det_transvection_of_ne _ _ (by simp), det_transvection_of_ne _ _ (by simp),
      one_mul]
  · rw [← mulVec_mulVec]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [transvection, add_mulVec, single_mulVec]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [transvection, add_mulVec, single_mulVec]
      · simp [transvection, add_mulVec, single_mulVec]
        simp [Matrix.single, Fin.ext_iff]

theorem Prim.cons {n : ℕ} {w : Fin (n + 1) → ℤ} (hw : Prim w) (c : ℤ) :
    Prim (Fin.cons c w : Fin (n + 2) → ℤ) := by
  obtain ⟨W, hW, rfl⟩ := hw
  obtain ⟨E, hE, hE'⟩ := exists_det_one_col n c
  refine ⟨border W * E, by rw [det_mul, det_border, hW, hE, one_mul], ?_⟩
  rw [← mulVec_mulVec, hE', border_mulVec]

/-! ### The quadratic form under a change of basis -/

theorem quad_conj {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    v ⬝ᵥ (Uᵀ * A * U) *ᵥ v = (U *ᵥ v) ⬝ᵥ A *ᵥ (U *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_single {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (Pi.single 0 1 : Fin (n + 1) → ℤ) ⬝ᵥ A *ᵥ Pi.single 0 1 = A 0 0 := by
  simp

/-! ### The reduced form `A' = a C − rᵀ r` -/

/-- The reduced matrix `A'_ij = A₀₀ · A_(i+1)(j+1) − A_0(i+1) · A_0(j+1)`. -/
def red {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

theorem red_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm) :
    (red A).IsSymm := by
  ext i j
  simp only [red, transpose_apply, of_apply]
  rw [hA.apply i.succ j.succ]
  ring

theorem quad_cons {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm) (c : ℤ)
    (w : Fin n → ℤ) :
    (Fin.cons c w : Fin (n + 1) → ℤ) ⬝ᵥ A *ᵥ (Fin.cons c w) =
      A 0 0 * c ^ 2 + 2 * c * ((fun i => A 0 i.succ) ⬝ᵥ w) +
        w ⬝ᵥ (A.submatrix Fin.succ Fin.succ) *ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    submatrix_apply]
  have h1 : ∑ i, w i * (A i.succ 0 * c + ∑ j, A i.succ j.succ * w j) =
      c * ∑ i, A 0 i.succ * w i + ∑ i, w i * ∑ j, A i.succ j.succ * w j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.apply i.succ 0]
    ring
  rw [h1]
  ring

theorem quad_red {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (w : Fin n → ℤ) :
    w ⬝ᵥ red A *ᵥ w =
      A 0 0 * (w ⬝ᵥ (A.submatrix Fin.succ Fin.succ) *ᵥ w) - ((fun i => A 0 i.succ) ⬝ᵥ w) ^ 2 := by
  have h : red A = A 0 0 • A.submatrix Fin.succ Fin.succ -
      vecMulVec (fun i => A 0 i.succ) (fun i => A 0 i.succ) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, submatrix_apply, smul_eq_mul]
    rfl
  rw [h, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_smul, dotProduct_comm w fun i => A 0 i.succ]
  simp only [smul_eq_mul]
  ring

/-- Completing the square. -/
theorem complete_square {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm)
    (c : ℤ) (w : Fin n → ℤ) :
    A 0 0 * ((Fin.cons c w : Fin (n + 1) → ℤ) ⬝ᵥ A *ᵥ (Fin.cons c w)) =
      (A 0 0 * c + (fun i => A 0 i.succ) ⬝ᵥ w) ^ 2 + w ⬝ᵥ red A *ᵥ w := by
  rw [quad_cons hA, quad_red]
  ring

theorem red_pos {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm)
    (hpos : ∀ v : Fin (n + 1) → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v) (w : Fin n → ℤ) (hw : w ≠ 0) :
    0 < w ⬝ᵥ red A *ᵥ w := by
  have ha : 0 < A 0 0 := by
    have := hpos (Pi.single 0 1) (fun h => by simpa using congrFun h 0)
    rwa [quad_single] at this
  set s := (fun i => A 0 i.succ) ⬝ᵥ w with hs
  have hv : (Fin.cons (-s) (A 0 0 • w) : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hw
    funext i
    have := congrFun h i.succ
    simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 ha.ne'
    · exact h0
  have h1 := hpos _ hv
  have h2 := complete_square hA (-s) (A 0 0 • w)
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, ← hs] at h2
  simp only [smul_eq_mul] at h2
  have h3 : A 0 0 * (Fin.cons (-s) (A 0 0 • w) : Fin (n + 1) → ℤ) ⬝ᵥ A *ᵥ Fin.cons (-s) (A 0 0 • w)
      = A 0 0 ^ 2 * (w ⬝ᵥ red A *ᵥ w) := by
    rw [h2]
    ring
  have h4 : 0 < A 0 0 ^ 2 * (w ⬝ᵥ red A *ᵥ w) := by
    rw [← h3]
    exact mul_pos ha h1
  exact (mul_pos_iff_of_pos_left (pow_pos ha 2)).1 h4

/-- The lower triangular matrix with first column `(1, −r)` and `a` on the rest of the
diagonal. -/
def elim {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of (Fin.cons (Pi.single 0 1) fun i => Fin.cons (-A 0 i.succ) (Pi.single i (A 0 0)))

theorem det_elim {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (elim A).det = A 0 0 ^ n := by
  rw [det_of_isLowerTriangular, Fin.prod_univ_succ]
  · simp [elim]
  · intro i j hij
    change i < j at hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      simp [elim, hij.ne']
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp at hij
      · intro hij
        have : i ≠ j := fun h => by simp [h] at hij
        simp [elim, this.symm]

theorem elim_mul_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin (n + 1)) :
    (elim A * A) 0 j = A 0 j := by
  simp [elim, Matrix.mul_apply, Pi.single_apply]

theorem elim_mul_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i : Fin n)
    (j : Fin (n + 1)) :
    (elim A * A) i.succ j = A 0 0 * A i.succ j - A 0 i.succ * A 0 j := by
  simp [elim, Matrix.mul_apply, Fin.sum_univ_succ, Pi.single_apply]
  ring

/-- `a · det A' = a ^ n · det A`. -/
theorem det_red {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm) :
    A 0 0 * (red A).det = A 0 0 ^ n * A.det := by
  have h1 : (elim A * A).det = A 0 0 ^ n * A.det := by rw [det_mul, det_elim]
  have h2 : (elim A * A).submatrix Fin.succ Fin.succ = red A := by
    ext i j
    simp [elim_mul_succ, red]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · simp [elim_mul_zero, h2]
  · intro i _
    rw [elim_mul_succ, hA.apply i.succ 0]
    ring

/-! ### The descent -/

/-- A whole number `c` with `|2 (a c + s)| ≤ a`. -/
theorem exists_near (a s : ℤ) (ha : 0 < a) : ∃ c : ℤ, (2 * (a * c + s)) ^ 2 ≤ a ^ 2 := by
  refine ⟨-((2 * s + a) / (2 * a)), ?_⟩
  have h1 := Int.mul_ediv_add_emod (2 * s + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * s + a) (show 2 * a ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * s + a) (show 0 < 2 * a by omega)
  have h4 : 2 * (a * -((2 * s + a) / (2 * a)) + s) = (2 * s + a) % (2 * a) - a := by linarith
  rw [h4]
  apply sq_le_sq' <;> linarith

/-- Among primitive vectors there is one at which the form is least. -/
theorem exists_min_prim {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hpos : ∀ v : Fin (n + 1) → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v) :
    ∃ v : Fin (n + 1) → ℤ, Prim v ∧ ∀ x, Prim x → v ⬝ᵥ A *ᵥ v ≤ x ⬝ᵥ A *ᵥ x := by
  classical
  have hex : ∃ m : ℕ, ∃ v : Fin (n + 1) → ℤ, Prim v ∧ v ⬝ᵥ A *ᵥ v = m :=
    ⟨_, Pi.single 0 1, prim_single, (Int.toNat_of_nonneg (hpos _ prim_single.ne_zero).le).symm⟩
  obtain ⟨v, hv, hvm⟩ := Nat.find_spec hex
  refine ⟨v, hv, fun x hx => ?_⟩
  have h := Nat.find_min' hex ⟨x, hx, (Int.toNat_of_nonneg (hpos _ hx.ne_zero).le).symm⟩
  rw [hvm, ← Int.toNat_of_nonneg (hpos _ hx.ne_zero).le]
  exact_mod_cast h

/-- The arithmetic at the end of the step. -/
theorem step_arith (a q D' D : ℤ) (N E : ℕ) (ha : 0 < a) (h1 : q ^ N * 3 ^ E ≤ 4 ^ E * D')
    (h2 : 3 * a ^ 2 ≤ 4 * q) (h3 : a * D' = a ^ N * D) :
    a ^ (N + 1) * 3 ^ (E + N) ≤ 4 ^ (E + N) * D := by
  have k1 : (3 * a ^ 2) ^ N ≤ (4 * q) ^ N := pow_le_pow_left₀ (by positivity) h2 N
  have k2 : a ^ N * (a ^ (N + 1) * 3 ^ (E + N)) ≤ a ^ N * (4 ^ (E + N) * D) := by
    calc a ^ N * (a ^ (N + 1) * 3 ^ (E + N)) = a * ((3 * a ^ 2) ^ N * 3 ^ E) := by ring
      _ ≤ a * ((4 * q) ^ N * 3 ^ E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 (by positivity)) ha.le
      _ = a * (4 ^ N * (q ^ N * 3 ^ E)) := by ring
      _ ≤ a * (4 ^ N * (4 ^ E * D')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) ha.le
      _ = 4 ^ (E + N) * (a * D') := by ring
      _ = a ^ N * (4 ^ (E + N) * D) := by rw [h3]; ring
  exact le_of_mul_le_mul_left k2 (pow_pos ha N)

/-- The step of the induction, for a matrix whose entry `A₀₀` is the least value of the form
at primitive vectors. -/
theorem step {n : ℕ} {A : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℤ} (hA : A.IsSymm)
    (hpos : ∀ v : Fin (n + 1 + 1) → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v)
    (hmin : ∀ x : Fin (n + 1 + 1) → ℤ, Prim x → A 0 0 ≤ x ⬝ᵥ A *ᵥ x) (E : ℕ)
    (IH : ∃ w : Fin (n + 1) → ℤ, Prim w ∧
      (w ⬝ᵥ red A *ᵥ w) ^ (n + 1) * 3 ^ E ≤ 4 ^ E * (red A).det) :
    A 0 0 ^ (n + 1 + 1) * 3 ^ (E + (n + 1)) ≤ 4 ^ (E + (n + 1)) * A.det := by
  obtain ⟨w, hw, hwq⟩ := IH
  have ha : 0 < A 0 0 := by
    have := hpos _ prim_single.ne_zero
    rwa [quad_single] at this
  obtain ⟨c, hc⟩ := exists_near (A 0 0) ((fun i => A 0 i.succ) ⬝ᵥ w) ha
  have h1 := complete_square hA c w
  have h2 := hmin _ (hw.cons c)
  have h3 : 3 * A 0 0 ^ 2 ≤ 4 * (w ⬝ᵥ red A *ᵥ w) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]
  exact step_arith _ _ _ _ _ _ ha hwq h3 (det_red hA)

/-- Hermite's inequality, with the value taken at a primitive vector. -/
theorem hermite_prim (n : ℕ) : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, A.IsSymm →
    (∀ v : Fin (n + 1) → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v) →
    ∃ v : Fin (n + 1) → ℤ, Prim v ∧
      (v ⬝ᵥ A *ᵥ v) ^ (n + 1) * 3 ^ ((n + 1) * (n + 1 - 1) / 2) ≤
        4 ^ ((n + 1) * (n + 1 - 1) / 2) * A.det := by
  induction n with
  | zero =>
    intro A _ _
    refine ⟨Pi.single 0 1, prim_single, ?_⟩
    rw [quad_single]
    simp
  | succ n ih =>
    intro A hA hpos
    obtain ⟨v, ⟨U, hU, rfl⟩, hmin⟩ := exists_min_prim A hpos
    have hA₁ : (Uᵀ * A * U).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
        Matrix.mul_assoc]
    have hpos₁ : ∀ x : Fin (n + 1 + 1) → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (Uᵀ * A * U) *ᵥ x := by
      intro x hx
      rw [quad_conj]
      exact hpos _ fun h => hx (eq_zero_of_mulVec_eq_zero (by rw [hU]; exact one_ne_zero) h)
    have hmin₁ : ∀ x : Fin (n + 1 + 1) → ℤ, Prim x →
        (Uᵀ * A * U) 0 0 ≤ x ⬝ᵥ (Uᵀ * A * U) *ᵥ x := by
      intro x hx
      rw [← quad_single (Uᵀ * A * U), quad_conj, quad_conj]
      exact hmin _ (hx.mulVec U hU)
    have hdet : (Uᵀ * A * U).det = A.det := by
      rw [det_mul, det_mul, det_transpose, hU, one_mul, mul_one]
    have key := step hA₁ hpos₁ hmin₁ _
      (ih (red (Uᵀ * A * U)) (red_isSymm hA₁) (red_pos hA₁ hpos₁))
    refine ⟨U *ᵥ Pi.single 0 1, ⟨U, hU, rfl⟩, ?_⟩
    rw [← quad_conj, quad_single, Nat.triangle_succ (n + 1), ← hdet]
    exact key

/-- Hermite's inequality. A symmetric integer matrix `A` of size `n ≥ 1` whose quadratic
form is positive on nonzero integer vectors takes a positive value `m = vᵀ A v` with
`m^n ≤ (4/3)^(n(n−1)/2) · det A`. -/
theorem hermite {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) (hsymm : A.IsSymm)
    (hpos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      (v ⬝ᵥ A.mulVec v) ^ n * 3 ^ (n * (n - 1) / 2) ≤ 4 ^ (n * (n - 1) / 2) * A.det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨v, hv, h⟩ := hermite_prim m A hsymm hpos
  exact ⟨v, hv.ne_zero, h⟩

end Fermat.Lattice

#print axioms Fermat.Lattice.hermite
