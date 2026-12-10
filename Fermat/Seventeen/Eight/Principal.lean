import Fermat.Lattice.Principal
import Fermat.Seventeen.Eight.Basic

/-!
# Every ideal of the numbers with eight components is principal

The numbers of `Fermat/Seventeen/Eight/Basic.lean` are octuples of whole numbers with an explicit
rule of multiplication (read with a 17th root of unity `ζ`: the combinations of the
`t_k = ζ^k + ζ^(−k)`). This file proves

    instance : IsPrincipalIdealRing R8

that is: every ideal of these numbers consists of the multiples of one number.

**This is classical.** In the usual language: the class number of the real subfield of the field
of 17th roots of unity is one. The usual proof takes Minkowski's bound and looks at the primes
below it. Here Minkowski's bound is replaced by Hermite's inequality
(`Fermat/Lattice/Principal.lean`, `isPrincipalIdealRing_of_short'`), which is proved by a descent
on whole numbers; the price is a larger bound, 277 (Minkowski's bound for these numbers is
`8!/8⁸·√(17⁷)`, about 48.7: a computation outside Lean, not used here), and so eight primes to
look at besides 17: 2, 13, 67, 101, 103, 137, 239, 271 (below Minkowski's bound only 2 would
remain).

Only whole numbers are used: no real numbers, no analysis, no number fields, no `Ideal.absNorm`,
no `Algebra.norm`; `tools/Audit.lean` checks this on the compiled proof. (Finite fields do
appear: the residue field of a maximal ideal, see below.)

## The hypotheses of the general theorem

1. `b8`: the basis `e0, …, e7` over the whole numbers.
2. `B8`: the bilinear form with `B8 x x = T x`, the trace form.
3. `det_gram`: its Gram determinant is `17⁷` (15 on the diagonal and −2 elsewhere; subtract the
   first row from the others, add the other columns to the first).
4. `natAbs_det_leftMulMatrix`: the determinant of the multiplication by `x` is `± Nm x`. The
   determinant `f` is multiplicative, `f(m) = m⁸` for a whole number `m`, and `f(sh x) = f(x)`
   because the multiplications by `x` and by `sh x` are conjugate by the shift; so
   `f(x)⁸ = f(product of the eight conjugates) = f(Nm x) = (Nm x)⁸`.
5. `means`: `8⁸·Nm² ≤ T⁸`, the inequality of the means (`amgm`).
6. `bound`: `k²·8⁸·3²⁸ ≤ 4²⁸·17⁷` forces `k ≤ 277`.
7. `isPrincipal_of_cardQuot_le`: a maximal ideal with at most 277 residues is principal.

## The maximal ideals with at most 277 residues

Let `P ≠ 0` be maximal with `k` residues. The residues form a field `F` with `k` elements, so
`k` is a power of a prime `q` (the characteristic of `F`), `k` is in `P`, and every element of
`F` is its own `k`-th power.

* `two_mul_tk_pow`: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`, by induction on `m` from the table of
  multiplication `t_i t_j = t_(i+j) + t_(i−j)` and Pascal's rule (with `ζ` this would be the
  binomial theorem for `(ζ^a + ζ^(−a))^m`).
* `prime_dvd_tk_pow`: for a prime `q` the inner coefficients are multiples of `q`, so
  `2·t_a^q − 2·t_(qa)` is a multiple of `q`.
* `map_tk_pow_char`, `map_tk_pow_char_pow`: hence in `F` the `q`-th power of `t_a` is `t_(qa)`
  (for `q = 2` directly from `t_a² = t_(2a) + 2`), and the `q^j`-th power is `t_(q^j·a)`.
* `map_tk_card`, `residue_facts`: so `t_1` and `t_k` have the same residue: `t_1 − t_k ∈ P`.
* `tk_sub_mul_wt`: if `c` is not `±1` modulo 17, then `t_1 − t_c` divides 17 (a table of fifteen
  cofactors). So either `k ≡ ±1` modulo 17, or 17 is in `P`.
* If 17 is in `P`: 17 is the norm of `μ`, the norm is the product of the eight conjugates
  (`prodConj_eq_Nm`) and `P` is prime, so a conjugate `ϖ` of `μ` is in `P`
  (`exists_conj_mem`). The multiples of `ϖ` have `|Nm ϖ| = 17` residues
  (`cardQuot_span_singleton`), so `k` divides 17, `k = 17`, and `P` is the set of multiples of
  `ϖ` (`isPrincipal_of_mem`: an ideal inside another with at most as many residues is equal to
  it).
* If `k ≡ ±1` modulo 17 and `k ≤ 277`: a finite check (`small_check`) leaves
  `k ∈ {16, 67, 101, 103, 137, 169, 239, 256, 271}`; every other `k` is 1 or a product of two
  coprime numbers greater than 1, which is not a power of a prime (`not_coprime_split`). For
  each of the nine values there is a number `π` with `|Nm π| = k` (for `k = 256`: with
  `|Nm π|² = k`), found by `experiments/path_x_primes.py`: `π2` of norm 16, `π13` of norm −169,
  and `π67`, …, `π271` of norm `±q`. Since `k` is in `P`, so is `Nm π`, so is a conjugate of
  `π`, and `P` is the set of its multiples as before (`isPrincipal_of_natCast_mem`).

The prime `q` is never determined from `k`, and no factorisation `q = unit · product of
conjugates of π` is needed: `Nm π` is a multiple of `q` in the whole numbers, and that is all
that is used.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Seventeen.Eight

open Module Matrix

/-! ### (1) The basis -/

theorem zsmul_x0 (m : ℤ) (x : R8) : (m • x).x0 = m * x.x0 := by rw [zsmul_eq_mul, intCast_mul_x0]
theorem zsmul_x1 (m : ℤ) (x : R8) : (m • x).x1 = m * x.x1 := by rw [zsmul_eq_mul, intCast_mul_x1]
theorem zsmul_x2 (m : ℤ) (x : R8) : (m • x).x2 = m * x.x2 := by rw [zsmul_eq_mul, intCast_mul_x2]
theorem zsmul_x3 (m : ℤ) (x : R8) : (m • x).x3 = m * x.x3 := by rw [zsmul_eq_mul, intCast_mul_x3]
theorem zsmul_x4 (m : ℤ) (x : R8) : (m • x).x4 = m * x.x4 := by rw [zsmul_eq_mul, intCast_mul_x4]
theorem zsmul_x5 (m : ℤ) (x : R8) : (m • x).x5 = m * x.x5 := by rw [zsmul_eq_mul, intCast_mul_x5]
theorem zsmul_x6 (m : ℤ) (x : R8) : (m • x).x6 = m * x.x6 := by rw [zsmul_eq_mul, intCast_mul_x6]
theorem zsmul_x7 (m : ℤ) (x : R8) : (m • x).x7 = m * x.x7 := by rw [zsmul_eq_mul, intCast_mul_x7]

/-- The eight components of a number, as a `ℤ`-linear bijection. -/
def coordEquiv : R8 ≃ₗ[ℤ] (Fin 8 → ℤ) where
  toFun x := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' m x := by
    funext i
    fin_cases i
    · exact zsmul_x0 m x
    · exact zsmul_x1 m x
    · exact zsmul_x2 m x
    · exact zsmul_x3 m x
    · exact zsmul_x4 m x
    · exact zsmul_x5 m x
    · exact zsmul_x6 m x
    · exact zsmul_x7 m x
  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e7` of the numbers over the whole numbers. -/
noncomputable def b8 : Basis (Fin 8) ℤ R8 := Basis.ofEquivFun coordEquiv

/-- The eight basis numbers, as a list. -/
def bvec : Fin 8 → R8 := ![e0, e1, e2, e3, e4, e5, e6, e7]

theorem b8_repr (x : R8) :
    (b8.repr x : Fin 8 → ℤ) = ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7] := rfl

theorem b8_apply (i : Fin 8) : b8 i = bvec i := by
  rw [b8, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ R8 := Module.Free.of_basis b8
instance : Module.Finite ℤ R8 := Module.Finite.of_basis b8

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def B8f (x y : R8) : ℤ :=
  17 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7) -
  2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7) *
    (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5 + y.x6 + y.x7)

theorem B8f_add_left (x y z : R8) : B8f (x + y) z = B8f x z + B8f y z := by
  simp only [B8f, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7]
  ring

theorem B8f_smul_left (m : ℤ) (x y : R8) : B8f (m • x) y = m • B8f x y := by
  simp only [B8f, zsmul_x0, zsmul_x1, zsmul_x2, zsmul_x3, zsmul_x4, zsmul_x5, zsmul_x6, zsmul_x7,
    smul_eq_mul]
  ring

theorem B8f_comm (x y : R8) : B8f x y = B8f y x := by
  simp only [B8f]
  ring

/-- The trace form as a bilinear form: `B8 x y` is the sum of the eight conjugates of `x·y`. -/
def B8 : LinearMap.BilinForm ℤ R8 :=
  LinearMap.mk₂ ℤ B8f B8f_add_left B8f_smul_left
    (fun x y z => by rw [B8f_comm, B8f_add_left, B8f_comm y, B8f_comm z])
    (fun m x y => by rw [B8f_comm, B8f_smul_left, B8f_comm y])

theorem B8_apply (x y : R8) : B8 x y = B8f x y := rfl

theorem B8_symm (x y : R8) : B8 x y = B8 y x := B8f_comm x y

theorem B8_self (x : R8) : B8 x x = T x := by
  rw [T_eq]; simp only [B8_apply, B8f]; ring

theorem B8_pos (x : R8) (hx : x ≠ 0) : 0 < B8 x x := by
  rw [B8_self]; exact T_pos hx

/-! ### (3) The Gram determinant -/

/-- The entries of the Gram matrix of the form in the basis: 15 on the diagonal, −2 elsewhere. -/
def gramf (i j : Fin 8) : ℤ := if i = j then 15 else -2

/-- The Gram matrix of the form in the basis. -/
def gram : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of gramf

theorem B8f_bvec : ∀ i j : Fin 8, B8f (bvec i) (bvec j) = gramf i j := by decide

theorem gram_eq : (Matrix.of fun i j => B8 (b8 i) (b8 j)) = gram := by
  ext i j
  rw [Matrix.of_apply, b8_apply, b8_apply, B8_apply, B8f_bvec, gram, Matrix.of_apply]

/-- Subtract the first row from the others. -/
def elimL : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

/-- Add the other columns to the first. -/
def elimR : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0

/-- The result: upper triangular with diagonal `(1, 17, …, 17)`. -/
def gramU : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else 17) else if i = 0 then -2 else 0

theorem elim_gram : elimL * gram * elimR = gramU := by decide +kernel

theorem det_elimL : elimL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimL (by decide)]
  decide

theorem det_elimR : elimR.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimR (by decide)]
  decide

theorem det_gramU : gramU.det = 17 ^ 7 := by
  rw [Matrix.det_of_isUpperTriangular (by decide)]
  decide

theorem det_gram : (Matrix.of fun i j => B8 (b8 i) (b8 j)).det = 17 ^ 7 := by
  rw [gram_eq]
  have h := congrArg Matrix.det elim_gram
  rw [Matrix.det_mul, Matrix.det_mul, det_elimL, det_elimR, det_gramU, one_mul, mul_one] at h
  exact h

/-! ### (4) The norm is the determinant of the multiplication, up to sign -/

/-- The determinant of the multiplication by `x`, in the basis. -/
noncomputable def detMul (x : R8) : ℤ := (Algebra.leftMulMatrix b8 x).det

theorem detMul_mul (x y : R8) : detMul (x * y) = detMul x * detMul y := by
  rw [detMul, map_mul, Matrix.det_mul, detMul, detMul]

theorem detMul_intCast (m : ℤ) : detMul (m : R8) = m ^ 8 := by
  rw [detMul, ← eq_intCast (algebraMap ℤ R8) m, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.det_diagonal]
  simp

/-- The conjugation as a `ℤ`-linear bijection. -/
def shL : R8 ≃ₗ[ℤ] R8 where
  toFun := sh
  invFun x := sh (sh (sh (sh (sh (sh (sh x))))))
  map_add' := map_add sh
  map_smul' m x := map_zsmul sh m x
  left_inv x := sh_eight x
  right_inv x := sh_eight x

/-- The multiplications by `x` and by its conjugate are conjugate linear maps. -/
theorem detMul_sh (x : R8) : detMul (sh x) = detMul x := by
  rw [detMul, detMul, Fermat.Lattice.det_leftMulMatrix, Fermat.Lattice.det_leftMulMatrix,
    ← LinearMap.det_conj (Algebra.lmul ℤ R8 x) shL]
  congr 1
  refine LinearMap.ext fun y => ?_
  have e : sh (shL.symm y) = y := shL.apply_symm_apply y
  change sh x * y = sh (x * shL.symm y)
  rw [map_mul, e]

theorem detMul_pow_eight (x : R8) : detMul x ^ 8 = Nm x ^ 8 := by
  rw [← detMul_intCast (Nm x), ← prodConj_eq_Nm, prodConj]
  simp only [detMul_mul, detMul_sh]
  ring

/-- **The norm is, up to sign, the determinant of the multiplication.** -/
theorem natAbs_det_leftMulMatrix (x : R8) :
    (Algebra.leftMulMatrix b8 x).det.natAbs = (Nm x).natAbs := by
  have h := congrArg Int.natAbs (detMul_pow_eight x)
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact Nat.pow_left_injective (by norm_num) h

/-- The number of residues modulo a number is the absolute value of its norm. -/
theorem cardQuot_span_singleton (x : R8) : (Ideal.span {x}).cardQuot = (Nm x).natAbs := by
  rw [Fermat.Lattice.cardQuot_span_singleton_eq_natAbs_det b8, natAbs_det_leftMulMatrix]

/-! ### (5), (6) The inequality of the means and the bound -/

theorem means (x : R8) : Nm x ^ 2 * ((8 : ℕ) : ℤ) ^ 8 ≤ B8 x x ^ 8 := by
  rw [B8_self]
  have h := amgm x
  push_cast
  linarith

theorem bound (k : ℕ)
    (h : (k : ℤ) ^ 2 * ((8 : ℕ) : ℤ) ^ 8 * 3 ^ (8 * (8 - 1) / 2) ≤
      4 ^ (8 * (8 - 1) / 2) * (Matrix.of fun i j => B8 (b8 i) (b8 j)).det) : k ≤ 277 := by
  rw [det_gram] at h
  by_contra hk
  have h1 : (278 : ℤ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have h2 : (278 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  norm_num at h h2
  linarith

/-! ### (7a) Powers of `t_a` -/

section Frobenius

open Fin.CommRing

/-- The index `(m − 2j)·a` modulo 17. -/
def idx (m j : ℕ) (a : Fin 17) : Fin 17 := ((m : Fin 17) - 2 * (j : Fin 17)) * a

theorem idx_zero_right (m : ℕ) (a : Fin 17) : idx m 0 a = (m : Fin 17) * a := by
  simp only [idx, Nat.cast_zero, mul_zero, sub_zero]

theorem idx_self (m : ℕ) (a : Fin 17) : idx m m a = -((m : Fin 17) * a) := by
  simp only [idx]; ring

theorem idx_succ_left (m j : ℕ) (a : Fin 17) : idx (m + 1) j a = a + idx m j a := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem idx_succ_succ (m j : ℕ) (a : Fin 17) : idx (m + 1) (j + 1) a = -(a - idx m j a) := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem tk_zero : tk 0 = 2 := by decide

/-- **The powers of `t_a`**: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`. In the usual language
`t_a = ζ^a + ζ^(−a)` and this is the binomial theorem, the terms `j` and `m − j` taken together;
here it is an induction on `m` from the table of multiplication `t_i t_j = t_(i+j) + t_(i−j)`
and Pascal's rule. -/
theorem two_mul_tk_pow (a : Fin 17) (m : ℕ) :
    2 * tk a ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R8) * tk (idx m j a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      idx_zero_right, Nat.cast_zero, zero_mul, tk_zero]
  | succ m ih =>
    have hL : 2 * tk a ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : R8) * tk (idx (m + 1) j a) +
          (m.choose j : R8) * tk (idx (m + 1) (j + 1) a)) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (tk _) (tk a), tk_mul, idx_succ_left, idx_succ_succ, tk_neg, mul_add]
    have h1 := Finset.sum_range_succ' (fun j => (m.choose j : R8) * tk (idx (m + 1) j a)) (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    have h2 := Finset.sum_range_succ'
      (fun j => ((m + 1).choose j : R8) * tk (idx (m + 1) j a)) (m + 1)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h2
    rw [hL, Finset.sum_add_distrib, h1, h2]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- For a prime `q`, twice `t_a^q − t_(qa)` is a multiple of `q`: in the sum for `2·t_a^q` the
terms `0 < j < q` have a binomial coefficient divisible by `q`, and the terms `j = 0` and
`j = q` are `t_(qa)` and `t_(−qa) = t_(qa)`. -/
theorem prime_dvd_tk_pow {q : ℕ} (hq : q.Prime) (a : Fin 17) :
    (q : R8) ∣ 2 * tk a ^ q - 2 * tk ((q : Fin 17) * a) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have h : 2 * tk a ^ (r + 1) - 2 * tk (((r + 1 : ℕ) : Fin 17) * a) =
      ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : R8) * tk (idx (r + 1) (j + 1) a) := by
    rw [two_mul_tk_pow, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.choose_self, idx_zero_right, idx_self, tk_neg, Nat.cast_one, one_mul]
    ring
  rw [h]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  exact Nat.cast_dvd_cast
    (hq.dvd_choose_self (Nat.succ_ne_zero j) (by have := Finset.mem_range.1 hj; omega))

/-! ### (7b) In a residue field -/

section Residue

variable {F : Type*} [Field F] [Fintype F] (φ : R8 →+* F)

/-- **In a residue field of characteristic `q`, raising to the power `q` multiplies the index
of `t_a` by `q`.** -/
theorem map_tk_pow_char (q : ℕ) [CharP F q] (a : Fin 17) :
    φ (tk a) ^ q = φ (tk ((q : Fin 17) * a)) := by
  -- stated explicitly: instance search otherwise finds `Nontrivial F` through local rings and
  -- Dedekind domains, which `tools/Audit.lean` rates as foreign
  have hnt : Nontrivial F := DivisionRing.toNontrivial
  have hq : q.Prime := CharP.char_is_prime F q
  by_cases h2 : q = 2
  · subst h2
    have e : tk a ^ 2 = tk (((2 : ℕ) : Fin 17) * a) + ((2 : ℕ) : R8) := by
      rw [pow_two, tk_mul, sub_self, tk_zero, Nat.cast_ofNat, Nat.cast_ofNat, two_mul]
    rw [← map_pow, e, map_add, map_natCast, CharP.cast_eq_zero F 2, add_zero]
  · obtain ⟨c, hc⟩ := prime_dvd_tk_pow hq a
    have h := congrArg φ hc
    rw [map_mul, map_natCast, CharP.cast_eq_zero F q, zero_mul, map_sub, map_mul, map_mul, map_pow,
      sub_eq_zero] at h
    have h2' : φ 2 ≠ 0 := by
      intro h0
      have h3 : ((2 : ℕ) : F) = 0 := by rw [Nat.cast_ofNat, ← map_ofNat φ 2]; exact h0
      rw [CharP.cast_eq_zero_iff F q] at h3
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h3)
    exact mul_left_cancel₀ h2' h

theorem map_tk_pow_char_pow (q : ℕ) [CharP F q] (j : ℕ) : ∀ a : Fin 17,
    φ (tk a) ^ (q ^ j) = φ (tk ((q : Fin 17) ^ j * a)) := by
  induction j with
  | zero =>
    intro a
    rw [pow_zero, pow_one, pow_zero, one_mul]
  | succ j ih =>
    intro a
    have e : (q : Fin 17) ^ (j + 1) * a = (q : Fin 17) * ((q : Fin 17) ^ j * a) := by ring
    rw [e, pow_succ, pow_mul, ih, map_tk_pow_char]

/-- In a residue field with `k` elements, `t_1` and `t_k` have the same image (every element
is its own `k`-th power, and `k` is a power of the characteristic), and `k` is a power of a
prime. -/
theorem map_tk_card :
    φ (tk 1) = φ (tk (Fin.ofNat 17 (Fintype.card F))) ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ Fintype.card F = q ^ f := by
  obtain ⟨q, hq⟩ := CharP.exists F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F q
  refine ⟨?_, q, n, hp, n.pos, hcard⟩
  have h := FiniteField.pow_card (φ (tk 1))
  rw [hcard, map_tk_pow_char_pow φ q, mul_one, ← Nat.cast_pow] at h
  rw [hcard]
  exact h.symm

end Residue

end Frobenius

/-- The facts about a maximal ideal `P ≠ 0` with `k` residues that come from its residue
field: `t_1 − t_k ∈ P`, `k ∈ P`, and `k` is a power of a prime. -/
theorem residue_facts (P : Ideal R8) [P.IsMaximal] (hP0 : P ≠ ⊥) :
    tk 1 - tk (Fin.ofNat 17 P.cardQuot) ∈ P ∧ (P.cardQuot : R8) ∈ P ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ P.cardQuot = q ^ f := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Field (R8 ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R8 ⧸ P) := Fintype.ofFinite _
  have hc : P.cardQuot = Fintype.card (R8 ⧸ P) := by
    rw [Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨h1, h2⟩ := map_tk_card (Ideal.Quotient.mk P)
  rw [← hc] at h1 h2
  refine ⟨?_, ?_, h2⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hc]
    exact FiniteField.cast_card_eq_zero _

/-! ### (7c) Two tables -/

/-- The cofactors of `t_1 − t_c` in 17, for `c ≠ ±1` (computed by
`experiments/path_x_log.py 17`; `t_c = t_(17−c)`). -/
def wt : Fin 17 → R8 :=
  ![⟨8, 21, 36, 35, 26, 30, 15, 33⟩, 0, ⟨3, -7, -12, -6, -3, -10, -5, -11⟩,
    ⟨16, 8, 4, 2, 1, 9, -4, -2⟩, ⟨4, 2, 1, -8, -4, -2, -1, 8⟩, ⟨11, 14, 7, 12, 6, 3, 10, 5⟩,
    ⟨-8, -4, -2, -1, -9, 4, 2, -16⟩, ⟨-3, -10, -5, -11, -14, -7, -12, -6⟩,
    ⟨5, 11, -3, 7, 12, 6, 3, 10⟩, ⟨5, 11, -3, 7, 12, 6, 3, 10⟩,
    ⟨-3, -10, -5, -11, -14, -7, -12, -6⟩, ⟨-8, -4, -2, -1, -9, 4, 2, -16⟩,
    ⟨11, 14, 7, 12, 6, 3, 10, 5⟩, ⟨4, 2, 1, -8, -4, -2, -1, 8⟩, ⟨16, 8, 4, 2, 1, 9, -4, -2⟩,
    ⟨3, -7, -12, -6, -3, -10, -5, -11⟩, 0]

/-- **For `c ≠ ±1` modulo 17 the number `t_1 − t_c` divides 17.** -/
theorem tk_sub_mul_wt : ∀ c : Fin 17, c ≠ 1 → c ≠ 16 → (tk 1 - tk c) * wt c = 17 := by
  decide +kernel

/-- A generator of a prime ideal above 2. -/
def π2 : R8 := ⟨-1, -1, 0, -1, -1, -1, 0, -1⟩
theorem Nm_π2 : Nm π2 = 16 := by decide +kernel

/-- A generator of a prime ideal above 13. -/
def π13 : R8 := ⟨0, -1, 0, -1, 1, 0, 0, -1⟩
theorem Nm_π13 : Nm π13 = -169 := by decide +kernel

/-- A generator of a prime ideal above 67. -/
def π67 : R8 := ⟨-1, -1, 0, 0, 0, -1, 0, -1⟩
theorem Nm_π67 : Nm π67 = -67 := by decide +kernel

/-- A generator of a prime ideal above 101. -/
def π101 : R8 := ⟨0, -1, 0, 0, 0, 0, 1, -1⟩
theorem Nm_π101 : Nm π101 = -101 := by decide +kernel

/-- A generator of a prime ideal above 103. -/
def π103 : R8 := ⟨-1, -1, -1, -1, 0, 0, 0, -1⟩
theorem Nm_π103 : Nm π103 = -103 := by decide +kernel

/-- A generator of a prime ideal above 137. -/
def π137 : R8 := ⟨-1, 0, 0, -1, 0, 0, 0, -1⟩
theorem Nm_π137 : Nm π137 = -137 := by decide +kernel

/-- A generator of a prime ideal above 239. -/
def π239 : R8 := ⟨-1, 0, 0, 0, 1, 0, 0, -1⟩
theorem Nm_π239 : Nm π239 = 239 := by decide +kernel

/-- A generator of a prime ideal above 271. -/
def π271 : R8 := ⟨0, -1, 0, -1, 0, 0, 1, -1⟩
theorem Nm_π271 : Nm π271 = -271 := by decide +kernel

/-- The finite check: a number `k ≤ 277` that is `±1` modulo 17 is one of nine numbers, or is 1,
or is the product of two coprime numbers greater than 1 (and then it is not a power of a
prime). -/
theorem small_check : ∀ k : Fin 278, (k.val % 17 = 1 ∨ k.val % 17 = 16) →
    (k.val = 16 ∨ k.val = 67 ∨ k.val = 101 ∨ k.val = 103 ∨ k.val = 137 ∨ k.val = 169 ∨
      k.val = 239 ∨ k.val = 256 ∨ k.val = 271) ∨ k.val = 1 ∨
    ∃ d : Fin 10, 1 < d.val ∧ 1 < k.val / d.val ∧ d.val * (k.val / d.val) = k.val ∧
      Nat.gcd d.val (k.val / d.val) = 1 := by
  decide +kernel

/-- A power of a prime is not the product of two coprime numbers greater than 1. -/
theorem not_coprime_split {q f d e : ℕ} (hq : q.Prime) (hd : 1 < d) (he : 1 < e)
    (h : d * e = q ^ f) (hg : Nat.gcd d e = 1) : False := by
  have key : ∀ x, 1 < x → x ∣ q ^ f → q ∣ x := by
    intro x hx hdvd
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (hpx.trans hdvd))
    rwa [hpq] at hpx
  have h1 := key d hd ⟨e, h.symm⟩
  have h2 := key e he ⟨d, by rw [← h, mul_comm]⟩
  have h3 := Nat.dvd_gcd h1 h2
  rw [hg] at h3
  exact hq.one_lt.ne' (Nat.dvd_one.1 h3)

/-! ### (7d) The maximal ideals with at most 277 residues are principal -/

theorem cardQuot_dvd_of_mem {P : Ideal R8} {x : R8} (hx : x ∈ P) :
    P.cardQuot ∣ (Nm x).natAbs := by
  rw [← cardQuot_span_singleton]
  exact Fermat.Lattice.cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem P).2 hx)

/-- An ideal with at least `|Nm x|` residues that contains `x ≠ 0` is generated by `x`. -/
theorem isPrincipal_of_mem {P : Ideal R8} {x : R8} (hx : x ∈ P) (h0 : Nm x ≠ 0)
    (hle : (Nm x).natAbs ≤ P.cardQuot) : P.IsPrincipal := by
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h, Nm_zero])
  have h := Fermat.Lattice.eq_of_le_of_cardQuot_le ((Ideal.span_singleton_le_iff_mem P).2 hx)
    (mt Ideal.span_singleton_eq_bot.1 hx0) (by rw [cardQuot_span_singleton]; exact hle)
  exact ⟨⟨x, h.symm⟩⟩

/-- A prime ideal that contains the norm of `π` contains a conjugate of `π`: the norm is the
product of the eight conjugates. -/
theorem exists_conj_mem {P : Ideal R8} (hP : P.IsPrime) {π : R8} (h : ((Nm π : ℤ) : R8) ∈ P) :
    ∃ ϖ ∈ P, Nm ϖ = Nm π := by
  rw [← prodConj_eq_Nm, prodConj] at h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  · exact ⟨π, h, rfl⟩
  all_goals exact ⟨_, h, by simp only [Nm_sh]⟩

/-- A maximal ideal with at least `n` residues that contains the whole number `n = |Nm π|` is
principal: it is generated by a conjugate of `π`. -/
theorem isPrincipal_of_natCast_mem {P : Ideal R8} (hP : P.IsMaximal) (π : R8) (n : ℕ)
    (hn : (Nm π).natAbs = n) (hpos : 0 < n) (hmem : (n : R8) ∈ P) (hle : n ≤ P.cardQuot) :
    P.IsPrincipal := by
  have h : ((Nm π : ℤ) : R8) ∈ P := by
    rcases Int.natAbs_eq (Nm π) with e | e
    · rw [e, hn, Int.cast_natCast]
      exact hmem
    · rw [e, hn, Int.cast_neg, Int.cast_natCast]
      exact P.neg_mem hmem
  obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h
  refine isPrincipal_of_mem hϖ ?_ (by rw [hN, hn]; exact hle)
  rw [hN]
  intro h0
  rw [h0, Int.natAbs_zero] at hn
  omega

/-- **Every maximal ideal with at most 277 residues is principal.** -/
theorem isPrincipal_of_cardQuot_le (P : Ideal R8) (hP : P.IsMaximal) (hk : P.cardQuot ≤ 277) :
    P.IsPrincipal := by
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨h1, hmem, q, f, hq, hf, hqf⟩ := residue_facts P hP0
  have hne1 : P.cardQuot ≠ 1 := fun h => hP.ne_top (Submodule.cardQuot_eq_one_iff.1 h)
  by_cases hc : Fin.ofNat 17 P.cardQuot = 1 ∨ Fin.ofNat 17 P.cardQuot = 16
  · -- the number of residues is `±1` modulo 17: one of nine numbers
    have hmod : P.cardQuot % 17 = 1 ∨ P.cardQuot % 17 = 16 := by
      rcases hc with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    rcases small_check ⟨P.cardQuot, by omega⟩ hmod with h | h | ⟨d, hd1, hd2, hd3, hd4⟩
    · have h256 : (256 : ℕ) = 16 ^ 2 := by norm_num
      rcases h with h | h | h | h | h | h | h | h | h <;> simp only at h <;> rw [h] at hmem
      · exact isPrincipal_of_natCast_mem hP π2 16 (by rw [Nm_π2]; rfl) (by norm_num) hmem
          (by omega)
      · exact isPrincipal_of_natCast_mem hP π67 67 (by rw [Nm_π67]; rfl) (by norm_num) hmem
          (by omega)
      · exact isPrincipal_of_natCast_mem hP π101 101 (by rw [Nm_π101]; rfl) (by norm_num) hmem
          (by omega)
      · exact isPrincipal_of_natCast_mem hP π103 103 (by rw [Nm_π103]; rfl) (by norm_num) hmem
          (by omega)
      · exact isPrincipal_of_natCast_mem hP π137 137 (by rw [Nm_π137]; rfl) (by norm_num) hmem
          (by omega)
      · exact isPrincipal_of_natCast_mem hP π13 169 (by rw [Nm_π13]; rfl) (by norm_num) hmem
          (by omega)
      · exact isPrincipal_of_natCast_mem hP π239 239 (by rw [Nm_π239]; rfl) (by norm_num) hmem
          (by omega)
      · rw [h256, Nat.cast_pow] at hmem
        exact isPrincipal_of_natCast_mem hP π2 16 (by rw [Nm_π2]; rfl) (by norm_num)
          (hP.isPrime.mem_of_pow_mem 2 hmem) (by omega)
      · exact isPrincipal_of_natCast_mem hP π271 271 (by rw [Nm_π271]; rfl) (by norm_num) hmem
          (by omega)
    · exact absurd h hne1
    · exact (not_coprime_split hq hd1 hd2 (hd3.trans hqf) hd4).elim
  · -- otherwise `t_1 − t_k` divides 17, so 17 is in the ideal, and so is a number of norm 17
    rw [not_or] at hc
    have h17 : ((Nm μ : ℤ) : R8) ∈ P := by
      have h2 := P.mul_mem_right (wt (Fin.ofNat 17 P.cardQuot)) h1
      rw [tk_sub_mul_wt _ hc.1 hc.2] at h2
      rw [Nm_μ, Int.cast_ofNat]
      exact h2
    obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h17
    rw [Nm_μ] at hN
    have hdvd := cardQuot_dvd_of_mem hϖ
    rw [hN] at hdvd
    have h17' : P.cardQuot = 17 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).1 hdvd with h | h
      · exact absurd h hne1
      · exact h
    exact isPrincipal_of_mem hϖ (by rw [hN]; norm_num) (by rw [hN, h17']; rfl)

/-! ### (8) Every ideal is principal -/

/-- **Every ideal of the numbers with eight components is principal.** -/
instance : IsPrincipalIdealRing R8 :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) b8 B8 B8_symm B8_pos Nm
    natAbs_det_leftMulMatrix means 277 bound isPrincipal_of_cardQuot_le

end Fermat.Seventeen.Eight

#print axioms Fermat.Seventeen.Eight.instIsPrincipalIdealRingR8
