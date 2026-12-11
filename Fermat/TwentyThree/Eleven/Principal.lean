import Fermat.Lattice.Principal
import Fermat.TwentyThree.Eleven.Basic
import Fermat.TwentyThree.Eleven.PrimeTab

/-!
# Every ideal of the numbers with eleven components is principal

The numbers of `Fermat/TwentyThree/Eleven/Basic.lean` are 11-tuples of whole numbers with an
explicit rule of multiplication (read with a 23rd root of unity `ζ`: the combinations of the
`t_k = ζ^k + ζ^(−k)`). This file proves

    instance : IsPrincipalIdealRing R11

that is: every ideal of these numbers consists of the multiples of one number.

**This is classical.** In the usual language: the class number of the real subfield of the field
of 23rd roots of unity is one. (The field of 23rd roots of unity itself has class number 3; that
is where unique factorisation first fails for the full system. Recalled, not used here.) The
usual proof takes Minkowski's bound and looks at the primes below it. Here Minkowski's bound is
replaced by Hermite's inequality (`Fermat/Lattice/Principal.lean`,
`isPrincipalIdealRing_of_short'`), which is proved by a descent on whole numbers; the price is a
larger bound, 32,869 (Minkowski's bound for these numbers is `11!/11¹¹·√(23¹⁰)`, about 900.5: a
computation outside Lean, not used here), and so 318 numbers of residues to look at besides 23:
314 primes and `2048 = 2¹¹`, `2209 = 47²`, `18769 = 137²`, `19321 = 139²`.

It is the companion, for the exponent 23, of `Fermat/Nineteen/Nine/Principal.lean` (nine
components, exponent 19), and follows it section by section with the same names. The one
difference is the list of the numbers of residues: twenty-one definitions and a case split
there, a table checked by the kernel here (`Fermat/TwentyThree/Eleven/PrimeTab.lean`, generated
by `tools/gen_eleven_primes.py`, which also made the search; a search is not a proof, the
kernel's check of each norm is).

Only whole numbers are used: no real numbers, no analysis, no number fields, no `Ideal.absNorm`,
no `Algebra.norm`; `tools/Audit.lean` checks this on the compiled proof. (Finite fields do
appear: the residue field of a maximal ideal, see below.)

## The hypotheses of the general theorem

1. `b11`: the basis `e0, …, e10` over the whole numbers.
2. `B11`: the bilinear form with `B11 x x = T x`, the trace form.
3. `det_gram`: its Gram determinant is `23¹⁰` (21 on the diagonal and −2 elsewhere; subtract the
   first row from the others, add the other columns to the first).
4. `natAbs_det_leftMulMatrix`: the determinant of the multiplication by `x` is `± Nm x`. The
   determinant `f` is multiplicative, `f(m) = m¹¹` for a whole number `m`, and `f(sh x) = f(x)`
   because the multiplications by `x` and by `sh x` are conjugate by the shift; so
   `f(x)¹¹ = f(product of the eleven conjugates) = f(Nm x) = (Nm x)¹¹`. (The degree is odd, so
   this even gives `f(x) = Nm x`; only the absolute value is needed.)
5. `means`: `11¹¹·Nm² ≤ T¹¹`, the inequality of the means (`amgm`).
6. `bound`: `k²·11¹¹·3⁵⁵ ≤ 4⁵⁵·23¹⁰` forces `k ≤ 32869`.
7. `isPrincipal_of_cardQuot_le`: a maximal ideal with at most 32,869 residues is principal.

## The maximal ideals with at most 32,869 residues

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
* `tk_sub_mul_wt`: if `c` is not `±1` modulo 23, then `t_1 − t_c` divides 23 (a table of
  twenty-one cofactors). So either `k ≡ ±1` modulo 23, or 23 is in `P`.
* If 23 is in `P`: 23 is the norm of `μ`, the norm is the product of the eleven conjugates
  (`prodConj_eq_Nm`) and `P` is prime, so a conjugate `ϖ` of `μ` is in `P`
  (`exists_conj_mem`). The multiples of `ϖ` have `|Nm ϖ| = 23` residues
  (`cardQuot_span_singleton`), so `k` divides 23, `k = 23`, and `P` is the set of multiples of
  `ϖ` (`isPrincipal_of_mem`: an ideal inside another with at most as many residues is equal to
  it).
* If `k ≡ ±1` modulo 23 and `k ≤ 32869`: a finite check (`small_check`, from `small_ok` of the
  table) says that `k` is 1, or one of the 318 numbers of the list `keys`, or a product of two
  coprime numbers greater than 1, which is not a power of a prime (`not_coprime_split`). For
  each of the 318 numbers the table `primeTab` holds a number `π` with `|Nm π| = k`
  (`exists_natAbs_Nm_eq`): the whole number 2 itself for `k = 2048` (2 stays prime here), and
  for the others a number with components between −2 and 2 found by the search of
  `tools/gen_eleven_primes.py`. The kernel computes the 318 norms (`primeTab1_ok`, …) with the
  plain function `nmf` of `Core.lean`, which is the norm (`Nm_eq_nmf`). Since `k` is in `P`, so
  is `Nm π`, so is a conjugate of `π`, and `P` is the set of its multiples as before
  (`isPrincipal_of_natCast_mem`).

The prime `q` is never determined from `k`, and no factorisation `q = unit · product of
conjugates of π` is needed: `Nm π` is a multiple of `q` in the whole numbers, and that is all
that is used. Because the degree is odd, the norms come with both signs (`Nm (−x) = −Nm x`);
only their absolute values are used.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.TwentyThree.Eleven

open Module Matrix

/-! ### (1) The basis -/

theorem zsmul_x0 (m : ℤ) (x : R11) : (m • x).x0 = m * x.x0 := by
  rw [zsmul_eq_mul, intCast_mul_x0]
theorem zsmul_x1 (m : ℤ) (x : R11) : (m • x).x1 = m * x.x1 := by
  rw [zsmul_eq_mul, intCast_mul_x1]
theorem zsmul_x2 (m : ℤ) (x : R11) : (m • x).x2 = m * x.x2 := by
  rw [zsmul_eq_mul, intCast_mul_x2]
theorem zsmul_x3 (m : ℤ) (x : R11) : (m • x).x3 = m * x.x3 := by
  rw [zsmul_eq_mul, intCast_mul_x3]
theorem zsmul_x4 (m : ℤ) (x : R11) : (m • x).x4 = m * x.x4 := by
  rw [zsmul_eq_mul, intCast_mul_x4]
theorem zsmul_x5 (m : ℤ) (x : R11) : (m • x).x5 = m * x.x5 := by
  rw [zsmul_eq_mul, intCast_mul_x5]
theorem zsmul_x6 (m : ℤ) (x : R11) : (m • x).x6 = m * x.x6 := by
  rw [zsmul_eq_mul, intCast_mul_x6]
theorem zsmul_x7 (m : ℤ) (x : R11) : (m • x).x7 = m * x.x7 := by
  rw [zsmul_eq_mul, intCast_mul_x7]
theorem zsmul_x8 (m : ℤ) (x : R11) : (m • x).x8 = m * x.x8 := by
  rw [zsmul_eq_mul, intCast_mul_x8]
theorem zsmul_x9 (m : ℤ) (x : R11) : (m • x).x9 = m * x.x9 := by
  rw [zsmul_eq_mul, intCast_mul_x9]
theorem zsmul_x10 (m : ℤ) (x : R11) : (m • x).x10 = m * x.x10 := by
  rw [zsmul_eq_mul, intCast_mul_x10]

/-- The eleven components of a number, as a `ℤ`-linear bijection. -/
def coordEquiv : R11 ≃ₗ[ℤ] (Fin 11 → ℤ) where
  toFun x := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10⟩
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
    · exact zsmul_x8 m x
    · exact zsmul_x9 m x
    · exact zsmul_x10 m x
  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e10` of the numbers over the whole numbers. -/
noncomputable def b11 : Basis (Fin 11) ℤ R11 := Basis.ofEquivFun coordEquiv

/-- The eleven basis numbers, as a list. -/
def bvec : Fin 11 → R11 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

theorem b11_repr (x : R11) :
    (b11.repr x : Fin 11 → ℤ) =
      ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10] := rfl

theorem b11_apply (i : Fin 11) : b11 i = bvec i := by
  rw [b11, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ R11 := Module.Free.of_basis b11
instance : Module.Finite ℤ R11 := Module.Finite.of_basis b11

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def B11f (x y : R11) : ℤ :=
  23 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7 + x.x8 * y.x8 + x.x9 * y.x9 + x.x10 * y.x10) -
  2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8 + x.x9 + x.x10) *
    (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5 + y.x6 + y.x7 + y.x8 + y.x9 + y.x10)

theorem B11f_add_left (x y z : R11) : B11f (x + y) z = B11f x z + B11f y z := by
  simp only [B11f, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, add_x9,
    add_x10]
  ring

theorem B11f_smul_left (m : ℤ) (x y : R11) : B11f (m • x) y = m • B11f x y := by
  simp only [B11f, zsmul_x0, zsmul_x1, zsmul_x2, zsmul_x3, zsmul_x4, zsmul_x5, zsmul_x6, zsmul_x7,
    zsmul_x8, zsmul_x9, zsmul_x10, smul_eq_mul]
  ring

theorem B11f_comm (x y : R11) : B11f x y = B11f y x := by
  simp only [B11f]
  ring

/-- The trace form as a bilinear form: `B11 x y` is the sum of the eleven conjugates of
`x·y`. -/
def B11 : LinearMap.BilinForm ℤ R11 :=
  LinearMap.mk₂ ℤ B11f B11f_add_left B11f_smul_left
    (fun x y z => by rw [B11f_comm, B11f_add_left, B11f_comm y, B11f_comm z])
    (fun m x y => by rw [B11f_comm, B11f_smul_left, B11f_comm y])

theorem B11_apply (x y : R11) : B11 x y = B11f x y := rfl

theorem B11_symm (x y : R11) : B11 x y = B11 y x := B11f_comm x y

theorem B11_self (x : R11) : B11 x x = T x := by
  rw [T_eq]; simp only [B11_apply, B11f]; ring

theorem B11_pos (x : R11) (hx : x ≠ 0) : 0 < B11 x x := by
  rw [B11_self]; exact T_pos hx

/-! ### (3) The Gram determinant -/

/-- The entries of the Gram matrix of the form in the basis: 21 on the diagonal, −2 elsewhere. -/
def gramf (i j : Fin 11) : ℤ := if i = j then 21 else -2

/-- The Gram matrix of the form in the basis. -/
def gram : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of gramf

theorem B11f_bvec : ∀ i j : Fin 11, B11f (bvec i) (bvec j) = gramf i j := by decide

theorem gram_eq : (Matrix.of fun i j => B11 (b11 i) (b11 j)) = gram := by
  ext i j
  rw [Matrix.of_apply, b11_apply, b11_apply, B11_apply, B11f_bvec, gram, Matrix.of_apply]

/-- Subtract the first row from the others. -/
def elimL : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

/-- Add the other columns to the first. -/
def elimR : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0

/-- The result: upper triangular with diagonal `(1, 23, …, 23)`. -/
def gramU : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else 23) else if i = 0 then -2 else 0

theorem elim_gram : elimL * gram * elimR = gramU := by decide +kernel

theorem det_elimL : elimL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimL (by decide +kernel)]
  decide

theorem det_elimR : elimR.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimR (by decide +kernel)]
  decide

theorem det_gramU : gramU.det = 23 ^ 10 := by
  rw [Matrix.det_of_isUpperTriangular (by decide +kernel)]
  decide

theorem det_gram : (Matrix.of fun i j => B11 (b11 i) (b11 j)).det = 23 ^ 10 := by
  rw [gram_eq]
  have h := congrArg Matrix.det elim_gram
  rw [Matrix.det_mul, Matrix.det_mul, det_elimL, det_elimR, det_gramU, one_mul, mul_one] at h
  exact h

/-! ### (4) The norm is the determinant of the multiplication, up to sign -/

/-- The determinant of the multiplication by `x`, in the basis. -/
noncomputable def detMul (x : R11) : ℤ := (Algebra.leftMulMatrix b11 x).det

theorem detMul_mul (x y : R11) : detMul (x * y) = detMul x * detMul y := by
  rw [detMul, map_mul, Matrix.det_mul, detMul, detMul]

theorem detMul_intCast (m : ℤ) : detMul (m : R11) = m ^ 11 := by
  rw [detMul, ← eq_intCast (algebraMap ℤ R11) m, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.det_diagonal]
  simp

/-- The conjugation as a `ℤ`-linear bijection. -/
def shL : R11 ≃ₗ[ℤ] R11 where
  toFun := sh
  invFun x := sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (x))))))))))
  map_add' := map_add sh
  map_smul' m x := map_zsmul sh m x
  left_inv x := sh_eleven x
  right_inv x := sh_eleven x

/-- The multiplications by `x` and by its conjugate are conjugate linear maps. -/
theorem detMul_sh (x : R11) : detMul (sh x) = detMul x := by
  rw [detMul, detMul, Fermat.Lattice.det_leftMulMatrix, Fermat.Lattice.det_leftMulMatrix,
    ← LinearMap.det_conj (Algebra.lmul ℤ R11 x) shL]
  congr 1
  refine LinearMap.ext fun y => ?_
  have e : sh (shL.symm y) = y := shL.apply_symm_apply y
  change sh x * y = sh (x * shL.symm y)
  rw [map_mul, e]

theorem detMul_pow_eleven (x : R11) : detMul x ^ 11 = Nm x ^ 11 := by
  rw [← detMul_intCast (Nm x), ← prodConj_eq_Nm, prodConj]
  simp only [detMul_mul, detMul_sh]
  ring

/-- **The norm is, up to sign, the determinant of the multiplication.** (The degree is odd, so
the two are even equal; the absolute value is what the general theorem asks for.) -/
theorem natAbs_det_leftMulMatrix (x : R11) :
    (Algebra.leftMulMatrix b11 x).det.natAbs = (Nm x).natAbs := by
  have h := congrArg Int.natAbs (detMul_pow_eleven x)
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact Nat.pow_left_injective (by norm_num) h

/-- The number of residues modulo a number is the absolute value of its norm. -/
theorem cardQuot_span_singleton (x : R11) : (Ideal.span {x}).cardQuot = (Nm x).natAbs := by
  rw [Fermat.Lattice.cardQuot_span_singleton_eq_natAbs_det b11, natAbs_det_leftMulMatrix]

/-! ### (5), (6) The inequality of the means and the bound -/

theorem means (x : R11) : Nm x ^ 2 * ((11 : ℕ) : ℤ) ^ 11 ≤ B11 x x ^ 11 := by
  rw [B11_self]
  have h := amgm x
  push_cast
  linarith

theorem bound (k : ℕ)
    (h : (k : ℤ) ^ 2 * ((11 : ℕ) : ℤ) ^ 11 * 3 ^ (11 * (11 - 1) / 2) ≤
      4 ^ (11 * (11 - 1) / 2) * (Matrix.of fun i j => B11 (b11 i) (b11 j)).det) :
    k ≤ 32869 := by
  rw [det_gram] at h
  by_contra hk
  have h1 : (32870 : ℤ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have h2 : (32870 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  norm_num at h h2
  linarith

/-! ### (7a) Powers of `t_a` -/

section Frobenius

open Fin.CommRing

/-- The index `(m − 2j)·a` modulo 23. -/
def idx (m j : ℕ) (a : Fin 23) : Fin 23 := ((m : Fin 23) - 2 * (j : Fin 23)) * a

theorem idx_zero_right (m : ℕ) (a : Fin 23) : idx m 0 a = (m : Fin 23) * a := by
  simp only [idx, Nat.cast_zero, mul_zero, sub_zero]

theorem idx_self (m : ℕ) (a : Fin 23) : idx m m a = -((m : Fin 23) * a) := by
  simp only [idx]; ring

theorem idx_succ_left (m j : ℕ) (a : Fin 23) : idx (m + 1) j a = a + idx m j a := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem idx_succ_succ (m j : ℕ) (a : Fin 23) : idx (m + 1) (j + 1) a = -(a - idx m j a) := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem tk_zero : tk 0 = 2 := by decide

/-- **The powers of `t_a`**: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`. In the usual language
`t_a = ζ^a + ζ^(−a)` and this is the binomial theorem, the terms `j` and `m − j` taken together;
here it is an induction on `m` from the table of multiplication `t_i t_j = t_(i+j) + t_(i−j)`
and Pascal's rule. -/
theorem two_mul_tk_pow (a : Fin 23) (m : ℕ) :
    2 * tk a ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R11) * tk (idx m j a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      idx_zero_right, Nat.cast_zero, zero_mul, tk_zero]
  | succ m ih =>
    have hL : 2 * tk a ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : R11) * tk (idx (m + 1) j a) +
          (m.choose j : R11) * tk (idx (m + 1) (j + 1) a)) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (tk _) (tk a), tk_mul, idx_succ_left, idx_succ_succ, tk_neg, mul_add]
    have h1 := Finset.sum_range_succ' (fun j => (m.choose j : R11) * tk (idx (m + 1) j a)) (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    have h2 := Finset.sum_range_succ'
      (fun j => ((m + 1).choose j : R11) * tk (idx (m + 1) j a)) (m + 1)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h2
    rw [hL, Finset.sum_add_distrib, h1, h2]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- For a prime `q`, twice `t_a^q − t_(qa)` is a multiple of `q`: in the sum for `2·t_a^q` the
terms `0 < j < q` have a binomial coefficient divisible by `q`, and the terms `j = 0` and
`j = q` are `t_(qa)` and `t_(−qa) = t_(qa)`. -/
theorem prime_dvd_tk_pow {q : ℕ} (hq : q.Prime) (a : Fin 23) :
    (q : R11) ∣ 2 * tk a ^ q - 2 * tk ((q : Fin 23) * a) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have h : 2 * tk a ^ (r + 1) - 2 * tk (((r + 1 : ℕ) : Fin 23) * a) =
      ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : R11) * tk (idx (r + 1) (j + 1) a) := by
    rw [two_mul_tk_pow, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.choose_self, idx_zero_right, idx_self, tk_neg, Nat.cast_one, one_mul]
    ring
  rw [h]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  exact Nat.cast_dvd_cast
    (hq.dvd_choose_self (Nat.succ_ne_zero j) (by have := Finset.mem_range.1 hj; omega))

/-! ### (7b) In a residue field -/

section Residue

variable {F : Type*} [Field F] [Fintype F] (φ : R11 →+* F)

/-- **In a residue field of characteristic `q`, raising to the power `q` multiplies the index
of `t_a` by `q`.** -/
theorem map_tk_pow_char (q : ℕ) [CharP F q] (a : Fin 23) :
    φ (tk a) ^ q = φ (tk ((q : Fin 23) * a)) := by
  -- stated explicitly: instance search otherwise finds `Nontrivial F` through local rings and
  -- Dedekind domains, which `tools/Audit.lean` rates as foreign
  have hnt : Nontrivial F := DivisionRing.toNontrivial
  have hq : q.Prime := CharP.char_is_prime F q
  by_cases h2 : q = 2
  · subst h2
    have e : tk a ^ 2 = tk (((2 : ℕ) : Fin 23) * a) + ((2 : ℕ) : R11) := by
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

theorem map_tk_pow_char_pow (q : ℕ) [CharP F q] (j : ℕ) : ∀ a : Fin 23,
    φ (tk a) ^ (q ^ j) = φ (tk ((q : Fin 23) ^ j * a)) := by
  induction j with
  | zero =>
    intro a
    rw [pow_zero, pow_one, pow_zero, one_mul]
  | succ j ih =>
    intro a
    have e : (q : Fin 23) ^ (j + 1) * a = (q : Fin 23) * ((q : Fin 23) ^ j * a) := by ring
    rw [e, pow_succ, pow_mul, ih, map_tk_pow_char]

/-- In a residue field with `k` elements, `t_1` and `t_k` have the same image (every element
is its own `k`-th power, and `k` is a power of the characteristic), and `k` is a power of a
prime. -/
theorem map_tk_card :
    φ (tk 1) = φ (tk (Fin.ofNat 23 (Fintype.card F))) ∧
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
theorem residue_facts (P : Ideal R11) [P.IsMaximal] (hP0 : P ≠ ⊥) :
    tk 1 - tk (Fin.ofNat 23 P.cardQuot) ∈ P ∧ (P.cardQuot : R11) ∈ P ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ P.cardQuot = q ^ f := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Field (R11 ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R11 ⧸ P) := Fintype.ofFinite _
  have hc : P.cardQuot = Fintype.card (R11 ⧸ P) := by
    rw [Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨h1, h2⟩ := map_tk_card (Ideal.Quotient.mk P)
  rw [← hc] at h1 h2
  refine ⟨?_, ?_, h2⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hc]
    exact FiniteField.cast_card_eq_zero _

/-! ### (7c) Two tables -/

/-- The cofactors of `t_1 − t_c` in 23, for `c ≠ ±1` (computed with the class `Real` of
`experiments/path_x_real.py`; `t_c = t_(23−c)`). -/
def wt : Fin 23 → R11 :=
  ![⟨11, 45, 21, 65, 38, 30, 60, 51, 56, 66, 63⟩, 0,
    ⟨4, -15, -7, -14, -5, -10, -20, -17, -11, -22, -21⟩, ⟨36, 26, 6, 12, 1, 25, 4, 8, 16, 9, 18⟩,
    ⟨-13, -3, -6, -12, -24, -2, -4, -8, -16, -9, -18⟩, ⟨12, 1, 2, 4, 8, 16, 9, -5, 13, 3, 6⟩,
    ⟨24, 2, 4, 8, 16, 9, 18, 13, 3, 6, 12⟩, ⟨6, 12, 1, 2, 4, 8, -7, 9, -5, 13, 3⟩,
    ⟨-25, -4, -8, -16, -9, -18, -36, -26, -6, -12, -1⟩,
    ⟨-1, -2, -4, -8, -16, -9, 5, -13, -3, -6, -12⟩, ⟨5, -13, -3, -6, -12, -1, -2, -4, -8, 7, -9⟩,
    ⟨7, 14, 5, 10, 20, 17, 11, 22, 21, -4, 15⟩, ⟨7, 14, 5, 10, 20, 17, 11, 22, 21, -4, 15⟩,
    ⟨5, -13, -3, -6, -12, -1, -2, -4, -8, 7, -9⟩, ⟨-1, -2, -4, -8, -16, -9, 5, -13, -3, -6, -12⟩,
    ⟨-25, -4, -8, -16, -9, -18, -36, -26, -6, -12, -1⟩, ⟨6, 12, 1, 2, 4, 8, -7, 9, -5, 13, 3⟩,
    ⟨24, 2, 4, 8, 16, 9, 18, 13, 3, 6, 12⟩, ⟨12, 1, 2, 4, 8, 16, 9, -5, 13, 3, 6⟩,
    ⟨-13, -3, -6, -12, -24, -2, -4, -8, -16, -9, -18⟩, ⟨36, 26, 6, 12, 1, 25, 4, 8, 16, 9, 18⟩,
    ⟨4, -15, -7, -14, -5, -10, -20, -17, -11, -22, -21⟩, 0]

/-- **For `c ≠ ±1` modulo 23 the number `t_1 − t_c` divides 23.** -/
theorem tk_sub_mul_wt : ∀ c : Fin 23, c ≠ 1 → c ≠ 22 → (tk 1 - tk c) * wt c = 23 := by
  decide +kernel

/-! The second table is `primeTab` of `PrimeTab.lean`: 318 pairs `(k, x)`, with the kernel's
check that `|nmf x| = k` for each of them. What follows reads the checks of that file, which
are statements about lists and truth values, as statements about numbers. -/

/-- An entry `(k, x)` of a checked list is a number `x` with `|Nm x| = k`. -/
theorem natAbs_Nm_of_tabOK : ∀ {l : List (ℕ × R11)}, tabOK l = true → ∀ {k : ℕ} {x : R11},
    (k, x) ∈ l → (Nm x).natAbs = k
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k', x') :: l, hl, k, x, h => by
    have hl' : ((nmf x').natAbs == k' && tabOK l) = true := hl
    rw [Bool.and_eq_true, beq_iff_eq] at hl'
    rcases List.mem_cons.1 h with h | h
    · rw [Prod.mk.injEq] at h
      rw [h.1, h.2, Nm_eq_nmf]
      exact hl'.1
    · exact natAbs_Nm_of_tabOK hl'.2 h

/-- Every entry `(k, x)` of the table is a number `x` with `|Nm x| = k`. -/
theorem natAbs_Nm_of_mem_primeTab {k : ℕ} {x : R11} (h : (k, x) ∈ primeTab) :
    (Nm x).natAbs = k := by
  simp only [primeTab, List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact natAbs_Nm_of_tabOK primeTab1_ok h
  · exact natAbs_Nm_of_tabOK primeTab2_ok h
  · exact natAbs_Nm_of_tabOK primeTab3_ok h
  · exact natAbs_Nm_of_tabOK primeTab4_ok h
  · exact natAbs_Nm_of_tabOK primeTab5_ok h
  · exact natAbs_Nm_of_tabOK primeTab6_ok h
  · exact natAbs_Nm_of_tabOK primeTab7_ok h
  · exact natAbs_Nm_of_tabOK primeTab8_ok h

/-- For each of the 318 numbers of the list `keys` there is a number of that norm, up to
sign. -/
theorem exists_natAbs_Nm_eq {k : ℕ} (h : k ∈ keys) : ∃ x : R11, (Nm x).natAbs = k := by
  rw [← primeTab_keys] at h
  obtain ⟨⟨k', x⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨x, natAbs_Nm_of_mem_primeTab hm⟩

/-- What the check `splitB` says. -/
theorem split_of_splitB {m : ℕ} (h : splitB m = true) :
    ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d * e = m ∧ Nat.gcd d e = 1 := by
  rw [splitB, List.any_eq_true] at h
  obtain ⟨d, -, hd⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  exact ⟨d, m / d, hd.1.1.1, hd.1.1.2, hd.1.2, hd.2⟩

/-- What the check `okB` says: `m` is 1, or one of the 318 numbers, or the product of two
coprime numbers greater than 1. -/
theorem of_okB {m : ℕ} (h : okB m = true) :
    m = 1 ∨ m ∈ keys ∨ ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d * e = m ∧ Nat.gcd d e = 1 := by
  rw [okB, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (split_of_splitB h))

/-- The finite check: a number `k ≤ 32869` that is `±1` modulo 23 is 1, or one of the 318
numbers of the table, or the product of two coprime numbers greater than 1 (and then it is not
a power of a prime). -/
theorem small_check (k : ℕ) (hk : k ≤ 32869) (hmod : k % 23 = 1 ∨ k % 23 = 22) :
    k = 1 ∨ k ∈ keys ∨ ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d * e = k ∧ Nat.gcd d e = 1 := by
  have h := small_ok ⟨k / 23, by omega⟩
  rcases hmod with hm | hm
  · have e : 23 * (k / 23) + 1 = k := by omega
    have h1 := h.1
    rw [e] at h1
    exact of_okB h1
  · have e : 23 * (k / 23) + 22 = k := by omega
    have h2 := h.2
    rw [e] at h2
    exact of_okB h2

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

/-! ### (7d) The maximal ideals with at most 32,869 residues are principal -/

theorem cardQuot_dvd_of_mem {P : Ideal R11} {x : R11} (hx : x ∈ P) :
    P.cardQuot ∣ (Nm x).natAbs := by
  rw [← cardQuot_span_singleton]
  exact Fermat.Lattice.cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem P).2 hx)

/-- An ideal with at least `|Nm x|` residues that contains `x ≠ 0` is generated by `x`. -/
theorem isPrincipal_of_mem {P : Ideal R11} {x : R11} (hx : x ∈ P) (h0 : Nm x ≠ 0)
    (hle : (Nm x).natAbs ≤ P.cardQuot) : P.IsPrincipal := by
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h, Nm_zero])
  have h := Fermat.Lattice.eq_of_le_of_cardQuot_le ((Ideal.span_singleton_le_iff_mem P).2 hx)
    (mt Ideal.span_singleton_eq_bot.1 hx0) (by rw [cardQuot_span_singleton]; exact hle)
  exact ⟨⟨x, h.symm⟩⟩

/-- A prime ideal that contains the norm of `π` contains a conjugate of `π`: the norm is the
product of the eleven conjugates. -/
theorem exists_conj_mem {P : Ideal R11} (hP : P.IsPrime) {π : R11} (h : ((Nm π : ℤ) : R11) ∈ P) :
    ∃ ϖ ∈ P, Nm ϖ = Nm π := by
  rw [← prodConj_eq_Nm, prodConj] at h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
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
theorem isPrincipal_of_natCast_mem {P : Ideal R11} (hP : P.IsMaximal) (π : R11) (n : ℕ)
    (hn : (Nm π).natAbs = n) (hpos : 0 < n) (hmem : (n : R11) ∈ P) (hle : n ≤ P.cardQuot) :
    P.IsPrincipal := by
  have h : ((Nm π : ℤ) : R11) ∈ P := by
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

/-- **Every maximal ideal with at most 32,869 residues is principal.** -/
theorem isPrincipal_of_cardQuot_le (P : Ideal R11) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ 32869) : P.IsPrincipal := by
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨h1, hmem, q, f, hq, hf, hqf⟩ := residue_facts P hP0
  have hne1 : P.cardQuot ≠ 1 := fun h => hP.ne_top (Submodule.cardQuot_eq_one_iff.1 h)
  by_cases hc : Fin.ofNat 23 P.cardQuot = 1 ∨ Fin.ofNat 23 P.cardQuot = 22
  · -- the number of residues is `±1` modulo 23: one of the 318 numbers of the table
    have hmod : P.cardQuot % 23 = 1 ∨ P.cardQuot % 23 = 22 := by
      rcases hc with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    rcases small_check P.cardQuot hk hmod with h | h | ⟨d, e, hd1, hd2, hd3, hd4⟩
    · exact absurd h hne1
    · obtain ⟨π, hπ⟩ := exists_natAbs_Nm_eq h
      have hpos : 0 < P.cardQuot := by
        rw [hqf]
        exact pow_pos hq.pos f
      exact isPrincipal_of_natCast_mem hP π P.cardQuot hπ hpos hmem le_rfl
    · exact (not_coprime_split hq hd1 hd2 (hd3.trans hqf) hd4).elim
  · -- otherwise `t_1 − t_k` divides 23, so 23 is in the ideal, and so is a number of norm 23
    rw [not_or] at hc
    have h23 : ((Nm μ : ℤ) : R11) ∈ P := by
      have h2 := P.mul_mem_right (wt (Fin.ofNat 23 P.cardQuot)) h1
      rw [tk_sub_mul_wt _ hc.1 hc.2] at h2
      rw [Nm_μ, Int.cast_ofNat]
      exact h2
    obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h23
    rw [Nm_μ] at hN
    have hdvd := cardQuot_dvd_of_mem hϖ
    rw [hN] at hdvd
    have h23' : P.cardQuot = 23 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).1 hdvd with h | h
      · exact absurd h hne1
      · exact h
    exact isPrincipal_of_mem hϖ (by rw [hN]; norm_num) (by rw [hN, h23']; rfl)

/-! ### (8) Every ideal is principal -/

/-- **Every ideal of the numbers with eleven components is principal.** -/
instance : IsPrincipalIdealRing R11 :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) b11 B11 B11_symm B11_pos Nm
    natAbs_det_leftMulMatrix means 32869 bound isPrincipal_of_cardQuot_le

end Fermat.TwentyThree.Eleven

#print axioms Fermat.TwentyThree.Eleven.instIsPrincipalIdealRingR11
