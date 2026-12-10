import Fermat.Lattice.Principal
import Fermat.Thirteen.Six.Basic

/-!
# Every ideal of the numbers with six components is principal

The numbers of `Fermat/Thirteen/Six/Basic.lean` are sextuples of whole numbers with an explicit
rule of multiplication (read with a 13th root of unity `ζ`: the combinations of the
`t_k = ζ^k + ζ^(−k)`). This file proves

    instance : IsPrincipalIdealRing R6

that is: every ideal of these numbers consists of the multiples of one number.

**This is classical.** In the usual language: the class number of the real subfield of the field
of 13th roots of unity is one. The usual proof takes Minkowski's bound and looks at the primes
below it. Here Minkowski's bound is replaced by Hermite's inequality
(`Fermat/Lattice/Principal.lean`, `isPrincipalIdealRing_of_short'`), which is proved by a descent
on whole numbers. The bound that comes out is 24, and **no prime other than 13 has to be looked
at**: there is no list of primes and no table of numbers of small norm.

The project has a second, independent proof of the same statement, by division with remainder
(`Fermat/Thirteen/Six/Euclid.lean`). That proof needs a certificate of several thousand cells
(`Cells*.lean`); this one needs no certificate. It is the file
`Fermat/Seventeen/Eight/Principal.lean` with 8 → 6 and 17 → 13, without its list of primes.

Only whole numbers are used: no real numbers, no analysis, no number fields, no `Ideal.absNorm`,
no `Algebra.norm`; `tools/Audit.lean` checks this on the compiled proof. (Finite fields do
appear: the residue field of a maximal ideal, see below.)

## The hypotheses of the general theorem

1. `b6`: the basis `e0, …, e5` over the whole numbers.
2. `B6`: the bilinear form with `B6 x x = T x`, the trace form.
3. `det_gram`: its Gram determinant is `13⁵` (11 on the diagonal and −2 elsewhere; subtract the
   first row from the others, add the other columns to the first).
4. `natAbs_det_leftMulMatrix`: the determinant of the multiplication by `x` is `± Nm x`. The
   determinant `f` is multiplicative, `f(m) = m⁶` for a whole number `m`, and `f(sh x) = f(x)`
   because the multiplications by `x` and by `sh x` are conjugate by the shift; so
   `f(x)⁶ = f(product of the six conjugates) = f(Nm x) = (Nm x)⁶`.
5. `means`: `6⁶·Nm² ≤ T⁶`, the inequality of the means (`amgm`).
6. `bound`: `k²·6⁶·3¹⁵ ≤ 4¹⁵·13⁵` forces `k ≤ 24` (`25²·6⁶·3¹⁵` is larger).
7. `isPrincipal_of_cardQuot_le`: a maximal ideal with at most 24 residues is principal.

## The maximal ideals with at most 24 residues

Let `P ≠ 0` be maximal with `k` residues. The residues form a field `F` with `k` elements, so
`k` is a power of a prime `q` (the characteristic of `F`), and every element of `F` is its own
`k`-th power.

* `two_mul_tk_pow`: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`, by induction on `m` from the table of
  multiplication `t_i t_j = t_(i+j) + t_(i−j)` and Pascal's rule (with `ζ` this would be the
  binomial theorem for `(ζ^a + ζ^(−a))^m`).
* `prime_dvd_tk_pow`: for a prime `q` the inner coefficients are multiples of `q`, so
  `2·t_a^q − 2·t_(qa)` is a multiple of `q`.
* `map_tk_pow_char`, `map_tk_pow_char_pow`: hence in `F` the `q`-th power of `t_a` is `t_(qa)`
  (for `q = 2` directly from `t_a² = t_(2a) + 2`), and the `q^j`-th power is `t_(q^j·a)`.
* `map_tk_card`, `residue_facts`: so `t_1` and `t_k` have the same residue: `t_1 − t_k ∈ P`.
* `small_check`, `not_coprime_split`: the numbers `k ≤ 24` that are `±1` modulo 13 are 1,
  `12 = 3·4` and `14 = 2·7`. The last two are products of two coprime numbers greater than 1,
  so they are not powers of a prime, and `k = 1` would make `P` the whole ring. So `k` is not
  `±1` modulo 13.
* `tk_sub_mul_wt`: if `c` is not `±1` modulo 13, then `t_1 − t_c` divides 13 (a table of eleven
  cofactors). So 13 is in `P`.
* 13 is the norm of `ϖ13 = 2 − t_1`, the norm is the product of the six conjugates
  (`prodConj_eq_Nm`) and `P` is prime, so a conjugate `ϖ` of `ϖ13` is in `P`
  (`exists_conj_mem`). The multiples of `ϖ` have `|Nm ϖ| = 13` residues
  (`cardQuot_span_singleton`), so `k` divides 13, `k = 13`, and `P` is the set of multiples of
  `ϖ` (`isPrincipal_of_mem`: an ideal inside another with at most as many residues is equal to
  it).
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Thirteen.Six

open Module Matrix

/-! ### (1) The basis -/

theorem zsmul_x0 (m : ℤ) (x : R6) : (m • x).x0 = m * x.x0 := by rw [zsmul_eq_mul, intCast_mul_x0]
theorem zsmul_x1 (m : ℤ) (x : R6) : (m • x).x1 = m * x.x1 := by rw [zsmul_eq_mul, intCast_mul_x1]
theorem zsmul_x2 (m : ℤ) (x : R6) : (m • x).x2 = m * x.x2 := by rw [zsmul_eq_mul, intCast_mul_x2]
theorem zsmul_x3 (m : ℤ) (x : R6) : (m • x).x3 = m * x.x3 := by rw [zsmul_eq_mul, intCast_mul_x3]
theorem zsmul_x4 (m : ℤ) (x : R6) : (m • x).x4 = m * x.x4 := by rw [zsmul_eq_mul, intCast_mul_x4]
theorem zsmul_x5 (m : ℤ) (x : R6) : (m • x).x5 = m * x.x5 := by rw [zsmul_eq_mul, intCast_mul_x5]

/-- The six components of a number, as a `ℤ`-linear bijection. -/
def coordEquiv : R6 ≃ₗ[ℤ] (Fin 6 → ℤ) where
  toFun x := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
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
  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e5` of the numbers over the whole numbers. -/
noncomputable def b6 : Basis (Fin 6) ℤ R6 := Basis.ofEquivFun coordEquiv

/-- The six basis numbers, as a list. -/
def bvec : Fin 6 → R6 := ![e0, e1, e2, e3, e4, e5]

theorem b6_repr (x : R6) :
    (b6.repr x : Fin 6 → ℤ) = ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5] := rfl

theorem b6_apply (i : Fin 6) : b6 i = bvec i := by
  rw [b6, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ R6 := Module.Free.of_basis b6
instance : Module.Finite ℤ R6 := Module.Finite.of_basis b6

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def B6f (x y : R6) : ℤ :=
  13 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5) -
  2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5) * (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5)

theorem B6f_add_left (x y z : R6) : B6f (x + y) z = B6f x z + B6f y z := by
  simp only [B6f, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5]
  ring

theorem B6f_smul_left (m : ℤ) (x y : R6) : B6f (m • x) y = m • B6f x y := by
  simp only [B6f, zsmul_x0, zsmul_x1, zsmul_x2, zsmul_x3, zsmul_x4, zsmul_x5, smul_eq_mul]
  ring

theorem B6f_comm (x y : R6) : B6f x y = B6f y x := by
  simp only [B6f]
  ring

/-- The trace form as a bilinear form: `B6 x y` is the sum of the six conjugates of `x·y`. -/
def B6 : LinearMap.BilinForm ℤ R6 :=
  LinearMap.mk₂ ℤ B6f B6f_add_left B6f_smul_left
    (fun x y z => by rw [B6f_comm, B6f_add_left, B6f_comm y, B6f_comm z])
    (fun m x y => by rw [B6f_comm, B6f_smul_left, B6f_comm y])

theorem B6_apply (x y : R6) : B6 x y = B6f x y := rfl

theorem B6_symm (x y : R6) : B6 x y = B6 y x := B6f_comm x y

theorem B6_self (x : R6) : B6 x x = T x := by
  simp only [B6_apply, B6f, T]; ring

theorem B6_pos (x : R6) (hx : x ≠ 0) : 0 < B6 x x := by
  rw [B6_self]; exact T_pos hx

/-! ### (3) The Gram determinant -/

/-- The entries of the Gram matrix of the form in the basis: 11 on the diagonal, −2 elsewhere. -/
def gramf (i j : Fin 6) : ℤ := if i = j then 11 else -2

/-- The Gram matrix of the form in the basis. -/
def gram : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of gramf

theorem B6f_bvec : ∀ i j : Fin 6, B6f (bvec i) (bvec j) = gramf i j := by decide

theorem gram_eq : (Matrix.of fun i j => B6 (b6 i) (b6 j)) = gram := by
  ext i j
  rw [Matrix.of_apply, b6_apply, b6_apply, B6_apply, B6f_bvec, gram, Matrix.of_apply]

/-- Subtract the first row from the others. -/
def elimL : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

/-- Add the other columns to the first. -/
def elimR : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0

/-- The result: upper triangular with diagonal `(1, 13, …, 13)`. -/
def gramU : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else 13) else if i = 0 then -2 else 0

theorem elim_gram : elimL * gram * elimR = gramU := by decide +kernel

theorem det_elimL : elimL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimL (by decide)]
  decide

theorem det_elimR : elimR.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimR (by decide)]
  decide

theorem det_gramU : gramU.det = 13 ^ 5 := by
  rw [Matrix.det_of_isUpperTriangular (by decide)]
  decide

theorem det_gram : (Matrix.of fun i j => B6 (b6 i) (b6 j)).det = 13 ^ 5 := by
  rw [gram_eq]
  have h := congrArg Matrix.det elim_gram
  rw [Matrix.det_mul, Matrix.det_mul, det_elimL, det_elimR, det_gramU, one_mul, mul_one] at h
  exact h

/-! ### (4) The norm is the determinant of the multiplication, up to sign -/

/-- The determinant of the multiplication by `x`, in the basis. -/
noncomputable def detMul (x : R6) : ℤ := (Algebra.leftMulMatrix b6 x).det

theorem detMul_mul (x y : R6) : detMul (x * y) = detMul x * detMul y := by
  rw [detMul, map_mul, Matrix.det_mul, detMul, detMul]

theorem detMul_intCast (m : ℤ) : detMul (m : R6) = m ^ 6 := by
  rw [detMul, ← eq_intCast (algebraMap ℤ R6) m, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.det_diagonal]
  simp

/-- The conjugation as a `ℤ`-linear bijection. -/
def shL : R6 ≃ₗ[ℤ] R6 where
  toFun := sh
  invFun x := sh (sh (sh (sh (sh x))))
  map_add' := map_add sh
  map_smul' m x := map_zsmul sh m x
  left_inv x := sh_six x
  right_inv x := sh_six x

/-- The multiplications by `x` and by its conjugate are conjugate linear maps. -/
theorem detMul_sh (x : R6) : detMul (sh x) = detMul x := by
  rw [detMul, detMul, Fermat.Lattice.det_leftMulMatrix, Fermat.Lattice.det_leftMulMatrix,
    ← LinearMap.det_conj (Algebra.lmul ℤ R6 x) shL]
  congr 1
  refine LinearMap.ext fun y => ?_
  have e : sh (shL.symm y) = y := shL.apply_symm_apply y
  change sh x * y = sh (x * shL.symm y)
  rw [map_mul, e]

theorem detMul_pow_six (x : R6) : detMul x ^ 6 = Nm x ^ 6 := by
  rw [← detMul_intCast (Nm x), ← prodConj_eq_Nm, prodConj]
  simp only [detMul_mul, detMul_sh]
  ring

/-- **The norm is, up to sign, the determinant of the multiplication.** -/
theorem natAbs_det_leftMulMatrix (x : R6) :
    (Algebra.leftMulMatrix b6 x).det.natAbs = (Nm x).natAbs := by
  have h := congrArg Int.natAbs (detMul_pow_six x)
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact Nat.pow_left_injective (by norm_num) h

/-- The number of residues modulo a number is the absolute value of its norm. -/
theorem cardQuot_span_singleton (x : R6) : (Ideal.span {x}).cardQuot = (Nm x).natAbs := by
  rw [Fermat.Lattice.cardQuot_span_singleton_eq_natAbs_det b6, natAbs_det_leftMulMatrix]

/-! ### (5), (6) The inequality of the means and the bound -/

theorem means (x : R6) : Nm x ^ 2 * ((6 : ℕ) : ℤ) ^ 6 ≤ B6 x x ^ 6 := by
  rw [B6_self]
  have h := amgm x
  push_cast
  linarith

theorem bound (k : ℕ)
    (h : (k : ℤ) ^ 2 * ((6 : ℕ) : ℤ) ^ 6 * 3 ^ (6 * (6 - 1) / 2) ≤
      4 ^ (6 * (6 - 1) / 2) * (Matrix.of fun i j => B6 (b6 i) (b6 j)).det) : k ≤ 24 := by
  rw [det_gram] at h
  by_contra hk
  have h1 : (25 : ℤ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have h2 : (25 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  norm_num at h h2
  linarith

/-! ### (7a) Powers of `t_a` -/

section Frobenius

open Fin.CommRing

/-- The index `(m − 2j)·a` modulo 13. -/
def tidx (m j : ℕ) (a : Fin 13) : Fin 13 := ((m : Fin 13) - 2 * (j : Fin 13)) * a

theorem tidx_zero_right (m : ℕ) (a : Fin 13) : tidx m 0 a = (m : Fin 13) * a := by
  simp only [tidx, Nat.cast_zero, mul_zero, sub_zero]

theorem tidx_self (m : ℕ) (a : Fin 13) : tidx m m a = -((m : Fin 13) * a) := by
  simp only [tidx]; ring

theorem tidx_succ_left (m j : ℕ) (a : Fin 13) : tidx (m + 1) j a = a + tidx m j a := by
  simp only [tidx, Nat.cast_add, Nat.cast_one]; ring

theorem tidx_succ_succ (m j : ℕ) (a : Fin 13) : tidx (m + 1) (j + 1) a = -(a - tidx m j a) := by
  simp only [tidx, Nat.cast_add, Nat.cast_one]; ring

theorem tk_zero : tk 0 = 2 := by decide

theorem tk_neg : ∀ i : Fin 13, tk (-i) = tk i := by decide

/-- **The powers of `t_a`**: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`. In the usual language
`t_a = ζ^a + ζ^(−a)` and this is the binomial theorem, the terms `j` and `m − j` taken together;
here it is an induction on `m` from the table of multiplication `t_i t_j = t_(i+j) + t_(i−j)`
and Pascal's rule. -/
theorem two_mul_tk_pow (a : Fin 13) (m : ℕ) :
    2 * tk a ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R6) * tk (tidx m j a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      tidx_zero_right, Nat.cast_zero, zero_mul, tk_zero]
  | succ m ih =>
    have hL : 2 * tk a ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : R6) * tk (tidx (m + 1) j a) +
          (m.choose j : R6) * tk (tidx (m + 1) (j + 1) a)) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (tk _) (tk a), tk_mul, tidx_succ_left, tidx_succ_succ, tk_neg, mul_add]
    have h1 := Finset.sum_range_succ' (fun j => (m.choose j : R6) * tk (tidx (m + 1) j a)) (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    have h2 := Finset.sum_range_succ'
      (fun j => ((m + 1).choose j : R6) * tk (tidx (m + 1) j a)) (m + 1)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h2
    rw [hL, Finset.sum_add_distrib, h1, h2]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- For a prime `q`, twice `t_a^q − t_(qa)` is a multiple of `q`: in the sum for `2·t_a^q` the
terms `0 < j < q` have a binomial coefficient divisible by `q`, and the terms `j = 0` and
`j = q` are `t_(qa)` and `t_(−qa) = t_(qa)`. -/
theorem prime_dvd_tk_pow {q : ℕ} (hq : q.Prime) (a : Fin 13) :
    (q : R6) ∣ 2 * tk a ^ q - 2 * tk ((q : Fin 13) * a) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have h : 2 * tk a ^ (r + 1) - 2 * tk (((r + 1 : ℕ) : Fin 13) * a) =
      ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : R6) * tk (tidx (r + 1) (j + 1) a) := by
    rw [two_mul_tk_pow, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.choose_self, tidx_zero_right, tidx_self, tk_neg, Nat.cast_one, one_mul]
    ring
  rw [h]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  exact Nat.cast_dvd_cast
    (hq.dvd_choose_self (Nat.succ_ne_zero j) (by have := Finset.mem_range.1 hj; omega))

/-! ### (7b) In a residue field -/

section Residue

variable {F : Type*} [Field F] [Fintype F] (φ : R6 →+* F)

/-- **In a residue field of characteristic `q`, raising to the power `q` multiplies the index
of `t_a` by `q`.** -/
theorem map_tk_pow_char (q : ℕ) [CharP F q] (a : Fin 13) :
    φ (tk a) ^ q = φ (tk ((q : Fin 13) * a)) := by
  -- stated explicitly: instance search otherwise finds `Nontrivial F` through local rings and
  -- Dedekind domains, which `tools/Audit.lean` rates as foreign
  have hnt : Nontrivial F := DivisionRing.toNontrivial
  have hq : q.Prime := CharP.char_is_prime F q
  by_cases h2 : q = 2
  · subst h2
    have e : tk a ^ 2 = tk (((2 : ℕ) : Fin 13) * a) + ((2 : ℕ) : R6) := by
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

theorem map_tk_pow_char_pow (q : ℕ) [CharP F q] (j : ℕ) : ∀ a : Fin 13,
    φ (tk a) ^ (q ^ j) = φ (tk ((q : Fin 13) ^ j * a)) := by
  induction j with
  | zero =>
    intro a
    rw [pow_zero, pow_one, pow_zero, one_mul]
  | succ j ih =>
    intro a
    have e : (q : Fin 13) ^ (j + 1) * a = (q : Fin 13) * ((q : Fin 13) ^ j * a) := by ring
    rw [e, pow_succ, pow_mul, ih, map_tk_pow_char]

/-- In a residue field with `k` elements, `t_1` and `t_k` have the same image (every element
is its own `k`-th power, and `k` is a power of the characteristic), and `k` is a power of a
prime. -/
theorem map_tk_card :
    φ (tk 1) = φ (tk (Fin.ofNat 13 (Fintype.card F))) ∧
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
field: `t_1 − t_k ∈ P`, and `k` is a power of a prime. -/
theorem residue_facts (P : Ideal R6) [P.IsMaximal] (hP0 : P ≠ ⊥) :
    tk 1 - tk (Fin.ofNat 13 P.cardQuot) ∈ P ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ P.cardQuot = q ^ f := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Field (R6 ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R6 ⧸ P) := Fintype.ofFinite _
  have hc : P.cardQuot = Fintype.card (R6 ⧸ P) := by
    rw [Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨h1, h2⟩ := map_tk_card (Ideal.Quotient.mk P)
  rw [← hc] at h1 h2
  refine ⟨?_, h2⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]

/-! ### (7c) The table, the number of norm 13 and the finite check -/

/-- The cofactors of `t_1 − t_c` in 13, for `c ≠ ±1` (computed by
`experiments/path_x_log.py 13`; `t_c = t_(13−c)`). -/
def wt : Fin 13 → R6 :=
  ![⟨6, 11, 18, 20, 15, 21⟩, 0, ⟨-2, -8, -6, -11, -5, -7⟩, ⟨9, -3, 1, 4, 3, -1⟩,
    ⟨-3, 1, -9, 3, -1, -4⟩, ⟨3, -1, -4, -3, 1, 4⟩, ⟨8, 6, 11, 5, 7, 2⟩, ⟨8, 6, 11, 5, 7, 2⟩,
    ⟨3, -1, -4, -3, 1, 4⟩, ⟨-3, 1, -9, 3, -1, -4⟩, ⟨9, -3, 1, 4, 3, -1⟩,
    ⟨-2, -8, -6, -11, -5, -7⟩, 0]

/-- **For `c ≠ ±1` modulo 13 the number `t_1 − t_c` divides 13.** -/
theorem tk_sub_mul_wt : ∀ c : Fin 13, c ≠ 1 → c ≠ 12 → (tk 1 - tk c) * wt c = 13 := by
  decide +kernel

/-- The number `2 − t₁`, of norm 13. -/
def ϖ13 : R6 := ⟨-3, -2, -2, -2, -2, -2⟩

theorem ϖ13_eq : ϖ13 = 2 - t1 := by decide

theorem Nm_ϖ13 : Nm ϖ13 = 13 := by decide +kernel

/-- The finite check: a number `k ≤ 24` that is `±1` modulo 13 is 1, or is the product of two
coprime numbers greater than 1 (and then it is not a power of a prime): `12 = 3·4`,
`14 = 2·7`. -/
theorem small_check : ∀ k : Fin 25, (k.val % 13 = 1 ∨ k.val % 13 = 12) →
    k.val = 1 ∨
    ∃ d : Fin 4, 1 < d.val ∧ 1 < k.val / d.val ∧ d.val * (k.val / d.val) = k.val ∧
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

/-! ### (7d) The maximal ideals with at most 24 residues are principal -/

theorem cardQuot_dvd_of_mem {P : Ideal R6} {x : R6} (hx : x ∈ P) :
    P.cardQuot ∣ (Nm x).natAbs := by
  rw [← cardQuot_span_singleton]
  exact Fermat.Lattice.cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem P).2 hx)

/-- An ideal with at least `|Nm x|` residues that contains `x ≠ 0` is generated by `x`. -/
theorem isPrincipal_of_mem {P : Ideal R6} {x : R6} (hx : x ∈ P) (h0 : Nm x ≠ 0)
    (hle : (Nm x).natAbs ≤ P.cardQuot) : P.IsPrincipal := by
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h, Nm_zero])
  have h := Fermat.Lattice.eq_of_le_of_cardQuot_le ((Ideal.span_singleton_le_iff_mem P).2 hx)
    (mt Ideal.span_singleton_eq_bot.1 hx0) (by rw [cardQuot_span_singleton]; exact hle)
  exact ⟨⟨x, h.symm⟩⟩

/-- A prime ideal that contains the norm of `π` contains a conjugate of `π`: the norm is the
product of the six conjugates. -/
theorem exists_conj_mem {P : Ideal R6} (hP : P.IsPrime) {π : R6} (h : ((Nm π : ℤ) : R6) ∈ P) :
    ∃ ϖ ∈ P, Nm ϖ = Nm π := by
  rw [← prodConj_eq_Nm, prodConj] at h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  · exact ⟨π, h, rfl⟩
  all_goals exact ⟨_, h, by simp only [Nm_sh]⟩

/-- **Every maximal ideal with at most 24 residues is principal.** -/
theorem isPrincipal_of_cardQuot_le (P : Ideal R6) (hP : P.IsMaximal) (hk : P.cardQuot ≤ 24) :
    P.IsPrincipal := by
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨h1, q, f, hq, hf, hqf⟩ := residue_facts P hP0
  have hne1 : P.cardQuot ≠ 1 := fun h => hP.ne_top (Submodule.cardQuot_eq_one_iff.1 h)
  -- the number of residues is not `±1` modulo 13: it would be 1, 12 or 14
  have hc : Fin.ofNat 13 P.cardQuot ≠ 1 ∧ Fin.ofNat 13 P.cardQuot ≠ 12 := by
    rw [← not_or]
    intro hc
    have hmod : P.cardQuot % 13 = 1 ∨ P.cardQuot % 13 = 12 := by
      rcases hc with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    rcases small_check ⟨P.cardQuot, by omega⟩ hmod with h | ⟨d, hd1, hd2, hd3, hd4⟩
    · exact hne1 h
    · exact not_coprime_split hq hd1 hd2 (hd3.trans hqf) hd4
  -- so `t_1 − t_k` divides 13, 13 is in the ideal, and so is a number of norm 13
  have h13 : ((Nm ϖ13 : ℤ) : R6) ∈ P := by
    have h2 := P.mul_mem_right (wt (Fin.ofNat 13 P.cardQuot)) h1
    rw [tk_sub_mul_wt _ hc.1 hc.2] at h2
    rw [Nm_ϖ13, Int.cast_ofNat]
    exact h2
  obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h13
  rw [Nm_ϖ13] at hN
  have hdvd := cardQuot_dvd_of_mem hϖ
  rw [hN] at hdvd
  have h13' : P.cardQuot = 13 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).1 hdvd with h | h
    · exact absurd h hne1
    · exact h
  exact isPrincipal_of_mem hϖ (by rw [hN]; norm_num) (by rw [hN, h13']; rfl)

/-! ### (8) Every ideal is principal -/

/-- **Every ideal of the numbers with six components is principal.** -/
instance instPrincipalOfHermite : IsPrincipalIdealRing R6 :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) b6 B6 B6_symm B6_pos Nm
    natAbs_det_leftMulMatrix means 24 bound isPrincipal_of_cardQuot_le

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.instPrincipalOfHermite
