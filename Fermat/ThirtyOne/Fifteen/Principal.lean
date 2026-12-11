import Fermat.Lattice.Principal
import Fermat.ThirtyOne.Fifteen.Basic
import Fermat.ThirtyOne.Fifteen.PrimeCover

/-!
# Every ideal of the numbers with fifteen components is principal

The numbers of `Fermat/ThirtyOne/Fifteen/Basic.lean` are 15-tuples of whole numbers with an
explicit rule of multiplication (read with a 31st root of unity `ζ`: the combinations of the
`t_k = ζ^k + ζ^(−k)`). This file proves

    instance : IsPrincipalIdealRing R15

that is: every ideal of these numbers consists of the multiples of one number.

**This is classical.** In the usual language: the class number of the real subfield of the field
of 31st roots of unity is one. (The field of 31st roots of unity itself has class number 9.
Recalled, not used here.) The usual proof takes Minkowski's bound and looks at the primes below
it. Here Minkowski's bound is replaced by Hermite's inequality (`Fermat/Lattice/Principal.lean`,
`isPrincipalIdealRing_of_short'`), which is proved by a descent on whole numbers; the price is a
larger bound, 150,706,188 (Minkowski's bound for these numbers is `15!/15¹⁵·√(31¹⁴)`, about
82160.4: a computation outside Lean, not used here), and so a long list of numbers of residues
to look at besides 31: 565,639 primes `q ≡ ±1` modulo 31, and 19 powers of other primes (`2⁵`,
`23⁵`, `29⁵`, `3¹⁵` and 15 cubes).

It is the companion, for the exponent 31, of `Fermat/TwentyNine/Fourteen/Principal.lean`
(fourteen components, exponent 29), and follows it section by section with the same names. The
table is eight times longer, and it is checked in the same way. (The degree is odd here, which
changes nothing in the proofs.)

**The kernel never multiplies two fifteen-component numbers for the table.** For each of the
565,658 numbers `s` the table holds a number `x` (found by lattice reduction,
`experiments/path_z_balanced.gp`; a search is not a proof) and the kernel checks `normIs`:
the norm of `x` is `±s` modulo two auxiliary primes `m₁ = 150707059` and `m₂ = 150707617`, with
the same sign, and the bound `(T x/15)^(15/2)` for its absolute value, from the trace form, is
less than `m₁·m₂ − 2²⁸`. This file proves that the check is sound (`normIs_sound`). That is the
usual modular computation of a norm (residues modulo auxiliary primes and a bound on the size),
so nothing new; what is particular is only the form in which the kernel is given it.

Only whole numbers are used: no real numbers, no analysis, no number fields, no `Ideal.absNorm`,
no `Algebra.norm`; `tools/Audit.lean` checks this on the compiled proof. (Finite fields do
appear: the residue field of a maximal ideal, see below; and the whole numbers modulo `m₁` and
modulo `m₂`.)

## The hypotheses of the general theorem

1. `b15`: the basis `e0, …, e14` over the whole numbers.
2. `B15`: the bilinear form with `B15 x x = T x`, the trace form.
3. `det_gram`: its Gram determinant is `31¹⁴` (29 on the diagonal and −2 elsewhere; subtract the
   first row from the others, add the other columns to the first).
4. `natAbs_det_leftMulMatrix`: the determinant of the multiplication by `x` is `± Nm x`. The
   determinant `f` is multiplicative, `f(m) = m¹⁵` for a whole number `m`, and `f(sh x) = f(x)`
   because the multiplications by `x` and by `sh x` are conjugate by the shift; so
   `f(x)¹⁵ = f(product of the fifteen conjugates) = f(Nm x) = (Nm x)¹⁵`. (The degree is odd, as
   for eleven components, so the two are even equal; only the absolute values are needed.)
5. `means`: `15¹⁵·Nm² ≤ T¹⁵`, the inequality of the means (`amgm`).
6. `bound`: `k²·15¹⁵·3¹⁰⁵ ≤ 4¹⁰⁵·31¹⁴` forces `k ≤ 150706188`.
7. `isPrincipal_of_cardQuot_le`: a maximal ideal with at most 150,706,188 residues is principal.

## The maximal ideals with at most 150,706,188 residues

Let `P ≠ 0` be maximal with `k` residues. The residues form a field `F` with `k` elements, so
`k = q^f` is a power of a prime `q` (the characteristic of `F`), `k` is in `P`, hence `q` is in
`P` (`P` is prime), and every element of `F` is its own `k`-th power.

* `two_mul_tk_pow`, `prime_dvd_tk_pow`, `map_tk_pow_char`, `map_tk_pow_char_pow`,
  `map_tk_card`, `residue_facts`: as for eleven components. In `F` the `q`-th power of `t_a` is
  `t_(qa)`, so `t_1` and `t_k` have the same residue: `t_1 − t_k ∈ P`.
* `tk_sub_mul_wt`: if `c` is not `±1` modulo 31, then `t_1 − t_c` divides 31 (a table of
  twenty-nine cofactors). So either `k ≡ ±1` modulo 31, or 31 is in `P`.
* If 31 is in `P`: 31 is the norm of `μ`, the norm is the product of the fifteen conjugates
  (`prodConj_eq_Nm`) and `P` is prime, so a conjugate `ϖ` of `μ` is in `P`
  (`exists_conj_mem`). The multiples of `ϖ` have `|Nm ϖ| = 31` residues
  (`cardQuot_span_singleton`), so `k` divides 31, `k = 31`, and `P` is the set of multiples of
  `ϖ` (`isPrincipal_of_mem`: an ideal inside another with at most as many residues is equal to
  it).
* If `k = q^f ≡ ±1` modulo 31 and `k ≤ 150706188`: the table gives a number `π` with
  `|Nm π| = q^a`, where `1 ≤ a` and `q^a ≤ k`. Then `q^a` is in `P`, so is `Nm π`, so is a
  conjugate of `π`, and `P` is the set of its multiples as before
  (`isPrincipal_of_natCast_mem`). There are two cases.
  - `q ≡ ±1` modulo 31 (`exists_natAbs_Nm_eq_prime`): `a = 1`. Write `q = 31j + 1` or
    `31j + 30`. For `j < 397` the check `small_ok` leaves, for a prime, only an entry of the
    list `smallTab`. For `397 ≤ j < 4861490` the kernel has walked through all candidates
    (`cover`, 118 files): each has a common factor with the product of the primes up to
    12276, which a prime above 12276 has not (`not_gcdOK`), or it is the next entry of the
    table.
  - otherwise (`exists_natAbs_Nm_eq_pow`): `f ≥ 2`, so `q ≤ 12276`, and `f ≤ 27`. The checks
    `spec_ok_0`, …, `spec_ok_24` say that either no power `q^i ≤ 150706188`, `i ≤ 27`, is `±1`
    modulo 31, or the list `specTab` has an entry `(q, a, Y)` with `1 ≤ a`, a number of norm
    `±q^a`, and `q^a ≤ q^i` for every such power.

The prime `q` is taken from the residue field (unlike for eleven components, where the number
of residues was looked up as a whole and `q` was never determined), so no argument about
products of coprime numbers is needed. No factorisation `q = unit · product of conjugates of π`
is needed either: `Nm π` is a multiple of `q` in the whole numbers, and that is all that is
used.

## The check `normIs` is sound

A number is stored as a natural number `Y` with fifteen hexadecimal digits `y_k = c_k + 8`,
where `c_k` is the coefficient of `t_k` (`numOf Y`). Let `normIs s Y = true`.

* **Size** (`abs_Nm_numOf_lt`). `traceOf Y` is at least the trace form of the number
  (`T_numOf_le`; the two are equal, which is not needed and not proved), and
  `traceOf Y ^ 15 < 15¹⁵·(m₁·m₂ − 2²⁸)²`; with the inequality of the means,
  `|Nm| < m₁·m₂ − 2²⁸`.
* **Homomorphisms** (`tauSeq`, `phi`, `phi_mul`, `phiHom`; as in
  `Fermat/TwentyThree/Eleven/Units.lean`, for any commutative ring). If the sequence
  `τ_0 = 2`, `τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` has `τ_16 = τ_15` and `1 + τ_1 + … + τ_15 = 0`,
  then `t_k ↦ τ_k` is a ring homomorphism. The roots `auxR1` modulo `m₁` and `auxR2` modulo `m₂`
  qualify (`aux1_fold`, `aux1_sum`, …: computed by the kernel), which gives `φ₁` and `φ₂`. The
  product of the values of `φ₁` at the fifteen conjugates of `x` is `Nm x` modulo `m₁`
  (`map_prodConj`).
* **A value is a linear form in the digits** (`map_numOf`): `ψ x = Σ y_k·ψ(t_k) + 8` for a
  homomorphism `ψ`, because `Σ t_k = −1`.
* **The middle digit** (`mid_aux`, `mid_eq`). The table packs the fifteen coefficients
  `ρ_k < 2²⁸` of the form as `R = Σ ρ_k·2^(40(15−k))` and the digits as `Z = Σ y_k·2^(40(k−1))`.
  Then `Z·R = L + B¹⁴·Σ y_k·ρ_k + B¹⁵·H` with `B = 2⁴⁰` and `L < B¹⁴`, and `Σ y_k·ρ_k < B`: the
  digit number 14 of the product is the linear form. Proved for lists of any length, by
  induction, with the bound `L ≤ 2³³·n·Bⁿ⁻²` (stated after multiplication by `B²`).
* **The rows** (`RowOK`, `rows1_ok`, `rows2_ok`: computed by the kernel). Each of the 30 packed
  rows of `PrimeCheck.lean` unpacks to fifteen numbers below `2²⁸` that are the values of the
  homomorphism, after `j` conjugations, at `t_1, …, t_15`.
* So `prod1 (spread Y)` is `Nm x` modulo `m₁` and `prod2 (spread Y)` is `Nm x` modulo `m₂`
  (`cast_val`, `cast_prod`, `cast_prod1`, `cast_prod2`), and `Nm x − s` or `Nm x + s` is a
  multiple of `m₁·m₂` of absolute value less than `m₁·m₂`: it is zero (`eq_zero_of_aux`,
  `normIs_sound`). That `m₁` and `m₂` are primes is not used, only that they are coprime.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.ThirtyOne.Fifteen

open Module Matrix

/-! ### (1) The basis -/

theorem zsmul_x0 (m : ℤ) (x : R15) : (m • x).x0 = m * x.x0 := by
  rw [zsmul_eq_mul, intCast_mul_x0]
theorem zsmul_x1 (m : ℤ) (x : R15) : (m • x).x1 = m * x.x1 := by
  rw [zsmul_eq_mul, intCast_mul_x1]
theorem zsmul_x2 (m : ℤ) (x : R15) : (m • x).x2 = m * x.x2 := by
  rw [zsmul_eq_mul, intCast_mul_x2]
theorem zsmul_x3 (m : ℤ) (x : R15) : (m • x).x3 = m * x.x3 := by
  rw [zsmul_eq_mul, intCast_mul_x3]
theorem zsmul_x4 (m : ℤ) (x : R15) : (m • x).x4 = m * x.x4 := by
  rw [zsmul_eq_mul, intCast_mul_x4]
theorem zsmul_x5 (m : ℤ) (x : R15) : (m • x).x5 = m * x.x5 := by
  rw [zsmul_eq_mul, intCast_mul_x5]
theorem zsmul_x6 (m : ℤ) (x : R15) : (m • x).x6 = m * x.x6 := by
  rw [zsmul_eq_mul, intCast_mul_x6]
theorem zsmul_x7 (m : ℤ) (x : R15) : (m • x).x7 = m * x.x7 := by
  rw [zsmul_eq_mul, intCast_mul_x7]
theorem zsmul_x8 (m : ℤ) (x : R15) : (m • x).x8 = m * x.x8 := by
  rw [zsmul_eq_mul, intCast_mul_x8]
theorem zsmul_x9 (m : ℤ) (x : R15) : (m • x).x9 = m * x.x9 := by
  rw [zsmul_eq_mul, intCast_mul_x9]
theorem zsmul_x10 (m : ℤ) (x : R15) : (m • x).x10 = m * x.x10 := by
  rw [zsmul_eq_mul, intCast_mul_x10]
theorem zsmul_x11 (m : ℤ) (x : R15) : (m • x).x11 = m * x.x11 := by
  rw [zsmul_eq_mul, intCast_mul_x11]
theorem zsmul_x12 (m : ℤ) (x : R15) : (m • x).x12 = m * x.x12 := by
  rw [zsmul_eq_mul, intCast_mul_x12]
theorem zsmul_x13 (m : ℤ) (x : R15) : (m • x).x13 = m * x.x13 := by
  rw [zsmul_eq_mul, intCast_mul_x13]
theorem zsmul_x14 (m : ℤ) (x : R15) : (m • x).x14 = m * x.x14 := by
  rw [zsmul_eq_mul, intCast_mul_x14]

/-- The fifteen components of a number, as a `ℤ`-linear bijection. -/
def coordEquiv : R15 ≃ₗ[ℤ] (Fin 15 → ℤ) where
  toFun x := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10, x.x11, x.x12,
    x.x13, x.x14]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14⟩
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
    · exact zsmul_x11 m x
    · exact zsmul_x12 m x
    · exact zsmul_x13 m x
    · exact zsmul_x14 m x
  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e14` of the numbers over the whole numbers. -/
noncomputable def b15 : Basis (Fin 15) ℤ R15 := Basis.ofEquivFun coordEquiv

/-- The fifteen basis numbers, as a list. -/
def bvec : Fin 15 → R15 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem b15_repr (x : R15) :
    (b15.repr x : Fin 15 → ℤ) =
      ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10, x.x11, x.x12, x.x13,
        x.x14] := rfl

theorem b15_apply (i : Fin 15) : b15 i = bvec i := by
  rw [b15, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ R15 := Module.Free.of_basis b15
instance : Module.Finite ℤ R15 := Module.Finite.of_basis b15

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def B15f (x y : R15) : ℤ :=
  31 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7 + x.x8 * y.x8 + x.x9 * y.x9 + x.x10 * y.x10 + x.x11 * y.x11 +
    x.x12 * y.x12 + x.x13 * y.x13 + x.x14 * y.x14) -
  2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8 + x.x9 + x.x10 + x.x11 + x.x12 +
    x.x13 + x.x14) *
    (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5 + y.x6 + y.x7 + y.x8 + y.x9 + y.x10 + y.x11 + y.x12 +
      y.x13 + y.x14)

theorem B15f_add_left (x y z : R15) : B15f (x + y) z = B15f x z + B15f y z := by
  simp only [B15f, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, add_x9,
    add_x10, add_x11, add_x12, add_x13, add_x14]
  ring

theorem B15f_smul_left (m : ℤ) (x y : R15) : B15f (m • x) y = m • B15f x y := by
  simp only [B15f, zsmul_x0, zsmul_x1, zsmul_x2, zsmul_x3, zsmul_x4, zsmul_x5, zsmul_x6, zsmul_x7,
    zsmul_x8, zsmul_x9, zsmul_x10, zsmul_x11, zsmul_x12, zsmul_x13, zsmul_x14, smul_eq_mul]
  ring

theorem B15f_comm (x y : R15) : B15f x y = B15f y x := by
  simp only [B15f]
  ring

/-- The trace form as a bilinear form: `B15 x y` is the sum of the fifteen conjugates of
`x·y`. -/
def B15 : LinearMap.BilinForm ℤ R15 :=
  LinearMap.mk₂ ℤ B15f B15f_add_left B15f_smul_left
    (fun x y z => by rw [B15f_comm, B15f_add_left, B15f_comm y, B15f_comm z])
    (fun m x y => by rw [B15f_comm, B15f_smul_left, B15f_comm y])

theorem B15_apply (x y : R15) : B15 x y = B15f x y := rfl

theorem B15_symm (x y : R15) : B15 x y = B15 y x := B15f_comm x y

theorem B15_self (x : R15) : B15 x x = T x := by
  rw [T_eq]; simp only [B15_apply, B15f]; ring

theorem B15_pos (x : R15) (hx : x ≠ 0) : 0 < B15 x x := by
  rw [B15_self]; exact T_pos hx

/-! ### (3) The Gram determinant -/

/-- The entries of the Gram matrix of the form in the basis: 29 on the diagonal, −2 elsewhere. -/
def gramf (i j : Fin 15) : ℤ := if i = j then 29 else -2

/-- The Gram matrix of the form in the basis. -/
def gram : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of gramf

theorem B15f_bvec : ∀ i j : Fin 15, B15f (bvec i) (bvec j) = gramf i j := by decide

theorem gram_eq : (Matrix.of fun i j => B15 (b15 i) (b15 j)) = gram := by
  ext i j
  rw [Matrix.of_apply, b15_apply, b15_apply, B15_apply, B15f_bvec, gram, Matrix.of_apply]

/-- Subtract the first row from the others. -/
def elimL : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

/-- Add the other columns to the first. -/
def elimR : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0

/-- The result: upper triangular with diagonal `(1, 31, …, 31)`. -/
def gramU : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else 31) else if i = 0 then -2 else 0

theorem elim_gram : elimL * gram * elimR = gramU := by decide +kernel

theorem det_elimL : elimL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimL (by decide +kernel)]
  decide

theorem det_elimR : elimR.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimR (by decide +kernel)]
  decide

theorem det_gramU : gramU.det = 31 ^ 14 := by
  rw [Matrix.det_of_isUpperTriangular (by decide +kernel)]
  decide

theorem det_gram : (Matrix.of fun i j => B15 (b15 i) (b15 j)).det = 31 ^ 14 := by
  rw [gram_eq]
  have h := congrArg Matrix.det elim_gram
  rw [Matrix.det_mul, Matrix.det_mul, det_elimL, det_elimR, det_gramU, one_mul, mul_one] at h
  exact h

/-! ### (4) The norm is the determinant of the multiplication, up to sign -/

/-- The determinant of the multiplication by `x`, in the basis. -/
noncomputable def detMul (x : R15) : ℤ := (Algebra.leftMulMatrix b15 x).det

theorem detMul_mul (x y : R15) : detMul (x * y) = detMul x * detMul y := by
  rw [detMul, map_mul, Matrix.det_mul, detMul, detMul]

theorem detMul_intCast (m : ℤ) : detMul (m : R15) = m ^ 15 := by
  rw [detMul, ← eq_intCast (algebraMap ℤ R15) m, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.det_diagonal]
  simp

/-- The conjugation as a `ℤ`-linear bijection. -/
def shL : R15 ≃ₗ[ℤ] R15 where
  toFun := sh
  invFun x := sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh x)))))))))))))
  map_add' := map_add sh
  map_smul' m x := map_zsmul sh m x
  left_inv x := sh_fifteen x
  right_inv x := sh_fifteen x

/-- The multiplications by `x` and by its conjugate are conjugate linear maps. -/
theorem detMul_sh (x : R15) : detMul (sh x) = detMul x := by
  rw [detMul, detMul, Fermat.Lattice.det_leftMulMatrix, Fermat.Lattice.det_leftMulMatrix,
    ← LinearMap.det_conj (Algebra.lmul ℤ R15 x) shL]
  -- not `congr 1`: it runs out of time here (it did not for eleven components)
  refine congrArg _ ?_
  refine LinearMap.ext fun y => ?_
  have e : sh (shL.symm y) = y := shL.apply_symm_apply y
  change sh x * y = sh (x * shL.symm y)
  rw [map_mul, e]

theorem detMul_pow_fifteen (x : R15) : detMul x ^ 15 = Nm x ^ 15 := by
  rw [← detMul_intCast (Nm x), ← prodConj_eq_Nm, prodConj]
  simp only [detMul_mul, detMul_sh]
  ring

/-- **The norm is, up to sign, the determinant of the multiplication.** (The degree is odd, so
the two are even equal; the absolute value is what the general theorem asks for.) -/
theorem natAbs_det_leftMulMatrix (x : R15) :
    (Algebra.leftMulMatrix b15 x).det.natAbs = (Nm x).natAbs := by
  have h := congrArg Int.natAbs (detMul_pow_fifteen x)
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact Nat.pow_left_injective (by norm_num) h

/-- The number of residues modulo a number is the absolute value of its norm. -/
theorem cardQuot_span_singleton (x : R15) : (Ideal.span {x}).cardQuot = (Nm x).natAbs := by
  rw [Fermat.Lattice.cardQuot_span_singleton_eq_natAbs_det b15, natAbs_det_leftMulMatrix]

/-! ### (5), (6) The inequality of the means and the bound -/

theorem means (x : R15) : Nm x ^ 2 * ((15 : ℕ) : ℤ) ^ 15 ≤ B15 x x ^ 15 := by
  rw [B15_self]
  have h := amgm x
  push_cast
  linarith

theorem bound (k : ℕ)
    (h : (k : ℤ) ^ 2 * ((15 : ℕ) : ℤ) ^ 15 * 3 ^ (15 * (15 - 1) / 2) ≤
      4 ^ (15 * (15 - 1) / 2) * (Matrix.of fun i j => B15 (b15 i) (b15 j)).det) :
    k ≤ 150706188 := by
  rw [det_gram] at h
  by_contra hk
  have h1 : (150706189 : ℤ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have h2 : (150706189 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  norm_num at h h2
  linarith

/-! ### (7a) Powers of `t_a` -/

section Frobenius

open Fin.CommRing

/-- The index `(m − 2j)·a` modulo 31. -/
def idx (m j : ℕ) (a : Fin 31) : Fin 31 := ((m : Fin 31) - 2 * (j : Fin 31)) * a

theorem idx_zero_right (m : ℕ) (a : Fin 31) : idx m 0 a = (m : Fin 31) * a := by
  simp only [idx, Nat.cast_zero, mul_zero, sub_zero]

theorem idx_self (m : ℕ) (a : Fin 31) : idx m m a = -((m : Fin 31) * a) := by
  simp only [idx]; ring

theorem idx_succ_left (m j : ℕ) (a : Fin 31) : idx (m + 1) j a = a + idx m j a := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem idx_succ_succ (m j : ℕ) (a : Fin 31) : idx (m + 1) (j + 1) a = -(a - idx m j a) := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem tk_zero : tk 0 = 2 := by decide

/-- **The powers of `t_a`**: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`. In the usual language
`t_a = ζ^a + ζ^(−a)` and this is the binomial theorem, the terms `j` and `m − j` taken together;
here it is an induction on `m` from the table of multiplication `t_i t_j = t_(i+j) + t_(i−j)`
and Pascal's rule. -/
theorem two_mul_tk_pow (a : Fin 31) (m : ℕ) :
    2 * tk a ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R15) * tk (idx m j a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      idx_zero_right, Nat.cast_zero, zero_mul, tk_zero]
  | succ m ih =>
    have hL : 2 * tk a ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : R15) * tk (idx (m + 1) j a) +
          (m.choose j : R15) * tk (idx (m + 1) (j + 1) a)) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (tk _) (tk a), tk_mul, idx_succ_left, idx_succ_succ, tk_neg, mul_add]
    have h1 := Finset.sum_range_succ' (fun j => (m.choose j : R15) * tk (idx (m + 1) j a)) (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    have h2 := Finset.sum_range_succ'
      (fun j => ((m + 1).choose j : R15) * tk (idx (m + 1) j a)) (m + 1)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h2
    rw [hL, Finset.sum_add_distrib, h1, h2]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- For a prime `q`, twice `t_a^q − t_(qa)` is a multiple of `q`: in the sum for `2·t_a^q` the
terms `0 < j < q` have a binomial coefficient divisible by `q`, and the terms `j = 0` and
`j = q` are `t_(qa)` and `t_(−qa) = t_(qa)`. -/
theorem prime_dvd_tk_pow {q : ℕ} (hq : q.Prime) (a : Fin 31) :
    (q : R15) ∣ 2 * tk a ^ q - 2 * tk ((q : Fin 31) * a) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have h : 2 * tk a ^ (r + 1) - 2 * tk (((r + 1 : ℕ) : Fin 31) * a) =
      ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : R15) * tk (idx (r + 1) (j + 1) a) := by
    rw [two_mul_tk_pow, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.choose_self, idx_zero_right, idx_self, tk_neg, Nat.cast_one, one_mul]
    ring
  rw [h]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  exact Nat.cast_dvd_cast
    (hq.dvd_choose_self (Nat.succ_ne_zero j) (by have := Finset.mem_range.1 hj; omega))

/-! ### (7b) In a residue field -/

section Residue

variable {F : Type*} [Field F] [Fintype F] (φ : R15 →+* F)

/-- **In a residue field of characteristic `q`, raising to the power `q` multiplies the index
of `t_a` by `q`.** -/
theorem map_tk_pow_char (q : ℕ) [CharP F q] (a : Fin 31) :
    φ (tk a) ^ q = φ (tk ((q : Fin 31) * a)) := by
  -- stated explicitly: instance search otherwise finds `Nontrivial F` through local rings and
  -- Dedekind domains, which `tools/Audit.lean` rates as foreign
  have hnt : Nontrivial F := DivisionRing.toNontrivial
  have hq : q.Prime := CharP.char_is_prime F q
  by_cases h2 : q = 2
  · subst h2
    have e : tk a ^ 2 = tk (((2 : ℕ) : Fin 31) * a) + ((2 : ℕ) : R15) := by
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

theorem map_tk_pow_char_pow (q : ℕ) [CharP F q] (j : ℕ) : ∀ a : Fin 31,
    φ (tk a) ^ (q ^ j) = φ (tk ((q : Fin 31) ^ j * a)) := by
  induction j with
  | zero =>
    intro a
    rw [pow_zero, pow_one, pow_zero, one_mul]
  | succ j ih =>
    intro a
    have e : (q : Fin 31) ^ (j + 1) * a = (q : Fin 31) * ((q : Fin 31) ^ j * a) := by ring
    rw [e, pow_succ, pow_mul, ih, map_tk_pow_char]

/-- In a residue field with `k` elements, `t_1` and `t_k` have the same image (every element
is its own `k`-th power, and `k` is a power of the characteristic), and `k` is a power of a
prime. -/
theorem map_tk_card :
    φ (tk 1) = φ (tk (Fin.ofNat 31 (Fintype.card F))) ∧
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
theorem residue_facts (P : Ideal R15) [P.IsMaximal] (hP0 : P ≠ ⊥) :
    tk 1 - tk (Fin.ofNat 31 P.cardQuot) ∈ P ∧ (P.cardQuot : R15) ∈ P ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ P.cardQuot = q ^ f := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Field (R15 ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R15 ⧸ P) := Fintype.ofFinite _
  have hc : P.cardQuot = Fintype.card (R15 ⧸ P) := by
    rw [Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨h1, h2⟩ := map_tk_card (Ideal.Quotient.mk P)
  rw [← hc] at h1 h2
  refine ⟨?_, ?_, h2⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hc]
    exact FiniteField.cast_card_eq_zero _

/-! ### (7c) The cofactors of `t_1 − t_c` in 31 -/

/-- The cofactors of `t_1 − t_c` in 31, for `c ≠ ±1` (computed with the class `Real` of
`experiments/path_x_real.py`; `t_c = t_(31−c)`). -/
def wt : Fin 31 → R15 :=
  ![⟨15, 42, 99, 54, 114, 65, 120, 119, 110, 29, 75, 117, 92, 84, 105⟩, 0,
    ⟨-5, -14, -33, -18, -38, -32, -40, -50, -47, -20, -25, -39, -41, -28, -35⟩,
    ⟨64, 49, 38, 1, 9, 50, 16, 20, 25, 8, 10, 28, 4, 36, 14⟩,
    ⟨-1, -9, -19, -16, -20, 6, -8, -10, 3, -4, -5, -14, -2, -18, -7⟩,
    ⟨11, 6, -8, -10, 3, -4, -5, -14, -2, -18, -7, -1, -9, 12, -16⟩,
    ⟨4, 5, 14, 2, 18, 7, 1, 9, -12, 16, -11, -6, 8, 10, -3⟩,
    ⟨21, 34, 27, 26, 17, 29, 13, 24, 30, 22, 12, 15, 11, 6, 23⟩,
    ⟨16, 20, -6, 8, 10, -3, 4, 5, 14, 2, 18, 7, 1, 9, 19⟩,
    ⟨-6, -23, -21, -34, -27, -26, -17, -29, -13, -24, -30, -22, -12, -15, -11⟩,
    ⟨-49, -38, -1, -9, -50, -16, -20, -25, -8, -10, -28, -4, -36, -14, -64⟩,
    ⟨27, 26, 17, 29, 13, 24, 30, 22, 12, 15, 42, 37, 23, 21, 3⟩,
    ⟨40, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7, 32⟩,
    ⟨-25, -8, -10, -28, -4, -5, -14, -2, -18, -7, -32, -40, -19, -16, -20⟩,
    ⟨-12, -15, -42, -37, -23, -21, -3, -27, -26, -17, -29, -13, -24, -30, -22⟩,
    ⟨20, 25, 39, 41, 28, 35, 5, 14, 33, 18, 38, 32, 40, 50, 47⟩,
    ⟨20, 25, 39, 41, 28, 35, 5, 14, 33, 18, 38, 32, 40, 50, 47⟩,
    ⟨-12, -15, -42, -37, -23, -21, -3, -27, -26, -17, -29, -13, -24, -30, -22⟩,
    ⟨-25, -8, -10, -28, -4, -5, -14, -2, -18, -7, -32, -40, -19, -16, -20⟩,
    ⟨40, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7, 32⟩,
    ⟨27, 26, 17, 29, 13, 24, 30, 22, 12, 15, 42, 37, 23, 21, 3⟩,
    ⟨-49, -38, -1, -9, -50, -16, -20, -25, -8, -10, -28, -4, -36, -14, -64⟩,
    ⟨-6, -23, -21, -34, -27, -26, -17, -29, -13, -24, -30, -22, -12, -15, -11⟩,
    ⟨16, 20, -6, 8, 10, -3, 4, 5, 14, 2, 18, 7, 1, 9, 19⟩,
    ⟨21, 34, 27, 26, 17, 29, 13, 24, 30, 22, 12, 15, 11, 6, 23⟩,
    ⟨4, 5, 14, 2, 18, 7, 1, 9, -12, 16, -11, -6, 8, 10, -3⟩,
    ⟨11, 6, -8, -10, 3, -4, -5, -14, -2, -18, -7, -1, -9, 12, -16⟩,
    ⟨-1, -9, -19, -16, -20, 6, -8, -10, 3, -4, -5, -14, -2, -18, -7⟩,
    ⟨64, 49, 38, 1, 9, 50, 16, 20, 25, 8, 10, 28, 4, 36, 14⟩,
    ⟨-5, -14, -33, -18, -38, -32, -40, -50, -47, -20, -25, -39, -41, -28, -35⟩, 0]

/-- **For `c ≠ ±1` modulo 31 the number `t_1 − t_c` divides 31.** -/
theorem tk_sub_mul_wt : ∀ c : Fin 31, c ≠ 1 → c ≠ 30 → (tk 1 - tk c) * wt c = 31 := by
  decide +kernel

/-! ### (7d) Ideals that contain a number of small norm -/

theorem cardQuot_dvd_of_mem {P : Ideal R15} {x : R15} (hx : x ∈ P) :
    P.cardQuot ∣ (Nm x).natAbs := by
  rw [← cardQuot_span_singleton]
  exact Fermat.Lattice.cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem P).2 hx)

/-- An ideal with at least `|Nm x|` residues that contains `x ≠ 0` is generated by `x`. -/
theorem isPrincipal_of_mem {P : Ideal R15} {x : R15} (hx : x ∈ P) (h0 : Nm x ≠ 0)
    (hle : (Nm x).natAbs ≤ P.cardQuot) : P.IsPrincipal := by
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h, Nm_zero])
  have h := Fermat.Lattice.eq_of_le_of_cardQuot_le ((Ideal.span_singleton_le_iff_mem P).2 hx)
    (mt Ideal.span_singleton_eq_bot.1 hx0) (by rw [cardQuot_span_singleton]; exact hle)
  exact ⟨⟨x, h.symm⟩⟩

/-- A prime ideal that contains the norm of `π` contains a conjugate of `π`: the norm is the
product of the fifteen conjugates. -/
theorem exists_conj_mem {P : Ideal R15} (hP : P.IsPrime) {π : R15} (h : ((Nm π : ℤ) : R15) ∈ P) :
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
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  rcases hP.mem_or_mem h with h | h
  · exact ⟨π, h, rfl⟩
  all_goals exact ⟨_, h, by simp only [Nm_sh]⟩

/-- A maximal ideal with at least `n` residues that contains the whole number `n = |Nm π|` is
principal: it is generated by a conjugate of `π`. -/
theorem isPrincipal_of_natCast_mem {P : Ideal R15} (hP : P.IsMaximal) (π : R15) (n : ℕ)
    (hn : (Nm π).natAbs = n) (hpos : 0 < n) (hmem : (n : R15) ∈ P) (hle : n ≤ P.cardQuot) :
    P.IsPrincipal := by
  have h : ((Nm π : ℤ) : R15) ∈ P := by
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

/-! ### (7e) Homomorphisms to a commutative ring

The homomorphisms to a commutative ring `A` that send `t₁` to `r`: the sequence `τ_0 = 2`,
`τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies `τ_a·τ_b = τ_(a+b) + τ_(a−b)` (`tauSeq_mul`),
which is the rule for the products `t_a·t_b`; if moreover `τ_16 = τ_15` it has `τ_(31−k) = τ_k`
(`tauSeq_fold`), and if `1 + τ_1 + … + τ_15 = 0` then `t_k ↦ τ_k` respects the rule for the
number one. So `phi` below respects sums, products and one. (The lemmas about `tauSeq` are
those of `Fermat/TwentyThree/Eleven/Units.lean`, proved again here: that file carries the units
for 23.) -/

/-- The sequence `τ_0 = 2`, `τ_1 = r`, `τ_(k+2) = r·τ_(k+1) − τ_k` in a commutative ring. -/
def tauSeq {A : Type*} [CommRing A] (r : A) : ℕ → A
  | 0 => 2
  | 1 => r
  | n + 2 => r * tauSeq r (n + 1) - tauSeq r n

theorem tauSeq_zero {A : Type*} [CommRing A] (r : A) : tauSeq r 0 = 2 := rfl

theorem tauSeq_one {A : Type*} [CommRing A] (r : A) : tauSeq r 1 = r := rfl

/-- **The rule of the products**: `τ_a · τ_b = τ_(a+b) + τ_(a−b)`, written with `a = d + b`. -/
theorem tauSeq_mul {A : Type*} [CommRing A] (r : A) :
    ∀ b d : ℕ, tauSeq r (d + b) * tauSeq r b = tauSeq r (d + b + b) + tauSeq r d
  | 0, d => by
    change tauSeq r d * 2 = tauSeq r d + tauSeq r d
    ring
  | 1, d => by
    have e : tauSeq r (d + 1 + 1) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    rw [e, tauSeq_one]
    ring
  | b + 2, d => by
    have h1 : tauSeq r (d + (b + 2)) * tauSeq r (b + 1) =
        tauSeq r (d + (b + 2) + (b + 1)) + tauSeq r (d + 1) := by
      have h := tauSeq_mul r (b + 1) (d + 1)
      rw [show d + 1 + (b + 1) = d + (b + 2) by omega] at h
      exact h
    have h0 : tauSeq r (d + (b + 2)) * tauSeq r b =
        tauSeq r (d + (b + 2) + b) + tauSeq r (d + 2) := by
      have h := tauSeq_mul r b (d + 2)
      rw [show d + 2 + b = d + (b + 2) by omega] at h
      exact h
    have e1 : tauSeq r (b + 2) = r * tauSeq r (b + 1) - tauSeq r b := rfl
    have e2 : tauSeq r (d + (b + 2) + (b + 2)) =
        r * tauSeq r (d + (b + 2) + (b + 1)) - tauSeq r (d + (b + 2) + b) := rfl
    have e3 : tauSeq r (d + 2) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    linear_combination tauSeq r (d + (b + 2)) * e1 + r * h1 - h0 - e2 - e3

/-- If the sequence turns round between the fifteenth and the sixteenth term, it runs backwards
from there: `τ_(31−k) = τ_k`. -/
theorem tauSeq_fold {A : Type*} [CommRing A] (r : A) (f16 : tauSeq r 16 = tauSeq r 15) :
    tauSeq r 17 = tauSeq r 14 ∧ tauSeq r 18 = tauSeq r 13 ∧ tauSeq r 19 = tauSeq r 12 ∧
      tauSeq r 20 = tauSeq r 11 ∧ tauSeq r 21 = tauSeq r 10 ∧ tauSeq r 22 = tauSeq r 9 ∧
      tauSeq r 23 = tauSeq r 8 ∧ tauSeq r 24 = tauSeq r 7 ∧ tauSeq r 25 = tauSeq r 6 ∧
      tauSeq r 26 = tauSeq r 5 ∧ tauSeq r 27 = tauSeq r 4 ∧ tauSeq r 28 = tauSeq r 3 ∧
      tauSeq r 29 = tauSeq r 2 ∧ tauSeq r 30 = tauSeq r 1 := by
  have r3 : tauSeq r 3 = r * tauSeq r 2 - tauSeq r 1 := rfl
  have r4 : tauSeq r 4 = r * tauSeq r 3 - tauSeq r 2 := rfl
  have r5 : tauSeq r 5 = r * tauSeq r 4 - tauSeq r 3 := rfl
  have r6 : tauSeq r 6 = r * tauSeq r 5 - tauSeq r 4 := rfl
  have r7 : tauSeq r 7 = r * tauSeq r 6 - tauSeq r 5 := rfl
  have r8 : tauSeq r 8 = r * tauSeq r 7 - tauSeq r 6 := rfl
  have r9 : tauSeq r 9 = r * tauSeq r 8 - tauSeq r 7 := rfl
  have r10 : tauSeq r 10 = r * tauSeq r 9 - tauSeq r 8 := rfl
  have r11 : tauSeq r 11 = r * tauSeq r 10 - tauSeq r 9 := rfl
  have r12 : tauSeq r 12 = r * tauSeq r 11 - tauSeq r 10 := rfl
  have r13 : tauSeq r 13 = r * tauSeq r 12 - tauSeq r 11 := rfl
  have r14 : tauSeq r 14 = r * tauSeq r 13 - tauSeq r 12 := rfl
  have r15 : tauSeq r 15 = r * tauSeq r 14 - tauSeq r 13 := rfl
  have r16 : tauSeq r 16 = r * tauSeq r 15 - tauSeq r 14 := rfl
  have r17 : tauSeq r 17 = r * tauSeq r 16 - tauSeq r 15 := rfl
  have r18 : tauSeq r 18 = r * tauSeq r 17 - tauSeq r 16 := rfl
  have r19 : tauSeq r 19 = r * tauSeq r 18 - tauSeq r 17 := rfl
  have r20 : tauSeq r 20 = r * tauSeq r 19 - tauSeq r 18 := rfl
  have r21 : tauSeq r 21 = r * tauSeq r 20 - tauSeq r 19 := rfl
  have r22 : tauSeq r 22 = r * tauSeq r 21 - tauSeq r 20 := rfl
  have r23 : tauSeq r 23 = r * tauSeq r 22 - tauSeq r 21 := rfl
  have r24 : tauSeq r 24 = r * tauSeq r 23 - tauSeq r 22 := rfl
  have r25 : tauSeq r 25 = r * tauSeq r 24 - tauSeq r 23 := rfl
  have r26 : tauSeq r 26 = r * tauSeq r 25 - tauSeq r 24 := rfl
  have r27 : tauSeq r 27 = r * tauSeq r 26 - tauSeq r 25 := rfl
  have r28 : tauSeq r 28 = r * tauSeq r 27 - tauSeq r 26 := rfl
  have r29 : tauSeq r 29 = r * tauSeq r 28 - tauSeq r 27 := rfl
  have r30 : tauSeq r 30 = r * tauSeq r 29 - tauSeq r 28 := rfl
  have f17 : tauSeq r 17 = tauSeq r 14 := by linear_combination r17 - r16 + r * f16 + f16
  have f18 : tauSeq r 18 = tauSeq r 13 := by
    linear_combination r18 - r15 + r * f17 - f16
  have f19 : tauSeq r 19 = tauSeq r 12 := by
    linear_combination r19 - r14 + r * f18 - f17
  have f20 : tauSeq r 20 = tauSeq r 11 := by
    linear_combination r20 - r13 + r * f19 - f18
  have f21 : tauSeq r 21 = tauSeq r 10 := by
    linear_combination r21 - r12 + r * f20 - f19
  have f22 : tauSeq r 22 = tauSeq r 9 := by
    linear_combination r22 - r11 + r * f21 - f20
  have f23 : tauSeq r 23 = tauSeq r 8 := by
    linear_combination r23 - r10 + r * f22 - f21
  have f24 : tauSeq r 24 = tauSeq r 7 := by
    linear_combination r24 - r9 + r * f23 - f22
  have f25 : tauSeq r 25 = tauSeq r 6 := by
    linear_combination r25 - r8 + r * f24 - f23
  have f26 : tauSeq r 26 = tauSeq r 5 := by
    linear_combination r26 - r7 + r * f25 - f24
  have f27 : tauSeq r 27 = tauSeq r 4 := by
    linear_combination r27 - r6 + r * f26 - f25
  have f28 : tauSeq r 28 = tauSeq r 3 := by
    linear_combination r28 - r5 + r * f27 - f26
  have f29 : tauSeq r 29 = tauSeq r 2 := by
    linear_combination r29 - r4 + r * f28 - f27
  have f30 : tauSeq r 30 = tauSeq r 1 := by
    linear_combination r30 - r3 + r * f29 - f28
  exact ⟨f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩

/-- The map `t_k ↦ τ k` on the fifteen components, which belong to `t₁`, `t₃`, `t₉`, `t₄`, `t₁₂`,
`t₅`, `t₁₅`, `t₁₄`, `t₁₁`, `t₂`, `t₆`, `t₁₃`, `t₈`, `t₇`, `t₁₀` in this order. -/
def phi {A : Type*} [CommRing A] (τ : ℕ → A) (x : R15) : A :=
  x.x0 * τ 1 + x.x1 * τ 3 + x.x2 * τ 9 + x.x3 * τ 4 + x.x4 * τ 12 + x.x5 * τ 5 + x.x6 * τ 15 +
    x.x7 * τ 14 + x.x8 * τ 11 + x.x9 * τ 2 + x.x10 * τ 6 + x.x11 * τ 13 + x.x12 * τ 8 +
    x.x13 * τ 7 + x.x14 * τ 10

theorem phi_zero {A : Type*} [CommRing A] (τ : ℕ → A) : phi τ 0 = 0 := by
  simp only [phi, zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6, zero_x7, zero_x8,
    zero_x9, zero_x10, zero_x11, zero_x12, zero_x13, zero_x14, Int.cast_zero, zero_mul, add_zero]

theorem phi_add {A : Type*} [CommRing A] (τ : ℕ → A) (x y : R15) :
    phi τ (x + y) = phi τ x + phi τ y := by
  simp only [phi, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, add_x9,
    add_x10, add_x11, add_x12, add_x13, add_x14]
  push_cast
  ring

/-- `phi` sends one to one, because one is `−t₁ − … − t₁₅`. -/
theorem phi_one {A : Type*} [CommRing A] (τ : ℕ → A)
    (hsum : 1 + τ 1 + τ 2 + τ 3 + τ 4 + τ 5 + τ 6 + τ 7 + τ 8 + τ 9 + τ 10 + τ 11 + τ 12 + τ 13 +
      τ 14 + τ 15 = 0) : phi τ 1 = 1 := by
  simp only [phi, one_x0, one_x1, one_x2, one_x3, one_x4, one_x5, one_x6, one_x7, one_x8, one_x9,
    one_x10, one_x11, one_x12, one_x13, one_x14]
  push_cast
  linear_combination -hsum

/-- **`phi` respects products.** The difference `phi (x * y) − phi x * phi y` is a combination,
with the products of a component of `x` and a component of `y` as coefficients, of the 120
relations `τ_a·τ_b = τ_(a+b) + τ_(b−a)` (`1 ≤ a ≤ b ≤ 15`), of the relations `τ_k = τ_(31−k)`,
of `τ_0 = 2` and of `1 + τ_1 + … + τ_15 = 0`. (The combination was written by a script, as the
one for eleven components in `Fermat/TwentyThree/Eleven/Units.lean`.) -/
theorem phi_mul {A : Type*} [CommRing A] (τ : ℕ → A) (h0 : τ 0 = 2)
    (hmul : ∀ b d : ℕ, τ (d + b) * τ b = τ (d + b + b) + τ d)
    (f16 : τ 16 = τ 15) (f17 : τ 17 = τ 14) (f18 : τ 18 = τ 13) (f19 : τ 19 = τ 12)
    (f20 : τ 20 = τ 11) (f21 : τ 21 = τ 10) (f22 : τ 22 = τ 9) (f23 : τ 23 = τ 8) (f24 : τ 24 = τ 7)
    (f25 : τ 25 = τ 6) (f26 : τ 26 = τ 5) (f27 : τ 27 = τ 4) (f28 : τ 28 = τ 3) (f29 : τ 29 = τ 2)
    (f30 : τ 30 = τ 1)
    (hsum : 1 + τ 1 + τ 2 + τ 3 + τ 4 + τ 5 + τ 6 + τ 7 + τ 8 + τ 9 + τ 10 + τ 11 + τ 12 + τ 13 +
      τ 14 + τ 15 = 0) (x y : R15) :
    phi τ (x * y) = phi τ x * phi τ y := by
  have m1_1 : τ 1 * τ 1 = τ 2 + τ 0 := hmul 1 0
  have m1_2 : τ 2 * τ 1 = τ 3 + τ 1 := hmul 1 1
  have m1_3 : τ 3 * τ 1 = τ 4 + τ 2 := hmul 1 2
  have m1_4 : τ 4 * τ 1 = τ 5 + τ 3 := hmul 1 3
  have m1_5 : τ 5 * τ 1 = τ 6 + τ 4 := hmul 1 4
  have m1_6 : τ 6 * τ 1 = τ 7 + τ 5 := hmul 1 5
  have m1_7 : τ 7 * τ 1 = τ 8 + τ 6 := hmul 1 6
  have m1_8 : τ 8 * τ 1 = τ 9 + τ 7 := hmul 1 7
  have m1_9 : τ 9 * τ 1 = τ 10 + τ 8 := hmul 1 8
  have m1_10 : τ 10 * τ 1 = τ 11 + τ 9 := hmul 1 9
  have m1_11 : τ 11 * τ 1 = τ 12 + τ 10 := hmul 1 10
  have m1_12 : τ 12 * τ 1 = τ 13 + τ 11 := hmul 1 11
  have m1_13 : τ 13 * τ 1 = τ 14 + τ 12 := hmul 1 12
  have m1_14 : τ 14 * τ 1 = τ 15 + τ 13 := hmul 1 13
  have m1_15 : τ 15 * τ 1 = τ 16 + τ 14 := hmul 1 14
  have m2_2 : τ 2 * τ 2 = τ 4 + τ 0 := hmul 2 0
  have m2_3 : τ 3 * τ 2 = τ 5 + τ 1 := hmul 2 1
  have m2_4 : τ 4 * τ 2 = τ 6 + τ 2 := hmul 2 2
  have m2_5 : τ 5 * τ 2 = τ 7 + τ 3 := hmul 2 3
  have m2_6 : τ 6 * τ 2 = τ 8 + τ 4 := hmul 2 4
  have m2_7 : τ 7 * τ 2 = τ 9 + τ 5 := hmul 2 5
  have m2_8 : τ 8 * τ 2 = τ 10 + τ 6 := hmul 2 6
  have m2_9 : τ 9 * τ 2 = τ 11 + τ 7 := hmul 2 7
  have m2_10 : τ 10 * τ 2 = τ 12 + τ 8 := hmul 2 8
  have m2_11 : τ 11 * τ 2 = τ 13 + τ 9 := hmul 2 9
  have m2_12 : τ 12 * τ 2 = τ 14 + τ 10 := hmul 2 10
  have m2_13 : τ 13 * τ 2 = τ 15 + τ 11 := hmul 2 11
  have m2_14 : τ 14 * τ 2 = τ 16 + τ 12 := hmul 2 12
  have m2_15 : τ 15 * τ 2 = τ 17 + τ 13 := hmul 2 13
  have m3_3 : τ 3 * τ 3 = τ 6 + τ 0 := hmul 3 0
  have m3_4 : τ 4 * τ 3 = τ 7 + τ 1 := hmul 3 1
  have m3_5 : τ 5 * τ 3 = τ 8 + τ 2 := hmul 3 2
  have m3_6 : τ 6 * τ 3 = τ 9 + τ 3 := hmul 3 3
  have m3_7 : τ 7 * τ 3 = τ 10 + τ 4 := hmul 3 4
  have m3_8 : τ 8 * τ 3 = τ 11 + τ 5 := hmul 3 5
  have m3_9 : τ 9 * τ 3 = τ 12 + τ 6 := hmul 3 6
  have m3_10 : τ 10 * τ 3 = τ 13 + τ 7 := hmul 3 7
  have m3_11 : τ 11 * τ 3 = τ 14 + τ 8 := hmul 3 8
  have m3_12 : τ 12 * τ 3 = τ 15 + τ 9 := hmul 3 9
  have m3_13 : τ 13 * τ 3 = τ 16 + τ 10 := hmul 3 10
  have m3_14 : τ 14 * τ 3 = τ 17 + τ 11 := hmul 3 11
  have m3_15 : τ 15 * τ 3 = τ 18 + τ 12 := hmul 3 12
  have m4_4 : τ 4 * τ 4 = τ 8 + τ 0 := hmul 4 0
  have m4_5 : τ 5 * τ 4 = τ 9 + τ 1 := hmul 4 1
  have m4_6 : τ 6 * τ 4 = τ 10 + τ 2 := hmul 4 2
  have m4_7 : τ 7 * τ 4 = τ 11 + τ 3 := hmul 4 3
  have m4_8 : τ 8 * τ 4 = τ 12 + τ 4 := hmul 4 4
  have m4_9 : τ 9 * τ 4 = τ 13 + τ 5 := hmul 4 5
  have m4_10 : τ 10 * τ 4 = τ 14 + τ 6 := hmul 4 6
  have m4_11 : τ 11 * τ 4 = τ 15 + τ 7 := hmul 4 7
  have m4_12 : τ 12 * τ 4 = τ 16 + τ 8 := hmul 4 8
  have m4_13 : τ 13 * τ 4 = τ 17 + τ 9 := hmul 4 9
  have m4_14 : τ 14 * τ 4 = τ 18 + τ 10 := hmul 4 10
  have m4_15 : τ 15 * τ 4 = τ 19 + τ 11 := hmul 4 11
  have m5_5 : τ 5 * τ 5 = τ 10 + τ 0 := hmul 5 0
  have m5_6 : τ 6 * τ 5 = τ 11 + τ 1 := hmul 5 1
  have m5_7 : τ 7 * τ 5 = τ 12 + τ 2 := hmul 5 2
  have m5_8 : τ 8 * τ 5 = τ 13 + τ 3 := hmul 5 3
  have m5_9 : τ 9 * τ 5 = τ 14 + τ 4 := hmul 5 4
  have m5_10 : τ 10 * τ 5 = τ 15 + τ 5 := hmul 5 5
  have m5_11 : τ 11 * τ 5 = τ 16 + τ 6 := hmul 5 6
  have m5_12 : τ 12 * τ 5 = τ 17 + τ 7 := hmul 5 7
  have m5_13 : τ 13 * τ 5 = τ 18 + τ 8 := hmul 5 8
  have m5_14 : τ 14 * τ 5 = τ 19 + τ 9 := hmul 5 9
  have m5_15 : τ 15 * τ 5 = τ 20 + τ 10 := hmul 5 10
  have m6_6 : τ 6 * τ 6 = τ 12 + τ 0 := hmul 6 0
  have m6_7 : τ 7 * τ 6 = τ 13 + τ 1 := hmul 6 1
  have m6_8 : τ 8 * τ 6 = τ 14 + τ 2 := hmul 6 2
  have m6_9 : τ 9 * τ 6 = τ 15 + τ 3 := hmul 6 3
  have m6_10 : τ 10 * τ 6 = τ 16 + τ 4 := hmul 6 4
  have m6_11 : τ 11 * τ 6 = τ 17 + τ 5 := hmul 6 5
  have m6_12 : τ 12 * τ 6 = τ 18 + τ 6 := hmul 6 6
  have m6_13 : τ 13 * τ 6 = τ 19 + τ 7 := hmul 6 7
  have m6_14 : τ 14 * τ 6 = τ 20 + τ 8 := hmul 6 8
  have m6_15 : τ 15 * τ 6 = τ 21 + τ 9 := hmul 6 9
  have m7_7 : τ 7 * τ 7 = τ 14 + τ 0 := hmul 7 0
  have m7_8 : τ 8 * τ 7 = τ 15 + τ 1 := hmul 7 1
  have m7_9 : τ 9 * τ 7 = τ 16 + τ 2 := hmul 7 2
  have m7_10 : τ 10 * τ 7 = τ 17 + τ 3 := hmul 7 3
  have m7_11 : τ 11 * τ 7 = τ 18 + τ 4 := hmul 7 4
  have m7_12 : τ 12 * τ 7 = τ 19 + τ 5 := hmul 7 5
  have m7_13 : τ 13 * τ 7 = τ 20 + τ 6 := hmul 7 6
  have m7_14 : τ 14 * τ 7 = τ 21 + τ 7 := hmul 7 7
  have m7_15 : τ 15 * τ 7 = τ 22 + τ 8 := hmul 7 8
  have m8_8 : τ 8 * τ 8 = τ 16 + τ 0 := hmul 8 0
  have m8_9 : τ 9 * τ 8 = τ 17 + τ 1 := hmul 8 1
  have m8_10 : τ 10 * τ 8 = τ 18 + τ 2 := hmul 8 2
  have m8_11 : τ 11 * τ 8 = τ 19 + τ 3 := hmul 8 3
  have m8_12 : τ 12 * τ 8 = τ 20 + τ 4 := hmul 8 4
  have m8_13 : τ 13 * τ 8 = τ 21 + τ 5 := hmul 8 5
  have m8_14 : τ 14 * τ 8 = τ 22 + τ 6 := hmul 8 6
  have m8_15 : τ 15 * τ 8 = τ 23 + τ 7 := hmul 8 7
  have m9_9 : τ 9 * τ 9 = τ 18 + τ 0 := hmul 9 0
  have m9_10 : τ 10 * τ 9 = τ 19 + τ 1 := hmul 9 1
  have m9_11 : τ 11 * τ 9 = τ 20 + τ 2 := hmul 9 2
  have m9_12 : τ 12 * τ 9 = τ 21 + τ 3 := hmul 9 3
  have m9_13 : τ 13 * τ 9 = τ 22 + τ 4 := hmul 9 4
  have m9_14 : τ 14 * τ 9 = τ 23 + τ 5 := hmul 9 5
  have m9_15 : τ 15 * τ 9 = τ 24 + τ 6 := hmul 9 6
  have m10_10 : τ 10 * τ 10 = τ 20 + τ 0 := hmul 10 0
  have m10_11 : τ 11 * τ 10 = τ 21 + τ 1 := hmul 10 1
  have m10_12 : τ 12 * τ 10 = τ 22 + τ 2 := hmul 10 2
  have m10_13 : τ 13 * τ 10 = τ 23 + τ 3 := hmul 10 3
  have m10_14 : τ 14 * τ 10 = τ 24 + τ 4 := hmul 10 4
  have m10_15 : τ 15 * τ 10 = τ 25 + τ 5 := hmul 10 5
  have m11_11 : τ 11 * τ 11 = τ 22 + τ 0 := hmul 11 0
  have m11_12 : τ 12 * τ 11 = τ 23 + τ 1 := hmul 11 1
  have m11_13 : τ 13 * τ 11 = τ 24 + τ 2 := hmul 11 2
  have m11_14 : τ 14 * τ 11 = τ 25 + τ 3 := hmul 11 3
  have m11_15 : τ 15 * τ 11 = τ 26 + τ 4 := hmul 11 4
  have m12_12 : τ 12 * τ 12 = τ 24 + τ 0 := hmul 12 0
  have m12_13 : τ 13 * τ 12 = τ 25 + τ 1 := hmul 12 1
  have m12_14 : τ 14 * τ 12 = τ 26 + τ 2 := hmul 12 2
  have m12_15 : τ 15 * τ 12 = τ 27 + τ 3 := hmul 12 3
  have m13_13 : τ 13 * τ 13 = τ 26 + τ 0 := hmul 13 0
  have m13_14 : τ 14 * τ 13 = τ 27 + τ 1 := hmul 13 1
  have m13_15 : τ 15 * τ 13 = τ 28 + τ 2 := hmul 13 2
  have m14_14 : τ 14 * τ 14 = τ 28 + τ 0 := hmul 14 0
  have m14_15 : τ 15 * τ 14 = τ 29 + τ 1 := hmul 14 1
  have m15_15 : τ 15 * τ 15 = τ 30 + τ 0 := hmul 15 0
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := x
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := y
  simp only [phi, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7, mul_x8, mul_x9,
    mul_x10, mul_x11, mul_x12, mul_x13, mul_x14]
  push_cast
  generalize ((a0 : ℤ) : A) = p0
  generalize ((a1 : ℤ) : A) = p1
  generalize ((a2 : ℤ) : A) = p2
  generalize ((a3 : ℤ) : A) = p3
  generalize ((a4 : ℤ) : A) = p4
  generalize ((a5 : ℤ) : A) = p5
  generalize ((a6 : ℤ) : A) = p6
  generalize ((a7 : ℤ) : A) = p7
  generalize ((a8 : ℤ) : A) = p8
  generalize ((a9 : ℤ) : A) = p9
  generalize ((a10 : ℤ) : A) = p10
  generalize ((a11 : ℤ) : A) = p11
  generalize ((a12 : ℤ) : A) = p12
  generalize ((a13 : ℤ) : A) = p13
  generalize ((a14 : ℤ) : A) = p14
  generalize ((b0 : ℤ) : A) = q0
  generalize ((b1 : ℤ) : A) = q1
  generalize ((b2 : ℤ) : A) = q2
  generalize ((b3 : ℤ) : A) = q3
  generalize ((b4 : ℤ) : A) = q4
  generalize ((b5 : ℤ) : A) = q5
  generalize ((b6 : ℤ) : A) = q6
  generalize ((b7 : ℤ) : A) = q7
  generalize ((b8 : ℤ) : A) = q8
  generalize ((b9 : ℤ) : A) = q9
  generalize ((b10 : ℤ) : A) = q10
  generalize ((b11 : ℤ) : A) = q11
  generalize ((b12 : ℤ) : A) = q12
  generalize ((b13 : ℤ) : A) = q13
  generalize ((b14 : ℤ) : A) = q14
  linear_combination -p0 * q0 * m1_1 - (p0 * q9 + p9 * q0) * m1_2 - (p0 * q1 + p1 * q0) * m1_3 -
    (p0 * q3 + p3 * q0) * m1_4 - (p0 * q5 + p5 * q0) * m1_5 - (p0 * q10 + p10 * q0) * m1_6 - (p0 *
    q13 + p13 * q0) * m1_7 - (p0 * q12 + p12 * q0) * m1_8 - (p0 * q2 + p2 * q0) * m1_9 - (p0 * q14 +
    p14 * q0) * m1_10 - (p0 * q8 + p8 * q0) * m1_11 - (p0 * q4 + p4 * q0) * m1_12 - (p0 * q11 +
    p11 * q0) * m1_13 - (p0 * q7 + p7 * q0) * m1_14 - (p0 * q6 + p6 * q0) * m1_15 - p9 * q9 * m2_2 -
    (p9 * q1 + p1 * q9) * m2_3 - (p9 * q3 + p3 * q9) * m2_4 - (p9 * q5 + p5 * q9) * m2_5 - (p9 *
    q10 + p10 * q9) * m2_6 - (p9 * q13 + p13 * q9) * m2_7 - (p9 * q12 + p12 * q9) * m2_8 - (p9 *
    q2 + p2 * q9) * m2_9 - (p9 * q14 + p14 * q9) * m2_10 - (p9 * q8 + p8 * q9) * m2_11 - (p9 * q4 +
    p4 * q9) * m2_12 - (p9 * q11 + p11 * q9) * m2_13 - (p9 * q7 + p7 * q9) * m2_14 - (p9 * q6 + p6 *
    q9) * m2_15 - p1 * q1 * m3_3 - (p1 * q3 + p3 * q1) * m3_4 - (p1 * q5 + p5 * q1) * m3_5 - (p1 *
    q10 + p10 * q1) * m3_6 - (p1 * q13 + p13 * q1) * m3_7 - (p1 * q12 + p12 * q1) * m3_8 - (p1 *
    q2 + p2 * q1) * m3_9 - (p1 * q14 + p14 * q1) * m3_10 - (p1 * q8 + p8 * q1) * m3_11 - (p1 * q4 +
    p4 * q1) * m3_12 - (p1 * q11 + p11 * q1) * m3_13 - (p1 * q7 + p7 * q1) * m3_14 - (p1 * q6 + p6 *
    q1) * m3_15 - p3 * q3 * m4_4 - (p3 * q5 + p5 * q3) * m4_5 - (p3 * q10 + p10 * q3) * m4_6 - (p3 *
    q13 + p13 * q3) * m4_7 - (p3 * q12 + p12 * q3) * m4_8 - (p3 * q2 + p2 * q3) * m4_9 - (p3 * q14 +
    p14 * q3) * m4_10 - (p3 * q8 + p8 * q3) * m4_11 - (p3 * q4 + p4 * q3) * m4_12 - (p3 * q11 +
    p11 * q3) * m4_13 - (p3 * q7 + p7 * q3) * m4_14 - (p3 * q6 + p6 * q3) * m4_15 - p5 * q5 * m5_5 -
    (p5 * q10 + p10 * q5) * m5_6 - (p5 * q13 + p13 * q5) * m5_7 - (p5 * q12 + p12 * q5) * m5_8 -
    (p5 * q2 + p2 * q5) * m5_9 - (p5 * q14 + p14 * q5) * m5_10 - (p5 * q8 + p8 * q5) * m5_11 - (p5 *
    q4 + p4 * q5) * m5_12 - (p5 * q11 + p11 * q5) * m5_13 - (p5 * q7 + p7 * q5) * m5_14 - (p5 * q6 +
    p6 * q5) * m5_15 - p10 * q10 * m6_6 - (p10 * q13 + p13 * q10) * m6_7 - (p10 * q12 + p12 * q10) *
    m6_8 - (p10 * q2 + p2 * q10) * m6_9 - (p10 * q14 + p14 * q10) * m6_10 - (p10 * q8 + p8 * q10) *
    m6_11 - (p10 * q4 + p4 * q10) * m6_12 - (p10 * q11 + p11 * q10) * m6_13 - (p10 * q7 + p7 *
    q10) * m6_14 - (p10 * q6 + p6 * q10) * m6_15 - p13 * q13 * m7_7 - (p13 * q12 + p12 * q13) *
    m7_8 - (p13 * q2 + p2 * q13) * m7_9 - (p13 * q14 + p14 * q13) * m7_10 - (p13 * q8 + p8 * q13) *
    m7_11 - (p13 * q4 + p4 * q13) * m7_12 - (p13 * q11 + p11 * q13) * m7_13 - (p13 * q7 + p7 *
    q13) * m7_14 - (p13 * q6 + p6 * q13) * m7_15 - p12 * q12 * m8_8 - (p12 * q2 + p2 * q12) * m8_9 -
    (p12 * q14 + p14 * q12) * m8_10 - (p12 * q8 + p8 * q12) * m8_11 - (p12 * q4 + p4 * q12) *
    m8_12 - (p12 * q11 + p11 * q12) * m8_13 - (p12 * q7 + p7 * q12) * m8_14 - (p12 * q6 + p6 *
    q12) * m8_15 - p2 * q2 * m9_9 - (p2 * q14 + p14 * q2) * m9_10 - (p2 * q8 + p8 * q2) * m9_11 -
    (p2 * q4 + p4 * q2) * m9_12 - (p2 * q11 + p11 * q2) * m9_13 - (p2 * q7 + p7 * q2) * m9_14 -
    (p2 * q6 + p6 * q2) * m9_15 - p14 * q14 * m10_10 - (p14 * q8 + p8 * q14) * m10_11 - (p14 * q4 +
    p4 * q14) * m10_12 - (p14 * q11 + p11 * q14) * m10_13 - (p14 * q7 + p7 * q14) * m10_14 - (p14 *
    q6 + p6 * q14) * m10_15 - p8 * q8 * m11_11 - (p8 * q4 + p4 * q8) * m11_12 - (p8 * q11 + p11 *
    q8) * m11_13 - (p8 * q7 + p7 * q8) * m11_14 - (p8 * q6 + p6 * q8) * m11_15 - p4 * q4 * m12_12 -
    (p4 * q11 + p11 * q4) * m12_13 - (p4 * q7 + p7 * q4) * m12_14 - (p4 * q6 + p6 * q4) * m12_15 -
    p11 * q11 * m13_13 - (p11 * q7 + p7 * q11) * m13_14 - (p11 * q6 + p6 * q11) * m13_15 - p7 * q7 *
    m14_14 - (p7 * q6 + p6 * q7) * m14_15 - p6 * q6 * m15_15 - (p0 * q6 + p1 * q11 + p2 * q13 + p3 *
    q4 + p4 * q3 + p5 * q8 + p6 * q0 + p7 * q9 + p8 * q5 + p9 * q7 + p10 * q14 + p11 * q1 + p12 *
    q12 + p13 * q2 + p14 * q10) * f16 - (p1 * q7 + p2 * q12 + p3 * q11 + p4 * q5 + p5 * q4 + p6 *
    q9 + p7 * q1 + p8 * q10 + p9 * q6 + p10 * q8 + p11 * q3 + p12 * q2 + p13 * q14 + p14 * q13) *
    f17 - (p1 * q6 + p2 * q2 + p3 * q7 + p4 * q10 + p5 * q11 + p6 * q1 + p7 * q3 + p8 * q13 + p10 *
    q4 + p11 * q5 + p12 * q14 + p13 * q8 + p14 * q12) * f18 - (p2 * q14 + p3 * q6 + p4 * q13 + p5 *
    q7 + p6 * q3 + p7 * q5 + p8 * q12 + p10 * q11 + p11 * q10 + p12 * q8 + p13 * q4 + p14 * q2) *
    f19 - (p2 * q8 + p4 * q12 + p5 * q6 + p6 * q5 + p7 * q10 + p8 * q2 + p10 * q7 + p11 * q13 +
    p12 * q4 + p13 * q11 + p14 * q14) * f20 - (p2 * q4 + p4 * q2 + p6 * q10 + p7 * q13 + p8 * q14 +
    p10 * q6 + p11 * q12 + p12 * q11 + p13 * q7 + p14 * q8) * f21 - (p2 * q11 + p4 * q14 + p6 *
    q13 + p7 * q12 + p8 * q8 + p11 * q2 + p12 * q7 + p13 * q6 + p14 * q4) * f22 - (p2 * q7 + p4 *
    q8 + p6 * q12 + p7 * q2 + p8 * q4 + p11 * q14 + p12 * q6 + p14 * q11) * f23 - (p2 * q6 + p4 *
    q4 + p6 * q2 + p7 * q14 + p8 * q11 + p11 * q8 + p14 * q7) * f24 - (p4 * q11 + p6 * q14 + p7 *
    q8 + p8 * q7 + p11 * q4 + p14 * q6) * f25 - (p4 * q7 + p6 * q8 + p7 * q4 + p8 * q6 + p11 *
    q11) * f26 - (p4 * q6 + p6 * q4 + p7 * q11 + p11 * q7) * f27 - (p6 * q11 + p7 * q7 + p11 * q6) *
    f28 - (p6 * q7 + p7 * q6) * f29 - (p6 * q6) * f30 - 2 * (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3 +
    p4 * q4 + p5 * q5 + p6 * q6 + p7 * q7 + p8 * q8 + p9 * q9 + p10 * q10 + p11 * q11 + p12 * q12 +
    p13 * q13 + p14 * q14) * hsum - (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4 + p5 * q5 +
    p6 * q6 + p7 * q7 + p8 * q8 + p9 * q9 + p10 * q10 + p11 * q11 + p12 * q12 + p13 * q13 + p14 *
    q14) * h0

/-- **The ring homomorphism that sends `t₁` to `r`**, for `r` with `τ_16 = τ_15` and
`1 + τ_1 + … + τ_15 = 0`. -/
def phiHom {A : Type*} [CommRing A] (r : A) (f16 : tauSeq r 16 = tauSeq r 15)
    (hsum : 1 + tauSeq r 1 + tauSeq r 2 + tauSeq r 3 + tauSeq r 4 + tauSeq r 5 + tauSeq r 6 +
      tauSeq r 7 + tauSeq r 8 + tauSeq r 9 + tauSeq r 10 + tauSeq r 11 + tauSeq r 12 + tauSeq r 13 +
      tauSeq r 14 + tauSeq r 15 = 0) : R15 →+* A where
  toFun := phi (tauSeq r)
  map_one' := phi_one _ hsum
  map_mul' := by
    obtain ⟨f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩ := tauSeq_fold r
      f16
    exact phi_mul _ (tauSeq_zero r) (tauSeq_mul r) f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
      f28 f29 f30 hsum
  map_zero' := phi_zero _
  map_add' := phi_add _

/-! ### (7f) The check `normIs` of the table is sound

`PrimeCheck.lean` writes its arithmetic with `Nat.add`, `Nat.mul`, `Nat.land`, … directly. The
first lemmas read these as the usual operations. -/

theorem nat_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nat_pow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem nat_shr (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nat_shl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem lo40_eq (x : ℕ) : lo40 x = x % 2 ^ 40 := Nat.and_two_pow_sub_one_eq_mod x 40

/-! #### The middle digit of a product -/

/-- The number with the digits `ys` to the base `2^40`, the lowest first. -/
def zval : List ℕ → ℕ
  | [] => 0
  | y :: ys => y + 2 ^ 40 * zval ys

/-- The number with the digits `as` to the base `2^40`, the highest first. -/
def rval : List ℕ → ℕ
  | [] => 0
  | a :: as => a * (2 ^ 40) ^ as.length + rval as

/-- The sum of the products of the entries of two lists. -/
def dot {S : Type*} [Add S] [Mul S] [Zero S] : List S → List S → S
  | y :: ys, a :: as => y * a + dot ys as
  | _, _ => 0

theorem rval_le : ∀ as : List ℕ, (∀ a ∈ as, a < 2 ^ 28) →
    2 ^ 40 * rval as ≤ 2 ^ 29 * (2 ^ 40) ^ as.length
  | [], _ => by simp [rval]
  | a :: as, h => by
    have ha : a < 2 ^ 28 := h a List.mem_cons_self
    have ih := rval_le as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 : a * (2 ^ 40) ^ as.length ≤ 2 ^ 28 * (2 ^ 40) ^ as.length :=
      Nat.mul_le_mul_right _ ha.le
    simp only [rval, List.length_cons]
    rw [pow_succ ((2 : ℕ) ^ 40) as.length]
    generalize ((2 : ℕ) ^ 40) ^ as.length = W at ih h1 ⊢
    generalize a * W = aW at h1 ⊢
    omega

theorem dot_le : ∀ ys as : List ℕ, (∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ 28) →
    dot ys as ≤ 15 * 2 ^ 28 * as.length
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | y :: ys, a :: as, hy, ha => by
    have ih := dot_le ys as (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have h1 : y * a ≤ 15 * 2 ^ 28 :=
      Nat.mul_le_mul (hy y List.mem_cons_self) (ha a List.mem_cons_self).le
    simp only [dot, List.length_cons]
    omega

/-- The product of `Z = Σ y_i·B^i` and `R = Σ a_i·B^(n−1−i)` (`B = 2^40`, `n` digits each, the
`y_i` at most 15 and the `a_i` below `2^28`) is `L + B^(n−1)·Σ y_i·a_i + B^n·H` with a small `L`:
the terms `y_i·a_l·B^(n−1+i−l)` with `i < l`, `i = l`, `i > l`. Everything is multiplied by `B²`
to keep the exponents in the natural numbers. -/
theorem mid_aux : ∀ ys as : List ℕ, ys.length = as.length → (∀ y ∈ ys, y ≤ 15) →
    (∀ a ∈ as, a < 2 ^ 28) → ∃ L H : ℕ,
      (2 ^ 40) ^ 2 * (zval ys * rval as) =
        L + (2 ^ 40) ^ (as.length + 1) * dot ys as + (2 ^ 40) ^ (as.length + 2) * H ∧
      L ≤ 2 ^ 33 * as.length * (2 ^ 40) ^ as.length
  | [], [], _, _, _ => ⟨0, 0, by simp [zval, rval, dot], by simp⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | y :: ys, a :: as, h, hy, ha => by
    obtain ⟨L, H, e, hL⟩ := mid_aux ys as (by simpa using h)
      (fun b hb => hy b (List.mem_cons_of_mem _ hb)) fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have hy0 : y ≤ 15 := hy y List.mem_cons_self
    have hR := rval_le as fun b hb => ha b (List.mem_cons_of_mem _ hb)
    refine ⟨2 ^ 40 * y * (2 ^ 40 * rval as) + 2 ^ 40 * L, a * zval ys + H, ?_, ?_⟩
    · simp only [zval, rval, dot, List.length_cons]
      have e1 : (2 ^ 40) ^ 2 * ((y + 2 ^ 40 * zval ys) * (a * (2 ^ 40) ^ as.length + rval as)) =
          2 ^ 40 * y * (2 ^ 40 * rval as) + 2 ^ 40 * ((2 ^ 40) ^ 2 * (zval ys * rval as)) +
            (2 ^ 40) ^ (as.length + 1 + 1) * (y * a) +
            (2 ^ 40) ^ (as.length + 1 + 2) * (a * zval ys) := by
        ring
      rw [e1, e]
      ring
    · simp only [List.length_cons]
      rw [pow_succ ((2 : ℕ) ^ 40) as.length]
      have h1 : 2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ 29 * (2 ^ 40) ^ as.length) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hy0) hR
      have h2 := Nat.mul_le_mul_left (2 ^ 40) hL
      refine le_trans (Nat.add_le_add h1 h2) ?_
      have e1 : 2 ^ 40 * 15 * (2 ^ 29 * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ 33 * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ 29 + 2 ^ 33 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ 33 * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ 33 + 2 ^ 33 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)

/-- **The middle digit.** For fifteen digits `y_i ≤ 15` and fifteen coefficients `a_i < 2^28`,
the digit number 14, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40(14−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = 15) (hl' : as.length = 15)
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ 28) :
    mid (zval ys) (rval as) = dot ys as := by
  obtain ⟨L, H, e, hL⟩ := mid_aux ys as (hl.trans hl'.symm) hy ha
  have hd := dot_le ys as hy ha
  rw [hl'] at e hL hd
  have hL' : L < (2 ^ 40) ^ 16 := lt_of_le_of_lt hL (by norm_num)
  have hd' : dot ys as < 2 ^ 40 := lt_of_le_of_lt hd (by norm_num)
  have e0 : (2 : ℕ) ^ 560 = (2 ^ 40) ^ 14 := by rw [← pow_mul]
  have e1 : zval ys * rval as / (2 ^ 40) ^ 14 =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ 14) :=
    (Nat.mul_div_mul_left _ _ (by norm_num)).symm
  have e2 : zval ys * rval as / 2 ^ 560 = dot ys as + 2 ^ 40 * H := by
    rw [e0, e1, e, ← pow_add,
      show L + (2 ^ 40) ^ (15 + 1) * dot ys as + (2 ^ 40) ^ (15 + 2) * H =
        L + (2 ^ 40) ^ 16 * (dot ys as + 2 ^ 40 * H) by ring,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hL', zero_add]
  rw [mid, lo40_eq, nat_shr, nat_mul, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd']

/-! #### The stored number and its digits -/

/-- The fifteen hexadecimal digits of `Y`. -/
def digs (Y : ℕ) : List ℕ :=
  [dig0 Y, dig1 Y, dig2 Y, dig3 Y, dig4 Y, dig5 Y, dig6 Y, dig7 Y, dig8 Y, dig9 Y, dig10 Y,
    dig11 Y, dig12 Y, dig13 Y, dig14 Y]

theorem digs_le (Y : ℕ) : ∀ y ∈ digs Y, y ≤ 15 := by
  intro y hy
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
    exact Nat.and_le_right

theorem spread_eq (Y : ℕ) : spread Y = zval (digs Y) := by
  -- `unfold`, not `rw`: `rw [spread]` goes on to try `rfl`, which unfolds the shift by 560
  unfold spread
  simp only [digs, zval, nat_add, nat_shl]
  rw [show (2 : ℕ) ^ 80 = (2 ^ 40) ^ 2 by rw [← pow_mul],
    show (2 : ℕ) ^ 120 = (2 ^ 40) ^ 3 by rw [← pow_mul],
    show (2 : ℕ) ^ 160 = (2 ^ 40) ^ 4 by rw [← pow_mul],
    show (2 : ℕ) ^ 200 = (2 ^ 40) ^ 5 by rw [← pow_mul],
    show (2 : ℕ) ^ 240 = (2 ^ 40) ^ 6 by rw [← pow_mul],
    show (2 : ℕ) ^ 280 = (2 ^ 40) ^ 7 by rw [← pow_mul],
    show (2 : ℕ) ^ 320 = (2 ^ 40) ^ 8 by rw [← pow_mul],
    show (2 : ℕ) ^ 360 = (2 ^ 40) ^ 9 by rw [← pow_mul],
    show (2 : ℕ) ^ 400 = (2 ^ 40) ^ 10 by rw [← pow_mul],
    show (2 : ℕ) ^ 440 = (2 ^ 40) ^ 11 by rw [← pow_mul],
    show (2 : ℕ) ^ 480 = (2 ^ 40) ^ 12 by rw [← pow_mul],
    show (2 : ℕ) ^ 520 = (2 ^ 40) ^ 13 by rw [← pow_mul],
    show (2 : ℕ) ^ 560 = (2 ^ 40) ^ 14 by rw [← pow_mul]]
  generalize (2 : ℕ) ^ 40 = B
  ring

/-- **The number stored in `Y`**: the coefficient of `t_k` is the hexadecimal digit number
`k − 1` of `Y`, minus 8. (The components are in the order of the basis: `t₁, t₃, t₉, t₄, t₁₂,
t₅, t₁₅, t₁₄, t₁₁, t₂, t₆, t₁₃, t₈, t₇, t₁₀`.) -/
def numOf (Y : ℕ) : R15 :=
  ⟨(dig0 Y : ℤ) - 8, (dig2 Y : ℤ) - 8, (dig8 Y : ℤ) - 8, (dig3 Y : ℤ) - 8, (dig11 Y : ℤ) - 8,
    (dig4 Y : ℤ) - 8, (dig14 Y : ℤ) - 8, (dig13 Y : ℤ) - 8, (dig10 Y : ℤ) - 8, (dig1 Y : ℤ) - 8,
    (dig5 Y : ℤ) - 8, (dig12 Y : ℤ) - 8, (dig7 Y : ℤ) - 8, (dig6 Y : ℤ) - 8, (dig9 Y : ℤ) - 8⟩

/-- `t₁, …, t₁₅` in the order of their indices. -/
def tlist : List R15 := [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

/-- The value of a ring homomorphism at the stored number, from the digits: a linear form,
plus 8 because the digits are the components plus 8 and `t₁ + … + t₁₅ = −1`. -/
theorem map_numOf {A : Type*} [CommRing A] (ψ : R15 →+* A) (Y : ℕ) :
    ψ (numOf Y) = dot ((digs Y).map (Nat.cast : ℕ → A)) (tlist.map ψ) + 8 := by
  have hs := congrArg ψ t_sum
  simp only [map_add, map_neg, map_one] at hs
  rw [eq_components (numOf Y)]
  simp only [numOf, digs, tlist, List.map, dot, map_add, map_mul, map_sub, map_natCast,
    map_ofNat, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  linear_combination (-8 : A) * hs

theorem cast_dot {A : Type*} [CommSemiring A] : ∀ ys as : List ℕ,
    ((dot ys as : ℕ) : A) = dot (ys.map (Nat.cast : ℕ → A)) (as.map (Nat.cast : ℕ → A))
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | y :: ys, a :: as => by
    simp only [dot, List.map_cons, Nat.cast_add, Nat.cast_mul, cast_dot ys as]

/-! #### The norm modulo an auxiliary prime -/

/-- The fifteen coefficients packed in `R`, the highest first. -/
def unpack (R : ℕ) : List ℕ :=
  (List.range 15).map fun i => R / (2 ^ 40) ^ (14 - i) % 2 ^ 40

/-- **A packed row is right for the homomorphism `ψ`**: it is the number with the fifteen
digits `unpack R` to the base `2^40`, they are below `2^28`, and they are the values of `ψ` at
`t₁, …, t₁₅`. For a homomorphism to the whole numbers modulo `m` this is a finite check. -/
def RowOK {A : Type*} [CommRing A] (ψ : R15 →+* A) (R : ℕ) : Prop :=
  rval (unpack R) = R ∧ (∀ a ∈ unpack R, a < 2 ^ 28) ∧
    (unpack R).map (Nat.cast : ℕ → A) = tlist.map ψ

instance {A : Type*} [CommRing A] [DecidableEq A] (ψ : R15 →+* A) (R : ℕ) :
    Decidable (RowOK ψ R) := by
  unfold RowOK
  infer_instance

/-- The function `val` of the table computes the value of the homomorphism: the middle digit
of one product is the linear form. -/
theorem cast_val {m : ℕ} (ψ : R15 →+* ZMod m) {R : ℕ} (h : RowOK ψ R) (Y : ℕ) :
    ((val m (spread Y) R : ℕ) : ZMod m) = ψ (numOf Y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm := mid_eq (digs Y) (unpack R) rfl rfl (digs_le Y) h2
  rw [h1, ← spread_eq] at hm
  rw [val, nat_mod, nat_add, ZMod.natCast_mod, Nat.cast_add, hm, cast_dot, h3, map_numOf,
    Nat.cast_ofNat]

theorem cast_modmul (m a b : ℕ) :
    ((Nat.mod (Nat.mul a b) m : ℕ) : ZMod m) = (a : ZMod m) * (b : ZMod m) := by
  rw [nat_mod, nat_mul, ZMod.natCast_mod, Nat.cast_mul]

/-- The product of the values of a homomorphism at the fifteen conjugates is its value at the
norm. -/
theorem map_prodConj {A : Type*} [CommRing A] (φ : R15 →+* A) (x : R15) :
    (φ.comp (conjs 0)) x * (φ.comp (conjs 1)) x * (φ.comp (conjs 2)) x * (φ.comp (conjs 3)) x *
      (φ.comp (conjs 4)) x * (φ.comp (conjs 5)) x * (φ.comp (conjs 6)) x * (φ.comp (conjs 7)) x *
      (φ.comp (conjs 8)) x * (φ.comp (conjs 9)) x * (φ.comp (conjs 10)) x *
      (φ.comp (conjs 11)) x * (φ.comp (conjs 12)) x * (φ.comp (conjs 13)) x *
      (φ.comp (conjs 14)) x =
      ((Nm x : ℤ) : A) := by
  have h := congrArg φ (prodConj_eq_Nm x)
  rw [map_intCast, prodConj] at h
  simp only [map_mul] at h
  simpa only [RingHom.comp_apply, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four,
    conjs_five, conjs_six, conjs_seven, conjs_eight, conjs_nine, conjs_ten, conjs_eleven,
    conjs_twelve, conjs_thirteen, conjs_fourteen] using h

/-- **The norm of the stored number modulo `m`**, as the table computes it: the product of the
fifteen values. -/
theorem cast_prod {m : ℕ} (φ : R15 →+* ZMod m) (rows : Fin 15 → ℕ)
    (h : ∀ j, RowOK (φ.comp (conjs j)) (rows j)) (Y : ℕ) :
    ((val m (spread Y) (rows 0) : ℕ) : ZMod m) * (val m (spread Y) (rows 1) : ℕ) *
      (val m (spread Y) (rows 2) : ℕ) * (val m (spread Y) (rows 3) : ℕ) *
      (val m (spread Y) (rows 4) : ℕ) * (val m (spread Y) (rows 5) : ℕ) *
      (val m (spread Y) (rows 6) : ℕ) * (val m (spread Y) (rows 7) : ℕ) *
      (val m (spread Y) (rows 8) : ℕ) * (val m (spread Y) (rows 9) : ℕ) *
      (val m (spread Y) (rows 10) : ℕ) * (val m (spread Y) (rows 11) : ℕ) *
      (val m (spread Y) (rows 12) : ℕ) * (val m (spread Y) (rows 13) : ℕ) *
      (val m (spread Y) (rows 14) : ℕ) =
      ((Nm (numOf Y) : ℤ) : ZMod m) := by
  rw [cast_val _ (h 0), cast_val _ (h 1), cast_val _ (h 2), cast_val _ (h 3), cast_val _ (h 4),
    cast_val _ (h 5), cast_val _ (h 6), cast_val _ (h 7), cast_val _ (h 8), cast_val _ (h 9),
    cast_val _ (h 10), cast_val _ (h 11), cast_val _ (h 12), cast_val _ (h 13), cast_val _ (h 14),
    map_prodConj]

/-! #### The two auxiliary primes -/

theorem aux1_fold : tauSeq (auxR1 : ZMod auxM1) 16 = tauSeq (auxR1 : ZMod auxM1) 15 := by
  decide +kernel

theorem aux1_sum : 1 + tauSeq (auxR1 : ZMod auxM1) 1 + tauSeq (auxR1 : ZMod auxM1) 2 +
    tauSeq (auxR1 : ZMod auxM1) 3 + tauSeq (auxR1 : ZMod auxM1) 4 + tauSeq (auxR1 : ZMod auxM1) 5 +
    tauSeq (auxR1 : ZMod auxM1) 6 + tauSeq (auxR1 : ZMod auxM1) 7 + tauSeq (auxR1 : ZMod auxM1) 8 +
    tauSeq (auxR1 : ZMod auxM1) 9 + tauSeq (auxR1 : ZMod auxM1) 10 +
    tauSeq (auxR1 : ZMod auxM1) 11 + tauSeq (auxR1 : ZMod auxM1) 12 +
    tauSeq (auxR1 : ZMod auxM1) 13 + tauSeq (auxR1 : ZMod auxM1) 14 +
    tauSeq (auxR1 : ZMod auxM1) 15 = 0 := by
  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM1` that sends `t₁` to `auxR1`. -/
def φ₁ : R15 →+* ZMod auxM1 := phiHom (auxR1 : ZMod auxM1) aux1_fold aux1_sum

/-- The fifteen packed rows modulo `auxM1`. -/
def rows1 : Fin 15 → ℕ :=
  ![row1_0, row1_1, row1_2, row1_3, row1_4, row1_5, row1_6, row1_7, row1_8, row1_9, row1_10,
    row1_11, row1_12, row1_13, row1_14]

/-- The row number `j` holds the values of the homomorphism `φ₁` after `j` conjugations. -/
theorem rows1_ok : ∀ j, RowOK (φ₁.comp (conjs j)) (rows1 j) := by decide +kernel

theorem cast_prod1 (Y : ℕ) :
    ((prod1 (spread Y) : ℕ) : ZMod auxM1) = ((Nm (numOf Y) : ℤ) : ZMod auxM1) := by
  simp only [prod1, cast_modmul]
  exact cast_prod φ₁ rows1 rows1_ok Y

theorem aux2_fold : tauSeq (auxR2 : ZMod auxM2) 16 = tauSeq (auxR2 : ZMod auxM2) 15 := by
  decide +kernel

theorem aux2_sum : 1 + tauSeq (auxR2 : ZMod auxM2) 1 + tauSeq (auxR2 : ZMod auxM2) 2 +
    tauSeq (auxR2 : ZMod auxM2) 3 + tauSeq (auxR2 : ZMod auxM2) 4 + tauSeq (auxR2 : ZMod auxM2) 5 +
    tauSeq (auxR2 : ZMod auxM2) 6 + tauSeq (auxR2 : ZMod auxM2) 7 + tauSeq (auxR2 : ZMod auxM2) 8 +
    tauSeq (auxR2 : ZMod auxM2) 9 + tauSeq (auxR2 : ZMod auxM2) 10 +
    tauSeq (auxR2 : ZMod auxM2) 11 + tauSeq (auxR2 : ZMod auxM2) 12 +
    tauSeq (auxR2 : ZMod auxM2) 13 + tauSeq (auxR2 : ZMod auxM2) 14 +
    tauSeq (auxR2 : ZMod auxM2) 15 = 0 := by
  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM2` that sends `t₁` to `auxR2`. -/
def φ₂ : R15 →+* ZMod auxM2 := phiHom (auxR2 : ZMod auxM2) aux2_fold aux2_sum

/-- The fifteen packed rows modulo `auxM2`. -/
def rows2 : Fin 15 → ℕ :=
  ![row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9, row2_10,
    row2_11, row2_12, row2_13, row2_14]

theorem rows2_ok : ∀ j, RowOK (φ₂.comp (conjs j)) (rows2 j) := by decide +kernel

theorem cast_prod2 (Y : ℕ) :
    ((prod2 (spread Y) : ℕ) : ZMod auxM2) = ((Nm (numOf Y) : ℤ) : ZMod auxM2) := by
  simp only [prod2, cast_modmul]
  exact cast_prod φ₂ rows2 rows2_ok Y

/-! #### The size of the norm -/

/-- The function `traceOf` of the table is at least the trace form of the stored number: as
whole numbers the two expressions agree, and the subtraction of natural numbers can only make
the result larger. -/
theorem T_numOf_le (Y : ℕ) : T (numOf Y) ≤ (traceOf Y : ℤ) := by
  have key : T (numOf Y) = ((Nat.mul 31 (sumSq Y) + 960 : ℕ) : ℤ) -
      ((Nat.mul 2 (sq (sumDig Y)) + Nat.mul 16 (sumDig Y) : ℕ) : ℤ) := by
    rw [T_eq]
    simp only [numOf, sumSq, sumDig, sq, nat_add, nat_mul]
    push_cast
    ring
  rw [key]
  exact Int.le_natCast_sub _ _

theorem traceLim_eq :
    (traceLim : ℤ) = 15 ^ 15 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 268435456) ^ 2 := by
  norm_num [traceLim, auxM1, auxM2]

/-- The size: the inequality of the means and the check on the trace form bound the norm of the
stored number. -/
theorem abs_Nm_numOf_lt {Y : ℕ} (h : traceOf Y ^ 15 < traceLim) :
    |Nm (numOf Y)| < (auxM1 : ℤ) * (auxM2 : ℤ) - 268435456 := by
  have h1 := amgm (numOf Y)
  have h2 : T (numOf Y) ^ 15 ≤ (traceOf Y : ℤ) ^ 15 :=
    pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) 15
  have h3 : (traceOf Y : ℤ) ^ 15 < 15 ^ 15 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 268435456) ^ 2 := by
    rw [← traceLim_eq]
    exact_mod_cast h
  have h4 : (15 : ℤ) ^ 15 * Nm (numOf Y) ^ 2 <
      15 ^ 15 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 268435456) ^ 2 :=
    lt_of_le_of_lt h1 (lt_of_le_of_lt h2 h3)
  exact abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left h4 (by norm_num)) (by norm_num [auxM1, auxM2])

/-- A whole number that vanishes modulo both auxiliary primes and is smaller than their product
is zero. -/
theorem eq_zero_of_aux {e : ℤ} (h1 : (e : ZMod auxM1) = 0) (h2 : (e : ZMod auxM2) = 0)
    (h3 : |e| < (auxM1 : ℤ) * (auxM2 : ℤ)) : e = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  have hc : IsCoprime (auxM1 : ℤ) (auxM2 : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (by decide +kernel)
  exact Int.eq_zero_of_abs_lt_dvd (hc.mul_dvd h1 h2) h3

/-- **The check `normIs` is sound**: if `normIs s Y` holds, the number stored in `Y` has norm
`s` or `−s`. The norm is known modulo the two auxiliary primes (`cast_prod1`, `cast_prod2`)
and its absolute value is less than their product minus `2^28` (`abs_Nm_numOf_lt`), and
`s < 2^28`. -/
theorem normIs_sound {s Y : ℕ} (h : normIs s Y = true) : ∃ x : R15, (Nm x).natAbs = s := by
  refine ⟨numOf Y, ?_⟩
  unfold normIs at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, nat_pow, nat_add] at h
  obtain ⟨hs, ht, hp⟩ := h
  have hb := abs_lt.1 (abs_Nm_numOf_lt ht)
  have hc1 := cast_prod1 Y
  have hc2 := cast_prod2 Y
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hc1
    rw [h2] at hc2
    have h0 : Nm (numOf Y) - (s : ℤ) = 0 := by
      refine eq_zero_of_aux ?_ ?_ (abs_lt.2 ⟨by omega, by omega⟩)
      · rw [Int.cast_sub, Int.cast_natCast, hc1, sub_self]
      · rw [Int.cast_sub, Int.cast_natCast, hc2, sub_self]
    omega
  · have h0 : Nm (numOf Y) + (s : ℤ) = 0 := by
      refine eq_zero_of_aux ?_ ?_ (abs_lt.2 ⟨by omega, by omega⟩)
      · rw [Int.cast_add, Int.cast_natCast, ← hc1, ← Nat.cast_add, h1, ZMod.natCast_self]
      · rw [Int.cast_add, Int.cast_natCast, ← hc2, ← Nat.cast_add, h2, ZMod.natCast_self]
    omega

/-! ### (7g) What the checks of the table say

The table (`PrimeCheck.lean`, `PrimeTab001.lean`, …, `PrimeCover.lean`) consists of statements
about truth values of functions on natural numbers. What follows reads them as statements about
primes and norms. -/

/-- A prime has no factor from the list of `hasSmallFactor` other than itself. -/
theorem hasSmallFactor_prime {q : ℕ} (hq : q.Prime) : hasSmallFactor q = false := by
  rw [Bool.eq_false_iff]
  intro h
  unfold hasSmallFactor at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, hdq⟩ := h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hdq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have hd2 : 2 ≤ d := by omega
  rcases (Nat.dvd_prime hq).1 (Nat.dvd_of_mod_eq_zero hdq.2) with h1 | h1 <;> omega

/-- A prime that divides a product of a list divides a factor (the product as `PrimeCheck.lean`
writes it). -/
theorem dvd_of_dvd_foldl {q : ℕ} (hq : q.Prime) : ∀ (l : List ℕ) (a : ℕ),
    q ∣ l.foldl Nat.mul a → q ∣ a ∨ ∃ d ∈ l, q ∣ d
  | [], _, h => Or.inl h
  | d :: l, a, h => by
    rcases dvd_of_dvd_foldl hq l (Nat.mul a d) h with h1 | ⟨e, he, h1⟩
    · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨d, List.mem_cons_self, h2⟩
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h1⟩

theorem primList_pos : ∀ d ∈ primList, 0 < d := by decide +kernel

/-- A prime above 12276 has no common factor with the product of the primes up to 12276. -/
theorem not_gcdOK {q : ℕ} (hq : q.Prime) (h : 12276 < q) : ¬gcdOK q = true := by
  intro hg
  unfold gcdOK at hg
  rw [Nat.blt_eq] at hg
  rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_left q primProd) with h1 | h1
  · omega
  · have hdp := Nat.gcd_dvd_right q primProd
    rw [h1, ← primProd_eq] at hdp
    rcases dvd_of_dvd_foldl hq primList 1 hdp with h2 | ⟨d, hd, hqd⟩
    · exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
    · have hd1 : d ≤ 12276 := Nat.le_of_ble_eq_true (List.all_eq_true.1 primList_le d hd)
      have hd2 := Nat.le_of_dvd (primList_pos d hd) hqd
      omega

/-- **For every prime `q ≡ ±1` modulo 31 up to 150,706,188 there is a number of norm `±q`**: the
565,639 entries of the table. Below `31·397` the list `smallTab`; from there on the walk
(`cover`), in which a candidate without an entry has a common factor with the product of the
primes up to 12276. -/
theorem exists_natAbs_Nm_eq_prime {q : ℕ} (hq : q.Prime) (hmod : q % 31 = 1 ∨ q % 31 = 30)
    (hle : q ≤ 150706188) : ∃ x : R15, (Nm x).natAbs = q := by
  have hq1 := hq.one_lt
  by_cases hj : q / 31 < 397
  · have h := small_ok ⟨q / 31, hj⟩
    have hok : okSmall q = true := by
      rcases hmod with hm | hm
      · have e : 31 * (q / 31) + 1 = q := by omega
        have h1 := h.1
        rwa [e] at h1
      · have e : 31 * (q / 31) + 30 = q := by omega
        have h2 := h.2
        rwa [e] at h2
    unfold okSmall at hok
    rw [hasSmallFactor_prime hq, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq,
      List.any_eq_true] at hok
    rcases hok with h1 | h1 | ⟨e, -, he⟩
    · omega
    · exact absurd h1 (by decide)
    · rw [Bool.and_eq_true] at he
      exact normIs_sound he.2
  · rcases cover (q / 31) (by omega) (by omega) q (by omega) with hg | ⟨Y, hY⟩
    · exact absurd hg (not_gcdOK hq (by omega))
    · exact normIs_sound hY

/-- What the check `powsOK` says. -/
theorem le_of_powsOK {q s f : ℕ} (h : powsOK q s = true) (hf : 0 < f) (hf' : f ≤ 27)
    (hle : q ^ f ≤ 150706188) (hmod : q ^ f % 31 = 1 ∨ q ^ f % 31 = 30) : s ≤ q ^ f := by
  unfold powsOK at h
  rw [List.all_eq_true] at h
  have h1 := h (f - 1) (List.mem_range.2 (by omega))
  rw [show f - 1 + 1 = f by omega, Bool.or_eq_true] at h1
  rcases h1 with h2 | h2
  · have h3 : (Nat.ble (q ^ f) 150706188 &&
        (Nat.beq (q ^ f % 31) 1 || Nat.beq (q ^ f % 31) 30)) = true := by
      rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq]
      exact ⟨hle, hmod⟩
    rw [h3] at h2
    exact absurd h2 (by decide)
  · exact Nat.le_of_ble_eq_true h2

/-- What the check `specEntry` says: no power of `q` qualifies, or the list has a number of norm
`±q^a` and every power that qualifies is at least `q^a`. -/
theorem of_specEntry {q : ℕ} : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, 0 < e.2.1) →
    specEntry q l = true → powsOK q 150706189 = true ∨
      ∃ a Y : ℕ, 0 < a ∧ normIs (q ^ a) Y = true ∧ powsOK q (q ^ a) = true
  | [], _, h => Or.inl h
  | (q', a, Y) :: l, hl, h => by
    unfold specEntry at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact Or.inr ⟨a, Y, hl (q', a, Y) List.mem_cons_self, h.1, h.2⟩
    · exact of_specEntry l (fun e he => hl e (List.mem_cons_of_mem _ he)) h

theorem specTab_pos : ∀ e ∈ specTab, 0 < e.2.1 := by decide

/-- The 25 checks `spec_ok_0`, …, `spec_ok_24` together. -/
theorem specOK_of_lt {q : ℕ} (h : q < 12277) : specOK q = true := by
  have key : ∀ b n : ℕ, (∀ i : Fin n, specOK (i.val + b) = true) → b ≤ q → q < b + n →
      specOK q = true := by
    intro b n hb h1 h2
    have h3 := hb ⟨q - b, by omega⟩
    rwa [show q - b + b = q by omega] at h3
  rcases lt_or_ge q 500 with h0 | h0
  · exact key 0 500 spec_ok_0 (by omega) (by omega)
  rcases lt_or_ge q 1000 with h1 | h1
  · exact key 500 500 spec_ok_1 h0 (by omega)
  rcases lt_or_ge q 1500 with h2 | h2
  · exact key 1000 500 spec_ok_2 h1 (by omega)
  rcases lt_or_ge q 2000 with h3 | h3
  · exact key 1500 500 spec_ok_3 h2 (by omega)
  rcases lt_or_ge q 2500 with h4 | h4
  · exact key 2000 500 spec_ok_4 h3 (by omega)
  rcases lt_or_ge q 3000 with h5 | h5
  · exact key 2500 500 spec_ok_5 h4 (by omega)
  rcases lt_or_ge q 3500 with h6 | h6
  · exact key 3000 500 spec_ok_6 h5 (by omega)
  rcases lt_or_ge q 4000 with h7 | h7
  · exact key 3500 500 spec_ok_7 h6 (by omega)
  rcases lt_or_ge q 4500 with h8 | h8
  · exact key 4000 500 spec_ok_8 h7 (by omega)
  rcases lt_or_ge q 5000 with h9 | h9
  · exact key 4500 500 spec_ok_9 h8 (by omega)
  rcases lt_or_ge q 5500 with h10 | h10
  · exact key 5000 500 spec_ok_10 h9 (by omega)
  rcases lt_or_ge q 6000 with h11 | h11
  · exact key 5500 500 spec_ok_11 h10 (by omega)
  rcases lt_or_ge q 6500 with h12 | h12
  · exact key 6000 500 spec_ok_12 h11 (by omega)
  rcases lt_or_ge q 7000 with h13 | h13
  · exact key 6500 500 spec_ok_13 h12 (by omega)
  rcases lt_or_ge q 7500 with h14 | h14
  · exact key 7000 500 spec_ok_14 h13 (by omega)
  rcases lt_or_ge q 8000 with h15 | h15
  · exact key 7500 500 spec_ok_15 h14 (by omega)
  rcases lt_or_ge q 8500 with h16 | h16
  · exact key 8000 500 spec_ok_16 h15 (by omega)
  rcases lt_or_ge q 9000 with h17 | h17
  · exact key 8500 500 spec_ok_17 h16 (by omega)
  rcases lt_or_ge q 9500 with h18 | h18
  · exact key 9000 500 spec_ok_18 h17 (by omega)
  rcases lt_or_ge q 10000 with h19 | h19
  · exact key 9500 500 spec_ok_19 h18 (by omega)
  rcases lt_or_ge q 10500 with h20 | h20
  · exact key 10000 500 spec_ok_20 h19 (by omega)
  rcases lt_or_ge q 11000 with h21 | h21
  · exact key 10500 500 spec_ok_21 h20 (by omega)
  rcases lt_or_ge q 11500 with h22 | h22
  · exact key 11000 500 spec_ok_22 h21 (by omega)
  rcases lt_or_ge q 12000 with h23 | h23
  · exact key 11500 500 spec_ok_23 h22 (by omega)
  · exact key 12000 277 spec_ok_24 h23 (by omega)

/-- **For a prime `q ≢ ±1` modulo 31 with a power `q^f ≡ ±1` up to 150,706,188 there is a number
of norm `±q^a` with `1 ≤ a` and `q^a ≤ q^f`**: the 19 entries of `specTab`. Here `f ≥ 2`, so
`q ≤ 12276`. -/
theorem exists_natAbs_Nm_eq_pow {q f : ℕ} (hq : q.Prime) (hf : 0 < f)
    (hle : q ^ f ≤ 150706188) (hmod : q ^ f % 31 = 1 ∨ q ^ f % 31 = 30)
    (hq1 : ¬(q % 31 = 1 ∨ q % 31 = 30)) :
    ∃ (a : ℕ) (x : R15), 0 < a ∧ q ^ a ≤ q ^ f ∧ (Nm x).natAbs = q ^ a := by
  have hq2 := hq.two_le
  have hf2 : 2 ≤ f := by
    by_contra hlt
    have e : f = 1 := by omega
    rw [e, pow_one] at hmod
    exact hq1 hmod
  have hqlt : q < 12277 := by
    by_contra hge
    have h1 : 12277 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : q ^ 2 ≤ q ^ f := Nat.pow_le_pow_right hq.pos hf2
    omega
  have hf27 : f ≤ 27 := by
    by_contra hgt
    have h1 : 2 ^ 28 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ f ≤ q ^ f := Nat.pow_le_pow_left hq2 f
    omega
  have hs := specOK_of_lt hqlt
  unfold specOK at hs
  rw [hasSmallFactor_prime hq, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.false_or,
    Nat.beq_eq, Nat.beq_eq, Nat.blt_eq] at hs
  have hse : specEntry q specTab = true := by
    rcases hs with h | h | h | h
    · exact absurd (Or.inl h) hq1
    · exact absurd (Or.inr h) hq1
    · omega
    · exact h
  rcases of_specEntry specTab specTab_pos hse with h | ⟨a, Y, ha, hn, hp⟩
  · have h1 := le_of_powsOK h hf hf27 hle hmod
    omega
  · obtain ⟨x, hx⟩ := normIs_sound hn
    exact ⟨a, x, ha, le_of_powsOK hp hf hf27 hle hmod, hx⟩

/-! ### (7h) The maximal ideals with at most 150,706,188 residues are principal -/

/-- **Every maximal ideal with at most 150,706,188 residues is principal.** -/
theorem isPrincipal_of_cardQuot_le (P : Ideal R15) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ 150706188) : P.IsPrincipal := by
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨h1, hmem, q, f, hq, hf, hqf⟩ := residue_facts P hP0
  have hne1 : P.cardQuot ≠ 1 := fun h => hP.ne_top (Submodule.cardQuot_eq_one_iff.1 h)
  by_cases hc : Fin.ofNat 31 P.cardQuot = 1 ∨ Fin.ofNat 31 P.cardQuot = 30
  · -- the number of residues `q^f` is `±1` modulo 31: the table has a number whose norm is,
    -- up to sign, a power of `q` that is at most `q^f`
    have hmod : P.cardQuot % 31 = 1 ∨ P.cardQuot % 31 = 30 := by
      rcases hc with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have hqmem : (q : R15) ∈ P := by
      rw [hqf, Nat.cast_pow] at hmem
      exact hP.isPrime.mem_of_pow_mem f hmem
    rw [hqf] at hk hmod
    by_cases hq1 : q % 31 = 1 ∨ q % 31 = 30
    · have hqle : q ≤ q ^ f := Nat.le_self_pow hf.ne' q
      obtain ⟨π, hπ⟩ := exists_natAbs_Nm_eq_prime hq hq1 (hqle.trans hk)
      exact isPrincipal_of_natCast_mem hP π q hπ hq.pos hqmem (by rw [hqf]; exact hqle)
    · obtain ⟨a, π, ha, hle, hπ⟩ := exists_natAbs_Nm_eq_pow hq hf hk hmod hq1
      refine isPrincipal_of_natCast_mem hP π (q ^ a) hπ (pow_pos hq.pos a) ?_
        (by rw [hqf]; exact hle)
      rw [Nat.cast_pow]
      exact Ideal.pow_mem_of_mem P hqmem a ha
  · -- otherwise `t_1 − t_k` divides 31, so 31 is in the ideal, and so is a number of norm 31
    rw [not_or] at hc
    have h31 : ((Nm μ : ℤ) : R15) ∈ P := by
      have h2 := P.mul_mem_right (wt (Fin.ofNat 31 P.cardQuot)) h1
      rw [tk_sub_mul_wt _ hc.1 hc.2] at h2
      rw [Nm_μ, Int.cast_ofNat]
      exact h2
    obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h31
    rw [Nm_μ] at hN
    have hdvd := cardQuot_dvd_of_mem hϖ
    rw [hN] at hdvd
    have h31' : P.cardQuot = 31 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).1 hdvd with h | h
      · exact absurd h hne1
      · exact h
    exact isPrincipal_of_mem hϖ (by rw [hN]; norm_num) (by rw [hN, h31']; rfl)

/-! ### (8) Every ideal is principal -/

/-- **Every ideal of the numbers with fifteen components is principal.** -/
instance : IsPrincipalIdealRing R15 :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) b15 B15 B15_symm B15_pos Nm
    natAbs_det_leftMulMatrix means 150706188 bound isPrincipal_of_cardQuot_le

end Fermat.ThirtyOne.Fifteen

#print axioms Fermat.ThirtyOne.Fifteen.instIsPrincipalIdealRingR15
#print axioms Fermat.ThirtyOne.Fifteen.normIs_sound
