import Fermat.Lattice.Principal
import Fermat.Lattice.Blichfeldt
import Fermat.FortyThree.TwentyOne.Basic
import Fermat.FortyThree.TwentyOne.Units
import Fermat.FortyThree.TwentyOne.PrimeCover

/-!
# Every ideal of the numbers with twenty-one components is principal

The numbers of `Fermat/FortyThree/TwentyOne/Basic.lean` are 21-tuples of whole numbers with an
explicit rule of multiplication (read with a 43rd root of unity `ζ`: the combinations of the
`t_k = ζ^k + ζ^(−k)`). This file proves

    instance : IsPrincipalIdealRing R21

that is: every ideal of these numbers consists of the multiples of one number.

**This is classical.** In the usual language: the class number of the real subfield of the field
of 43rd roots of unity is one. (The field of 43rd roots of unity itself has class number 211.
Recalled, not used here.) The usual proof takes Minkowski's bound and looks at the primes below
it. Here, as for 29, 31, 37 and 41, Minkowski's bound is replaced by Hermite's inequality
(`Fermat/Lattice/Principal.lean`, `isPrincipalIdealRing_of_short'`), which is proved by a
descent on whole numbers; the price is a larger bound. (Minkowski's bound for these numbers is
`21!/21²¹·√(43²⁰)`, about 188983234.5: a computation outside Lean, not used here.)

It is the companion, for the exponent 43, of `Fermat/TwentyNine/Fourteen/Principal.lean`
(fourteen components, exponent 29), `Fermat/ThirtyOne/Fifteen/Principal.lean` (fifteen
components, exponent 31), `Fermat/ThirtySeven/Eighteen/Principal.lean` (eighteen components,
exponent 37) and `Fermat/FortyOne/Twenty/Principal.lean` (twenty components, exponent 41), and
follows them section by section with the same names. (This file is written by
`tools/gen_real_principal.py 43` from the file for 29; the same script writes the file for 41.
The degree is odd here, as for 31, which changes nothing in the proofs.)

## Two bounds, and a weighted count between them

For 29 and 31 one number plays two parts: Hermite's bound, up to which the maximal ideals have
to be shown principal, and the reach of the table of numbers of prescribed norm. Here, as for
37 and 41, they are two numbers.

* **Hermite's bound** is 3,714,918,624,545,411 (`bound`). No table reaches it.
* **The table** reaches 348,111,258 (`isPrincipal_of_cardQuot_le`): 891,131 primes `q ≡ ±1`
  modulo 43, and 13 powers of other primes (`2⁷`, `11⁷` and 11 cubes).
* **Between the two** (`isPrincipal_of_cardQuot_le_hermite`) stands a count of short numbers.
  For 37 it was the plain count of `Fermat/Lattice/Pigeonhole.lean` (more than `N` numbers
  with trace form at most `r` give a number `d ≠ 0` with trace form at most `4r` in an ideal
  with `N` residues). **Here, as for 41, it is the weighted count of
  `Fermat/Lattice/Blichfeldt.lean`.** Give every number `x` with trace form `T x < ρ` the
  weight `ρ − T x`. If the weights add up to more than `ρ·N`, one residue class of an ideal
  with `N` residues has weight more than `ρ`; then two numbers of that class differ by a
  `d ≠ 0` with `T d < 2ρ`, since the sum of `T (x − y)` over all pairs of a class is at most
  twice the number of its elements times the sum of their `T`. So `d` is in the ideal and
  `|Nm d|² ≤ ((2ρ − 1)/21)²¹`; and if that is at most `(348111258·N)²`, the ideal is principal,
  because the maximal ideals with at most 348,111,258 residues are
  (`Fermat.Lattice.isPrincipal_of_small`). The radius of the difference is `2ρ` where the plain
  count has `4r`; this is what brings the reach that the table needs down to 348,111,258. In
  all 545 pairs `(ρ, L)`, "the weights at the radius `ρ` add up to more than `ρ·N` for every
  `N < L`", from `(445, 360758574)` to `(2075, 3781459068516245)`, cover every `N` above
  348,111,258 up to Hermite's bound. The kernel computes the weights: the numbers of short
  vectors are digits of one power of a natural number (`Fermat.Lattice.weightLB`,
  `levels_weight_1`, …, `levels_weight_6`).

  This too is classical in substance: it is Blichfeldt's averaging argument (the one behind
  his bound for the density of sphere packings), as a pigeonhole principle with weights, and
  it is applied only between the table and Hermite's bound. The reach 348,111,258 of the table
  and the 545 pairs were chosen with `experiments/path_ac_blichfeldt.py` so that the steps
  close up (a computation outside Lean; Lean checks only that they do close up, `levels_chain`,
  and that the weights are large enough).

**The kernel never multiplies two twenty-one-component numbers for the table.** For each of the
891,144 numbers `s` the table holds a number `x` (found by lattice reduction,
`experiments/path_z_balanced.gp`; a search is not a proof) and the kernel checks `normIs`:
the norm of `x` is `±s` modulo two auxiliary primes `m₁ = 348111317` and `m₂ = 348111403`, with
the same sign, and the bound `(T x/21)^(21/2)` for its absolute value, from the trace form, is
less than `m₁·m₂ − 2²⁹`. This file proves that the check is sound (`normIs_sound`). That is the
usual modular computation of a norm (residues modulo auxiliary primes and a bound on the size),
so nothing new; what is particular is only the form in which the kernel is given it.

Only whole numbers are used: no real numbers, no analysis, no number fields, no `Ideal.absNorm`,
no `Algebra.norm`; `tools/Audit.lean` checks this on the compiled proof. (Finite fields do
appear: the residue field of a maximal ideal, see below; and the whole numbers modulo `m₁` and
modulo `m₂`.)

## The hypotheses of the general theorem

1. `b21`: the basis `e0, …, e20` over the whole numbers.
2. `B21`: the bilinear form with `B21 x x = T x`, the trace form.
3. `det_gram`: its Gram determinant is `43²⁰` (41 on the diagonal and −2 elsewhere; subtract the
   first row from the others, add the other columns to the first).
4. `natAbs_det_leftMulMatrix`: the determinant of the multiplication by `x` is `± Nm x`. The
   determinant `f` is multiplicative, `f(m) = m²¹` for a whole number `m`, and `f(sh x) = f(x)`
   because the multiplications by `x` and by `sh x` are conjugate by the shift; so
   `f(x)²¹ = f(product of the twenty-one conjugates) = f(Nm x) = (Nm x)²¹`. (The degree is odd,
   as for eleven and fifteen components, so the two are even equal; only the absolute values
   are needed.)
5. `means`: `21²¹·Nm² ≤ T²¹`, the inequality of the means (`amgm`).
6. `bound`: `k²·21²¹·3²¹⁰ ≤ 4²¹⁰·43²⁰` forces `k ≤ 3714918624545411`.
7. `isPrincipal_of_cardQuot_le_hermite`: a maximal ideal with at most 3,714,918,624,545,411
   residues is principal. From `isPrincipal_of_cardQuot_le` (at most 348,111,258 residues: the
   table) and the weighted count.

In the file `bound` comes after the table, as section (8), so that the two numbers are not
taken for one another: sections (1) to (5) and (7a) to (7h) are those of the files for 29 and
31, with 348,111,258 as the bound of (7); (8) is Hermite's bound, about 10,671,641 times the
reach of the table; (9) the weighted count; (10) the instance.

## The maximal ideals with at most 348,111,258 residues

Let `P ≠ 0` be maximal with `k` residues. The residues form a field `F` with `k` elements, so
`k = q^f` is a power of a prime `q` (the characteristic of `F`), `k` is in `P`, hence `q` is in
`P` (`P` is prime), and every element of `F` is its own `k`-th power.

* `two_mul_tk_pow`, `prime_dvd_tk_pow`, `map_tk_pow_char`, `map_tk_pow_char_pow`,
  `map_tk_card`, `residue_facts`: as for eleven components. In `F` the `q`-th power of `t_a` is
  `t_(qa)`, so `t_1` and `t_k` have the same residue: `t_1 − t_k ∈ P`.
* `tk_sub_mul_wt`: if `c` is not `±1` modulo 43, then `t_1 − t_c` divides 43 (a table of
  forty-one cofactors). So either `k ≡ ±1` modulo 43, or 43 is in `P`.
* If 43 is in `P`: 43 is the norm of `μ`, the norm is the product of the twenty-one conjugates
  (`prodConj_eq_Nm`) and `P` is prime, so a conjugate `ϖ` of `μ` is in `P`
  (`exists_conj_mem`). The multiples of `ϖ` have `|Nm ϖ| = 43` residues
  (`cardQuot_span_singleton`), so `k` divides 43, `k = 43`, and `P` is the set of multiples of
  `ϖ` (`isPrincipal_of_mem`: an ideal inside another with at most as many residues is equal to
  it).
* If `k = q^f ≡ ±1` modulo 43 and `k ≤ 348111258`: the table gives a number `π` with
  `|Nm π| = q^a`, where `1 ≤ a` and `q^a ≤ k`. Then `q^a` is in `P`, so is `Nm π`, so is a
  conjugate of `π`, and `P` is the set of its multiples as before
  (`isPrincipal_of_natCast_mem`). There are two cases.
  - `q ≡ ±1` modulo 43 (`exists_natAbs_Nm_eq_prime`): `a = 1`. Write `q = 43j + 1` or
    `43j + 42`. For `j < 434` the check `small_ok` leaves, for a prime, only an entry of the
    list `smallTab`. For `434 ≤ j < 8095611` the kernel has walked through all candidates
    (`cover`, 186 files): each has a common factor with the product of the primes up to 18657,
    which a prime above 18657 has not (`not_gcdOK`), or it is the next entry of the table.
  - otherwise (`exists_natAbs_Nm_eq_pow`): `f ≥ 2`, so `q ≤ 18657`, and `f ≤ 28`. The checks
    `spec_ok_0`, …, `spec_ok_37` say that either no power `q^i ≤ 348111258`, `i ≤ 28`, is `±1`
    modulo 43, or the list `specTab` has an entry `(q, a, Y)` with `1 ≤ a`, a number of norm
    `±q^a`, and `q^a ≤ q^i` for every such power.

The prime `q` is taken from the residue field (unlike for eleven components, where the number
of residues was looked up as a whole and `q` was never determined), so no argument about
products of coprime numbers is needed. No factorisation `q = unit · product of conjugates of π`
is needed either: `Nm π` is a multiple of `q` in the whole numbers, and that is all that is
used.

## The check `normIs` is sound

A number is stored as a natural number `Y` with twenty-one hexadecimal digits `y_k = c_k + 8`,
where `c_k` is the coefficient of `t_k` (`numOf Y`). Let `normIs s Y = true`.

* **Size** (`abs_Nm_numOf_lt`). `traceOf Y` is at least the trace form of the number
  (`T_numOf_le`; the two are equal, which is not needed and not proved), and
  `traceOf Y ^ 21 < 21²¹·(m₁·m₂ − 2²⁹)²`; with the inequality of the means,
  `|Nm| < m₁·m₂ − 2²⁹`.
* **Homomorphisms** (`tauSeq`, `phi`, `phi_mul`, `phiHom`: declared in `Units.lean` of this
  directory, for any commutative ring). If the sequence `τ_0 = 2`, `τ_1 = r`,
  `τ_(k+1) = r·τ_k − τ_(k−1)` has `τ_22 = τ_21` and `1 + τ_1 + … + τ_21 = 0`, then `t_k ↦ τ_k`
  is a ring homomorphism. The roots `auxR1` modulo `m₁` and `auxR2` modulo `m₂` qualify
  (`aux1_fold`, `aux1_sum`, …: computed by the kernel), which gives `φ₁` and `φ₂`. The product
  of the values of `φ₁` at the twenty-one conjugates of `x` is `Nm x` modulo `m₁`
  (`map_prodConj`).
* **A value is a linear form in the digits** (`map_numOf`): `ψ x = Σ y_k·ψ(t_k) + 8` for a
  homomorphism `ψ`, because `Σ t_k = −1`.
* **The middle digit** (`mid_aux`, `mid_eq`). The table packs the twenty-one coefficients
  `ρ_k < 2²⁹` of the form as `R = Σ ρ_k·2^(40(21−k))` and the digits as `Z = Σ y_k·2^(40(k−1))`.
  Then `Z·R = L + B²⁰·Σ y_k·ρ_k + B²¹·H` with `B = 2⁴⁰` and `L < B²⁰`, and `Σ y_k·ρ_k < B`: the
  digit number 20 of the product is the linear form. Proved for lists of any length, by
  induction, with the bound `L ≤ 2³⁴·n·Bⁿ⁻²` (stated after multiplication by `B²`).
* **The rows** (`RowOK`, `rows1_ok`, `rows2_ok`: computed by the kernel). Each of the 42 packed
  rows of `PrimeCheck.lean` unpacks to twenty-one numbers below `2²⁹` that are the values of
  the homomorphism, after `j` conjugations, at `t_1, …, t_21`.
* So `prod1 (spread Y)` is `Nm x` modulo `m₁` and `prod2 (spread Y)` is `Nm x` modulo `m₂`
  (`cast_val`, `cast_prod`, `cast_prod1`, `cast_prod2`), and `Nm x − s` or `Nm x + s` is a
  multiple of `m₁·m₂` of absolute value less than `m₁·m₂`: it is zero (`eq_zero_of_aux`,
  `normIs_sound`). That `m₁` and `m₂` are primes is not used, only that they are coprime.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.FortyThree.TwentyOne

open Module Matrix

/-! ### (1) The basis -/

theorem zsmul_x0 (m : ℤ) (x : R21) : (m • x).x0 = m * x.x0 := by
  rw [zsmul_eq_mul, intCast_mul_x0]
theorem zsmul_x1 (m : ℤ) (x : R21) : (m • x).x1 = m * x.x1 := by
  rw [zsmul_eq_mul, intCast_mul_x1]
theorem zsmul_x2 (m : ℤ) (x : R21) : (m • x).x2 = m * x.x2 := by
  rw [zsmul_eq_mul, intCast_mul_x2]
theorem zsmul_x3 (m : ℤ) (x : R21) : (m • x).x3 = m * x.x3 := by
  rw [zsmul_eq_mul, intCast_mul_x3]
theorem zsmul_x4 (m : ℤ) (x : R21) : (m • x).x4 = m * x.x4 := by
  rw [zsmul_eq_mul, intCast_mul_x4]
theorem zsmul_x5 (m : ℤ) (x : R21) : (m • x).x5 = m * x.x5 := by
  rw [zsmul_eq_mul, intCast_mul_x5]
theorem zsmul_x6 (m : ℤ) (x : R21) : (m • x).x6 = m * x.x6 := by
  rw [zsmul_eq_mul, intCast_mul_x6]
theorem zsmul_x7 (m : ℤ) (x : R21) : (m • x).x7 = m * x.x7 := by
  rw [zsmul_eq_mul, intCast_mul_x7]
theorem zsmul_x8 (m : ℤ) (x : R21) : (m • x).x8 = m * x.x8 := by
  rw [zsmul_eq_mul, intCast_mul_x8]
theorem zsmul_x9 (m : ℤ) (x : R21) : (m • x).x9 = m * x.x9 := by
  rw [zsmul_eq_mul, intCast_mul_x9]
theorem zsmul_x10 (m : ℤ) (x : R21) : (m • x).x10 = m * x.x10 := by
  rw [zsmul_eq_mul, intCast_mul_x10]
theorem zsmul_x11 (m : ℤ) (x : R21) : (m • x).x11 = m * x.x11 := by
  rw [zsmul_eq_mul, intCast_mul_x11]
theorem zsmul_x12 (m : ℤ) (x : R21) : (m • x).x12 = m * x.x12 := by
  rw [zsmul_eq_mul, intCast_mul_x12]
theorem zsmul_x13 (m : ℤ) (x : R21) : (m • x).x13 = m * x.x13 := by
  rw [zsmul_eq_mul, intCast_mul_x13]
theorem zsmul_x14 (m : ℤ) (x : R21) : (m • x).x14 = m * x.x14 := by
  rw [zsmul_eq_mul, intCast_mul_x14]
theorem zsmul_x15 (m : ℤ) (x : R21) : (m • x).x15 = m * x.x15 := by
  rw [zsmul_eq_mul, intCast_mul_x15]
theorem zsmul_x16 (m : ℤ) (x : R21) : (m • x).x16 = m * x.x16 := by
  rw [zsmul_eq_mul, intCast_mul_x16]
theorem zsmul_x17 (m : ℤ) (x : R21) : (m • x).x17 = m * x.x17 := by
  rw [zsmul_eq_mul, intCast_mul_x17]
theorem zsmul_x18 (m : ℤ) (x : R21) : (m • x).x18 = m * x.x18 := by
  rw [zsmul_eq_mul, intCast_mul_x18]
theorem zsmul_x19 (m : ℤ) (x : R21) : (m • x).x19 = m * x.x19 := by
  rw [zsmul_eq_mul, intCast_mul_x19]
theorem zsmul_x20 (m : ℤ) (x : R21) : (m • x).x20 = m * x.x20 := by
  rw [zsmul_eq_mul, intCast_mul_x20]

/-- The twenty-one components of a number, as a `ℤ`-linear bijection. -/
def coordEquiv : R21 ≃ₗ[ℤ] (Fin 21 → ℤ) where
  toFun x := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10, x.x11, x.x12,
    x.x13, x.x14, x.x15, x.x16, x.x17, x.x18, x.x19, x.x20]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15,
    v 16, v 17, v 18, v 19, v 20⟩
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
    · exact zsmul_x15 m x
    · exact zsmul_x16 m x
    · exact zsmul_x17 m x
    · exact zsmul_x18 m x
    · exact zsmul_x19 m x
    · exact zsmul_x20 m x
  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e20` of the numbers over the whole numbers. -/
noncomputable def b21 : Basis (Fin 21) ℤ R21 := Basis.ofEquivFun coordEquiv

/-- The twenty-one basis numbers, as a list. -/
def bvec : Fin 21 → R21 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
  e16, e17, e18, e19, e20]

theorem b21_repr (x : R21) :
    (b21.repr x : Fin 21 → ℤ) =
      ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10, x.x11, x.x12, x.x13,
        x.x14, x.x15, x.x16, x.x17, x.x18, x.x19, x.x20] := rfl

theorem b21_apply (i : Fin 21) : b21 i = bvec i := by
  rw [b21, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ R21 := Module.Free.of_basis b21
instance : Module.Finite ℤ R21 := Module.Finite.of_basis b21

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def B21f (x y : R21) : ℤ :=
  43 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7 + x.x8 * y.x8 + x.x9 * y.x9 + x.x10 * y.x10 + x.x11 * y.x11 +
    x.x12 * y.x12 + x.x13 * y.x13 + x.x14 * y.x14 + x.x15 * y.x15 + x.x16 * y.x16 + x.x17 * y.x17 +
    x.x18 * y.x18 + x.x19 * y.x19 + x.x20 * y.x20) -
  2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8 + x.x9 + x.x10 + x.x11 + x.x12 +
    x.x13 + x.x14 + x.x15 + x.x16 + x.x17 + x.x18 + x.x19 + x.x20) *
    (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5 + y.x6 + y.x7 + y.x8 + y.x9 + y.x10 + y.x11 + y.x12 +
      y.x13 + y.x14 + y.x15 + y.x16 + y.x17 + y.x18 + y.x19 + y.x20)

theorem B21f_add_left (x y z : R21) : B21f (x + y) z = B21f x z + B21f y z := by
  simp only [B21f, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, add_x9,
    add_x10, add_x11, add_x12, add_x13, add_x14, add_x15, add_x16, add_x17, add_x18, add_x19,
    add_x20]
  ring

theorem B21f_smul_left (m : ℤ) (x y : R21) : B21f (m • x) y = m • B21f x y := by
  simp only [B21f, zsmul_x0, zsmul_x1, zsmul_x2, zsmul_x3, zsmul_x4, zsmul_x5, zsmul_x6, zsmul_x7,
    zsmul_x8, zsmul_x9, zsmul_x10, zsmul_x11, zsmul_x12, zsmul_x13, zsmul_x14, zsmul_x15, zsmul_x16,
    zsmul_x17, zsmul_x18, zsmul_x19, zsmul_x20, smul_eq_mul]
  ring

theorem B21f_comm (x y : R21) : B21f x y = B21f y x := by
  simp only [B21f]
  ring

/-- The trace form as a bilinear form: `B21 x y` is the sum of the twenty-one conjugates of
`x·y`. -/
def B21 : LinearMap.BilinForm ℤ R21 :=
  LinearMap.mk₂ ℤ B21f B21f_add_left B21f_smul_left
    (fun x y z => by rw [B21f_comm, B21f_add_left, B21f_comm y, B21f_comm z])
    (fun m x y => by rw [B21f_comm, B21f_smul_left, B21f_comm y])

theorem B21_apply (x y : R21) : B21 x y = B21f x y := rfl

theorem B21_symm (x y : R21) : B21 x y = B21 y x := B21f_comm x y

theorem B21_self (x : R21) : B21 x x = T x := by
  rw [T_eq]; simp only [B21_apply, B21f]; ring

theorem B21_pos (x : R21) (hx : x ≠ 0) : 0 < B21 x x := by
  rw [B21_self]; exact T_pos hx

/-! ### (3) The Gram determinant -/

/-- The entries of the Gram matrix of the form in the basis: 41 on the diagonal, −2 elsewhere. -/
def gramf (i j : Fin 21) : ℤ := if i = j then 41 else -2

/-- The Gram matrix of the form in the basis. -/
def gram : Matrix (Fin 21) (Fin 21) ℤ := Matrix.of gramf

theorem B21f_bvec : ∀ i j : Fin 21, B21f (bvec i) (bvec j) = gramf i j := by decide

theorem gram_eq : (Matrix.of fun i j => B21 (b21 i) (b21 j)) = gram := by
  ext i j
  rw [Matrix.of_apply, b21_apply, b21_apply, B21_apply, B21f_bvec, gram, Matrix.of_apply]

/-- Subtract the first row from the others. -/
def elimL : Matrix (Fin 21) (Fin 21) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

/-- Add the other columns to the first. -/
def elimR : Matrix (Fin 21) (Fin 21) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0

/-- The result: upper triangular with diagonal `(1, 43, …, 43)`. -/
def gramU : Matrix (Fin 21) (Fin 21) ℤ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else 43) else if i = 0 then -2 else 0

theorem elim_gram : elimL * gram * elimR = gramU := by decide +kernel

theorem det_elimL : elimL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimL (by decide +kernel)]
  decide

theorem det_elimR : elimR.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimR (by decide +kernel)]
  decide

theorem det_gramU : gramU.det = 43 ^ 20 := by
  rw [Matrix.det_of_isUpperTriangular (by decide +kernel)]
  decide

theorem det_gram : (Matrix.of fun i j => B21 (b21 i) (b21 j)).det = 43 ^ 20 := by
  rw [gram_eq]
  have h := congrArg Matrix.det elim_gram
  rw [Matrix.det_mul, Matrix.det_mul, det_elimL, det_elimR, det_gramU, one_mul, mul_one] at h
  exact h

/-! ### (4) The norm is the determinant of the multiplication, up to sign -/

/-- The determinant of the multiplication by `x`, in the basis. -/
noncomputable def detMul (x : R21) : ℤ := (Algebra.leftMulMatrix b21 x).det

theorem detMul_mul (x y : R21) : detMul (x * y) = detMul x * detMul y := by
  rw [detMul, map_mul, Matrix.det_mul, detMul, detMul]

theorem detMul_intCast (m : ℤ) : detMul (m : R21) = m ^ 21 := by
  rw [detMul, ← eq_intCast (algebraMap ℤ R21) m, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.det_diagonal]
  simp

/-- The conjugation as a `ℤ`-linear bijection. -/
def shL : R21 ≃ₗ[ℤ] R21 where
  toFun := sh
  invFun x :=
    sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (
      sh x)))))))))))))))))))
  map_add' := map_add sh
  map_smul' m x := map_zsmul sh m x
  left_inv x := sh_twentyOne x
  right_inv x := sh_twentyOne x

/-- The multiplications by `x` and by its conjugate are conjugate linear maps. -/
theorem detMul_sh (x : R21) : detMul (sh x) = detMul x := by
  rw [detMul, detMul, Fermat.Lattice.det_leftMulMatrix, Fermat.Lattice.det_leftMulMatrix,
    ← LinearMap.det_conj (Algebra.lmul ℤ R21 x) shL]
  -- not `congr 1`: it runs out of time here (it did not for eleven components)
  refine congrArg _ ?_
  refine LinearMap.ext fun y => ?_
  have e : sh (shL.symm y) = y := shL.apply_symm_apply y
  change sh x * y = sh (x * shL.symm y)
  rw [map_mul, e]

theorem detMul_pow_twentyOne (x : R21) : detMul x ^ 21 = Nm x ^ 21 := by
  rw [← detMul_intCast (Nm x), ← prodConj_eq_Nm, prodConj]
  simp only [detMul_mul, detMul_sh]
  ring

/-- **The norm is, up to sign, the determinant of the multiplication.** (The degree is odd, so
the two are even equal; the absolute value is what the general theorem asks for.) -/
theorem natAbs_det_leftMulMatrix (x : R21) :
    (Algebra.leftMulMatrix b21 x).det.natAbs = (Nm x).natAbs := by
  have h := congrArg Int.natAbs (detMul_pow_twentyOne x)
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact Nat.pow_left_injective (by norm_num) h

/-- The number of residues modulo a number is the absolute value of its norm. -/
theorem cardQuot_span_singleton (x : R21) : (Ideal.span {x}).cardQuot = (Nm x).natAbs := by
  rw [Fermat.Lattice.cardQuot_span_singleton_eq_natAbs_det b21, natAbs_det_leftMulMatrix]

/-! ### (5) The inequality of the means -/

theorem means (x : R21) : Nm x ^ 2 * ((21 : ℕ) : ℤ) ^ 21 ≤ B21 x x ^ 21 := by
  rw [B21_self]
  have h := amgm x
  push_cast
  linarith

/-! ### (7a) Powers of `t_a` -/

section Frobenius

open Fin.CommRing

/-- The index `(m − 2j)·a` modulo 43. -/
def idx (m j : ℕ) (a : Fin 43) : Fin 43 := ((m : Fin 43) - 2 * (j : Fin 43)) * a

theorem idx_zero_right (m : ℕ) (a : Fin 43) : idx m 0 a = (m : Fin 43) * a := by
  simp only [idx, Nat.cast_zero, mul_zero, sub_zero]

theorem idx_self (m : ℕ) (a : Fin 43) : idx m m a = -((m : Fin 43) * a) := by
  simp only [idx]; ring

theorem idx_succ_left (m j : ℕ) (a : Fin 43) : idx (m + 1) j a = a + idx m j a := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem idx_succ_succ (m j : ℕ) (a : Fin 43) : idx (m + 1) (j + 1) a = -(a - idx m j a) := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem tk_zero : tk 0 = 2 := by decide

/-- **The powers of `t_a`**: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`. In the usual language
`t_a = ζ^a + ζ^(−a)` and this is the binomial theorem, the terms `j` and `m − j` taken together;
here it is an induction on `m` from the table of multiplication `t_i t_j = t_(i+j) + t_(i−j)`
and Pascal's rule. -/
theorem two_mul_tk_pow (a : Fin 43) (m : ℕ) :
    2 * tk a ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R21) * tk (idx m j a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      idx_zero_right, Nat.cast_zero, zero_mul, tk_zero]
  | succ m ih =>
    have hL : 2 * tk a ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : R21) * tk (idx (m + 1) j a) +
          (m.choose j : R21) * tk (idx (m + 1) (j + 1) a)) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (tk _) (tk a), tk_mul, idx_succ_left, idx_succ_succ, tk_neg, mul_add]
    have h1 := Finset.sum_range_succ' (fun j => (m.choose j : R21) * tk (idx (m + 1) j a)) (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    have h2 := Finset.sum_range_succ'
      (fun j => ((m + 1).choose j : R21) * tk (idx (m + 1) j a)) (m + 1)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h2
    rw [hL, Finset.sum_add_distrib, h1, h2]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- For a prime `q`, twice `t_a^q − t_(qa)` is a multiple of `q`: in the sum for `2·t_a^q` the
terms `0 < j < q` have a binomial coefficient divisible by `q`, and the terms `j = 0` and
`j = q` are `t_(qa)` and `t_(−qa) = t_(qa)`. -/
theorem prime_dvd_tk_pow {q : ℕ} (hq : q.Prime) (a : Fin 43) :
    (q : R21) ∣ 2 * tk a ^ q - 2 * tk ((q : Fin 43) * a) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have h : 2 * tk a ^ (r + 1) - 2 * tk (((r + 1 : ℕ) : Fin 43) * a) =
      ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : R21) * tk (idx (r + 1) (j + 1) a) := by
    rw [two_mul_tk_pow, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.choose_self, idx_zero_right, idx_self, tk_neg, Nat.cast_one, one_mul]
    ring
  rw [h]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  exact Nat.cast_dvd_cast
    (hq.dvd_choose_self (Nat.succ_ne_zero j) (by have := Finset.mem_range.1 hj; omega))

/-! ### (7b) In a residue field -/

section Residue

variable {F : Type*} [Field F] [Fintype F] (φ : R21 →+* F)

/-- **In a residue field of characteristic `q`, raising to the power `q` multiplies the index
of `t_a` by `q`.** -/
theorem map_tk_pow_char (q : ℕ) [CharP F q] (a : Fin 43) :
    φ (tk a) ^ q = φ (tk ((q : Fin 43) * a)) := by
  -- stated explicitly: instance search otherwise finds `Nontrivial F` through local rings and
  -- Dedekind domains, which `tools/Audit.lean` rates as foreign
  have hnt : Nontrivial F := DivisionRing.toNontrivial
  have hq : q.Prime := CharP.char_is_prime F q
  by_cases h2 : q = 2
  · subst h2
    have e : tk a ^ 2 = tk (((2 : ℕ) : Fin 43) * a) + ((2 : ℕ) : R21) := by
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

theorem map_tk_pow_char_pow (q : ℕ) [CharP F q] (j : ℕ) : ∀ a : Fin 43,
    φ (tk a) ^ (q ^ j) = φ (tk ((q : Fin 43) ^ j * a)) := by
  induction j with
  | zero =>
    intro a
    rw [pow_zero, pow_one, pow_zero, one_mul]
  | succ j ih =>
    intro a
    have e : (q : Fin 43) ^ (j + 1) * a = (q : Fin 43) * ((q : Fin 43) ^ j * a) := by ring
    rw [e, pow_succ, pow_mul, ih, map_tk_pow_char]

/-- In a residue field with `k` elements, `t_1` and `t_k` have the same image (every element
is its own `k`-th power, and `k` is a power of the characteristic), and `k` is a power of a
prime. -/
theorem map_tk_card :
    φ (tk 1) = φ (tk (Fin.ofNat 43 (Fintype.card F))) ∧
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
theorem residue_facts (P : Ideal R21) [P.IsMaximal] (hP0 : P ≠ ⊥) :
    tk 1 - tk (Fin.ofNat 43 P.cardQuot) ∈ P ∧ (P.cardQuot : R21) ∈ P ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ P.cardQuot = q ^ f := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Field (R21 ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R21 ⧸ P) := Fintype.ofFinite _
  have hc : P.cardQuot = Fintype.card (R21 ⧸ P) := by
    rw [Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨h1, h2⟩ := map_tk_card (Ideal.Quotient.mk P)
  rw [← hc] at h1 h2
  refine ⟨?_, ?_, h2⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hc]
    exact FiniteField.cast_card_eq_zero _

/-! ### (7c) The cofactors of `t_1 − t_c` in 43 -/

/-- The cofactors of `t_1 − t_c` in 43, for `c ≠ ±1` (computed with the class `Real` of
`experiments/path_x_real.py`; `t_c = t_(43−c)`). -/
def wt : Fin 43 → R21 :=
  ![⟨21, 60, 153, 216, 95, 210, 41, 111, 225, 176, 165, 195, 78, 186, 126, 231, 230, 221, 140, 228,
    203⟩, 0, ⟨-7, -20, -51, -72, -46, -70, -28, -37, -75, -73, -55, -65, -26, -62, -42, -77, -91,
    -88, -61, -76, -82⟩, ⟨121, 100, 83, 16, 101, 49, 11, 13, 31, 64, 17, 67, 1, 9, 81, 41, 25, 53,
    4, 36, 23⟩, ⟨-10, -4, -36, -23, 8, -14, 3, -16, -15, -6, -11, -13, -31, -21, -17, -24, -1, -9,
    5, -41, -25⟩, ⟨26, 19, -1, -9, 5, 2, -25, -10, -4, 7, -23, 8, -14, 3, 27, -15, -6, -11, -13, 12,
    -21⟩, ⟨8, -14, 3, -16, -15, -6, -11, -13, -31, -21, -17, -24, -1, -9, 5, 2, -25, -10, -4, 7,
    20⟩, ⟨13, 31, 21, 17, 24, 1, 9, -5, -2, 25, 10, 4, -7, -20, -8, 14, -3, 16, 15, 6, 11⟩, ⟨-29,
    -3, 16, 15, 6, -32, 13, -12, 21, 17, -19, 1, 9, -5, -2, -18, 10, -39, -50, -20, -8⟩, ⟨25, 10, 4,
    -7, 23, 35, 14, -3, 16, 15, 6, 11, 13, 31, 21, 17, 24, 1, 9, -5, -2⟩, ⟨48, 45, 18, 33, 39, 50,
    20, 51, 29, 3, 27, 28, 37, 32, 30, 12, 22, 69, 62, 42, 34⟩, ⟨31, 21, 17, 24, 1, 9, -5, 41, 25,
    10, 4, 36, 23, -8, 14, -3, 16, 15, 6, 11, 13⟩, ⟨20, 8, -14, 3, -16, -15, -6, -11, -13, 12, 22,
    -17, -24, -1, -9, 5, 2, -25, -10, -4, 7⟩, ⟨-27, -28, -37, -32, -30, -12, -22, -69, -62, -42,
    -34, -48, -45, -18, -33, -39, -50, -20, -51, -29, -3⟩, ⟨-100, -83, -16, -101, -49, -11, -13,
    -31, -64, -17, -67, -1, -9, -81, -41, -25, -53, -4, -36, -23, -121⟩, ⟨12, 22, 26, 19, 42, -9, 5,
    45, 18, 33, 39, 7, 20, 8, 29, 46, 27, 28, 37, 32, -13⟩, ⟨50, 20, 8, 29, 3, -16, -15, -6, 32,
    -13, 12, -21, -17, 19, -1, -9, 5, 2, 18, -10, 39⟩, ⟨-5, -2, 25, 10, 4, -7, 23, -8, 14, -3, -27,
    15, 6, 11, 13, -12, 21, -26, -19, 1, 9⟩, ⟨1, 9, -5, -2, 25, 10, 4, -7, -20, -8, 14, -3, 16, 15,
    6, 11, 13, -12, -22, 17, 24⟩, ⟨-4, 7, -23, -35, -14, 3, -16, -15, -6, -11, -13, -31, -21, -17,
    -24, -1, -9, 5, 2, -25, -10⟩, ⟨9, -5, -45, -18, -33, -39, -7, -20, -8, -29, -46, -27, -28, -37,
    -32, 13, -12, -22, -26, -19, -42⟩, ⟨28, 37, 75, 73, 55, 65, 26, 62, 42, 77, 91, 88, 61, 76, 82,
    7, 20, 51, 72, 46, 70⟩, ⟨28, 37, 75, 73, 55, 65, 26, 62, 42, 77, 91, 88, 61, 76, 82, 7, 20, 51,
    72, 46, 70⟩, ⟨9, -5, -45, -18, -33, -39, -7, -20, -8, -29, -46, -27, -28, -37, -32, 13, -12,
    -22, -26, -19, -42⟩, ⟨-4, 7, -23, -35, -14, 3, -16, -15, -6, -11, -13, -31, -21, -17, -24, -1,
    -9, 5, 2, -25, -10⟩, ⟨1, 9, -5, -2, 25, 10, 4, -7, -20, -8, 14, -3, 16, 15, 6, 11, 13, -12, -22,
    17, 24⟩, ⟨-5, -2, 25, 10, 4, -7, 23, -8, 14, -3, -27, 15, 6, 11, 13, -12, 21, -26, -19, 1, 9⟩,
    ⟨50, 20, 8, 29, 3, -16, -15, -6, 32, -13, 12, -21, -17, 19, -1, -9, 5, 2, 18, -10, 39⟩, ⟨12, 22,
    26, 19, 42, -9, 5, 45, 18, 33, 39, 7, 20, 8, 29, 46, 27, 28, 37, 32, -13⟩, ⟨-100, -83, -16,
    -101, -49, -11, -13, -31, -64, -17, -67, -1, -9, -81, -41, -25, -53, -4, -36, -23, -121⟩, ⟨-27,
    -28, -37, -32, -30, -12, -22, -69, -62, -42, -34, -48, -45, -18, -33, -39, -50, -20, -51, -29,
    -3⟩, ⟨20, 8, -14, 3, -16, -15, -6, -11, -13, 12, 22, -17, -24, -1, -9, 5, 2, -25, -10, -4, 7⟩,
    ⟨31, 21, 17, 24, 1, 9, -5, 41, 25, 10, 4, 36, 23, -8, 14, -3, 16, 15, 6, 11, 13⟩, ⟨48, 45, 18,
    33, 39, 50, 20, 51, 29, 3, 27, 28, 37, 32, 30, 12, 22, 69, 62, 42, 34⟩, ⟨25, 10, 4, -7, 23, 35,
    14, -3, 16, 15, 6, 11, 13, 31, 21, 17, 24, 1, 9, -5, -2⟩, ⟨-29, -3, 16, 15, 6, -32, 13, -12, 21,
    17, -19, 1, 9, -5, -2, -18, 10, -39, -50, -20, -8⟩, ⟨13, 31, 21, 17, 24, 1, 9, -5, -2, 25, 10,
    4, -7, -20, -8, 14, -3, 16, 15, 6, 11⟩, ⟨8, -14, 3, -16, -15, -6, -11, -13, -31, -21, -17, -24,
    -1, -9, 5, 2, -25, -10, -4, 7, 20⟩, ⟨26, 19, -1, -9, 5, 2, -25, -10, -4, 7, -23, 8, -14, 3, 27,
    -15, -6, -11, -13, 12, -21⟩, ⟨-10, -4, -36, -23, 8, -14, 3, -16, -15, -6, -11, -13, -31, -21,
    -17, -24, -1, -9, 5, -41, -25⟩, ⟨121, 100, 83, 16, 101, 49, 11, 13, 31, 64, 17, 67, 1, 9, 81,
    41, 25, 53, 4, 36, 23⟩, ⟨-7, -20, -51, -72, -46, -70, -28, -37, -75, -73, -55, -65, -26, -62,
    -42, -77, -91, -88, -61, -76, -82⟩, 0]

/-- **For `c ≠ ±1` modulo 43 the number `t_1 − t_c` divides 43.** -/
theorem tk_sub_mul_wt : ∀ c : Fin 43, c ≠ 1 → c ≠ 42 → (tk 1 - tk c) * wt c = 43 := by
  decide +kernel

/-! ### (7d) Ideals that contain a number of small norm -/

theorem cardQuot_dvd_of_mem {P : Ideal R21} {x : R21} (hx : x ∈ P) :
    P.cardQuot ∣ (Nm x).natAbs := by
  rw [← cardQuot_span_singleton]
  exact Fermat.Lattice.cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem P).2 hx)

/-- An ideal with at least `|Nm x|` residues that contains `x ≠ 0` is generated by `x`. -/
theorem isPrincipal_of_mem {P : Ideal R21} {x : R21} (hx : x ∈ P) (h0 : Nm x ≠ 0)
    (hle : (Nm x).natAbs ≤ P.cardQuot) : P.IsPrincipal := by
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h, Nm_zero])
  have h := Fermat.Lattice.eq_of_le_of_cardQuot_le ((Ideal.span_singleton_le_iff_mem P).2 hx)
    (mt Ideal.span_singleton_eq_bot.1 hx0) (by rw [cardQuot_span_singleton]; exact hle)
  exact ⟨⟨x, h.symm⟩⟩

/-- A prime ideal that contains the norm of `π` contains a conjugate of `π`: the norm is the
product of the twenty-one conjugates. -/
theorem exists_conj_mem {P : Ideal R21} (hP : P.IsPrime) {π : R21} (h : ((Nm π : ℤ) : R21) ∈ P) :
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
theorem isPrincipal_of_natCast_mem {P : Ideal R21} (hP : P.IsMaximal) (π : R21) (n : ℕ)
    (hn : (Nm π).natAbs = n) (hpos : 0 < n) (hmem : (n : R21) ∈ P) (hle : n ≤ P.cardQuot) :
    P.IsPrincipal := by
  have h : ((Nm π : ℤ) : R21) ∈ P := by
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

The homomorphisms to a commutative ring `A` that send `t₁` to `r` are those of `Units.lean`:
the sequence `tauSeq r` (`τ_0 = 2`, `τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)`), the map `phi`
(`t_k ↦ τ_k`) and, if `τ_22 = τ_21` and `1 + τ_1 + … + τ_21 = 0`, the ring homomorphism
`phiHom r`. (In the files for 29 and 31 this file declares them. From 37 on the file of the
units needs them as well and declares them publicly, so they are taken from there.) -/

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

theorem rval_le : ∀ as : List ℕ, (∀ a ∈ as, a < 2 ^ 29) →
    2 ^ 40 * rval as ≤ 2 ^ 30 * (2 ^ 40) ^ as.length
  | [], _ => by simp [rval]
  | a :: as, h => by
    have ha : a < 2 ^ 29 := h a List.mem_cons_self
    have ih := rval_le as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 : a * (2 ^ 40) ^ as.length ≤ 2 ^ 29 * (2 ^ 40) ^ as.length :=
      Nat.mul_le_mul_right _ ha.le
    simp only [rval, List.length_cons]
    rw [pow_succ ((2 : ℕ) ^ 40) as.length]
    generalize ((2 : ℕ) ^ 40) ^ as.length = W at ih h1 ⊢
    generalize a * W = aW at h1 ⊢
    omega

theorem dot_le : ∀ ys as : List ℕ, (∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ 29) →
    dot ys as ≤ 15 * 2 ^ 29 * as.length
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | y :: ys, a :: as, hy, ha => by
    have ih := dot_le ys as (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have h1 : y * a ≤ 15 * 2 ^ 29 :=
      Nat.mul_le_mul (hy y List.mem_cons_self) (ha a List.mem_cons_self).le
    simp only [dot, List.length_cons]
    omega

/-- The product of `Z = Σ y_i·B^i` and `R = Σ a_i·B^(n−1−i)` (`B = 2^40`, `n` digits each, the
`y_i` at most 15 and the `a_i` below `2^29`) is `L + B^(n−1)·Σ y_i·a_i + B^n·H` with a small `L`:
the terms `y_i·a_l·B^(n−1+i−l)` with `i < l`, `i = l`, `i > l`. Everything is multiplied by `B²`
to keep the exponents in the natural numbers. -/
theorem mid_aux : ∀ ys as : List ℕ, ys.length = as.length → (∀ y ∈ ys, y ≤ 15) →
    (∀ a ∈ as, a < 2 ^ 29) → ∃ L H : ℕ,
      (2 ^ 40) ^ 2 * (zval ys * rval as) =
        L + (2 ^ 40) ^ (as.length + 1) * dot ys as + (2 ^ 40) ^ (as.length + 2) * H ∧
      L ≤ 2 ^ 34 * as.length * (2 ^ 40) ^ as.length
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
      have h1 : 2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ 30 * (2 ^ 40) ^ as.length) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hy0) hR
      have h2 := Nat.mul_le_mul_left (2 ^ 40) hL
      refine le_trans (Nat.add_le_add h1 h2) ?_
      have e1 : 2 ^ 40 * 15 * (2 ^ 30 * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ 34 * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ 30 + 2 ^ 34 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ 34 * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ 34 + 2 ^ 34 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)

/-- **The middle digit.** For twenty-one digits `y_i ≤ 15` and twenty-one coefficients
`a_i < 2^29`, the digit number 20, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40(20−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = 21) (hl' : as.length = 21)
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ 29) :
    mid (zval ys) (rval as) = dot ys as := by
  obtain ⟨L, H, e, hL⟩ := mid_aux ys as (hl.trans hl'.symm) hy ha
  have hd := dot_le ys as hy ha
  rw [hl'] at e hL hd
  have hL' : L < (2 ^ 40) ^ 22 := lt_of_le_of_lt hL (by norm_num)
  have hd' : dot ys as < 2 ^ 40 := lt_of_le_of_lt hd (by norm_num)
  have e0 : (2 : ℕ) ^ 800 = (2 ^ 40) ^ 20 := by rw [← pow_mul]
  have e1 : zval ys * rval as / (2 ^ 40) ^ 20 =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ 20) :=
    (Nat.mul_div_mul_left _ _ (by norm_num)).symm
  have e2 : zval ys * rval as / 2 ^ 800 = dot ys as + 2 ^ 40 * H := by
    rw [e0, e1, e, ← pow_add,
      show L + (2 ^ 40) ^ (21 + 1) * dot ys as + (2 ^ 40) ^ (21 + 2) * H =
        L + (2 ^ 40) ^ 22 * (dot ys as + 2 ^ 40 * H) by ring,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hL', zero_add]
  rw [mid, lo40_eq, nat_shr, nat_mul, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd']

/-! #### The stored number and its digits -/

/-- The twenty-one hexadecimal digits of `Y`. -/
def digs (Y : ℕ) : List ℕ :=
  [dig0 Y, dig1 Y, dig2 Y, dig3 Y, dig4 Y, dig5 Y, dig6 Y, dig7 Y, dig8 Y, dig9 Y, dig10 Y,
    dig11 Y, dig12 Y, dig13 Y, dig14 Y, dig15 Y, dig16 Y, dig17 Y, dig18 Y, dig19 Y, dig20 Y]

theorem digs_le (Y : ℕ) : ∀ y ∈ digs Y, y ≤ 15 := by
  intro y hy
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (rw [h]; exact Nat.and_le_right)

theorem spread_eq (Y : ℕ) : spread Y = zval (digs Y) := by
  -- `unfold`, not `rw`: `rw [spread]` goes on to try `rfl`, which unfolds the shift by 800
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
    show (2 : ℕ) ^ 560 = (2 ^ 40) ^ 14 by rw [← pow_mul],
    show (2 : ℕ) ^ 600 = (2 ^ 40) ^ 15 by rw [← pow_mul],
    show (2 : ℕ) ^ 640 = (2 ^ 40) ^ 16 by rw [← pow_mul],
    show (2 : ℕ) ^ 680 = (2 ^ 40) ^ 17 by rw [← pow_mul],
    show (2 : ℕ) ^ 720 = (2 ^ 40) ^ 18 by rw [← pow_mul],
    show (2 : ℕ) ^ 760 = (2 ^ 40) ^ 19 by rw [← pow_mul],
    show (2 : ℕ) ^ 800 = (2 ^ 40) ^ 20 by rw [← pow_mul]]
  generalize (2 : ℕ) ^ 40 = B
  ring

/-- **The number stored in `Y`**: the coefficient of `t_k` is the hexadecimal digit number
`k − 1` of `Y`, minus 8. (The components are in the order of the basis: `t₁, t₃, t₉, t₁₆, t₅,
t₁₅, t₂, t₆, t₁₈, t₁₁, t₁₀, t₁₃, t₄, t₁₂, t₇, t₂₁, t₂₀, t₁₇, t₈, t₁₉, t₁₄`.) -/
def numOf (Y : ℕ) : R21 :=
  ⟨(dig0 Y : ℤ) - 8, (dig2 Y : ℤ) - 8, (dig8 Y : ℤ) - 8, (dig15 Y : ℤ) - 8, (dig4 Y : ℤ) - 8,
    (dig14 Y : ℤ) - 8, (dig1 Y : ℤ) - 8, (dig5 Y : ℤ) - 8, (dig17 Y : ℤ) - 8, (dig10 Y : ℤ) - 8,
    (dig9 Y : ℤ) - 8, (dig12 Y : ℤ) - 8, (dig3 Y : ℤ) - 8, (dig11 Y : ℤ) - 8, (dig6 Y : ℤ) - 8,
    (dig20 Y : ℤ) - 8, (dig19 Y : ℤ) - 8, (dig16 Y : ℤ) - 8, (dig7 Y : ℤ) - 8, (dig18 Y : ℤ) - 8,
    (dig13 Y : ℤ) - 8⟩

/-- `t₁, …, t₂₁` in the order of their indices. -/
def tlist : List R21 := [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
  t18, t19, t20, t21]

/-- The value of a ring homomorphism at the stored number, from the digits: a linear form,
plus 8 because the digits are the components plus 8 and `t₁ + … + t₂₁ = −1`. -/
theorem map_numOf {A : Type*} [CommRing A] (ψ : R21 →+* A) (Y : ℕ) :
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

/-- The twenty-one coefficients packed in `R`, the highest first. -/
def unpack (R : ℕ) : List ℕ :=
  (List.range 21).map fun i => R / (2 ^ 40) ^ (20 - i) % 2 ^ 40

/-- **A packed row is right for the homomorphism `ψ`**: it is the number with the twenty-one
digits `unpack R` to the base `2^40`, they are below `2^29`, and they are the values of `ψ` at
`t₁, …, t₂₁`. For a homomorphism to the whole numbers modulo `m` this is a finite check. -/
def RowOK {A : Type*} [CommRing A] (ψ : R21 →+* A) (R : ℕ) : Prop :=
  rval (unpack R) = R ∧ (∀ a ∈ unpack R, a < 2 ^ 29) ∧
    (unpack R).map (Nat.cast : ℕ → A) = tlist.map ψ

instance {A : Type*} [CommRing A] [DecidableEq A] (ψ : R21 →+* A) (R : ℕ) :
    Decidable (RowOK ψ R) := by
  unfold RowOK
  infer_instance

/-- The function `val` of the table computes the value of the homomorphism: the middle digit
of one product is the linear form. -/
theorem cast_val {m : ℕ} (ψ : R21 →+* ZMod m) {R : ℕ} (h : RowOK ψ R) (Y : ℕ) :
    ((val m (spread Y) R : ℕ) : ZMod m) = ψ (numOf Y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm := mid_eq (digs Y) (unpack R) rfl rfl (digs_le Y) h2
  rw [h1, ← spread_eq] at hm
  rw [val, nat_mod, nat_add, ZMod.natCast_mod, Nat.cast_add, hm, cast_dot, h3, map_numOf,
    Nat.cast_ofNat]

theorem cast_modmul (m a b : ℕ) :
    ((Nat.mod (Nat.mul a b) m : ℕ) : ZMod m) = (a : ZMod m) * (b : ZMod m) := by
  rw [nat_mod, nat_mul, ZMod.natCast_mod, Nat.cast_mul]

/-- The product of the values of a homomorphism at the twenty-one conjugates is its value at
the norm. -/
theorem map_prodConj {A : Type*} [CommRing A] (φ : R21 →+* A) (x : R21) :
    (φ.comp (conjs 0)) x * (φ.comp (conjs 1)) x * (φ.comp (conjs 2)) x * (φ.comp (conjs 3)) x *
      (φ.comp (conjs 4)) x * (φ.comp (conjs 5)) x * (φ.comp (conjs 6)) x * (φ.comp (conjs 7)) x *
      (φ.comp (conjs 8)) x * (φ.comp (conjs 9)) x * (φ.comp (conjs 10)) x *
      (φ.comp (conjs 11)) x * (φ.comp (conjs 12)) x * (φ.comp (conjs 13)) x *
      (φ.comp (conjs 14)) x * (φ.comp (conjs 15)) x * (φ.comp (conjs 16)) x *
      (φ.comp (conjs 17)) x * (φ.comp (conjs 18)) x * (φ.comp (conjs 19)) x *
      (φ.comp (conjs 20)) x =
      ((Nm x : ℤ) : A) := by
  have h := congrArg φ (prodConj_eq_Nm x)
  rw [map_intCast, prodConj] at h
  simp only [map_mul] at h
  simpa only [RingHom.comp_apply, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four,
    conjs_five, conjs_six, conjs_seven, conjs_eight, conjs_nine, conjs_ten, conjs_eleven,
    conjs_twelve, conjs_thirteen, conjs_fourteen, conjs_fifteen, conjs_sixteen, conjs_seventeen,
    conjs_eighteen, conjs_nineteen, conjs_twenty] using h

/-- **The norm of the stored number modulo `m`**, as the table computes it: the product of the
twenty-one values. -/
theorem cast_prod {m : ℕ} (φ : R21 →+* ZMod m) (rows : Fin 21 → ℕ)
    (h : ∀ j, RowOK (φ.comp (conjs j)) (rows j)) (Y : ℕ) :
    ((val m (spread Y) (rows 0) : ℕ) : ZMod m) * (val m (spread Y) (rows 1) : ℕ) *
      (val m (spread Y) (rows 2) : ℕ) * (val m (spread Y) (rows 3) : ℕ) *
      (val m (spread Y) (rows 4) : ℕ) * (val m (spread Y) (rows 5) : ℕ) *
      (val m (spread Y) (rows 6) : ℕ) * (val m (spread Y) (rows 7) : ℕ) *
      (val m (spread Y) (rows 8) : ℕ) * (val m (spread Y) (rows 9) : ℕ) *
      (val m (spread Y) (rows 10) : ℕ) * (val m (spread Y) (rows 11) : ℕ) *
      (val m (spread Y) (rows 12) : ℕ) * (val m (spread Y) (rows 13) : ℕ) *
      (val m (spread Y) (rows 14) : ℕ) * (val m (spread Y) (rows 15) : ℕ) *
      (val m (spread Y) (rows 16) : ℕ) * (val m (spread Y) (rows 17) : ℕ) *
      (val m (spread Y) (rows 18) : ℕ) * (val m (spread Y) (rows 19) : ℕ) *
      (val m (spread Y) (rows 20) : ℕ) =
      ((Nm (numOf Y) : ℤ) : ZMod m) := by
  rw [cast_val _ (h 0), cast_val _ (h 1), cast_val _ (h 2), cast_val _ (h 3), cast_val _ (h 4),
    cast_val _ (h 5), cast_val _ (h 6), cast_val _ (h 7), cast_val _ (h 8), cast_val _ (h 9),
    cast_val _ (h 10), cast_val _ (h 11), cast_val _ (h 12), cast_val _ (h 13), cast_val _ (h 14),
    cast_val _ (h 15), cast_val _ (h 16), cast_val _ (h 17), cast_val _ (h 18), cast_val _ (h 19),
    cast_val _ (h 20), map_prodConj]

/-! #### The two auxiliary primes -/

theorem aux1_fold : tauSeq (auxR1 : ZMod auxM1) 22 = tauSeq (auxR1 : ZMod auxM1) 21 := by
  decide +kernel

theorem aux1_sum : 1 + tauSeq (auxR1 : ZMod auxM1) 1 + tauSeq (auxR1 : ZMod auxM1) 2 +
    tauSeq (auxR1 : ZMod auxM1) 3 + tauSeq (auxR1 : ZMod auxM1) 4 + tauSeq (auxR1 : ZMod auxM1) 5 +
    tauSeq (auxR1 : ZMod auxM1) 6 + tauSeq (auxR1 : ZMod auxM1) 7 + tauSeq (auxR1 : ZMod auxM1) 8 +
    tauSeq (auxR1 : ZMod auxM1) 9 + tauSeq (auxR1 : ZMod auxM1) 10 +
    tauSeq (auxR1 : ZMod auxM1) 11 + tauSeq (auxR1 : ZMod auxM1) 12 +
    tauSeq (auxR1 : ZMod auxM1) 13 + tauSeq (auxR1 : ZMod auxM1) 14 +
    tauSeq (auxR1 : ZMod auxM1) 15 + tauSeq (auxR1 : ZMod auxM1) 16 +
    tauSeq (auxR1 : ZMod auxM1) 17 + tauSeq (auxR1 : ZMod auxM1) 18 +
    tauSeq (auxR1 : ZMod auxM1) 19 + tauSeq (auxR1 : ZMod auxM1) 20 +
    tauSeq (auxR1 : ZMod auxM1) 21 = 0 := by
  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM1` that sends `t₁` to `auxR1`. -/
def φ₁ : R21 →+* ZMod auxM1 := phiHom (auxR1 : ZMod auxM1) aux1_fold aux1_sum

/-- The twenty-one packed rows modulo `auxM1`. -/
def rows1 : Fin 21 → ℕ :=
  ![row1_0, row1_1, row1_2, row1_3, row1_4, row1_5, row1_6, row1_7, row1_8, row1_9, row1_10,
    row1_11, row1_12, row1_13, row1_14, row1_15, row1_16, row1_17, row1_18, row1_19, row1_20]

/-- The row number `j` holds the values of the homomorphism `φ₁` after `j` conjugations. -/
theorem rows1_ok : ∀ j, RowOK (φ₁.comp (conjs j)) (rows1 j) := by decide +kernel

theorem cast_prod1 (Y : ℕ) :
    ((prod1 (spread Y) : ℕ) : ZMod auxM1) = ((Nm (numOf Y) : ℤ) : ZMod auxM1) := by
  simp only [prod1, cast_modmul]
  exact cast_prod φ₁ rows1 rows1_ok Y

theorem aux2_fold : tauSeq (auxR2 : ZMod auxM2) 22 = tauSeq (auxR2 : ZMod auxM2) 21 := by
  decide +kernel

theorem aux2_sum : 1 + tauSeq (auxR2 : ZMod auxM2) 1 + tauSeq (auxR2 : ZMod auxM2) 2 +
    tauSeq (auxR2 : ZMod auxM2) 3 + tauSeq (auxR2 : ZMod auxM2) 4 + tauSeq (auxR2 : ZMod auxM2) 5 +
    tauSeq (auxR2 : ZMod auxM2) 6 + tauSeq (auxR2 : ZMod auxM2) 7 + tauSeq (auxR2 : ZMod auxM2) 8 +
    tauSeq (auxR2 : ZMod auxM2) 9 + tauSeq (auxR2 : ZMod auxM2) 10 +
    tauSeq (auxR2 : ZMod auxM2) 11 + tauSeq (auxR2 : ZMod auxM2) 12 +
    tauSeq (auxR2 : ZMod auxM2) 13 + tauSeq (auxR2 : ZMod auxM2) 14 +
    tauSeq (auxR2 : ZMod auxM2) 15 + tauSeq (auxR2 : ZMod auxM2) 16 +
    tauSeq (auxR2 : ZMod auxM2) 17 + tauSeq (auxR2 : ZMod auxM2) 18 +
    tauSeq (auxR2 : ZMod auxM2) 19 + tauSeq (auxR2 : ZMod auxM2) 20 +
    tauSeq (auxR2 : ZMod auxM2) 21 = 0 := by
  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM2` that sends `t₁` to `auxR2`. -/
def φ₂ : R21 →+* ZMod auxM2 := phiHom (auxR2 : ZMod auxM2) aux2_fold aux2_sum

/-- The twenty-one packed rows modulo `auxM2`. -/
def rows2 : Fin 21 → ℕ :=
  ![row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9, row2_10,
    row2_11, row2_12, row2_13, row2_14, row2_15, row2_16, row2_17, row2_18, row2_19, row2_20]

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
  have key : T (numOf Y) = ((Nat.mul 43 (sumSq Y) + 1344 : ℕ) : ℤ) -
      ((Nat.mul 2 (sq (sumDig Y)) + Nat.mul 16 (sumDig Y) : ℕ) : ℤ) := by
    rw [T_eq]
    simp only [numOf, sumSq, sumDig, sq, nat_add, nat_mul]
    push_cast
    ring
  rw [key]
  exact Int.le_natCast_sub _ _

theorem traceLim_eq :
    (traceLim : ℤ) = 21 ^ 21 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 536870912) ^ 2 := by
  norm_num [traceLim, auxM1, auxM2]

/-- The size: the inequality of the means and the check on the trace form bound the norm of the
stored number. -/
theorem abs_Nm_numOf_lt {Y : ℕ} (h : traceOf Y ^ 21 < traceLim) :
    |Nm (numOf Y)| < (auxM1 : ℤ) * (auxM2 : ℤ) - 536870912 := by
  have h1 := amgm (numOf Y)
  have h2 : T (numOf Y) ^ 21 ≤ (traceOf Y : ℤ) ^ 21 :=
    pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) 21
  have h3 : (traceOf Y : ℤ) ^ 21 < 21 ^ 21 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 536870912) ^ 2 := by
    rw [← traceLim_eq]
    exact_mod_cast h
  have h4 : (21 : ℤ) ^ 21 * Nm (numOf Y) ^ 2 <
      21 ^ 21 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 536870912) ^ 2 :=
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
and its absolute value is less than their product minus `2^29` (`abs_Nm_numOf_lt`), and
`s < 2^29`. -/
theorem normIs_sound {s Y : ℕ} (h : normIs s Y = true) : ∃ x : R21, (Nm x).natAbs = s := by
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

/-- A prime above 18657 has no common factor with the product of the primes up to 18657. -/
theorem not_gcdOK {q : ℕ} (hq : q.Prime) (h : 18657 < q) : ¬gcdOK q = true := by
  intro hg
  unfold gcdOK at hg
  rw [Nat.blt_eq] at hg
  rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_left q primProd) with h1 | h1
  · omega
  · have hdp := Nat.gcd_dvd_right q primProd
    rw [h1, ← primProd_eq] at hdp
    rcases dvd_of_dvd_foldl hq primList 1 hdp with h2 | ⟨d, hd, hqd⟩
    · exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
    · have hd1 : d ≤ 18657 := Nat.le_of_ble_eq_true (List.all_eq_true.1 primList_le d hd)
      have hd2 := Nat.le_of_dvd (primList_pos d hd) hqd
      omega

/-- **For every prime `q ≡ ±1` modulo 43 up to 348,111,258 there is a number of norm `±q`**: the
891,131 entries of the table. Below `43·434` the list `smallTab`; from there on the walk (`cover`),
in which a candidate without an entry has a common factor with the product of the primes up to
18657. -/
theorem exists_natAbs_Nm_eq_prime {q : ℕ} (hq : q.Prime) (hmod : q % 43 = 1 ∨ q % 43 = 42)
    (hle : q ≤ 348111258) : ∃ x : R21, (Nm x).natAbs = q := by
  have hq1 := hq.one_lt
  by_cases hj : q / 43 < 434
  · have h := small_ok ⟨q / 43, hj⟩
    have hok : okSmall q = true := by
      rcases hmod with hm | hm
      · have e : 43 * (q / 43) + 1 = q := by omega
        have h1 := h.1
        rwa [e] at h1
      · have e : 43 * (q / 43) + 42 = q := by omega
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
  · rcases cover (q / 43) (by omega) (by omega) q (by omega) with hg | ⟨Y, hY⟩
    · exact absurd hg (not_gcdOK hq (by omega))
    · exact normIs_sound hY

/-- What the check `powsOK` says. -/
theorem le_of_powsOK {q s f : ℕ} (h : powsOK q s = true) (hf : 0 < f) (hf' : f ≤ 28)
    (hle : q ^ f ≤ 348111258) (hmod : q ^ f % 43 = 1 ∨ q ^ f % 43 = 42) : s ≤ q ^ f := by
  unfold powsOK at h
  rw [List.all_eq_true] at h
  have h1 := h (f - 1) (List.mem_range.2 (by omega))
  rw [show f - 1 + 1 = f by omega, Bool.or_eq_true] at h1
  rcases h1 with h2 | h2
  · have h3 : (Nat.ble (q ^ f) 348111258 &&
        (Nat.beq (q ^ f % 43) 1 || Nat.beq (q ^ f % 43) 42)) = true := by
      rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq]
      exact ⟨hle, hmod⟩
    rw [h3] at h2
    exact absurd h2 (by decide)
  · exact Nat.le_of_ble_eq_true h2

/-- What the check `specEntry` says: no power of `q` qualifies, or the list has a number of norm
`±q^a` and every power that qualifies is at least `q^a`. -/
theorem of_specEntry {q : ℕ} : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, 0 < e.2.1) →
    specEntry q l = true → powsOK q 348111259 = true ∨
      ∃ a Y : ℕ, 0 < a ∧ normIs (q ^ a) Y = true ∧ powsOK q (q ^ a) = true
  | [], _, h => Or.inl h
  | (q', a, Y) :: l, hl, h => by
    unfold specEntry at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact Or.inr ⟨a, Y, hl (q', a, Y) List.mem_cons_self, h.1, h.2⟩
    · exact of_specEntry l (fun e he => hl e (List.mem_cons_of_mem _ he)) h

theorem specTab_pos : ∀ e ∈ specTab, 0 < e.2.1 := by decide +kernel

/-- The 38 checks `spec_ok_0`, …, `spec_ok_37` together. -/
theorem specOK_of_lt {q : ℕ} (h : q < 18658) : specOK q = true := by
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
  rcases lt_or_ge q 12500 with h24 | h24
  · exact key 12000 500 spec_ok_24 h23 (by omega)
  rcases lt_or_ge q 13000 with h25 | h25
  · exact key 12500 500 spec_ok_25 h24 (by omega)
  rcases lt_or_ge q 13500 with h26 | h26
  · exact key 13000 500 spec_ok_26 h25 (by omega)
  rcases lt_or_ge q 14000 with h27 | h27
  · exact key 13500 500 spec_ok_27 h26 (by omega)
  rcases lt_or_ge q 14500 with h28 | h28
  · exact key 14000 500 spec_ok_28 h27 (by omega)
  rcases lt_or_ge q 15000 with h29 | h29
  · exact key 14500 500 spec_ok_29 h28 (by omega)
  rcases lt_or_ge q 15500 with h30 | h30
  · exact key 15000 500 spec_ok_30 h29 (by omega)
  rcases lt_or_ge q 16000 with h31 | h31
  · exact key 15500 500 spec_ok_31 h30 (by omega)
  rcases lt_or_ge q 16500 with h32 | h32
  · exact key 16000 500 spec_ok_32 h31 (by omega)
  rcases lt_or_ge q 17000 with h33 | h33
  · exact key 16500 500 spec_ok_33 h32 (by omega)
  rcases lt_or_ge q 17500 with h34 | h34
  · exact key 17000 500 spec_ok_34 h33 (by omega)
  rcases lt_or_ge q 18000 with h35 | h35
  · exact key 17500 500 spec_ok_35 h34 (by omega)
  rcases lt_or_ge q 18500 with h36 | h36
  · exact key 18000 500 spec_ok_36 h35 (by omega)
  · exact key 18500 158 spec_ok_37 h36 (by omega)

/-- **For a prime `q ≢ ±1` modulo 43 with a power `q^f ≡ ±1` up to 348,111,258 there is a number
of norm `±q^a` with `1 ≤ a` and `q^a ≤ q^f`**: the 13 entries of `specTab`. Here `f ≥ 2`, so
`q ≤ 18657`. -/
theorem exists_natAbs_Nm_eq_pow {q f : ℕ} (hq : q.Prime) (hf : 0 < f)
    (hle : q ^ f ≤ 348111258) (hmod : q ^ f % 43 = 1 ∨ q ^ f % 43 = 42)
    (hq1 : ¬(q % 43 = 1 ∨ q % 43 = 42)) :
    ∃ (a : ℕ) (x : R21), 0 < a ∧ q ^ a ≤ q ^ f ∧ (Nm x).natAbs = q ^ a := by
  have hq2 := hq.two_le
  have hf2 : 2 ≤ f := by
    by_contra hlt
    have e : f = 1 := by omega
    rw [e, pow_one] at hmod
    exact hq1 hmod
  have hqlt : q < 18658 := by
    by_contra hge
    have h1 : 18658 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : q ^ 2 ≤ q ^ f := Nat.pow_le_pow_right hq.pos hf2
    omega
  have hf28 : f ≤ 28 := by
    by_contra hgt
    have h1 : 2 ^ 29 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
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
  · have h1 := le_of_powsOK h hf hf28 hle hmod
    omega
  · obtain ⟨x, hx⟩ := normIs_sound hn
    exact ⟨a, x, ha, le_of_powsOK hp hf hf28 hle hmod, hx⟩

/-! ### (7h) The maximal ideals with at most 348,111,258 residues are principal -/

/-- **Every maximal ideal with at most 348,111,258 residues is principal.** -/
theorem isPrincipal_of_cardQuot_le (P : Ideal R21) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ 348111258) : P.IsPrincipal := by
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨h1, hmem, q, f, hq, hf, hqf⟩ := residue_facts P hP0
  have hne1 : P.cardQuot ≠ 1 := fun h => hP.ne_top (Submodule.cardQuot_eq_one_iff.1 h)
  by_cases hc : Fin.ofNat 43 P.cardQuot = 1 ∨ Fin.ofNat 43 P.cardQuot = 42
  · -- the number of residues `q^f` is `±1` modulo 43: the table has a number whose norm is,
    -- up to sign, a power of `q` that is at most `q^f`
    have hmod : P.cardQuot % 43 = 1 ∨ P.cardQuot % 43 = 42 := by
      rcases hc with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have hqmem : (q : R21) ∈ P := by
      rw [hqf, Nat.cast_pow] at hmem
      exact hP.isPrime.mem_of_pow_mem f hmem
    rw [hqf] at hk hmod
    by_cases hq1 : q % 43 = 1 ∨ q % 43 = 42
    · have hqle : q ≤ q ^ f := Nat.le_self_pow hf.ne' q
      obtain ⟨π, hπ⟩ := exists_natAbs_Nm_eq_prime hq hq1 (hqle.trans hk)
      exact isPrincipal_of_natCast_mem hP π q hπ hq.pos hqmem (by rw [hqf]; exact hqle)
    · obtain ⟨a, π, ha, hle, hπ⟩ := exists_natAbs_Nm_eq_pow hq hf hk hmod hq1
      refine isPrincipal_of_natCast_mem hP π (q ^ a) hπ (pow_pos hq.pos a) ?_
        (by rw [hqf]; exact hle)
      rw [Nat.cast_pow]
      exact Ideal.pow_mem_of_mem P hqmem a ha
  · -- otherwise `t_1 − t_k` divides 43, so 43 is in the ideal, and so is a number of norm 43
    rw [not_or] at hc
    have h43 : ((Nm μ : ℤ) : R21) ∈ P := by
      have h2 := P.mul_mem_right (wt (Fin.ofNat 43 P.cardQuot)) h1
      rw [tk_sub_mul_wt _ hc.1 hc.2] at h2
      rw [Nm_μ, Int.cast_ofNat]
      exact h2
    obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h43
    rw [Nm_μ] at hN
    have hdvd := cardQuot_dvd_of_mem hϖ
    rw [hN] at hdvd
    have h43' : P.cardQuot = 43 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 43)).1 hdvd with h | h
      · exact absurd h hne1
      · exact h
    exact isPrincipal_of_mem hϖ (by rw [hN]; norm_num) (by rw [hN, h43']; rfl)

/-! ### (8) Hermite's bound

The general theorem (`Fermat.Lattice.isPrincipalIdealRing_of_short'`) asks for the maximal
ideals with at most `k` residues to be principal for every `k` with
`k²·21^21·3^210 ≤ 4^210·43^20`. For 29 and 31 the table reaches the largest such `k`. Here it
is 3,714,918,624,545,411, about 10,671,641 times the reach of the table. -/

theorem bound (k : ℕ)
    (h : (k : ℤ) ^ 2 * ((21 : ℕ) : ℤ) ^ 21 * 3 ^ (21 * (21 - 1) / 2) ≤
      4 ^ (21 * (21 - 1) / 2) * (Matrix.of fun i j => B21 (b21 i) (b21 j)).det) :
    k ≤ 3714918624545411 := by
  rw [det_gram] at h
  by_contra hk
  have h1 : (3714918624545412 : ℤ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have h2 : (3714918624545412 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  norm_num at h h2
  linarith

/-! ### (9) Between the table and Hermite's bound: a weighted count of short numbers

`Fermat/Lattice/Blichfeldt.lean`: give every number `x` with `T x < ρ` the weight `ρ − T x`. If
the weights add up to more than `ρ·N`, one residue class of an ideal with `N` residues has
weight more than `ρ`, and then two numbers of that class have a difference `d ≠ 0` with
`T d < 2ρ` (Blichfeldt's averaging argument); `d` is in the ideal, and `|Nm d|² ≤ ((2ρ − 1)/21)^21`
by the inequality of the means. If that is at most `(348111258·N)²`, the ideal is principal: it
contains `d`, the multiples of `d` have at most 348111258 times as many residues as the ideal,
and the maximal ideals with at most 348111258 residues are principal (the table;
`Fermat.Lattice.isPrincipal_of_small`).

What this file supplies: the list `levels` of 545 pairs `(ρ, L)`, in six parts, with two
checks by the kernel. `levels_chain`: `(2ρ − 1)^21 ≤ 21^21·(348111258·L')²` for the `L'` of the pair
before (for the first pair `L' = 348111259`). `levels_weight_1`, …, `levels_weight_6`:
`ρ·L < W(ρ) + ρ`, where `W(ρ)` is the total weight of a set of numbers with `T < ρ`; so
`ρ·N < W(ρ)` for every `N < L`. The number `N` of residues of an ideal with
`348111258 < N ≤ 3714918624545411` is below the first `L` or between two consecutive ones, and
the last `L` is above 3714918624545411.

The weight is `Fermat.Lattice.weightLB`: it reads the number of vectors `y` with entries between
−7 and 7, with a given sum of squares up to 52 and a given sum between −10 and 10, off the digits
of one power of a natural number, and weighs the `x = y + k·(1, …, 1)` with `|k| ≤ 10` and
`T x = 43·Σxᵢ² − 2·(Σxᵢ)² < ρ`. (The pairs were computed with `experiments/path_ac_blichfeldt.py`:
`W(ρ)` is the exact weight of all `x` with `T x < ρ`, each `ρ` is the largest that the chain
allows, and each `L` the largest with `ρ·L < W(ρ) + ρ`. The kernel only checks the two
inequalities.) -/

/-- The trace form of the number with the components `y` is the form of `Pigeonhole.lean`. -/
theorem T_coordEquiv_symm (y : Fin 21 → ℤ) : T (coordEquiv.symm y) = Fermat.Lattice.Tf 21 y := by
  rw [T_eq, Fermat.Lattice.Tf, Fermat.Lattice.sq_cast, Fermat.Lattice.sm, sum_univ_twentyOne,
    sum_univ_twentyOne]
  change 43 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2 +
      y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 + y 15 ^ 2 +
      y 16 ^ 2 + y 17 ^ 2 + y 18 ^ 2 + y 19 ^ 2 + y 20 ^ 2) -
      2 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9 + y 10 + y 11 + y 12 + y 13 +
        y 14 + y 15 + y 16 + y 17 + y 18 + y 19 + y 20) ^ 2 =
    (2 * ((21 : ℕ) : ℤ) + 1) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 +
      y 6 ^ 2 + y 7 ^ 2 + y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 +
      y 15 ^ 2 + y 16 ^ 2 + y 17 ^ 2 + y 18 ^ 2 + y 19 ^ 2 + y 20 ^ 2) -
      2 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9 + y 10 + y 11 + y 12 + y 13 +
        y 14 + y 15 + y 16 + y 17 + y 18 + y 19 + y 20) ^ 2
  norm_num

/-- The levels `(ρ, L)`, part 1 of 6. -/
def levels_1 : List (ℕ × ℕ) :=
  [(445, 360758574), (446, 369324421), (447, 378123019), (448, 387312849), (449, 396461745),
    (450, 405569979), (451, 414637822), (452, 424171156), (453, 433662400), (454, 443750004),
    (455, 454220259), (456, 465459496), (457, 476649546), (458, 487790731), (459, 498883371),
    (460, 509927782), (461, 520924278), (462, 532743553), (463, 544511772), (464, 556229267),
    (465, 567896364), (466, 579814686), (467, 592008362), (468, 604149927), (469, 617098276),
    (470, 629991525), (471, 643622519), (472, 658278602), (473, 672872715), (474, 687582156),
    (475, 703305746), (476, 718963271), (477, 734555145), (478, 750712603), (479, 766802598),
    (480, 783891670), (481, 800909685), (482, 817857085), (483, 835520894), (484, 854344344),
    (485, 874415559), (486, 894404176), (487, 915536714), (488, 937097501), (489, 959885091),
    (490, 983892342), (491, 1008852967), (492, 1033712126), (493, 1058470437), (495, 1108736300),
    (497, 1160500883), (499, 1215899574), (501, 1271457808), (503, 1326574227), (505, 1381990864),
    (507, 1437704165), (509, 1494951837), (511, 1557656039), (513, 1622025763), (515, 1689296572),
    (517, 1757975229), (519, 1829176114), (521, 1901773637), (523, 1977010587), (525, 2052928317),
    (527, 2133304235), (529, 2216367049), (531, 2304248177), (533, 2398216127), (535, 2496734787),
    (537, 2594519603), (539, 2695967787), (541, 2803984123), (543, 2919667382), (545, 3034501589),
    (547, 3148496057), (549, 3268561779), (551, 3387755879), (552, 3448628095), (553, 3510965669),
    (554, 3573078198), (555, 3638397326), (556, 3703481493), (557, 3771545698), (558, 3843503109),
    (559, 3915203068), (560, 3987559624), (561, 4063782091), (562, 4139733304), (563, 4215414709),
    (564, 4293576341)]

/-- The levels `(ρ, L)`, part 2 of 6. -/
def levels_2 : List (ℕ × ℕ) :=
  [(565, 4371461295), (566, 4453174175), (567, 4534598825), (568, 4615736769), (569, 4699839917),
    (570, 4788283087), (571, 4881353223), (572, 4974097939), (573, 5071140967), (574, 5170299850),
    (575, 5274030151), (576, 5382312111), (577, 5494316622), (578, 5605933574), (580, 5828012821),
    (582, 6056784919), (584, 6296015713), (586, 6544111441), (588, 6790519444), (590, 7035256883),
    (592, 7284929880), (594, 7532921577), (596, 7799995748), (598, 8076522851), (600, 8360551721),
    (602, 8654873766), (604, 8959086578), (606, 9265399030), (608, 9583441455), (610, 9909359515),
    (612, 10240058601), (614, 10589624627), (616, 10946825557), (618, 11330491616),
    (620, 11734994560), (622, 12143882872), (624, 12557921697), (626, 12986100501),
    (628, 13445497433), (630, 13912585716), (632, 14376717743), (634, 14849114074),
    (636, 15329696744), (638, 15813651226), (640, 16314247474), (642, 16834065053),
    (644, 17385061060), (646, 17949272751), (648, 18539704105), (650, 19136068666),
    (651, 19437652802), (652, 19751406323), (653, 20064198884), (654, 20376034893),
    (655, 20697887013), (656, 21033246033), (657, 21382789813), (658, 21731271149),
    (659, 22093189442), (660, 22463116179), (662, 23245211916), (664, 24064246877),
    (666, 24878362710), (668, 25714343506), (670, 26584746782), (672, 27485867444),
    (674, 28381640209), (676, 29272112544), (678, 30180592638), (680, 31083728731),
    (682, 32042847506), (684, 33031174190), (686, 34044106702), (688, 35092605607),
    (690, 36171575338), (692, 37258335938), (694, 38380007891), (696, 39527803570),
    (698, 40689828057), (700, 41913503326), (702, 43163072103), (704, 44492364336),
    (706, 45888509121), (708, 47298007180), (710, 48722757488), (712, 50188871622),
    (714, 51746640680), (716, 53325484924), (718, 54895533378), (720, 56488201373),
    (722, 58103300936)]

/-- The levels `(ρ, L)`, part 3 of 6. -/
def levels_3 : List (ℕ × ℕ) :=
  [(724, 59730324209), (726, 61411976987), (728, 63147477913), (730, 64970196315),
    (732, 66830210929), (734, 68763263709), (736, 70714327612), (738, 72719380099),
    (740, 74749620724), (742, 76871644109), (744, 79103592838), (746, 81430531134),
    (748, 83896741845), (750, 86465122415), (752, 89019841386), (754, 91636178271),
    (756, 94350733999), (758, 97155765283), (761, 101335667353), (764, 105552372835),
    (767, 109824215993), (769, 112831497251), (771, 115905119193), (773, 119089882305),
    (775, 122325178082), (777, 125654724055), (779, 129021781669), (781, 132471951658),
    (783, 135950267962), (785, 139567463166), (787, 143301193354), (789, 147180251324),
    (791, 151253819227), (793, 155471230426), (795, 159667421945), (797, 163965153710),
    (799, 168435144571), (801, 173091603215), (804, 180032854067), (807, 187078707896),
    (809, 191798854193), (811, 196672010576), (813, 201660266945), (815, 206781062143),
    (817, 212130670396), (819, 217606460270), (821, 223144096060), (823, 228804017850),
    (825, 234615864664), (827, 240481443879), (829, 246692508296), (831, 253070110334),
    (833, 259765648324), (835, 266823521411), (837, 273940636302), (839, 281118647523),
    (842, 292246670925), (845, 303842890512), (848, 315357061375), (851, 327063070590),
    (854, 339064978064), (857, 351568507132), (860, 364619052831), (863, 378091756874),
    (866, 391836461785), (869, 405962004219), (871, 415707119689), (873, 425752635909),
    (875, 436151054503), (877, 447027383119), (880, 463849834779), (883, 480850458654),
    (886, 498812609759), (889, 517137785695), (892, 535518848335), (895, 554133785408),
    (898, 573355462370), (901, 593325130712), (904, 614195032899), (907, 635683625420),
    (910, 657766674214), (912, 672679061539), (914, 688124402570), (916, 704163017595),
    (918, 720750935079), (920, 738125852134), (923, 765023850844), (926, 792182167858),
    (929, 820681242321), (932, 849630404914), (935, 878610161700)]

/-- The levels `(ρ, L)`, part 4 of 6. -/
def levels_4 : List (ℕ × ℕ) :=
  [(938, 907835891355), (941, 938254709996), (944, 969729076236), (947, 1002356541677),
    (950, 1035808648774), (953, 1070178481307), (956, 1105154905374), (959, 1141833200677),
    (962, 1180328919079), (965, 1220949226851), (968, 1261947482527), (971, 1304340937626),
    (974, 1348547218498), (977, 1392482017605), (980, 1437286371960), (983, 1482810704285),
    (986, 1529835578986), (989, 1578966065313), (992, 1629592047663), (995, 1681111287623),
    (998, 1734001672032), (1001, 1789188362471), (1004, 1846747453996), (1007, 1908040305287),
    (1010, 1970347798262), (1013, 2034133792260), (1016, 2100804578362), (1019, 2167524289569),
    (1022, 2234792236051), (1025, 2302699712303), (1028, 2373549765660), (1031, 2446591899350),
    (1034, 2521885433866), (1037, 2598690327074), (1040, 2677363012019), (1043, 2757935111821),
    (1046, 2842092165464), (1049, 2930757537439), (1052, 3022629310461), (1055, 3115307936164),
    (1058, 3212271846638), (1061, 3310809505228), (1064, 3409555021239), (1067, 3509268015602),
    (1070, 3611902421490), (1073, 3717807635986), (1076, 3827543500176), (1079, 3939924995601),
    (1082, 4054931475949), (1085, 4171857016064), (1088, 4294331977813), (1091, 4422371787770),
    (1094, 4557023345985), (1097, 4692775464287), (1100, 4832462213221), (1103, 4976967620680),
    (1106, 5120689092836), (1109, 5266503990104), (1112, 5414831857083), (1115, 5567720594870),
    (1118, 5726063532224), (1121, 5888456379305), (1124, 6053369679841), (1127, 6221918387122),
    (1130, 6396573836448), (1133, 6577358768209), (1136, 6768145933108), (1139, 6961622851027),
    (1142, 7159313810856), (1145, 7365348900116), (1149, 7640246197730), (1153, 7919026428939),
    (1156, 8133709636080), (1159, 8354670520170), (1162, 8582933256741), (1165, 8816242781354),
    (1168, 9054599193922), (1171, 9296609756919), (1174, 9549118877146), (1177, 9812204719826),
    (1180, 10087798507056), (1183, 10365495374842), (1186, 10650685167370), (1190, 11042921514707),
    (1194, 11436202819787), (1198, 11836628449200), (1202, 12252448156071), (1206, 12685508484472),
    (1210, 13128218267558), (1213, 13467920358348), (1216, 13819098751589)]

/-- The levels `(ρ, L)`, part 5 of 6. -/
def levels_5 : List (ℕ × ℕ) :=
  [(1219, 14181831195657), (1222, 14563293093718), (1226, 15080598923073), (1230, 15616546892953),
    (1234, 16163940328412), (1238, 16715738190094), (1242, 17279470145431), (1246, 17866609749048),
    (1250, 18473811538566), (1254, 19095710184371), (1258, 19734299073747), (1262, 20405448711988),
    (1266, 21115936262411), (1270, 21837806600475), (1274, 22590813851196), (1278, 23348824946602),
    (1282, 24115549485938), (1286, 24906498757721), (1290, 25724876837910), (1294, 26567620260592),
    (1298, 27431917094374), (1302, 28322152759394), (1306, 29254754861758), (1310, 30234795541093),
    (1314, 31230230359706), (1318, 32267733756073), (1322, 33308075165497), (1326, 34360616836001),
    (1330, 35448629557847), (1334, 36576448033819), (1338, 37734851700336), (1342, 38916873820354),
    (1346, 40144549722169), (1350, 41434999161682), (1354, 42772535651075), (1358, 44141725327202),
    (1362, 45554038868532), (1366, 46969868755563), (1370, 48407928424341), (1374, 49893730384123),
    (1378, 51433976588716), (1382, 53004288937979), (1386, 54612157436348), (1390, 56285669503885),
    (1394, 58047785928419), (1398, 59849562307438), (1402, 61707937356393), (1406, 63600812432922),
    (1410, 65506621464806), (1414, 67449038932187), (1418, 69461802758339), (1422, 71534218489941),
    (1426, 73650495023617), (1430, 75816231208137), (1434, 78077759043283), (1438, 80455249100246),
    (1442, 82866287146973), (1446, 85369460965454), (1450, 87887670338547), (1454, 90431934642957),
    (1458, 93045723017824), (1462, 95739779739884), (1466, 98504923129869), (1470, 101332372973802),
    (1474, 104234981333204), (1478, 107260097210905), (1482, 110421813477816),
    (1486, 113627375077674), (1490, 116952149345696), (1495, 121124743767256),
    (1500, 125374031878555), (1504, 128900484132434), (1508, 132525205055586),
    (1512, 136222102729693), (1516, 140000344021198), (1520, 143935584161934),
    (1524, 148060788598402), (1528, 152241025302030), (1533, 157663260199818),
    (1538, 163130202724154), (1543, 168695119308566), (1548, 174479829389168),
    (1553, 180445516143918), (1558, 186552920269334), (1562, 191632471739240),
    (1566, 196951413339845), (1571, 203744583958322), (1576, 210793421889778),
    (1581, 217899527398033), (1586, 225129280981027), (1591, 232636766096113)]

/-- The levels `(ρ, L)`, part 6 of 6. -/
def levels_6 : List (ℕ × ℕ) :=
  [(1596, 240373465424447), (1601, 248289159743726), (1606, 256553521905764),
    (1611, 265245748429082), (1616, 274130824514891), (1621, 283287144592122),
    (1626, 292491385935386), (1631, 301960251032153), (1636, 311781038405611),
    (1641, 321836401168165), (1646, 332176891128660), (1651, 343016195880399),
    (1656, 354272247319821), (1661, 365867296411179), (1666, 377614200060254),
    (1671, 389520964188208), (1676, 401827476541473), (1681, 414507846589970),
    (1686, 427483588664740), (1691, 440928241403850), (1696, 455074606694397),
    (1701, 469517687097018), (1706, 484460603544628), (1711, 499476726784552),
    (1716, 514817539318132), (1721, 530679100776964), (1726, 546964777921944),
    (1731, 563643905363858), (1736, 581044655920131), (1741, 599178422130352),
    (1746, 617782419379913), (1751, 636714647135861), (1756, 655840255841345),
    (1761, 675524791782896), (1766, 695857662926093), (1771, 716613381559310),
    (1776, 737969066670011), (1781, 760389534124931), (1786, 783372895717814),
    (1791, 807116636957533), (1796, 831029966971490), (1801, 855308963287389),
    (1806, 880406127391507), (1811, 906176693243364), (1816, 932471179621352),
    (1821, 959782030369636), (1826, 988337329693518), (1831, 1017452567611831),
    (1836, 1047353927773763), (1841, 1077392932458288), (1846, 1108190426270679),
    (1851, 1139996737260946), (1856, 1172472676712214), (1861, 1205760780469953),
    (1866, 1240465811397031), (1871, 1276351411340952), (1877, 1320644388386350),
    (1883, 1365461435727392), (1889, 1411295157468047), (1895, 1458884683706260),
    (1901, 1507590229942212), (1907, 1558207758186628), (1913, 1611289404023696),
    (1919, 1665952119614013), (1925, 1721461132621915), (1931, 1777975687470799),
    (1937, 1836549578940672), (1943, 1896642782162086), (1949, 1958668878658716),
    (1955, 2023910865685471), (1961, 2090924159126617), (1967, 2159348562685970),
    (1973, 2228708926809236), (1979, 2300476345734825), (1985, 2374284168878332),
    (1991, 2450123083304247), (1997, 2529830527042353), (2003, 2611652726585269),
    (2009, 2695634130809598), (2015, 2780570218484305), (2021, 2868142711318151),
    (2027, 2958232511677639), (2033, 3050745526763168), (2039, 3147523780502365),
    (2045, 3247180068888150), (2051, 3349798726628669), (2057, 3453165463270996),
    (2063, 3559670235427665), (2069, 3669280256736114), (2075, 3781459068516245)]

/-- The levels `(ρ, L)`: the numbers with `T < ρ` have total weight `Σ (ρ − T x)` more than
`ρ·N` for every `N < L`. -/
def levels : List (ℕ × ℕ) :=
  levels_1 ++ (levels_2 ++ (levels_3 ++ (levels_4 ++ (levels_5 ++ levels_6))))

/-- The radius of each level is small enough for the ideals with at least as many residues as
the level before reaches, and the first for those with more than 348,111,258 residues. -/
theorem levels_chain : Fermat.Lattice.ChainW 21 348111258 348111259 levels := by
  decide +kernel

section Weight

/-! The weight of `Blichfeldt.lean` is large enough at each level. One declaration for each part
of the list: within a declaration the kernel computes the power of the large number once. -/

set_option Elab.async false

theorem levels_weight_1 : ∀ e ∈ levels_1,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_2 : ∀ e ∈ levels_2,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_3 : ∀ e ∈ levels_3,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_4 : ∀ e ∈ levels_4,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_5 : ∀ e ∈ levels_5,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_6 : ∀ e ∈ levels_6,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  decide +kernel

end Weight

/-- At every level `(ρ, L)` the weight `W(ρ)` of `Blichfeldt.lean` is more than `ρ·(L − 1)`: the
six parts together. -/
theorem levels_weight : ∀ e ∈ levels,
    e.1 * e.2 < Fermat.Lattice.weightLB 21 10 7 10 295 96 52 e.1 + e.1 := by
  unfold levels
  exact List.forall_mem_append.2 ⟨levels_weight_1, List.forall_mem_append.2 ⟨levels_weight_2,
    List.forall_mem_append.2 ⟨levels_weight_3, List.forall_mem_append.2 ⟨levels_weight_4,
    List.forall_mem_append.2 ⟨levels_weight_5, levels_weight_6⟩⟩⟩⟩⟩

/-- For each level `(ρ, L)` there is a finite set of numbers whose weights `ρ − T x` add up to
more than `ρ·(L − 1)` (the form in which `Fermat.Lattice.isPrincipal_maximal_of_wlevels` asks
for it, with `B21 x x` for `T x`). -/
theorem levels_short : ∀ e ∈ levels, ∃ X : Finset R21,
    (e.1 : ℤ) * e.2 < ∑ x ∈ X, ((e.1 : ℤ) - B21 x x) + e.1 := by
  intro e he
  obtain ⟨X, -, hX⟩ := Fermat.Lattice.exists_weighted_finset_of_levels 21 10 10 7 10 295 96 52
    rfl (by decide) (by decide) levels levels_weight e he
  refine ⟨X.map coordEquiv.symm.toEquiv.toEmbedding, ?_⟩
  have key : ∑ x ∈ X.map coordEquiv.symm.toEquiv.toEmbedding, ((e.1 : ℤ) - B21 x x) =
      ∑ y ∈ X, ((e.1 : ℤ) - Fermat.Lattice.Tf 21 y) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (e.1 : ℤ) - B21 (coordEquiv.symm y) (coordEquiv.symm y) = _
    rw [B21_self, T_coordEquiv_symm]
  rw [key]
  exact hX

/-- **Every maximal ideal with at most 3,714,918,624,545,411 residues is principal**: up to
348,111,258 residues by the table, from there on by the weighted count. -/
theorem isPrincipal_of_cardQuot_le_hermite (P : Ideal R21) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ 3714918624545411) : P.IsPrincipal :=
  Fermat.Lattice.isPrincipal_maximal_of_wlevels (n := 21) (by norm_num) B21 Nm
    (fun x => by rw [B21_self]; exact T_nonneg x) cardQuot_span_singleton means 348111258
    isPrincipal_of_cardQuot_le 348111259 levels levels_chain levels_short (le_refl _)
    3714918624545411 ⟨(2075, 3781459068516245), by decide +kernel, by decide⟩ P hP hk

/-! ### (10) Every ideal is principal -/

/-- **Every ideal of the numbers with twenty-one components is principal.** -/
instance : IsPrincipalIdealRing R21 :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) b21 B21 B21_symm B21_pos Nm
    natAbs_det_leftMulMatrix means 3714918624545411 bound isPrincipal_of_cardQuot_le_hermite

end Fermat.FortyThree.TwentyOne

#print axioms Fermat.FortyThree.TwentyOne.instIsPrincipalIdealRingR21
#print axioms Fermat.FortyThree.TwentyOne.normIs_sound
#print axioms Fermat.FortyThree.TwentyOne.isPrincipal_of_cardQuot_le_hermite
