import Fermat.Lattice.Principal
import Fermat.Lattice.Blichfeldt
import Fermat.FortyOne.Twenty.Basic
import Fermat.FortyOne.Twenty.Units
import Fermat.FortyOne.Twenty.PrimeCover

/-!
# Every ideal of the numbers with twenty components is principal

The numbers of `Fermat/FortyOne/Twenty/Basic.lean` are 20-tuples of whole numbers with an
explicit rule of multiplication (read with a 41st root of unity `ζ`: the combinations of the
`t_k = ζ^k + ζ^(−k)`). This file proves

    instance : IsPrincipalIdealRing R20

that is: every ideal of these numbers consists of the multiples of one number.

**This is classical.** In the usual language: the class number of the real subfield of the field
of 41st roots of unity is one. (The field of 41st roots of unity itself has class number 121.
Recalled, not used here.) The usual proof takes Minkowski's bound and looks at the primes below
it. Here, as for 29, 31 and 37, Minkowski's bound is replaced by Hermite's inequality
(`Fermat/Lattice/Principal.lean`, `isPrincipalIdealRing_of_short'`), which is proved by a
descent on whole numbers; the price is a larger bound. (Minkowski's bound for these numbers is
`20!/20²⁰·√(41¹⁹)`, about 48637511.0: a computation outside Lean, not used here.)

It is the companion, for the exponent 41, of `Fermat/TwentyNine/Fourteen/Principal.lean`
(fourteen components, exponent 29), `Fermat/ThirtyOne/Fifteen/Principal.lean` (fifteen
components, exponent 31) and `Fermat/ThirtySeven/Eighteen/Principal.lean` (eighteen components,
exponent 37), and follows them section by section with the same names. (This file is written by
`tools/gen_real_principal.py 41` from the file for 29; the same script writes
`Fermat/FortyThree/TwentyOne/Principal.lean`, twenty-one components, exponent 43.)

## Two bounds, and a weighted count between them

For 29 and 31 one number plays two parts: Hermite's bound, up to which the maximal ideals have
to be shown principal, and the reach of the table of numbers of prescribed norm. Here, as for
37, they are two numbers.

* **Hermite's bound** is 151,470,012,057,424 (`bound`). No table reaches it.
* **The table** reaches 92,226,135 (`isPrincipal_of_cardQuot_le`): 266,871 primes `q ≡ ±1`
  modulo 41, and 69 powers of other primes (`2¹⁰`, `5¹⁰`, `23⁵`, `31⁵`, `37⁵`, `3⁴`, `79⁴` and
  62 squares). (The table has one entry more, for the prime 92226137: the walk ends with the
  last pair of candidates `41j + 1`, `41j + 40` that begins below the bound.)
* **Between the two** (`isPrincipal_of_cardQuot_le_hermite`) stands a count of short numbers.
  For 37 it was the plain count of `Fermat/Lattice/Pigeonhole.lean` (more than `N` numbers
  with trace form at most `r` give a number `d ≠ 0` with trace form at most `4r` in an ideal
  with `N` residues). **Here it is the weighted count of `Fermat/Lattice/Blichfeldt.lean`.**
  Give every number `x` with trace form `T x < ρ` the weight `ρ − T x`. If the weights add up
  to more than `ρ·N`, one residue class of an ideal with `N` residues has weight more than
  `ρ`; then two numbers of that class differ by a `d ≠ 0` with `T d < 2ρ`, since the sum of
  `T (x − y)` over all pairs of a class is at most twice the number of its elements times the
  sum of their `T`. So `d` is in the ideal and `|Nm d|² ≤ ((2ρ − 1)/20)²⁰`; and if that is at
  most `(92226135·N)²`, the ideal is principal, because the maximal ideals with at most
  92,226,135 residues are (`Fermat.Lattice.isPrincipal_of_small`). The radius of the difference
  is `2ρ` where the plain count has `4r`; this is what brings the reach that the table needs
  down to 92,226,135. In all 469 pairs `(ρ, L)`, "the weights at the radius `ρ` add up to more
  than `ρ·N` for every `N < L`", from `(392, 98390716)` to `(1637, 154576461032624)`, cover
  every `N` above 92,226,135 up to Hermite's bound. The kernel computes the weights: the numbers
  of short vectors are digits of one power of a natural number (`Fermat.Lattice.weightLB`,
  `levels_weight_1`, …, `levels_weight_5`).

  This too is classical in substance: it is Blichfeldt's averaging argument (the one behind
  his bound for the density of sphere packings), as a pigeonhole principle with weights, and
  it is applied only between the table and Hermite's bound. The reach 92,226,135 of the table
  and the 469 pairs were chosen with `experiments/path_ac_blichfeldt.py` so that the steps
  close up (a computation outside Lean; Lean checks only that they do close up, `levels_chain`,
  and that the weights are large enough).

**The kernel never multiplies two twenty-component numbers for the table.** For each of the
266,941 numbers `s` the table holds a number `x` (found by lattice reduction,
`experiments/path_z_balanced.gp`; a search is not a proof) and the kernel checks `normIs`:
the norm of `x` is `±s` modulo two auxiliary primes `m₁ = 92227123` and `m₂ = 92228107`, with
the same sign, and the bound `(T x/20)¹⁰` for its absolute value, from the trace form, is less
than `m₁·m₂ − 2²⁷`. This file proves that the check is sound (`normIs_sound`). That is the usual
modular computation of a norm (residues modulo auxiliary primes and a bound on the size), so
nothing new; what is particular is only the form in which the kernel is given it.

Only whole numbers are used: no real numbers, no analysis, no number fields, no `Ideal.absNorm`,
no `Algebra.norm`; `tools/Audit.lean` checks this on the compiled proof. (Finite fields do
appear: the residue field of a maximal ideal, see below; and the whole numbers modulo `m₁` and
modulo `m₂`.)

## The hypotheses of the general theorem

1. `b20`: the basis `e0, …, e19` over the whole numbers.
2. `B20`: the bilinear form with `B20 x x = T x`, the trace form.
3. `det_gram`: its Gram determinant is `41¹⁹` (39 on the diagonal and −2 elsewhere; subtract the
   first row from the others, add the other columns to the first).
4. `natAbs_det_leftMulMatrix`: the determinant of the multiplication by `x` is `± Nm x`. The
   determinant `f` is multiplicative, `f(m) = m²⁰` for a whole number `m`, and `f(sh x) = f(x)`
   because the multiplications by `x` and by `sh x` are conjugate by the shift; so
   `f(x)²⁰ = f(product of the twenty conjugates) = f(Nm x) = (Nm x)²⁰`. (The degree is even, so
   this gives the two up to sign only; the absolute values are what is needed.)
5. `means`: `20²⁰·Nm² ≤ T²⁰`, the inequality of the means (`amgm`).
6. `bound`: `k²·20²⁰·3¹⁹⁰ ≤ 4¹⁹⁰·41¹⁹` forces `k ≤ 151470012057424`.
7. `isPrincipal_of_cardQuot_le_hermite`: a maximal ideal with at most 151,470,012,057,424
   residues is principal. From `isPrincipal_of_cardQuot_le` (at most 92,226,135 residues: the
   table) and the weighted count.

In the file `bound` comes after the table, as section (8), so that the two numbers are not
taken for one another: sections (1) to (5) and (7a) to (7h) are those of the files for 29 and
31, with 92,226,135 as the bound of (7); (8) is Hermite's bound, about 1,642,376 times the
reach of the table; (9) the weighted count; (10) the instance.

## The maximal ideals with at most 92,226,135 residues

Let `P ≠ 0` be maximal with `k` residues. The residues form a field `F` with `k` elements, so
`k = q^f` is a power of a prime `q` (the characteristic of `F`), `k` is in `P`, hence `q` is in
`P` (`P` is prime), and every element of `F` is its own `k`-th power.

* `two_mul_tk_pow`, `prime_dvd_tk_pow`, `map_tk_pow_char`, `map_tk_pow_char_pow`,
  `map_tk_card`, `residue_facts`: as for eleven components. In `F` the `q`-th power of `t_a` is
  `t_(qa)`, so `t_1` and `t_k` have the same residue: `t_1 − t_k ∈ P`.
* `tk_sub_mul_wt`: if `c` is not `±1` modulo 41, then `t_1 − t_c` divides 41 (a table of
  thirty-nine cofactors). So either `k ≡ ±1` modulo 41, or 41 is in `P`.
* If 41 is in `P`: 41 is the norm of `μ`, the norm is the product of the twenty conjugates
  (`prodConj_eq_Nm`) and `P` is prime, so a conjugate `ϖ` of `μ` is in `P`
  (`exists_conj_mem`). The multiples of `ϖ` have `|Nm ϖ| = 41` residues
  (`cardQuot_span_singleton`), so `k` divides 41, `k = 41`, and `P` is the set of multiples of
  `ϖ` (`isPrincipal_of_mem`: an ideal inside another with at most as many residues is equal to
  it).
* If `k = q^f ≡ ±1` modulo 41 and `k ≤ 92226135`: the table gives a number `π` with
  `|Nm π| = q^a`, where `1 ≤ a` and `q^a ≤ k`. Then `q^a` is in `P`, so is `Nm π`, so is a
  conjugate of `π`, and `P` is the set of its multiples as before
  (`isPrincipal_of_natCast_mem`). There are two cases.
  - `q ≡ ±1` modulo 41 (`exists_natAbs_Nm_eq_prime`): `a = 1`. Write `q = 41j + 1` or
    `41j + 40`. For `j < 235` the check `small_ok` leaves, for a prime, only an entry of the
    list `smallTab`. For `235 ≤ j < 2249418` the kernel has walked through all candidates
    (`cover`, 56 files): each has a common factor with the product of the primes up to 9603,
    which a prime above 9603 has not (`not_gcdOK`), or it is the next entry of the table.
  - otherwise (`exists_natAbs_Nm_eq_pow`): `f ≥ 2`, so `q ≤ 9603`, and `f ≤ 26`. The checks
    `spec_ok_0`, …, `spec_ok_19` say that either no power `q^i ≤ 92226135`, `i ≤ 26`, is `±1`
    modulo 41, or the list `specTab` has an entry `(q, a, Y)` with `1 ≤ a`, a number of norm
    `±q^a`, and `q^a ≤ q^i` for every such power.

The prime `q` is taken from the residue field (unlike for eleven components, where the number
of residues was looked up as a whole and `q` was never determined), so no argument about
products of coprime numbers is needed. No factorisation `q = unit · product of conjugates of π`
is needed either: `Nm π` is a multiple of `q` in the whole numbers, and that is all that is
used.

## The check `normIs` is sound

A number is stored as a natural number `Y` with twenty hexadecimal digits `y_k = c_k + 8`,
where `c_k` is the coefficient of `t_k` (`numOf Y`). Let `normIs s Y = true`.

* **Size** (`abs_Nm_numOf_lt`). `traceOf Y` is at least the trace form of the number
  (`T_numOf_le`; the two are equal, which is not needed and not proved), and
  `traceOf Y ^ 20 < 20²⁰·(m₁·m₂ − 2²⁷)²`; with the inequality of the means,
  `|Nm| < m₁·m₂ − 2²⁷`.
* **Homomorphisms** (`tauSeq`, `phi`, `phi_mul`, `phiHom`: declared in `Units.lean` of this
  directory, for any commutative ring). If the sequence `τ_0 = 2`, `τ_1 = r`,
  `τ_(k+1) = r·τ_k − τ_(k−1)` has `τ_21 = τ_20` and `1 + τ_1 + … + τ_20 = 0`, then `t_k ↦ τ_k`
  is a ring homomorphism. The roots `auxR1` modulo `m₁` and `auxR2` modulo `m₂` qualify
  (`aux1_fold`, `aux1_sum`, …: computed by the kernel), which gives `φ₁` and `φ₂`. The product
  of the values of `φ₁` at the twenty conjugates of `x` is `Nm x` modulo `m₁`
  (`map_prodConj`).
* **A value is a linear form in the digits** (`map_numOf`): `ψ x = Σ y_k·ψ(t_k) + 8` for a
  homomorphism `ψ`, because `Σ t_k = −1`.
* **The middle digit** (`mid_aux`, `mid_eq`). The table packs the twenty coefficients
  `ρ_k < 2²⁷` of the form as `R = Σ ρ_k·2^(40(20−k))` and the digits as `Z = Σ y_k·2^(40(k−1))`.
  Then `Z·R = L + B¹⁹·Σ y_k·ρ_k + B²⁰·H` with `B = 2⁴⁰` and `L < B¹⁹`, and `Σ y_k·ρ_k < B`: the
  digit number 19 of the product is the linear form. Proved for lists of any length, by
  induction, with the bound `L ≤ 2³²·n·Bⁿ⁻²` (stated after multiplication by `B²`).
* **The rows** (`RowOK`, `rows1_ok`, `rows2_ok`: computed by the kernel). Each of the 40 packed
  rows of `PrimeCheck.lean` unpacks to twenty numbers below `2²⁷` that are the values of the
  homomorphism, after `j` conjugations, at `t_1, …, t_20`.
* So `prod1 (spread Y)` is `Nm x` modulo `m₁` and `prod2 (spread Y)` is `Nm x` modulo `m₂`
  (`cast_val`, `cast_prod`, `cast_prod1`, `cast_prod2`), and `Nm x − s` or `Nm x + s` is a
  multiple of `m₁·m₂` of absolute value less than `m₁·m₂`: it is zero (`eq_zero_of_aux`,
  `normIs_sound`). That `m₁` and `m₂` are primes is not used, only that they are coprime.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.FortyOne.Twenty

open Module Matrix

/-! ### (1) The basis -/

theorem zsmul_x0 (m : ℤ) (x : R20) : (m • x).x0 = m * x.x0 := by
  rw [zsmul_eq_mul, intCast_mul_x0]
theorem zsmul_x1 (m : ℤ) (x : R20) : (m • x).x1 = m * x.x1 := by
  rw [zsmul_eq_mul, intCast_mul_x1]
theorem zsmul_x2 (m : ℤ) (x : R20) : (m • x).x2 = m * x.x2 := by
  rw [zsmul_eq_mul, intCast_mul_x2]
theorem zsmul_x3 (m : ℤ) (x : R20) : (m • x).x3 = m * x.x3 := by
  rw [zsmul_eq_mul, intCast_mul_x3]
theorem zsmul_x4 (m : ℤ) (x : R20) : (m • x).x4 = m * x.x4 := by
  rw [zsmul_eq_mul, intCast_mul_x4]
theorem zsmul_x5 (m : ℤ) (x : R20) : (m • x).x5 = m * x.x5 := by
  rw [zsmul_eq_mul, intCast_mul_x5]
theorem zsmul_x6 (m : ℤ) (x : R20) : (m • x).x6 = m * x.x6 := by
  rw [zsmul_eq_mul, intCast_mul_x6]
theorem zsmul_x7 (m : ℤ) (x : R20) : (m • x).x7 = m * x.x7 := by
  rw [zsmul_eq_mul, intCast_mul_x7]
theorem zsmul_x8 (m : ℤ) (x : R20) : (m • x).x8 = m * x.x8 := by
  rw [zsmul_eq_mul, intCast_mul_x8]
theorem zsmul_x9 (m : ℤ) (x : R20) : (m • x).x9 = m * x.x9 := by
  rw [zsmul_eq_mul, intCast_mul_x9]
theorem zsmul_x10 (m : ℤ) (x : R20) : (m • x).x10 = m * x.x10 := by
  rw [zsmul_eq_mul, intCast_mul_x10]
theorem zsmul_x11 (m : ℤ) (x : R20) : (m • x).x11 = m * x.x11 := by
  rw [zsmul_eq_mul, intCast_mul_x11]
theorem zsmul_x12 (m : ℤ) (x : R20) : (m • x).x12 = m * x.x12 := by
  rw [zsmul_eq_mul, intCast_mul_x12]
theorem zsmul_x13 (m : ℤ) (x : R20) : (m • x).x13 = m * x.x13 := by
  rw [zsmul_eq_mul, intCast_mul_x13]
theorem zsmul_x14 (m : ℤ) (x : R20) : (m • x).x14 = m * x.x14 := by
  rw [zsmul_eq_mul, intCast_mul_x14]
theorem zsmul_x15 (m : ℤ) (x : R20) : (m • x).x15 = m * x.x15 := by
  rw [zsmul_eq_mul, intCast_mul_x15]
theorem zsmul_x16 (m : ℤ) (x : R20) : (m • x).x16 = m * x.x16 := by
  rw [zsmul_eq_mul, intCast_mul_x16]
theorem zsmul_x17 (m : ℤ) (x : R20) : (m • x).x17 = m * x.x17 := by
  rw [zsmul_eq_mul, intCast_mul_x17]
theorem zsmul_x18 (m : ℤ) (x : R20) : (m • x).x18 = m * x.x18 := by
  rw [zsmul_eq_mul, intCast_mul_x18]
theorem zsmul_x19 (m : ℤ) (x : R20) : (m • x).x19 = m * x.x19 := by
  rw [zsmul_eq_mul, intCast_mul_x19]

/-- The twenty components of a number, as a `ℤ`-linear bijection. -/
def coordEquiv : R20 ≃ₗ[ℤ] (Fin 20 → ℤ) where
  toFun x := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10, x.x11, x.x12,
    x.x13, x.x14, x.x15, x.x16, x.x17, x.x18, x.x19]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15,
    v 16, v 17, v 18, v 19⟩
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
  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e19` of the numbers over the whole numbers. -/
noncomputable def b20 : Basis (Fin 20) ℤ R20 := Basis.ofEquivFun coordEquiv

/-- The twenty basis numbers, as a list. -/
def bvec : Fin 20 → R20 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
  e16, e17, e18, e19]

theorem b20_repr (x : R20) :
    (b20.repr x : Fin 20 → ℤ) =
      ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9, x.x10, x.x11, x.x12, x.x13,
        x.x14, x.x15, x.x16, x.x17, x.x18, x.x19] := rfl

theorem b20_apply (i : Fin 20) : b20 i = bvec i := by
  rw [b20, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ R20 := Module.Free.of_basis b20
instance : Module.Finite ℤ R20 := Module.Finite.of_basis b20

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def B20f (x y : R20) : ℤ :=
  41 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7 + x.x8 * y.x8 + x.x9 * y.x9 + x.x10 * y.x10 + x.x11 * y.x11 +
    x.x12 * y.x12 + x.x13 * y.x13 + x.x14 * y.x14 + x.x15 * y.x15 + x.x16 * y.x16 + x.x17 * y.x17 +
    x.x18 * y.x18 + x.x19 * y.x19) -
  2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8 + x.x9 + x.x10 + x.x11 + x.x12 +
    x.x13 + x.x14 + x.x15 + x.x16 + x.x17 + x.x18 + x.x19) *
    (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5 + y.x6 + y.x7 + y.x8 + y.x9 + y.x10 + y.x11 + y.x12 +
      y.x13 + y.x14 + y.x15 + y.x16 + y.x17 + y.x18 + y.x19)

theorem B20f_add_left (x y z : R20) : B20f (x + y) z = B20f x z + B20f y z := by
  simp only [B20f, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, add_x9,
    add_x10, add_x11, add_x12, add_x13, add_x14, add_x15, add_x16, add_x17, add_x18, add_x19]
  ring

theorem B20f_smul_left (m : ℤ) (x y : R20) : B20f (m • x) y = m • B20f x y := by
  simp only [B20f, zsmul_x0, zsmul_x1, zsmul_x2, zsmul_x3, zsmul_x4, zsmul_x5, zsmul_x6, zsmul_x7,
    zsmul_x8, zsmul_x9, zsmul_x10, zsmul_x11, zsmul_x12, zsmul_x13, zsmul_x14, zsmul_x15, zsmul_x16,
    zsmul_x17, zsmul_x18, zsmul_x19, smul_eq_mul]
  ring

theorem B20f_comm (x y : R20) : B20f x y = B20f y x := by
  simp only [B20f]
  ring

/-- The trace form as a bilinear form: `B20 x y` is the sum of the twenty conjugates of
`x·y`. -/
def B20 : LinearMap.BilinForm ℤ R20 :=
  LinearMap.mk₂ ℤ B20f B20f_add_left B20f_smul_left
    (fun x y z => by rw [B20f_comm, B20f_add_left, B20f_comm y, B20f_comm z])
    (fun m x y => by rw [B20f_comm, B20f_smul_left, B20f_comm y])

theorem B20_apply (x y : R20) : B20 x y = B20f x y := rfl

theorem B20_symm (x y : R20) : B20 x y = B20 y x := B20f_comm x y

theorem B20_self (x : R20) : B20 x x = T x := by
  rw [T_eq]; simp only [B20_apply, B20f]; ring

theorem B20_pos (x : R20) (hx : x ≠ 0) : 0 < B20 x x := by
  rw [B20_self]; exact T_pos hx

/-! ### (3) The Gram determinant -/

/-- The entries of the Gram matrix of the form in the basis: 39 on the diagonal, −2 elsewhere. -/
def gramf (i j : Fin 20) : ℤ := if i = j then 39 else -2

/-- The Gram matrix of the form in the basis. -/
def gram : Matrix (Fin 20) (Fin 20) ℤ := Matrix.of gramf

theorem B20f_bvec : ∀ i j : Fin 20, B20f (bvec i) (bvec j) = gramf i j := by decide

theorem gram_eq : (Matrix.of fun i j => B20 (b20 i) (b20 j)) = gram := by
  ext i j
  rw [Matrix.of_apply, b20_apply, b20_apply, B20_apply, B20f_bvec, gram, Matrix.of_apply]

/-- Subtract the first row from the others. -/
def elimL : Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

/-- Add the other columns to the first. -/
def elimR : Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0

/-- The result: upper triangular with diagonal `(1, 41, …, 41)`. -/
def gramU : Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else 41) else if i = 0 then -2 else 0

theorem elim_gram : elimL * gram * elimR = gramU := by decide +kernel

theorem det_elimL : elimL.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimL (by decide +kernel)]
  decide

theorem det_elimR : elimR.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular elimR (by decide +kernel)]
  decide

theorem det_gramU : gramU.det = 41 ^ 19 := by
  rw [Matrix.det_of_isUpperTriangular (by decide +kernel)]
  decide

theorem det_gram : (Matrix.of fun i j => B20 (b20 i) (b20 j)).det = 41 ^ 19 := by
  rw [gram_eq]
  have h := congrArg Matrix.det elim_gram
  rw [Matrix.det_mul, Matrix.det_mul, det_elimL, det_elimR, det_gramU, one_mul, mul_one] at h
  exact h

/-! ### (4) The norm is the determinant of the multiplication, up to sign -/

/-- The determinant of the multiplication by `x`, in the basis. -/
noncomputable def detMul (x : R20) : ℤ := (Algebra.leftMulMatrix b20 x).det

theorem detMul_mul (x y : R20) : detMul (x * y) = detMul x * detMul y := by
  rw [detMul, map_mul, Matrix.det_mul, detMul, detMul]

theorem detMul_intCast (m : ℤ) : detMul (m : R20) = m ^ 20 := by
  rw [detMul, ← eq_intCast (algebraMap ℤ R20) m, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.det_diagonal]
  simp

/-- The conjugation as a `ℤ`-linear bijection. -/
def shL : R20 ≃ₗ[ℤ] R20 where
  toFun := sh
  invFun x :=
    sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (
      sh x))))))))))))))))))
  map_add' := map_add sh
  map_smul' m x := map_zsmul sh m x
  left_inv x := sh_twenty x
  right_inv x := sh_twenty x

/-- The multiplications by `x` and by its conjugate are conjugate linear maps. -/
theorem detMul_sh (x : R20) : detMul (sh x) = detMul x := by
  rw [detMul, detMul, Fermat.Lattice.det_leftMulMatrix, Fermat.Lattice.det_leftMulMatrix,
    ← LinearMap.det_conj (Algebra.lmul ℤ R20 x) shL]
  -- not `congr 1`: it runs out of time here (it did not for eleven components)
  refine congrArg _ ?_
  refine LinearMap.ext fun y => ?_
  have e : sh (shL.symm y) = y := shL.apply_symm_apply y
  change sh x * y = sh (x * shL.symm y)
  rw [map_mul, e]

theorem detMul_pow_twenty (x : R20) : detMul x ^ 20 = Nm x ^ 20 := by
  rw [← detMul_intCast (Nm x), ← prodConj_eq_Nm, prodConj]
  simp only [detMul_mul, detMul_sh]
  ring

/-- **The norm is, up to sign, the determinant of the multiplication.** (The degree is even, so
the twentieth powers do not give the sign; the absolute value is what the general theorem asks
for.) -/
theorem natAbs_det_leftMulMatrix (x : R20) :
    (Algebra.leftMulMatrix b20 x).det.natAbs = (Nm x).natAbs := by
  have h := congrArg Int.natAbs (detMul_pow_twenty x)
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact Nat.pow_left_injective (by norm_num) h

/-- The number of residues modulo a number is the absolute value of its norm. -/
theorem cardQuot_span_singleton (x : R20) : (Ideal.span {x}).cardQuot = (Nm x).natAbs := by
  rw [Fermat.Lattice.cardQuot_span_singleton_eq_natAbs_det b20, natAbs_det_leftMulMatrix]

/-! ### (5) The inequality of the means -/

theorem means (x : R20) : Nm x ^ 2 * ((20 : ℕ) : ℤ) ^ 20 ≤ B20 x x ^ 20 := by
  rw [B20_self]
  have h := amgm x
  push_cast
  linarith

/-! ### (7a) Powers of `t_a` -/

section Frobenius

open Fin.CommRing

/-- The index `(m − 2j)·a` modulo 41. -/
def idx (m j : ℕ) (a : Fin 41) : Fin 41 := ((m : Fin 41) - 2 * (j : Fin 41)) * a

theorem idx_zero_right (m : ℕ) (a : Fin 41) : idx m 0 a = (m : Fin 41) * a := by
  simp only [idx, Nat.cast_zero, mul_zero, sub_zero]

theorem idx_self (m : ℕ) (a : Fin 41) : idx m m a = -((m : Fin 41) * a) := by
  simp only [idx]; ring

theorem idx_succ_left (m j : ℕ) (a : Fin 41) : idx (m + 1) j a = a + idx m j a := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem idx_succ_succ (m j : ℕ) (a : Fin 41) : idx (m + 1) (j + 1) a = -(a - idx m j a) := by
  simp only [idx, Nat.cast_add, Nat.cast_one]; ring

theorem tk_zero : tk 0 = 2 := by decide

/-- **The powers of `t_a`**: `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)`. In the usual language
`t_a = ζ^a + ζ^(−a)` and this is the binomial theorem, the terms `j` and `m − j` taken together;
here it is an induction on `m` from the table of multiplication `t_i t_j = t_(i+j) + t_(i−j)`
and Pascal's rule. -/
theorem two_mul_tk_pow (a : Fin 41) (m : ℕ) :
    2 * tk a ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R20) * tk (idx m j a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      idx_zero_right, Nat.cast_zero, zero_mul, tk_zero]
  | succ m ih =>
    have hL : 2 * tk a ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : R20) * tk (idx (m + 1) j a) +
          (m.choose j : R20) * tk (idx (m + 1) (j + 1) a)) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (tk _) (tk a), tk_mul, idx_succ_left, idx_succ_succ, tk_neg, mul_add]
    have h1 := Finset.sum_range_succ' (fun j => (m.choose j : R20) * tk (idx (m + 1) j a)) (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    have h2 := Finset.sum_range_succ'
      (fun j => ((m + 1).choose j : R20) * tk (idx (m + 1) j a)) (m + 1)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h2
    rw [hL, Finset.sum_add_distrib, h1, h2]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- For a prime `q`, twice `t_a^q − t_(qa)` is a multiple of `q`: in the sum for `2·t_a^q` the
terms `0 < j < q` have a binomial coefficient divisible by `q`, and the terms `j = 0` and
`j = q` are `t_(qa)` and `t_(−qa) = t_(qa)`. -/
theorem prime_dvd_tk_pow {q : ℕ} (hq : q.Prime) (a : Fin 41) :
    (q : R20) ∣ 2 * tk a ^ q - 2 * tk ((q : Fin 41) * a) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have h : 2 * tk a ^ (r + 1) - 2 * tk (((r + 1 : ℕ) : Fin 41) * a) =
      ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : R20) * tk (idx (r + 1) (j + 1) a) := by
    rw [two_mul_tk_pow, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.choose_self, idx_zero_right, idx_self, tk_neg, Nat.cast_one, one_mul]
    ring
  rw [h]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  exact Nat.cast_dvd_cast
    (hq.dvd_choose_self (Nat.succ_ne_zero j) (by have := Finset.mem_range.1 hj; omega))

/-! ### (7b) In a residue field -/

section Residue

variable {F : Type*} [Field F] [Fintype F] (φ : R20 →+* F)

/-- **In a residue field of characteristic `q`, raising to the power `q` multiplies the index
of `t_a` by `q`.** -/
theorem map_tk_pow_char (q : ℕ) [CharP F q] (a : Fin 41) :
    φ (tk a) ^ q = φ (tk ((q : Fin 41) * a)) := by
  -- stated explicitly: instance search otherwise finds `Nontrivial F` through local rings and
  -- Dedekind domains, which `tools/Audit.lean` rates as foreign
  have hnt : Nontrivial F := DivisionRing.toNontrivial
  have hq : q.Prime := CharP.char_is_prime F q
  by_cases h2 : q = 2
  · subst h2
    have e : tk a ^ 2 = tk (((2 : ℕ) : Fin 41) * a) + ((2 : ℕ) : R20) := by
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

theorem map_tk_pow_char_pow (q : ℕ) [CharP F q] (j : ℕ) : ∀ a : Fin 41,
    φ (tk a) ^ (q ^ j) = φ (tk ((q : Fin 41) ^ j * a)) := by
  induction j with
  | zero =>
    intro a
    rw [pow_zero, pow_one, pow_zero, one_mul]
  | succ j ih =>
    intro a
    have e : (q : Fin 41) ^ (j + 1) * a = (q : Fin 41) * ((q : Fin 41) ^ j * a) := by ring
    rw [e, pow_succ, pow_mul, ih, map_tk_pow_char]

/-- In a residue field with `k` elements, `t_1` and `t_k` have the same image (every element
is its own `k`-th power, and `k` is a power of the characteristic), and `k` is a power of a
prime. -/
theorem map_tk_card :
    φ (tk 1) = φ (tk (Fin.ofNat 41 (Fintype.card F))) ∧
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
theorem residue_facts (P : Ideal R20) [P.IsMaximal] (hP0 : P ≠ ⊥) :
    tk 1 - tk (Fin.ofNat 41 P.cardQuot) ∈ P ∧ (P.cardQuot : R20) ∈ P ∧
      ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ P.cardQuot = q ^ f := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  let : Field (R20 ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R20 ⧸ P) := Fintype.ofFinite _
  have hc : P.cardQuot = Fintype.card (R20 ⧸ P) := by
    rw [Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨h1, h2⟩ := map_tk_card (Ideal.Quotient.mk P)
  rw [← hc] at h1 h2
  refine ⟨?_, ?_, h2⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hc]
    exact FiniteField.cast_card_eq_zero _

/-! ### (7c) The cofactors of `t_1 − t_c` in 41 -/

/-- The cofactors of `t_1 − t_c` in 41, for `c ≠ ±1` (computed with the class `Real` of
`experiments/path_x_real.py`; `t_c = t_(41−c)`). -/
def wt : Fin 41 → R20 :=
  ![⟨20, 105, 90, 165, 200, 189, 39, 174, 155, 209, 144, 182, 74, 204, 210, 57, 207, 195, 132, 119⟩,
    0, ⟨7, -35, -30, -55, -53, -63, -13, -58, -38, -56, -48, -47, -11, -68, -70, -19, -69, -65, -44,
    -26⟩, ⟨100, -8, 81, 46, 16, 2, -10, 9, -4, 20, 64, 49, 1, 36, 25, 80, 10, 32, 4, 62⟩, ⟨-15, -7,
    -6, -11, -27, -29, -19, -28, -24, -44, -26, -34, -35, -30, -14, -12, -22, -13, -17, -38⟩, ⟨47,
    11, 27, 29, 19, 28, 24, 3, 26, 34, 35, 30, 14, 12, 22, 54, 17, 38, 15, 48⟩, ⟨17, -3, 15, 7, 6,
    11, 27, 29, 19, 28, 24, 3, 26, 34, -6, 30, 14, 12, 22, 13⟩, ⟨3, -15, -7, -6, -11, -27, -29, -19,
    -28, -24, -3, -26, -34, 6, -30, -14, -12, -22, -13, -17⟩, ⟨-27, -29, -19, -28, -24, -3, -26,
    -34, -35, -30, -14, -12, -22, -54, -17, -38, -15, -48, -47, -11⟩, ⟨10, -9, 4, 21, -23, -8, -1,
    5, 16, 2, -10, 9, -4, -21, 23, 8, 1, -5, -16, -2⟩, ⟨35, 30, 14, 12, 22, 13, 17, 38, 15, 7, 6,
    11, 27, 29, 19, 28, 24, 44, 26, 34⟩, ⟨-7, -6, 30, -27, 12, 22, 13, 17, -3, 15, 7, 6, 11, 27,
    -12, 19, -13, 24, 3, 26⟩, ⟨40, 5, 16, 2, 31, 50, -4, 20, 23, 8, 1, -5, -16, -2, 10, 32, 4, -20,
    18, -8⟩, ⟨36, 66, 39, 51, 32, 4, 21, 18, 33, 40, 46, 16, 43, 31, 50, 37, 61, 23, 49, 42⟩, ⟨-80,
    -10, -32, -4, -62, -100, 8, -81, -46, -16, -2, 10, -9, 4, -20, -64, -49, -1, -36, -25⟩, ⟨27,
    -12, -22, -13, -17, 3, -15, -7, -6, -11, -27, 12, -19, 13, -24, -3, -26, 7, 6, -30⟩, ⟨16, 2,
    -10, 9, -4, 20, -18, 8, 1, -5, -16, -2, 10, -9, 4, 21, 18, -8, -1, 5⟩, ⟨-20, -23, -8, -1, 5, 16,
    2, -10, -32, -4, 20, -18, 8, -40, -5, -16, -2, -31, -50, 4⟩, ⟨4, -20, 18, -8, -1, 5, 16, 2, -10,
    9, -4, -21, -18, 8, 1, -5, -16, -2, 10, -9⟩, ⟨-16, -43, -31, -50, -37, -61, -23, -49, -42, -36,
    -66, -39, -51, -32, -4, -21, -18, -33, -40, -46⟩, ⟨13, 58, 38, 56, 48, 47, 11, 68, 70, 19, 69,
    65, 44, 26, -7, 35, 30, 55, 53, 63⟩, ⟨13, 58, 38, 56, 48, 47, 11, 68, 70, 19, 69, 65, 44, 26,
    -7, 35, 30, 55, 53, 63⟩, ⟨-16, -43, -31, -50, -37, -61, -23, -49, -42, -36, -66, -39, -51, -32,
    -4, -21, -18, -33, -40, -46⟩, ⟨4, -20, 18, -8, -1, 5, 16, 2, -10, 9, -4, -21, -18, 8, 1, -5,
    -16, -2, 10, -9⟩, ⟨-20, -23, -8, -1, 5, 16, 2, -10, -32, -4, 20, -18, 8, -40, -5, -16, -2, -31,
    -50, 4⟩, ⟨16, 2, -10, 9, -4, 20, -18, 8, 1, -5, -16, -2, 10, -9, 4, 21, 18, -8, -1, 5⟩, ⟨27,
    -12, -22, -13, -17, 3, -15, -7, -6, -11, -27, 12, -19, 13, -24, -3, -26, 7, 6, -30⟩, ⟨-80, -10,
    -32, -4, -62, -100, 8, -81, -46, -16, -2, 10, -9, 4, -20, -64, -49, -1, -36, -25⟩, ⟨36, 66, 39,
    51, 32, 4, 21, 18, 33, 40, 46, 16, 43, 31, 50, 37, 61, 23, 49, 42⟩, ⟨40, 5, 16, 2, 31, 50, -4,
    20, 23, 8, 1, -5, -16, -2, 10, 32, 4, -20, 18, -8⟩, ⟨-7, -6, 30, -27, 12, 22, 13, 17, -3, 15, 7,
    6, 11, 27, -12, 19, -13, 24, 3, 26⟩, ⟨35, 30, 14, 12, 22, 13, 17, 38, 15, 7, 6, 11, 27, 29, 19,
    28, 24, 44, 26, 34⟩, ⟨10, -9, 4, 21, -23, -8, -1, 5, 16, 2, -10, 9, -4, -21, 23, 8, 1, -5, -16,
    -2⟩, ⟨-27, -29, -19, -28, -24, -3, -26, -34, -35, -30, -14, -12, -22, -54, -17, -38, -15, -48,
    -47, -11⟩, ⟨3, -15, -7, -6, -11, -27, -29, -19, -28, -24, -3, -26, -34, 6, -30, -14, -12, -22,
    -13, -17⟩, ⟨17, -3, 15, 7, 6, 11, 27, 29, 19, 28, 24, 3, 26, 34, -6, 30, 14, 12, 22, 13⟩, ⟨47,
    11, 27, 29, 19, 28, 24, 3, 26, 34, 35, 30, 14, 12, 22, 54, 17, 38, 15, 48⟩, ⟨-15, -7, -6, -11,
    -27, -29, -19, -28, -24, -44, -26, -34, -35, -30, -14, -12, -22, -13, -17, -38⟩, ⟨100, -8, 81,
    46, 16, 2, -10, 9, -4, 20, 64, 49, 1, 36, 25, 80, 10, 32, 4, 62⟩, ⟨7, -35, -30, -55, -53, -63,
    -13, -58, -38, -56, -48, -47, -11, -68, -70, -19, -69, -65, -44, -26⟩, 0]

/-- **For `c ≠ ±1` modulo 41 the number `t_1 − t_c` divides 41.** -/
theorem tk_sub_mul_wt : ∀ c : Fin 41, c ≠ 1 → c ≠ 40 → (tk 1 - tk c) * wt c = 41 := by
  decide +kernel

/-! ### (7d) Ideals that contain a number of small norm -/

theorem cardQuot_dvd_of_mem {P : Ideal R20} {x : R20} (hx : x ∈ P) :
    P.cardQuot ∣ (Nm x).natAbs := by
  rw [← cardQuot_span_singleton]
  exact Fermat.Lattice.cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem P).2 hx)

/-- An ideal with at least `|Nm x|` residues that contains `x ≠ 0` is generated by `x`. -/
theorem isPrincipal_of_mem {P : Ideal R20} {x : R20} (hx : x ∈ P) (h0 : Nm x ≠ 0)
    (hle : (Nm x).natAbs ≤ P.cardQuot) : P.IsPrincipal := by
  have hx0 : x ≠ 0 := fun h => h0 (by rw [h, Nm_zero])
  have h := Fermat.Lattice.eq_of_le_of_cardQuot_le ((Ideal.span_singleton_le_iff_mem P).2 hx)
    (mt Ideal.span_singleton_eq_bot.1 hx0) (by rw [cardQuot_span_singleton]; exact hle)
  exact ⟨⟨x, h.symm⟩⟩

/-- A prime ideal that contains the norm of `π` contains a conjugate of `π`: the norm is the
product of the twenty conjugates. -/
theorem exists_conj_mem {P : Ideal R20} (hP : P.IsPrime) {π : R20} (h : ((Nm π : ℤ) : R20) ∈ P) :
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
  · exact ⟨π, h, rfl⟩
  all_goals exact ⟨_, h, by simp only [Nm_sh]⟩

/-- A maximal ideal with at least `n` residues that contains the whole number `n = |Nm π|` is
principal: it is generated by a conjugate of `π`. -/
theorem isPrincipal_of_natCast_mem {P : Ideal R20} (hP : P.IsMaximal) (π : R20) (n : ℕ)
    (hn : (Nm π).natAbs = n) (hpos : 0 < n) (hmem : (n : R20) ∈ P) (hle : n ≤ P.cardQuot) :
    P.IsPrincipal := by
  have h : ((Nm π : ℤ) : R20) ∈ P := by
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
(`t_k ↦ τ_k`) and, if `τ_21 = τ_20` and `1 + τ_1 + … + τ_20 = 0`, the ring homomorphism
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

theorem rval_le : ∀ as : List ℕ, (∀ a ∈ as, a < 2 ^ 27) →
    2 ^ 40 * rval as ≤ 2 ^ 28 * (2 ^ 40) ^ as.length
  | [], _ => by simp [rval]
  | a :: as, h => by
    have ha : a < 2 ^ 27 := h a List.mem_cons_self
    have ih := rval_le as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 : a * (2 ^ 40) ^ as.length ≤ 2 ^ 27 * (2 ^ 40) ^ as.length :=
      Nat.mul_le_mul_right _ ha.le
    simp only [rval, List.length_cons]
    rw [pow_succ ((2 : ℕ) ^ 40) as.length]
    generalize ((2 : ℕ) ^ 40) ^ as.length = W at ih h1 ⊢
    generalize a * W = aW at h1 ⊢
    omega

theorem dot_le : ∀ ys as : List ℕ, (∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ 27) →
    dot ys as ≤ 15 * 2 ^ 27 * as.length
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | y :: ys, a :: as, hy, ha => by
    have ih := dot_le ys as (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have h1 : y * a ≤ 15 * 2 ^ 27 :=
      Nat.mul_le_mul (hy y List.mem_cons_self) (ha a List.mem_cons_self).le
    simp only [dot, List.length_cons]
    omega

/-- The product of `Z = Σ y_i·B^i` and `R = Σ a_i·B^(n−1−i)` (`B = 2^40`, `n` digits each, the
`y_i` at most 15 and the `a_i` below `2^27`) is `L + B^(n−1)·Σ y_i·a_i + B^n·H` with a small `L`:
the terms `y_i·a_l·B^(n−1+i−l)` with `i < l`, `i = l`, `i > l`. Everything is multiplied by `B²`
to keep the exponents in the natural numbers. -/
theorem mid_aux : ∀ ys as : List ℕ, ys.length = as.length → (∀ y ∈ ys, y ≤ 15) →
    (∀ a ∈ as, a < 2 ^ 27) → ∃ L H : ℕ,
      (2 ^ 40) ^ 2 * (zval ys * rval as) =
        L + (2 ^ 40) ^ (as.length + 1) * dot ys as + (2 ^ 40) ^ (as.length + 2) * H ∧
      L ≤ 2 ^ 32 * as.length * (2 ^ 40) ^ as.length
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
      have h1 : 2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ 28 * (2 ^ 40) ^ as.length) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hy0) hR
      have h2 := Nat.mul_le_mul_left (2 ^ 40) hL
      refine le_trans (Nat.add_le_add h1 h2) ?_
      have e1 : 2 ^ 40 * 15 * (2 ^ 28 * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ 32 * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ 28 + 2 ^ 32 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ 32 * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ 32 + 2 ^ 32 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)

/-- **The middle digit.** For twenty digits `y_i ≤ 15` and twenty coefficients
`a_i < 2^27`, the digit number 19, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40(19−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = 20) (hl' : as.length = 20)
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ 27) :
    mid (zval ys) (rval as) = dot ys as := by
  obtain ⟨L, H, e, hL⟩ := mid_aux ys as (hl.trans hl'.symm) hy ha
  have hd := dot_le ys as hy ha
  rw [hl'] at e hL hd
  have hL' : L < (2 ^ 40) ^ 21 := lt_of_le_of_lt hL (by norm_num)
  have hd' : dot ys as < 2 ^ 40 := lt_of_le_of_lt hd (by norm_num)
  have e0 : (2 : ℕ) ^ 760 = (2 ^ 40) ^ 19 := by rw [← pow_mul]
  have e1 : zval ys * rval as / (2 ^ 40) ^ 19 =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ 19) :=
    (Nat.mul_div_mul_left _ _ (by norm_num)).symm
  have e2 : zval ys * rval as / 2 ^ 760 = dot ys as + 2 ^ 40 * H := by
    rw [e0, e1, e, ← pow_add,
      show L + (2 ^ 40) ^ (20 + 1) * dot ys as + (2 ^ 40) ^ (20 + 2) * H =
        L + (2 ^ 40) ^ 21 * (dot ys as + 2 ^ 40 * H) by ring,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hL', zero_add]
  rw [mid, lo40_eq, nat_shr, nat_mul, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd']

/-! #### The stored number and its digits -/

/-- The twenty hexadecimal digits of `Y`. -/
def digs (Y : ℕ) : List ℕ :=
  [dig0 Y, dig1 Y, dig2 Y, dig3 Y, dig4 Y, dig5 Y, dig6 Y, dig7 Y, dig8 Y, dig9 Y, dig10 Y,
    dig11 Y, dig12 Y, dig13 Y, dig14 Y, dig15 Y, dig16 Y, dig17 Y, dig18 Y, dig19 Y]

theorem digs_le (Y : ℕ) : ∀ y ∈ digs Y, y ≤ 15 := by
  intro y hy
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (rw [h]; exact Nat.and_le_right)

theorem spread_eq (Y : ℕ) : spread Y = zval (digs Y) := by
  -- `unfold`, not `rw`: `rw [spread]` goes on to try `rfl`, which unfolds the shift by 760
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
    show (2 : ℕ) ^ 760 = (2 ^ 40) ^ 19 by rw [← pow_mul]]
  generalize (2 : ℕ) ^ 40 = B
  ring

/-- **The number stored in `Y`**: the coefficient of `t_k` is the hexadecimal digit number
`k − 1` of `Y`, minus 8. (The components are in the order of the basis: `t₁, t₆, t₅, t₁₁, t₁₆,
t₁₄, t₂, t₁₂, t₁₀, t₁₉, t₉, t₁₃, t₄, t₁₇, t₂₀, t₃, t₁₈, t₁₅, t₈, t₇`.) -/
def numOf (Y : ℕ) : R20 :=
  ⟨(dig0 Y : ℤ) - 8, (dig5 Y : ℤ) - 8, (dig4 Y : ℤ) - 8, (dig10 Y : ℤ) - 8, (dig15 Y : ℤ) - 8,
    (dig13 Y : ℤ) - 8, (dig1 Y : ℤ) - 8, (dig11 Y : ℤ) - 8, (dig9 Y : ℤ) - 8, (dig18 Y : ℤ) - 8,
    (dig8 Y : ℤ) - 8, (dig12 Y : ℤ) - 8, (dig3 Y : ℤ) - 8, (dig16 Y : ℤ) - 8, (dig19 Y : ℤ) - 8,
    (dig2 Y : ℤ) - 8, (dig17 Y : ℤ) - 8, (dig14 Y : ℤ) - 8, (dig7 Y : ℤ) - 8, (dig6 Y : ℤ) - 8⟩

/-- `t₁, …, t₂₀` in the order of their indices. -/
def tlist : List R20 := [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
  t18, t19, t20]

/-- The value of a ring homomorphism at the stored number, from the digits: a linear form,
plus 8 because the digits are the components plus 8 and `t₁ + … + t₂₀ = −1`. -/
theorem map_numOf {A : Type*} [CommRing A] (ψ : R20 →+* A) (Y : ℕ) :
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

/-- The twenty coefficients packed in `R`, the highest first. -/
def unpack (R : ℕ) : List ℕ :=
  (List.range 20).map fun i => R / (2 ^ 40) ^ (19 - i) % 2 ^ 40

/-- **A packed row is right for the homomorphism `ψ`**: it is the number with the twenty
digits `unpack R` to the base `2^40`, they are below `2^27`, and they are the values of `ψ` at
`t₁, …, t₂₀`. For a homomorphism to the whole numbers modulo `m` this is a finite check. -/
def RowOK {A : Type*} [CommRing A] (ψ : R20 →+* A) (R : ℕ) : Prop :=
  rval (unpack R) = R ∧ (∀ a ∈ unpack R, a < 2 ^ 27) ∧
    (unpack R).map (Nat.cast : ℕ → A) = tlist.map ψ

instance {A : Type*} [CommRing A] [DecidableEq A] (ψ : R20 →+* A) (R : ℕ) :
    Decidable (RowOK ψ R) := by
  unfold RowOK
  infer_instance

/-- The function `val` of the table computes the value of the homomorphism: the middle digit
of one product is the linear form. -/
theorem cast_val {m : ℕ} (ψ : R20 →+* ZMod m) {R : ℕ} (h : RowOK ψ R) (Y : ℕ) :
    ((val m (spread Y) R : ℕ) : ZMod m) = ψ (numOf Y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm := mid_eq (digs Y) (unpack R) rfl rfl (digs_le Y) h2
  rw [h1, ← spread_eq] at hm
  rw [val, nat_mod, nat_add, ZMod.natCast_mod, Nat.cast_add, hm, cast_dot, h3, map_numOf,
    Nat.cast_ofNat]

theorem cast_modmul (m a b : ℕ) :
    ((Nat.mod (Nat.mul a b) m : ℕ) : ZMod m) = (a : ZMod m) * (b : ZMod m) := by
  rw [nat_mod, nat_mul, ZMod.natCast_mod, Nat.cast_mul]

/-- The product of the values of a homomorphism at the twenty conjugates is its value at
the norm. -/
theorem map_prodConj {A : Type*} [CommRing A] (φ : R20 →+* A) (x : R20) :
    (φ.comp (conjs 0)) x * (φ.comp (conjs 1)) x * (φ.comp (conjs 2)) x * (φ.comp (conjs 3)) x *
      (φ.comp (conjs 4)) x * (φ.comp (conjs 5)) x * (φ.comp (conjs 6)) x * (φ.comp (conjs 7)) x *
      (φ.comp (conjs 8)) x * (φ.comp (conjs 9)) x * (φ.comp (conjs 10)) x *
      (φ.comp (conjs 11)) x * (φ.comp (conjs 12)) x * (φ.comp (conjs 13)) x *
      (φ.comp (conjs 14)) x * (φ.comp (conjs 15)) x * (φ.comp (conjs 16)) x *
      (φ.comp (conjs 17)) x * (φ.comp (conjs 18)) x * (φ.comp (conjs 19)) x =
      ((Nm x : ℤ) : A) := by
  have h := congrArg φ (prodConj_eq_Nm x)
  rw [map_intCast, prodConj] at h
  simp only [map_mul] at h
  simpa only [RingHom.comp_apply, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four,
    conjs_five, conjs_six, conjs_seven, conjs_eight, conjs_nine, conjs_ten, conjs_eleven,
    conjs_twelve, conjs_thirteen, conjs_fourteen, conjs_fifteen, conjs_sixteen, conjs_seventeen,
    conjs_eighteen, conjs_nineteen] using h

/-- **The norm of the stored number modulo `m`**, as the table computes it: the product of the
twenty values. -/
theorem cast_prod {m : ℕ} (φ : R20 →+* ZMod m) (rows : Fin 20 → ℕ)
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
      (val m (spread Y) (rows 18) : ℕ) * (val m (spread Y) (rows 19) : ℕ) =
      ((Nm (numOf Y) : ℤ) : ZMod m) := by
  rw [cast_val _ (h 0), cast_val _ (h 1), cast_val _ (h 2), cast_val _ (h 3), cast_val _ (h 4),
    cast_val _ (h 5), cast_val _ (h 6), cast_val _ (h 7), cast_val _ (h 8), cast_val _ (h 9),
    cast_val _ (h 10), cast_val _ (h 11), cast_val _ (h 12), cast_val _ (h 13), cast_val _ (h 14),
    cast_val _ (h 15), cast_val _ (h 16), cast_val _ (h 17), cast_val _ (h 18), cast_val _ (h 19),
    map_prodConj]

/-! #### The two auxiliary primes -/

theorem aux1_fold : tauSeq (auxR1 : ZMod auxM1) 21 = tauSeq (auxR1 : ZMod auxM1) 20 := by
  decide +kernel

theorem aux1_sum : 1 + tauSeq (auxR1 : ZMod auxM1) 1 + tauSeq (auxR1 : ZMod auxM1) 2 +
    tauSeq (auxR1 : ZMod auxM1) 3 + tauSeq (auxR1 : ZMod auxM1) 4 + tauSeq (auxR1 : ZMod auxM1) 5 +
    tauSeq (auxR1 : ZMod auxM1) 6 + tauSeq (auxR1 : ZMod auxM1) 7 + tauSeq (auxR1 : ZMod auxM1) 8 +
    tauSeq (auxR1 : ZMod auxM1) 9 + tauSeq (auxR1 : ZMod auxM1) 10 +
    tauSeq (auxR1 : ZMod auxM1) 11 + tauSeq (auxR1 : ZMod auxM1) 12 +
    tauSeq (auxR1 : ZMod auxM1) 13 + tauSeq (auxR1 : ZMod auxM1) 14 +
    tauSeq (auxR1 : ZMod auxM1) 15 + tauSeq (auxR1 : ZMod auxM1) 16 +
    tauSeq (auxR1 : ZMod auxM1) 17 + tauSeq (auxR1 : ZMod auxM1) 18 +
    tauSeq (auxR1 : ZMod auxM1) 19 + tauSeq (auxR1 : ZMod auxM1) 20 = 0 := by
  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM1` that sends `t₁` to `auxR1`. -/
def φ₁ : R20 →+* ZMod auxM1 := phiHom (auxR1 : ZMod auxM1) aux1_fold aux1_sum

/-- The twenty packed rows modulo `auxM1`. -/
def rows1 : Fin 20 → ℕ :=
  ![row1_0, row1_1, row1_2, row1_3, row1_4, row1_5, row1_6, row1_7, row1_8, row1_9, row1_10,
    row1_11, row1_12, row1_13, row1_14, row1_15, row1_16, row1_17, row1_18, row1_19]

/-- The row number `j` holds the values of the homomorphism `φ₁` after `j` conjugations. -/
theorem rows1_ok : ∀ j, RowOK (φ₁.comp (conjs j)) (rows1 j) := by decide +kernel

theorem cast_prod1 (Y : ℕ) :
    ((prod1 (spread Y) : ℕ) : ZMod auxM1) = ((Nm (numOf Y) : ℤ) : ZMod auxM1) := by
  simp only [prod1, cast_modmul]
  exact cast_prod φ₁ rows1 rows1_ok Y

theorem aux2_fold : tauSeq (auxR2 : ZMod auxM2) 21 = tauSeq (auxR2 : ZMod auxM2) 20 := by
  decide +kernel

theorem aux2_sum : 1 + tauSeq (auxR2 : ZMod auxM2) 1 + tauSeq (auxR2 : ZMod auxM2) 2 +
    tauSeq (auxR2 : ZMod auxM2) 3 + tauSeq (auxR2 : ZMod auxM2) 4 + tauSeq (auxR2 : ZMod auxM2) 5 +
    tauSeq (auxR2 : ZMod auxM2) 6 + tauSeq (auxR2 : ZMod auxM2) 7 + tauSeq (auxR2 : ZMod auxM2) 8 +
    tauSeq (auxR2 : ZMod auxM2) 9 + tauSeq (auxR2 : ZMod auxM2) 10 +
    tauSeq (auxR2 : ZMod auxM2) 11 + tauSeq (auxR2 : ZMod auxM2) 12 +
    tauSeq (auxR2 : ZMod auxM2) 13 + tauSeq (auxR2 : ZMod auxM2) 14 +
    tauSeq (auxR2 : ZMod auxM2) 15 + tauSeq (auxR2 : ZMod auxM2) 16 +
    tauSeq (auxR2 : ZMod auxM2) 17 + tauSeq (auxR2 : ZMod auxM2) 18 +
    tauSeq (auxR2 : ZMod auxM2) 19 + tauSeq (auxR2 : ZMod auxM2) 20 = 0 := by
  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM2` that sends `t₁` to `auxR2`. -/
def φ₂ : R20 →+* ZMod auxM2 := phiHom (auxR2 : ZMod auxM2) aux2_fold aux2_sum

/-- The twenty packed rows modulo `auxM2`. -/
def rows2 : Fin 20 → ℕ :=
  ![row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9, row2_10,
    row2_11, row2_12, row2_13, row2_14, row2_15, row2_16, row2_17, row2_18, row2_19]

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
  have key : T (numOf Y) = ((Nat.mul 41 (sumSq Y) + 1280 : ℕ) : ℤ) -
      ((Nat.mul 2 (sq (sumDig Y)) + Nat.mul 16 (sumDig Y) : ℕ) : ℤ) := by
    rw [T_eq]
    simp only [numOf, sumSq, sumDig, sq, nat_add, nat_mul]
    push_cast
    ring
  rw [key]
  exact Int.le_natCast_sub _ _

theorem traceLim_eq :
    (traceLim : ℤ) = 20 ^ 20 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 134217728) ^ 2 := by
  norm_num [traceLim, auxM1, auxM2]

/-- The size: the inequality of the means and the check on the trace form bound the norm of the
stored number. -/
theorem abs_Nm_numOf_lt {Y : ℕ} (h : traceOf Y ^ 20 < traceLim) :
    |Nm (numOf Y)| < (auxM1 : ℤ) * (auxM2 : ℤ) - 134217728 := by
  have h1 := amgm (numOf Y)
  have h2 : T (numOf Y) ^ 20 ≤ (traceOf Y : ℤ) ^ 20 :=
    pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) 20
  have h3 : (traceOf Y : ℤ) ^ 20 < 20 ^ 20 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 134217728) ^ 2 := by
    rw [← traceLim_eq]
    exact_mod_cast h
  have h4 : (20 : ℤ) ^ 20 * Nm (numOf Y) ^ 2 <
      20 ^ 20 * ((auxM1 : ℤ) * (auxM2 : ℤ) - 134217728) ^ 2 :=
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
and its absolute value is less than their product minus `2^27` (`abs_Nm_numOf_lt`), and
`s < 2^27`. -/
theorem normIs_sound {s Y : ℕ} (h : normIs s Y = true) : ∃ x : R20, (Nm x).natAbs = s := by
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

The table (`PrimeCheck.lean`, `PrimeTab01.lean`, …, `PrimeCover.lean`) consists of statements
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

/-- A prime above 9603 has no common factor with the product of the primes up to 9603. -/
theorem not_gcdOK {q : ℕ} (hq : q.Prime) (h : 9603 < q) : ¬gcdOK q = true := by
  intro hg
  unfold gcdOK at hg
  rw [Nat.blt_eq] at hg
  rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_left q primProd) with h1 | h1
  · omega
  · have hdp := Nat.gcd_dvd_right q primProd
    rw [h1, ← primProd_eq] at hdp
    rcases dvd_of_dvd_foldl hq primList 1 hdp with h2 | ⟨d, hd, hqd⟩
    · exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
    · have hd1 : d ≤ 9603 := Nat.le_of_ble_eq_true (List.all_eq_true.1 primList_le d hd)
      have hd2 := Nat.le_of_dvd (primList_pos d hd) hqd
      omega

/-- **For every prime `q ≡ ±1` modulo 41 up to 92,226,135 there is a number of norm `±q`**: the
266,872 entries of the table (the last, for the prime 92226137, is above that bound). Below `41·235`
the list `smallTab`; from there on the walk (`cover`), in which a candidate without an entry has a
common factor with the product of the primes up to 9603. -/
theorem exists_natAbs_Nm_eq_prime {q : ℕ} (hq : q.Prime) (hmod : q % 41 = 1 ∨ q % 41 = 40)
    (hle : q ≤ 92226135) : ∃ x : R20, (Nm x).natAbs = q := by
  have hq1 := hq.one_lt
  by_cases hj : q / 41 < 235
  · have h := small_ok ⟨q / 41, hj⟩
    have hok : okSmall q = true := by
      rcases hmod with hm | hm
      · have e : 41 * (q / 41) + 1 = q := by omega
        have h1 := h.1
        rwa [e] at h1
      · have e : 41 * (q / 41) + 40 = q := by omega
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
  · rcases cover (q / 41) (by omega) (by omega) q (by omega) with hg | ⟨Y, hY⟩
    · exact absurd hg (not_gcdOK hq (by omega))
    · exact normIs_sound hY

/-- What the check `powsOK` says. -/
theorem le_of_powsOK {q s f : ℕ} (h : powsOK q s = true) (hf : 0 < f) (hf' : f ≤ 26)
    (hle : q ^ f ≤ 92226135) (hmod : q ^ f % 41 = 1 ∨ q ^ f % 41 = 40) : s ≤ q ^ f := by
  unfold powsOK at h
  rw [List.all_eq_true] at h
  have h1 := h (f - 1) (List.mem_range.2 (by omega))
  rw [show f - 1 + 1 = f by omega, Bool.or_eq_true] at h1
  rcases h1 with h2 | h2
  · have h3 : (Nat.ble (q ^ f) 92226135 &&
        (Nat.beq (q ^ f % 41) 1 || Nat.beq (q ^ f % 41) 40)) = true := by
      rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq]
      exact ⟨hle, hmod⟩
    rw [h3] at h2
    exact absurd h2 (by decide)
  · exact Nat.le_of_ble_eq_true h2

/-- What the check `specEntry` says: no power of `q` qualifies, or the list has a number of norm
`±q^a` and every power that qualifies is at least `q^a`. -/
theorem of_specEntry {q : ℕ} : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, 0 < e.2.1) →
    specEntry q l = true → powsOK q 92226136 = true ∨
      ∃ a Y : ℕ, 0 < a ∧ normIs (q ^ a) Y = true ∧ powsOK q (q ^ a) = true
  | [], _, h => Or.inl h
  | (q', a, Y) :: l, hl, h => by
    unfold specEntry at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact Or.inr ⟨a, Y, hl (q', a, Y) List.mem_cons_self, h.1, h.2⟩
    · exact of_specEntry l (fun e he => hl e (List.mem_cons_of_mem _ he)) h

theorem specTab_pos : ∀ e ∈ specTab, 0 < e.2.1 := by decide +kernel

/-- The 20 checks `spec_ok_0`, …, `spec_ok_19` together. -/
theorem specOK_of_lt {q : ℕ} (h : q < 9604) : specOK q = true := by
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
  · exact key 9500 104 spec_ok_19 h18 (by omega)

/-- **For a prime `q ≢ ±1` modulo 41 with a power `q^f ≡ ±1` up to 92,226,135 there is a number
of norm `±q^a` with `1 ≤ a` and `q^a ≤ q^f`**: the 69 entries of `specTab`. Here `f ≥ 2`, so
`q ≤ 9603`. -/
theorem exists_natAbs_Nm_eq_pow {q f : ℕ} (hq : q.Prime) (hf : 0 < f)
    (hle : q ^ f ≤ 92226135) (hmod : q ^ f % 41 = 1 ∨ q ^ f % 41 = 40)
    (hq1 : ¬(q % 41 = 1 ∨ q % 41 = 40)) :
    ∃ (a : ℕ) (x : R20), 0 < a ∧ q ^ a ≤ q ^ f ∧ (Nm x).natAbs = q ^ a := by
  have hq2 := hq.two_le
  have hf2 : 2 ≤ f := by
    by_contra hlt
    have e : f = 1 := by omega
    rw [e, pow_one] at hmod
    exact hq1 hmod
  have hqlt : q < 9604 := by
    by_contra hge
    have h1 : 9604 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : q ^ 2 ≤ q ^ f := Nat.pow_le_pow_right hq.pos hf2
    omega
  have hf26 : f ≤ 26 := by
    by_contra hgt
    have h1 : 2 ^ 27 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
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
  · have h1 := le_of_powsOK h hf hf26 hle hmod
    omega
  · obtain ⟨x, hx⟩ := normIs_sound hn
    exact ⟨a, x, ha, le_of_powsOK hp hf hf26 hle hmod, hx⟩

/-! ### (7h) The maximal ideals with at most 92,226,135 residues are principal -/

/-- **Every maximal ideal with at most 92,226,135 residues is principal.** -/
theorem isPrincipal_of_cardQuot_le (P : Ideal R20) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ 92226135) : P.IsPrincipal := by
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨h1, hmem, q, f, hq, hf, hqf⟩ := residue_facts P hP0
  have hne1 : P.cardQuot ≠ 1 := fun h => hP.ne_top (Submodule.cardQuot_eq_one_iff.1 h)
  by_cases hc : Fin.ofNat 41 P.cardQuot = 1 ∨ Fin.ofNat 41 P.cardQuot = 40
  · -- the number of residues `q^f` is `±1` modulo 41: the table has a number whose norm is,
    -- up to sign, a power of `q` that is at most `q^f`
    have hmod : P.cardQuot % 41 = 1 ∨ P.cardQuot % 41 = 40 := by
      rcases hc with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have hqmem : (q : R20) ∈ P := by
      rw [hqf, Nat.cast_pow] at hmem
      exact hP.isPrime.mem_of_pow_mem f hmem
    rw [hqf] at hk hmod
    by_cases hq1 : q % 41 = 1 ∨ q % 41 = 40
    · have hqle : q ≤ q ^ f := Nat.le_self_pow hf.ne' q
      obtain ⟨π, hπ⟩ := exists_natAbs_Nm_eq_prime hq hq1 (hqle.trans hk)
      exact isPrincipal_of_natCast_mem hP π q hπ hq.pos hqmem (by rw [hqf]; exact hqle)
    · obtain ⟨a, π, ha, hle, hπ⟩ := exists_natAbs_Nm_eq_pow hq hf hk hmod hq1
      refine isPrincipal_of_natCast_mem hP π (q ^ a) hπ (pow_pos hq.pos a) ?_
        (by rw [hqf]; exact hle)
      rw [Nat.cast_pow]
      exact Ideal.pow_mem_of_mem P hqmem a ha
  · -- otherwise `t_1 − t_k` divides 41, so 41 is in the ideal, and so is a number of norm 41
    rw [not_or] at hc
    have h41 : ((Nm μ : ℤ) : R20) ∈ P := by
      have h2 := P.mul_mem_right (wt (Fin.ofNat 41 P.cardQuot)) h1
      rw [tk_sub_mul_wt _ hc.1 hc.2] at h2
      rw [Nm_μ, Int.cast_ofNat]
      exact h2
    obtain ⟨ϖ, hϖ, hN⟩ := exists_conj_mem hP.isPrime h41
    rw [Nm_μ] at hN
    have hdvd := cardQuot_dvd_of_mem hϖ
    rw [hN] at hdvd
    have h41' : P.cardQuot = 41 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 41)).1 hdvd with h | h
      · exact absurd h hne1
      · exact h
    exact isPrincipal_of_mem hϖ (by rw [hN]; norm_num) (by rw [hN, h41']; rfl)

/-! ### (8) Hermite's bound

The general theorem (`Fermat.Lattice.isPrincipalIdealRing_of_short'`) asks for the maximal
ideals with at most `k` residues to be principal for every `k` with
`k²·20^20·3^190 ≤ 4^190·41^19`. For 29 and 31 the table reaches the largest such `k`. Here it
is 151,470,012,057,424, about 1,642,376 times the reach of the table. -/

theorem bound (k : ℕ)
    (h : (k : ℤ) ^ 2 * ((20 : ℕ) : ℤ) ^ 20 * 3 ^ (20 * (20 - 1) / 2) ≤
      4 ^ (20 * (20 - 1) / 2) * (Matrix.of fun i j => B20 (b20 i) (b20 j)).det) :
    k ≤ 151470012057424 := by
  rw [det_gram] at h
  by_contra hk
  have h1 : (151470012057425 : ℤ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have h2 : (151470012057425 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  norm_num at h h2
  linarith

/-! ### (9) Between the table and Hermite's bound: a weighted count of short numbers

`Fermat/Lattice/Blichfeldt.lean`: give every number `x` with `T x < ρ` the weight `ρ − T x`. If
the weights add up to more than `ρ·N`, one residue class of an ideal with `N` residues has
weight more than `ρ`, and then two numbers of that class have a difference `d ≠ 0` with
`T d < 2ρ` (Blichfeldt's averaging argument); `d` is in the ideal, and `|Nm d|² ≤ ((2ρ − 1)/20)^20`
by the inequality of the means. If that is at most `(92226135·N)²`, the ideal is principal: it
contains `d`, the multiples of `d` have at most 92226135 times as many residues as the ideal,
and the maximal ideals with at most 92226135 residues are principal (the table;
`Fermat.Lattice.isPrincipal_of_small`).

What this file supplies: the list `levels` of 469 pairs `(ρ, L)`, in five parts, with two
checks by the kernel. `levels_chain`: `(2ρ − 1)^20 ≤ 20^20·(92226135·L')²` for the `L'` of the pair
before (for the first pair `L' = 92226136`). `levels_weight_1`, …, `levels_weight_5`:
`ρ·L < W(ρ) + ρ`, where `W(ρ)` is the total weight of a set of numbers with `T < ρ`; so
`ρ·N < W(ρ)` for every `N < L`. The number `N` of residues of an ideal with
`92226135 < N ≤ 151470012057424` is below the first `L` or between two consecutive ones, and
the last `L` is above 151470012057424.

The weight is `Fermat.Lattice.weightLB`: it reads the number of vectors `y` with entries between
−6 and 6, with a given sum of squares up to 44 and a given sum between −9 and 10, off the digits
of one power of a natural number, and weighs the `x = y + k·(1, …, 1)` with `|k| ≤ 10` and
`T x = 41·Σxᵢ² − 2·(Σxᵢ)² < ρ`. (The pairs were computed with `experiments/path_ac_blichfeldt.py`:
`W(ρ)` is the exact weight of all `x` with `T x < ρ`, each `ρ` is the largest that the chain
allows, and each `L` the largest with `ρ·L < W(ρ) + ρ`. The kernel only checks the two
inequalities.) -/

/-- The trace form of the number with the components `y` is the form of `Pigeonhole.lean`. -/
theorem T_coordEquiv_symm (y : Fin 20 → ℤ) : T (coordEquiv.symm y) = Fermat.Lattice.Tf 20 y := by
  rw [T_eq, Fermat.Lattice.Tf, Fermat.Lattice.sq_cast, Fermat.Lattice.sm, sum_univ_twenty,
    sum_univ_twenty]
  change 41 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2 +
      y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 + y 15 ^ 2 +
      y 16 ^ 2 + y 17 ^ 2 + y 18 ^ 2 + y 19 ^ 2) -
      2 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9 + y 10 + y 11 + y 12 + y 13 +
        y 14 + y 15 + y 16 + y 17 + y 18 + y 19) ^ 2 =
    (2 * ((20 : ℕ) : ℤ) + 1) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 +
      y 6 ^ 2 + y 7 ^ 2 + y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2 + y 11 ^ 2 + y 12 ^ 2 + y 13 ^ 2 + y 14 ^ 2 +
      y 15 ^ 2 + y 16 ^ 2 + y 17 ^ 2 + y 18 ^ 2 + y 19 ^ 2) -
      2 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9 + y 10 + y 11 + y 12 + y 13 +
        y 14 + y 15 + y 16 + y 17 + y 18 + y 19) ^ 2
  norm_num

/-- The levels `(ρ, L)`, part 1 of 5. -/
def levels_1 : List (ℕ × ℕ) :=
  [(392, 98390716), (394, 103545982), (396, 108790479), (398, 113982268), (400, 119122138),
    (402, 124681022), (404, 130958851), (406, 137269915), (408, 143922547), (410, 150803531),
    (411, 154435458), (412, 158294560), (413, 162251255), (414, 166188835), (415, 170241993),
    (416, 174406232), (417, 178550499), (418, 182674936), (419, 187033772), (420, 191485580),
    (421, 196267318), (422, 201026393), (423, 205762967), (424, 210477199), (425, 215169246),
    (426, 219839264), (427, 224739292), (428, 229616423), (429, 234815912), (430, 239991218),
    (431, 245437367), (432, 251099224), (433, 256734928), (434, 262798754), (435, 268834701),
    (436, 275296090), (437, 281727908), (438, 288130357), (439, 294503637), (440, 300847948),
    (441, 307163487), (442, 313898117), (443, 320794264), (444, 327845511), (445, 334865067),
    (446, 341853145), (447, 349349938), (448, 357255659), (449, 365126165), (450, 373562248),
    (451, 382496760), (452, 391500846), (453, 400808377), (454, 410671503), (455, 420491274),
    (456, 430862352), (457, 441803327), (458, 452696524), (459, 463542256), (460, 474781378),
    (461, 486682495), (463, 510907606), (465, 534924330), (467, 558735343), (469, 583510073),
    (471, 608974442), (473, 636086967), (475, 664018761), (477, 692465978), (479, 721071822),
    (481, 749439779), (483, 778120407), (485, 810200009), (487, 843063275), (489, 877365472),
    (491, 912558712), (493, 949764590), (495, 989865182), (497, 1030880986), (499, 1073494899),
    (501, 1116801654), (503, 1163331491), (505, 1210841919), (507, 1257977511), (509, 1305781530),
    (511, 1355587862), (513, 1407517687), (514, 1434943981), (515, 1462263766), (516, 1491153340),
    (517, 1519931156), (518, 1550267683), (519, 1580487307), (520, 1610590701)]

/-- The levels `(ρ, L)`, part 2 of 5. -/
def levels_2 : List (ℕ × ℕ) :=
  [(521, 1640578535), (522, 1670451473), (523, 1700210175), (524, 1731514749), (525, 1763605617),
    (526, 1796462890), (527, 1829195467), (528, 1861804057), (529, 1896222620), (530, 1932169291),
    (531, 1967980570), (532, 2005777585), (533, 2045358793), (534, 2085297826), (535, 2126475722),
    (536, 2169613207), (537, 2212590032), (538, 2257516606), (539, 2304453676), (540, 2351216905),
    (542, 2445911346), (544, 2547751572), (546, 2650112682), (548, 2751726630), (550, 2854712311),
    (552, 2960802185), (554, 3069991472), (556, 3185376283), (558, 3302935804), (560, 3422948971),
    (562, 3542107952), (564, 3660421833), (566, 3785347659), (568, 3919535959), (570, 4054773015),
    (572, 4196065602), (574, 4342509537), (576, 4497361520), (578, 4658946815), (580, 4826693514),
    (582, 4995692656), (584, 5172712212), (586, 5359275907), (588, 5544570461), (590, 5728608781),
    (592, 5918379188), (594, 6115306906), (596, 6322099593), (598, 6536057236), (600, 6758739870),
    (602, 6985011882), (604, 7209785405), (606, 7438166711), (608, 7680007958), (610, 7923528733),
    (611, 8050482760), (612, 8182141668), (613, 8313371020), (614, 8450410371), (615, 8592802708),
    (616, 8736563200), (617, 8884381023), (619, 9191040581), (621, 9514580779), (623, 9842412451),
    (625, 10185768364), (627, 10542702441), (629, 10897366666), (631, 11249782624),
    (633, 11612666477), (635, 11984385723), (637, 12373740916), (639, 12772875980),
    (641, 13180053506), (643, 13590116081), (645, 13997635633), (647, 14409120866),
    (649, 14852443677), (651, 15302460506), (653, 15769985389), (655, 16248443080),
    (657, 16749733427), (659, 17278936670), (661, 17819506004), (663, 18379210222),
    (665, 18945220311), (667, 19543655198), (669, 20149936632), (671, 20752603870),
    (673, 21361633132), (675, 21988550447), (677, 22634102268), (679, 23306692822),
    (681, 24002169819)]

/-- The levels `(ρ, L)`, part 3 of 5. -/
def levels_3 : List (ℕ × ℕ) :=
  [(683, 24720433349), (685, 25434502639), (687, 26144414320), (689, 26887258540),
    (691, 27655558214), (693, 28434479059), (695, 29251465537), (697, 30111054793),
    (699, 31004509335), (701, 31937839427), (703, 32914817860), (705, 33902785366),
    (707, 34932044296), (709, 35998828724), (711, 37059611551), (713, 38114443283),
    (715, 39196888649), (717, 40303815758), (719, 41457134483), (722, 43231824656),
    (725, 45052200184), (728, 46857572616), (730, 48110667204), (732, 49426326595),
    (734, 50752375121), (736, 52128268628), (738, 53550828340), (740, 55033572716),
    (742, 56569946657), (744, 58158245617), (746, 59758040806), (748, 61418061329),
    (750, 63144402245), (753, 65716718989), (756, 68319072717), (758, 70115596305),
    (760, 71982235486), (762, 73896524554), (764, 75864614212), (766, 77854363936),
    (768, 79833750380), (770, 81835405945), (772, 83937613634), (774, 86055044011),
    (776, 88265916726), (778, 90536054695), (780, 92918084190), (782, 95403148061),
    (784, 97951332813), (786, 100601691535), (788, 103273809678), (790, 106082488826),
    (793, 110317201640), (796, 114559838459), (799, 118924786404), (802, 123501884321),
    (805, 128235595235), (808, 133009863546), (811, 137791266696), (814, 142880496921),
    (817, 148116731016), (819, 151720058113), (821, 155469125019), (823, 159381080830),
    (826, 165426906539), (829, 171628114514), (832, 178163339422), (835, 184712713771),
    (838, 191330620719), (841, 198209099601), (844, 205407150717), (847, 212832833143),
    (850, 220275831392), (853, 227870933990), (856, 235790684113), (858, 241266973162),
    (860, 246871713539), (862, 252720117945), (864, 258800041161), (867, 268237695665),
    (870, 277937491021), (873, 288140304298), (876, 298347064142), (879, 308657987335),
    (882, 319324575109), (885, 330457965271), (888, 341853674852), (891, 353258292488),
    (894, 364881016100), (897, 377061954241), (900, 389650933425), (903, 402806765931),
    (906, 416634345463), (909, 430999284617)]

/-- The levels `(ρ, L)`, part 4 of 5. -/
def levels_4 : List (ℕ × ℕ) :=
  [(912, 445717457541), (915, 461048281390), (918, 476278903776), (921, 491909663221),
    (924, 508083702199), (927, 524816563427), (930, 542011370864), (933, 559095600761),
    (936, 576908438683), (939, 595161154993), (942, 614226189610), (945, 634264160182),
    (948, 655206887668), (951, 676853859685), (954, 699360646522), (957, 722215058986),
    (960, 745103980518), (963, 768549806416), (966, 792939720700), (969, 818067107938),
    (972, 843395530852), (975, 868760822087), (978, 895420322664), (981, 922729653559),
    (984, 951084595233), (987, 980876974567), (990, 1011773123430), (993, 1043358352363),
    (996, 1076368669975), (999, 1109426791151), (1002, 1142774318928), (1005, 1177189471119),
    (1008, 1212932232930), (1011, 1249561494745), (1014, 1286249446934), (1017, 1323555648695),
    (1020, 1362254761639), (1023, 1402212357293), (1026, 1443910663342), (1029, 1487473471753),
    (1032, 1532699443036), (1035, 1578953343167), (1038, 1626854570113), (1041, 1674479709297),
    (1044, 1723189181008), (1047, 1773347860713), (1050, 1824965659376), (1053, 1877678624560),
    (1056, 1930092084259), (1059, 1984518202406), (1062, 2040219456900), (1065, 2097935490996),
    (1068, 2158134584556), (1071, 2220665222255), (1074, 2284907132213), (1077, 2351407907196),
    (1080, 2418870463325), (1084, 2509160903986), (1088, 2603033607484), (1092, 2700602447228),
    (1096, 2799481567225), (1099, 2874722994196), (1102, 2952597809056), (1105, 3032786205890),
    (1108, 3116167430118), (1111, 3202994969422), (1114, 3292850220669), (1117, 3384583720083),
    (1121, 3510834963855), (1125, 3637436346670), (1129, 3768793999130), (1133, 3904992597733),
    (1137, 4042796025720), (1141, 4183825770941), (1145, 4330238780187), (1149, 4483132079173),
    (1153, 4644229490692), (1157, 4810981065729), (1161, 4984452238908), (1165, 5158367887226),
    (1169, 5336962240947), (1173, 5522904173791), (1177, 5712940422611), (1181, 5904450734985),
    (1185, 6103821468455), (1189, 6311538548888), (1193, 6529669155268), (1197, 6756510940975),
    (1201, 6992244866115), (1205, 7229529938487), (1209, 7471812718492), (1213, 7723699159700),
    (1217, 7981850996971), (1221, 8240644492894)]

/-- The levels `(ρ, L)`, part 5 of 5. -/
def levels_5 : List (ℕ × ℕ) :=
  [(1225, 8509976661770), (1229, 8788706363133), (1233, 9081529515245), (1237, 9386119828896),
    (1241, 9700841294770), (1245, 10021739788006), (1249, 10346320077415), (1253, 10681939553263),
    (1257, 11028919178944), (1261, 11376749205911), (1265, 11736536500815), (1269, 12106946474215),
    (1273, 12494976393170), (1277, 12900939246978), (1281, 13318323830272), (1285, 13749007248987),
    (1289, 14180722938042), (1293, 14626611028857), (1297, 15086934466623), (1301, 15552129699583),
    (1305, 16026733142671), (1309, 16517012905811), (1313, 17026423581091), (1317, 17559773548494),
    (1321, 18109725296051), (1325, 18679109553343), (1329, 19249746287491), (1333, 19833747383774),
    (1337, 20438705940064), (1341, 21055127787483), (1345, 21675704206677), (1349, 22318714135545),
    (1353, 22985007018329), (1357, 23680494526834), (1361, 24400175301547), (1365, 25144656991601),
    (1369, 25893520573312), (1373, 26656266068964), (1377, 27445620500950), (1381, 28252478211728),
    (1385, 29061150026432), (1389, 29898483745907), (1393, 30761648608051), (1397, 31663367574940),
    (1401, 32597242142669), (1405, 33558652857901), (1410, 34780388829912), (1415, 36028266735289),
    (1420, 37326563830778), (1425, 38639898481656), (1430, 39994359680901), (1434, 41115797835718),
    (1438, 42286011799694), (1442, 43496843004511), (1447, 45059646110912), (1452, 46644324676468),
    (1457, 48271737379273), (1462, 49957603768853), (1467, 51657358738354), (1472, 53419429130984),
    (1477, 55253527392500), (1482, 57180843841962), (1487, 59175139000701), (1492, 61208325243623),
    (1497, 63282496202676), (1502, 65435687297671), (1507, 67612368732139), (1512, 69853327062425),
    (1517, 72180142166015), (1522, 74619010083268), (1527, 77147839536609), (1532, 79746849422198),
    (1537, 82374071539014), (1542, 85098953184084), (1547, 87876442886466), (1552, 90709201734977),
    (1557, 93639413758957), (1562, 96711942501565), (1567, 99899488887170), (1572, 103191480417422),
    (1577, 106508692215267), (1582, 109936614716539), (1587, 113448260581263),
    (1592, 117007704805957), (1597, 120686578119533), (1602, 124534878160186),
    (1607, 128528990698606), (1612, 132661922432442), (1617, 136825000896750),
    (1622, 141111926951624), (1627, 145525098746587), (1632, 149971807527070),
    (1637, 154576461032624)]

/-- The levels `(ρ, L)`: the numbers with `T < ρ` have total weight `Σ (ρ − T x)` more than
`ρ·N` for every `N < L`. -/
def levels : List (ℕ × ℕ) :=
  levels_1 ++ (levels_2 ++ (levels_3 ++ (levels_4 ++ levels_5)))

/-- The radius of each level is small enough for the ideals with at least as many residues as
the level before reaches, and the first for those with more than 92,226,135 residues. -/
theorem levels_chain : Fermat.Lattice.ChainW 20 92226135 92226136 levels := by
  decide +kernel

section Weight

/-! The weight of `Blichfeldt.lean` is large enough at each level. One declaration for each part
of the list: within a declaration the kernel computes the power of the large number once. -/

set_option Elab.async false

theorem levels_weight_1 : ∀ e ∈ levels_1,
    e.1 * e.2 < Fermat.Lattice.weightLB 20 9 6 10 241 80 44 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_2 : ∀ e ∈ levels_2,
    e.1 * e.2 < Fermat.Lattice.weightLB 20 9 6 10 241 80 44 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_3 : ∀ e ∈ levels_3,
    e.1 * e.2 < Fermat.Lattice.weightLB 20 9 6 10 241 80 44 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_4 : ∀ e ∈ levels_4,
    e.1 * e.2 < Fermat.Lattice.weightLB 20 9 6 10 241 80 44 e.1 + e.1 := by
  decide +kernel

theorem levels_weight_5 : ∀ e ∈ levels_5,
    e.1 * e.2 < Fermat.Lattice.weightLB 20 9 6 10 241 80 44 e.1 + e.1 := by
  decide +kernel

end Weight

/-- At every level `(ρ, L)` the weight `W(ρ)` of `Blichfeldt.lean` is more than `ρ·(L − 1)`: the
five parts together. -/
theorem levels_weight : ∀ e ∈ levels,
    e.1 * e.2 < Fermat.Lattice.weightLB 20 9 6 10 241 80 44 e.1 + e.1 := by
  unfold levels
  exact List.forall_mem_append.2 ⟨levels_weight_1, List.forall_mem_append.2 ⟨levels_weight_2,
    List.forall_mem_append.2 ⟨levels_weight_3, List.forall_mem_append.2 ⟨levels_weight_4,
    levels_weight_5⟩⟩⟩⟩

/-- For each level `(ρ, L)` there is a finite set of numbers whose weights `ρ − T x` add up to
more than `ρ·(L − 1)` (the form in which `Fermat.Lattice.isPrincipal_maximal_of_wlevels` asks
for it, with `B20 x x` for `T x`). -/
theorem levels_short : ∀ e ∈ levels, ∃ X : Finset R20,
    (e.1 : ℤ) * e.2 < ∑ x ∈ X, ((e.1 : ℤ) - B20 x x) + e.1 := by
  intro e he
  obtain ⟨X, -, hX⟩ := Fermat.Lattice.exists_weighted_finset_of_levels 20 9 10 6 10 241 80 44
    rfl (by decide) (by decide) levels levels_weight e he
  refine ⟨X.map coordEquiv.symm.toEquiv.toEmbedding, ?_⟩
  have key : ∑ x ∈ X.map coordEquiv.symm.toEquiv.toEmbedding, ((e.1 : ℤ) - B20 x x) =
      ∑ y ∈ X, ((e.1 : ℤ) - Fermat.Lattice.Tf 20 y) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (e.1 : ℤ) - B20 (coordEquiv.symm y) (coordEquiv.symm y) = _
    rw [B20_self, T_coordEquiv_symm]
  rw [key]
  exact hX

/-- **Every maximal ideal with at most 151,470,012,057,424 residues is principal**: up to
92,226,135 residues by the table, from there on by the weighted count. -/
theorem isPrincipal_of_cardQuot_le_hermite (P : Ideal R20) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ 151470012057424) : P.IsPrincipal :=
  Fermat.Lattice.isPrincipal_maximal_of_wlevels (n := 20) (by norm_num) B20 Nm
    (fun x => by rw [B20_self]; exact T_nonneg x) cardQuot_span_singleton means 92226135
    isPrincipal_of_cardQuot_le 92226136 levels levels_chain levels_short (le_refl _)
    151470012057424 ⟨(1637, 154576461032624), by decide +kernel, by decide⟩ P hP hk

/-! ### (10) Every ideal is principal -/

/-- **Every ideal of the numbers with twenty components is principal.** -/
instance : IsPrincipalIdealRing R20 :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) b20 B20 B20_symm B20_pos Nm
    natAbs_det_leftMulMatrix means 151470012057424 bound isPrincipal_of_cardQuot_le_hermite

end Fermat.FortyOne.Twenty

#print axioms Fermat.FortyOne.Twenty.instIsPrincipalIdealRingR20
#print axioms Fermat.FortyOne.Twenty.normIs_sound
#print axioms Fermat.FortyOne.Twenty.isPrincipal_of_cardQuot_le_hermite
