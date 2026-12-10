import Mathlib
import Fermat.Lattice.Hermite

/-!
# Every ideal is principal, from Hermite's inequality

For a ring `R` that is a domain and has a `ℤ`-basis of `n` elements (in the applications:
tuples of whole numbers with an explicit multiplication), this file reduces "every ideal of
`R` is principal" to a finite check: the maximal ideals of index at most `M` are principal,
for an explicit bound `M`.

This is the classical argument for the finiteness of the class number (Dedekind, Minkowski),
with Hermite's constant `(4/3) ^ (n (n − 1) / 2)` in place of Minkowski's.  The constant is
worse, but Hermite's inequality (`Fermat.Lattice.hermite`) is proved by a descent on whole
numbers, whereas Mathlib's proof of Minkowski's bound uses real numbers and measure theory.
Nothing here uses real numbers, analysis, number fields or Dedekind domains; `tools/Audit.lean`
checks this on the compiled proofs.

The index of an ideal `I` is `I.cardQuot` (`Submodule.cardQuot`), the number of residues modulo
`I`, with the value `0` when there are infinitely many (for `I = ⊥`).  Mathlib's
`Ideal.absNorm` is the same number but is only defined for Dedekind domains, and
`Algebra.norm` lives in a file on norms of field extensions; neither is used.  The "norm" of
an element `x` is `LinearMap.det (Algebra.lmul ℤ R x)`, the determinant of the multiplication
by `x`, or equally `(Algebra.leftMulMatrix b x).det` in a basis `b` (`det_leftMulMatrix`).

## Results

* `exists_short_mem` (A): for a positive symmetric bilinear form `B` on `R` with Gram
  determinant `D` in the basis, every nonzero ideal `I` contains `a ≠ 0` with
  `B(a, a) ^ n ≤ (4/3) ^ (n (n − 1) / 2) · D · [R : I]²`.
  Proof: a `ℤ`-basis of `I` (`Ideal.selfBasis`, Smith normal form) has Gram matrix `Pᵀ G P`,
  where `P` is the matrix of the basis of `I` in the basis of `R`, and `|det P| = [R : I]`
  (`Submodule.natAbs_det_basis_change`).  Apply Hermite's inequality to it.
* `isPrincipal_of_small` (B): if the maximal ideals of index at most `M` are principal, then
  an ideal `I` containing `γ ≠ 0` with `[R : (γ)] ≤ M · [R : I]` is principal.
  Proof by induction on `[R : (γ)]`.  If `I ≠ (γ)`, choose `δ ∈ I` outside `(γ)` for which
  `C = {r : r δ ∈ (γ)}` has the least index.  Then `C` is a prime ideal (if `x y ∈ C` and
  `x ∉ C`, the ideal `{r : r x δ ∈ (γ)}` contains `C` and has at least its index, so it is
  `C`, and it contains `y`), nonzero (it contains `γ`), hence maximal (a finite domain is a
  field), and its index divides `[I : (γ)]` (`cardQuot_col_mul_dvd`), so it is at most `M`.
  So `C = (π)`; then `γ = π γ'`, `π δ = r γ`, `δ = r γ'` with `r ∉ C`, so
  `1 = y r + x π` and `γ' = y δ + x γ ∈ I`, with `[R : (γ')] = [R : (γ)] / [R : (π)]`
  smaller.
* `isPrincipalIdealRing_of_short` (C): (A) and (B) together, given a function `Nm` with
  `|Nm x| = |det (multiplication by x)|` and `Nm(x)² nⁿ ≤ B(x, x)ⁿ` (in the applications: the
  inequality between the arithmetic and the geometric mean), and `M` such that
  `k² nⁿ ≤ (4/3) ^ (n (n − 1) / 2) · D` implies `k ≤ M`.
  `isPrincipalIdealRing_of_short'` is the same with `(Algebra.leftMulMatrix b x).det`.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Lattice

open Module Matrix

/-! ### Gram matrices -/

section Gram

variable {R : Type*} [CommRing R]

theorem bilin_sum_smul {n : ℕ} (B : LinearMap.BilinForm ℤ R) (e : Fin n → R)
    (v w : Fin n → ℤ) :
    B (∑ i, v i • e i) (∑ j, w j • e j) =
      v ⬝ᵥ (Matrix.of fun i j => B (e i) (e j)) *ᵥ w := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, dotProduct, mulVec,
    of_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The Gram matrix of a family `e`, in terms of the Gram matrix of a basis `b` and the
coordinates of `e` in `b`. -/
theorem gram_toMatrix {n : ℕ} (b : Basis (Fin n) ℤ R) (B : LinearMap.BilinForm ℤ R)
    (e : Fin n → R) :
    (Matrix.of fun k l => B (e k) (e l)) =
      (b.toMatrix e)ᵀ * (Matrix.of fun i j => B (b i) (b j)) * b.toMatrix e := by
  ext k l
  have hk : ∀ k, ∑ i, b.toMatrix e i k • b i = e k := fun k => by
    simp only [Basis.toMatrix_apply]
    exact b.sum_repr (e k)
  have h1 : B (e k) (e l) =
      B (∑ i, b.toMatrix e i k • b i) (∑ j, b.toMatrix e j l • b j) := by rw [hk k, hk l]
  rw [of_apply, h1, bilin_sum_smul]
  simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Gram

/-! ### (A) A short element in every ideal -/

/-- In every nonzero ideal `I` of a ring `R` with a `ℤ`-basis of `n` elements and a positive
symmetric bilinear form `B` there is `a ≠ 0` with
`B(a, a) ^ n ≤ (4/3) ^ (n (n − 1) / 2) · disc(B) · [R : I]²`. -/
theorem exists_short_mem {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) ℤ R) (B : LinearMap.BilinForm ℤ R)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧
      (B a a) ^ n * 3 ^ (n * (n - 1) / 2)
        ≤ 4 ^ (n * (n - 1) / 2) * (Matrix.of fun i j => B (b i) (b j)).det
            * (I.cardQuot : ℤ) ^ 2 := by
  classical
  have : Module.Free ℤ R := Module.Free.of_basis b
  have : Module.Finite ℤ R := Module.Finite.of_basis b
  let bI : Basis (Fin n) ℤ I := Ideal.selfBasis b I hI
  have hval : ∀ v : Fin n → ℤ,
      v ⬝ᵥ (Matrix.of fun k l => B (bI k : R) (bI l : R)) *ᵥ v =
        B ((∑ k, v k • bI k : I) : R) ((∑ k, v k • bI k : I) : R) := by
    intro v
    rw [← bilin_sum_smul]
    simp
  have hne : ∀ v : Fin n → ℤ, v ≠ 0 → ((∑ k, v k • bI k : I) : R) ≠ 0 := by
    intro v hv h
    apply hv
    have h' : (∑ k, v k • bI k : I) = 0 := Subtype.ext h
    funext k
    exact Fintype.linearIndependent_iff.1 bI.linearIndependent v h' k
  have hsym' : (Matrix.of fun k l => B (bI k : R) (bI l : R)).IsSymm := by
    ext k l
    exact hsymm _ _
  obtain ⟨v, hv, hineq⟩ := hermite hn _ hsym' fun v hv => by
    rw [hval]
    exact hpos _ (hne v hv)
  refine ⟨_, (∑ k, v k • bI k : I).2, hne v hv, ?_⟩
  rw [← hval]
  have hdet : (Matrix.of fun k l => B (bI k : R) (bI l : R)).det =
      (Matrix.of fun i j => B (b i) (b j)).det * (I.cardQuot : ℤ) ^ 2 := by
    rw [gram_toMatrix b B fun k => (bI k : R), det_mul, det_mul, det_transpose,
      ← Basis.det_apply]
    have h : (b.det fun k => (bI k : R)).natAbs = I.cardQuot :=
      Submodule.natAbs_det_basis_change b (I.restrictScalars ℤ) bI
    rw [← h, Int.natCast_natAbs, sq_abs]
    ring
  rw [hdet, ← mul_assoc] at hineq
  exact hineq

/-! ### The index of an ideal -/

section CardQuot

variable {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]

theorem cardQuot_pos {I : Ideal R} (hI : I ≠ ⊥) : 0 < I.cardQuot := by
  have := Ideal.finiteQuotientOfFreeOfNeBot I hI
  rw [Submodule.cardQuot_apply]
  exact Nat.card_pos

omit [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] in
theorem cardQuot_dvd_of_le {I J : Ideal R} (h : J ≤ I) : I.cardQuot ∣ J.cardQuot :=
  AddSubgroup.index_dvd_of_le (Submodule.toAddSubgroup_mono h)

/-- An inclusion of nonzero ideals of the same index is an equality. -/
theorem eq_of_le_of_cardQuot_le {I J : Ideal R} (h : J ≤ I) (hJ : J ≠ ⊥)
    (hc : J.cardQuot ≤ I.cardQuot) : J = I := by
  have h1 : J.toAddSubgroup.relIndex I.toAddSubgroup * I.cardQuot = J.cardQuot :=
    AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono h)
  have h2 := cardQuot_pos hJ
  have ha : 0 < I.cardQuot := lt_of_lt_of_le h2 hc
  have h3 : J.toAddSubgroup.relIndex I.toAddSubgroup ≤ 1 := by
    refine Nat.le_of_mul_le_mul_right ?_ ha
    rw [h1, one_mul]
    exact hc
  have h4 : J.toAddSubgroup.relIndex I.toAddSubgroup ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    omega
  have h5 : J.toAddSubgroup.relIndex I.toAddSubgroup = 1 := by omega
  exact le_antisymm h ((Submodule.toAddSubgroup_le _ _).1 (AddSubgroup.relIndex_eq_one.1 h5))

/-- The index of a principal ideal is the absolute value of the determinant of the
multiplication by a generator.  (This is `Ideal.absNorm_span_singleton` of Mathlib, without
the hypothesis that `R` is a Dedekind domain and without `Algebra.norm`.) -/
theorem cardQuot_span_singleton (r : R) :
    (Ideal.span {r}).cardQuot = (LinearMap.det (Algebra.lmul ℤ R r)).natAbs := by
  let b := Module.Free.chooseBasis ℤ R
  by_cases hr : r = 0
  · have : Infinite R := Module.Free.infinite ℤ R
    have : Nonempty (Module.Free.ChooseBasisIndex ℤ R) := b.index_nonempty
    rw [hr, map_zero, LinearMap.det_zero' b, Int.natAbs_zero, Ideal.span_singleton_eq_bot.2 rfl,
      Submodule.cardQuot_bot]
  have key : (LinearMap.det (((Ideal.span {r}).restrictScalars ℤ).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap
        ((b.equiv (Ideal.basisSpanSingleton b hr) (Equiv.refl _) : R →+ Ideal.span {r})))).natAbs
      = (Ideal.span {r}).cardQuot :=
    Submodule.natAbs_det_equiv ((Ideal.span {r}).restrictScalars ℤ)
      (b.equiv (Ideal.basisSpanSingleton b hr) (Equiv.refl _))
  rw [← key]
  congr
  refine b.ext fun i => ?_
  change ((b.equiv (Ideal.basisSpanSingleton b hr) (Equiv.refl _) (b i) : Ideal.span {r}) : R) =
    r * b i
  rw [Basis.equiv_apply, Equiv.refl_apply, Ideal.basisSpanSingleton_apply]

theorem cardQuot_span_singleton_mul (x y : R) :
    (Ideal.span {x * y}).cardQuot = (Ideal.span {x}).cardQuot * (Ideal.span {y}).cardQuot := by
  simp only [cardQuot_span_singleton, map_mul, Int.natAbs_mul]

omit [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] in
theorem det_leftMulMatrix {n : ℕ} (b : Basis (Fin n) ℤ R) (x : R) :
    (Algebra.leftMulMatrix b x).det = LinearMap.det (Algebra.lmul ℤ R x) := by
  rw [← LinearMap.det_toMatrix b, ← Algebra.toMatrix_lmul_eq]
  rfl

/-- The index of a principal ideal, as the determinant of the matrix of the multiplication
by a generator in a basis. -/
theorem cardQuot_span_singleton_eq_natAbs_det {n : ℕ} (b : Basis (Fin n) ℤ R) (x : R) :
    (Ideal.span {x}).cardQuot = (Algebra.leftMulMatrix b x).det.natAbs := by
  rw [cardQuot_span_singleton, det_leftMulMatrix]

omit [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] in
theorem mem_col {γ δ r : R} :
    r ∈ (Ideal.span {γ}).colon ({δ} : Set R) ↔ r * δ ∈ Ideal.span {γ} := by
  rw [Submodule.mem_colon_singleton, smul_eq_mul]

omit [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] in
/-- For `γ, δ ∈ I`, the index of `{r : r δ ∈ (γ)}` times the index of `I` divides the index
of `(γ)`: the map `r ↦ r δ` from `R` to `I / (γ)` has kernel `{r : r δ ∈ (γ)}`. -/
theorem cardQuot_col_mul_dvd {I : Ideal R} {γ δ : R} (hγ : γ ∈ I) (hδ : δ ∈ I) :
    ((Ideal.span {γ}).colon ({δ} : Set R)).cardQuot * I.cardQuot ∣
      (Ideal.span {γ}).cardQuot := by
  have hle : Ideal.span {γ} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hγ
  have h1 : (Ideal.span {γ}).toAddSubgroup.relIndex I.toAddSubgroup * I.cardQuot =
      (Ideal.span {γ}).cardQuot :=
    AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono hle)
  rw [← h1]
  refine Nat.mul_dvd_mul_right ?_ _
  let g : R →+ I.toAddSubgroup :=
    (AddMonoidHom.mulRight δ).codRestrict I.toAddSubgroup fun r => I.mul_mem_left r hδ
  let f : R →+ I.toAddSubgroup ⧸ (Ideal.span {γ}).toAddSubgroup.addSubgroupOf I.toAddSubgroup :=
    (QuotientAddGroup.mk' _).comp g
  have hker : f.ker = ((Ideal.span {γ}).colon ({δ} : Set R)).toAddSubgroup := by
    ext r
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
      Submodule.mem_toAddSubgroup, mem_col]
    rfl
  have h2 : ((Ideal.span {γ}).colon ({δ} : Set R)).cardQuot = Nat.card f.range := by
    rw [← AddSubgroup.index_ker, hker]
    rfl
  rw [h2]
  exact AddSubgroup.card_addSubgroup_dvd_card f.range

/-- A nonzero prime ideal is maximal: the quotient is a finite domain. -/
theorem isMaximal_of_isPrime {P : Ideal R} (hP : P.IsPrime) (h0 : P ≠ ⊥) : P.IsMaximal := by
  have := Ideal.finiteQuotientOfFreeOfNeBot P h0
  exact Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain (R ⧸ P))

end CardQuot

/-! ### (B) Principal from small maximal ideals -/

/-- If every maximal ideal of index at most `M` is principal, then every ideal `I` that
contains a nonzero `γ` with `[R : (γ)] ≤ M · [R : I]` is principal. -/
theorem isPrincipal_of_small {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] (M : ℕ)
    (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (I : Ideal R) (γ : R) (hγ : γ ∈ I) (hγ0 : γ ≠ 0)
    (hle : (Ideal.span {γ}).cardQuot ≤ M * I.cardQuot) : I.IsPrincipal := by
  classical
  have hI0 : I ≠ ⊥ := fun h => hγ0 (by rw [h] at hγ; exact (Submodule.mem_bot R).1 hγ)
  have hIpos := cardQuot_pos hI0
  suffices H : ∀ k : ℕ, ∀ γ : R, γ ∈ I → γ ≠ 0 → (Ideal.span {γ}).cardQuot = k →
      k ≤ M * I.cardQuot → I.IsPrincipal from H _ γ hγ hγ0 rfl hle
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro γ hγ hγ0 hk hle
  have hspan : Ideal.span {γ} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hγ
  by_cases hI : I = Ideal.span {γ}
  · exact ⟨⟨γ, hI⟩⟩
  -- an element `δ` of `I` outside `(γ)` whose colon ideal has the least index
  have hex0 : ∃ δ, δ ∈ I ∧ δ ∉ Ideal.span {γ} := by
    by_contra hcon
    exact hI (le_antisymm (fun x hx => by_contra fun h => hcon ⟨x, hx, h⟩) hspan)
  have hex : ∃ m : ℕ, ∃ δ, δ ∈ I ∧ δ ∉ Ideal.span {γ} ∧
      ((Ideal.span {γ}).colon ({δ} : Set R)).cardQuot = m := by
    obtain ⟨δ, h1, h2⟩ := hex0
    exact ⟨_, δ, h1, h2, rfl⟩
  obtain ⟨δ, hδI, hδγ, hδm⟩ := Nat.find_spec hex
  have hmin : ∀ δ', δ' ∈ I → δ' ∉ Ideal.span {γ} →
      ((Ideal.span {γ}).colon ({δ} : Set R)).cardQuot ≤
        ((Ideal.span {γ}).colon ({δ'} : Set R)).cardQuot := by
    intro δ' h1 h2
    rw [hδm]
    exact Nat.find_min' hex ⟨δ', h1, h2, rfl⟩
  have hdvd := cardQuot_col_mul_dvd hγ hδI
  generalize hC : (Ideal.span {γ}).colon ({δ} : Set R) = C at hmin hdvd
  have hmemC : ∀ r, r ∈ C ↔ r * δ ∈ Ideal.span {γ} := fun r => by rw [← hC, mem_col]
  have hγC : γ ∈ C :=
    (hmemC γ).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self γ))
  have hC0 : C ≠ ⊥ := fun h => hγ0 (by rw [h] at hγC; exact (Submodule.mem_bot R).1 hγC)
  have hCtop : C ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ C := h ▸ Submodule.mem_top
    rw [hmemC, one_mul] at h1
    exact hδγ h1
  -- it is a prime ideal
  have hCprime : C.IsPrime := by
    refine ⟨hCtop, fun {x y} hxy => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hx, hy⟩ := hcon
    have hx1 : x * δ ∈ I := I.mul_mem_left x hδI
    have hx2 : x * δ ∉ Ideal.span {γ} := fun h => hx ((hmemC x).2 h)
    have hsub : C ≤ (Ideal.span {γ}).colon ({x * δ} : Set R) := by
      intro r hr
      rw [hmemC] at hr
      rw [mem_col]
      have := Ideal.mul_mem_left _ x hr
      rwa [mul_left_comm] at this
    have heq : C = (Ideal.span {γ}).colon ({x * δ} : Set R) :=
      eq_of_le_of_cardQuot_le hsub hC0 (hmin _ hx1 hx2)
    apply hy
    have h1 := (hmemC _).1 hxy
    rw [heq, mem_col]
    rwa [mul_comm x y, mul_assoc] at h1
  -- hence maximal, of index at most `M`, hence principal
  have hCmax : C.IsMaximal := isMaximal_of_isPrime hCprime hC0
  have hkpos : 0 < (Ideal.span {γ}).cardQuot :=
    cardQuot_pos (mt Ideal.span_singleton_eq_bot.1 hγ0)
  have hCM : C.cardQuot ≤ M := by
    have h1 := Nat.le_of_dvd hkpos hdvd
    have h2 : C.cardQuot * I.cardQuot ≤ M * I.cardQuot := by omega
    exact Nat.le_of_mul_le_mul_right h2 hIpos
  obtain ⟨⟨π, hπ⟩⟩ := hsmall C hCmax hCM
  have hπ' : C = Ideal.span {π} := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    apply hC0
    rw [hπ']
    exact Ideal.span_singleton_eq_bot.2 rfl
  have hπC : π ∈ C := by
    rw [hπ']
    exact Ideal.mem_span_singleton_self π
  -- divide `γ` by the generator
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ((hmemC π).1 hπC)
  obtain ⟨γ', hγ'⟩ := Ideal.mem_span_singleton'.1 (hπ' ▸ hγC)
  have hδ_eq : δ = r * γ' := by
    apply mul_left_cancel₀ hπ0
    rw [← hr, ← hγ']
    ring
  have hrC : r ∉ C := by
    intro h
    rw [hπ'] at h
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 h
    apply hδγ
    rw [Ideal.mem_span_singleton']
    exact ⟨r', by rw [hδ_eq, ← hr', ← hγ']; ring⟩
  obtain ⟨y, i, hi, hyi⟩ := hCmax.exists_inv hrC
  rw [hπ'] at hi
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hi
  have hγ'I : γ' ∈ I := by
    have h1 : γ' = y * δ + x * γ := by
      calc γ' = γ' * (y * r + i) := by rw [hyi, mul_one]
        _ = y * δ + x * γ := by rw [hδ_eq, ← hx, ← hγ']; ring
    rw [h1]
    exact I.add_mem (I.mul_mem_left _ hδI) (I.mul_mem_left _ hγ)
  have hγ'0 : γ' ≠ 0 := by
    rintro rfl
    apply hγ0
    rw [← hγ', zero_mul]
  have hmul : (Ideal.span {γ}).cardQuot = (Ideal.span {γ'}).cardQuot * C.cardQuot := by
    rw [← hγ', cardQuot_span_singleton_mul, hπ']
  have hC1 : C.cardQuot ≠ 1 := fun h => hCtop (Submodule.cardQuot_eq_one_iff.1 h)
  have hCpos := cardQuot_pos hC0
  have hγ'pos : 0 < (Ideal.span {γ'}).cardQuot :=
    cardQuot_pos (mt Ideal.span_singleton_eq_bot.1 hγ'0)
  have hlt : (Ideal.span {γ'}).cardQuot < k := by
    rw [← hk, hmul]
    have h2 : 2 ≤ C.cardQuot := by omega
    nlinarith
  exact ih _ hlt γ' hγ'I hγ'0 rfl (hlt.le.trans hle)

/-! ### (C) Together -/

/-- A ring `R` with a `ℤ`-basis of `n` elements, a positive symmetric bilinear form `B` and a
function `Nm` that is the determinant of the multiplication up to sign and satisfies
`Nm(x)² nⁿ ≤ B(x, x)ⁿ`, is a principal ideal ring as soon as its maximal ideals of index at
most `M` are principal, where `M` bounds the `k` with
`k² nⁿ ≤ (4/3) ^ (n (n − 1) / 2) · disc(B)`. -/
theorem isPrincipalIdealRing_of_short {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 0 < n) (b : Module.Basis (Fin n) ℤ R) (B : LinearMap.BilinForm ℤ R)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (Nm : R → ℤ) (hNm : ∀ x, (LinearMap.det (Algebra.lmul ℤ R x)).natAbs = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ B x x ^ n)
    (M : ℕ)
    (hM : ∀ k : ℕ, (k : ℤ) ^ 2 * (n : ℤ) ^ n * 3 ^ (n * (n - 1) / 2)
            ≤ 4 ^ (n * (n - 1) / 2) * (Matrix.of fun i j => B (b i) (b j)).det → k ≤ M)
    (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal) :
    IsPrincipalIdealRing R := by
  have : Module.Free ℤ R := Module.Free.of_basis b
  have : Module.Finite ℤ R := Module.Finite.of_basis b
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]
    exact bot_isPrincipal
  obtain ⟨a, haI, ha0, hineq⟩ := exists_short_mem hn b B hsymm hpos I hI
  have hNpos := cardQuot_pos hI
  obtain ⟨k, hk⟩ := cardQuot_dvd_of_le ((Ideal.span_singleton_le_iff_mem I).2 haI)
  refine isPrincipal_of_small M hsmall I a haI ha0 ?_
  rw [hk, mul_comm]
  refine Nat.mul_le_mul_right _ (hM k ?_)
  have h1 : Nm a ^ 2 = ((I.cardQuot : ℤ) * k) ^ 2 := by
    rw [← Nat.cast_mul, ← hk, cardQuot_span_singleton, hNm, Int.natCast_natAbs, sq_abs]
  have hN : (0 : ℤ) < (I.cardQuot : ℤ) ^ 2 := pow_pos (by exact_mod_cast hNpos) 2
  have h3 : (I.cardQuot : ℤ) ^ 2 * ((k : ℤ) ^ 2 * (n : ℤ) ^ n * 3 ^ (n * (n - 1) / 2)) ≤
      (I.cardQuot : ℤ) ^ 2 *
        (4 ^ (n * (n - 1) / 2) * (Matrix.of fun i j => B (b i) (b j)).det) := by
    calc (I.cardQuot : ℤ) ^ 2 * ((k : ℤ) ^ 2 * (n : ℤ) ^ n * 3 ^ (n * (n - 1) / 2))
        = Nm a ^ 2 * (n : ℤ) ^ n * 3 ^ (n * (n - 1) / 2) := by rw [h1]; ring
      _ ≤ B a a ^ n * 3 ^ (n * (n - 1) / 2) :=
        mul_le_mul_of_nonneg_right (hmeans a) (by positivity)
      _ ≤ 4 ^ (n * (n - 1) / 2) * (Matrix.of fun i j => B (b i) (b j)).det
            * (I.cardQuot : ℤ) ^ 2 := hineq
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hN

/-- The same with the determinant of the matrix of the multiplication in the basis `b`. -/
theorem isPrincipalIdealRing_of_short' {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 0 < n) (b : Module.Basis (Fin n) ℤ R) (B : LinearMap.BilinForm ℤ R)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (Nm : R → ℤ) (hNm : ∀ x, (Algebra.leftMulMatrix b x).det.natAbs = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ B x x ^ n)
    (M : ℕ)
    (hM : ∀ k : ℕ, (k : ℤ) ^ 2 * (n : ℤ) ^ n * 3 ^ (n * (n - 1) / 2)
            ≤ 4 ^ (n * (n - 1) / 2) * (Matrix.of fun i j => B (b i) (b j)).det → k ≤ M)
    (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal) :
    IsPrincipalIdealRing R := by
  have : Module.Free ℤ R := Module.Free.of_basis b
  have : Module.Finite ℤ R := Module.Finite.of_basis b
  exact isPrincipalIdealRing_of_short hn b B hsymm hpos Nm
    (fun x => by rw [← det_leftMulMatrix b, hNm]) hmeans M hM hsmall

end Fermat.Lattice

#print axioms Fermat.Lattice.exists_short_mem
#print axioms Fermat.Lattice.isPrincipal_of_small
#print axioms Fermat.Lattice.isPrincipalIdealRing_of_short
#print axioms Fermat.Lattice.isPrincipalIdealRing_of_short'
