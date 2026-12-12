import Mathlib

attribute [-instance] NormMulClass.toNoZeroDivisors
-- keep `Nontrivial` and the like for a field from being found through regular local rings
-- (which brings Dedekind domains and Krull dimension under a proof about residues)
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing

/-!
# An auxiliary prime picks the pair

The descent of `Fermat/Kummer/RealDescentPair.lean` has `n` relations

    s² − cⱼ·P = cⱼ · ηⱼ · ρⱼ^p,        ηⱼ a unit,   j = 1, …, n,

in which every quotient `ηᵢ/ηⱼ` is a whole number modulo `p`, and it needs two of them whose
units differ by a `p`-th power. This file proves that there are two (`pair_of_two_views`),
from

* the lemma on units up to one unit `E`: a unit that is a whole number modulo `p` is
  `E^a · v^p` (`Fermat/Kummer/SaturationIrregular.lean`);
* an auxiliary prime `q = p·k + 1` and two ring homomorphisms `φ₀, φ₁` to the whole numbers
  modulo `q`, in which `E` is not a `p`-th power residue (`φ(E)^k ≠ 1`);
* three finite tables about the residues `g(j) = φ(cⱼ)`.

**The argument.** Write `ηⱼ = η₁·E^(aⱼ)·vⱼ^p`. If two of the exponents `aⱼ` agree modulo `p`,
those two relations will do. Suppose they are all different. Under `φ`, raising to the power
`k` removes the `p`-th powers (`x^(pk) = 1` for `x ≠ 0` modulo `q`): the relation `j` becomes

    ((A − g(j)·π)/g(j))^k = H · ε^(aⱼ)   or   0,      A = φ(s)², π = φ(P), ε = φ(E)^k,

with `H ≠ 0` not depending on `j`. The number `ε` has order `p`, so the right sides that are
not `0` are all different. The left sides depend on `τ = A/π` alone, up to a common factor,
and for all `τ` outside a short list `B` two of them are equal and not `0` (first table; the
second covers `π = 0`). So `τ` is in the list, for `φ₀` and for `φ₁`. But the two
homomorphisms see the same exponents `aⱼ`, and `φ₁(E)^k = (φ₀(E)^k)^m`: for two indices
`j, l` the left sides `U₀, U₁` satisfy `U₀(j)^m·U₁(l) = U₁(j)·U₀(l)^m`. The third table says
that no pair of entries of the two lists allows this.

The file is about one ring `R` and the whole numbers modulo `q`; it knows nothing of the
numbers with `n` components. The tables for 37 (with `q = 149`, where the list has three
entries) are in `Fermat/ThirtySeven/Eighteen/Pair.lean`.

Vandiver's criterion uses an auxiliary prime in which the exceptional units are not `p`-th
power residues (recalled, not checked against a source). The argument above was derived in
this project (journal, entry 45); whether it coincides with a published one has not been
checked.
-/

namespace Fermat.Kummer

/-- A number `ε ≠ 1` with `ε^p = 1`, `p` prime, has `ε^a = ε^b` only for `a ≡ b` modulo `p`.
(Stated for a commutative monoid and proved by hand, with `ε^(p−1)` as the inverse and a
multiple `d·m = p·t + 1`: the lemmas on the order of an element reach far into Mathlib.) -/
theorem modEq_of_pow_eq_pow {M : Type*} [CommMonoid M] {ε : M} {p : ℕ} (hp : p.Prime)
    (h1 : ε ^ p = 1) (hne : ε ≠ 1) : ∀ {a b : ℕ}, ε ^ a = ε ^ b → a ≡ b [MOD p] := by
  have key : ∀ a d : ℕ, ε ^ a = ε ^ (a + d) → a ≡ a + d [MOD p] := by
    intro a d h
    have e : (ε ^ (p - 1)) ^ a * ε ^ a = 1 := by
      rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hp.one_le, h1, one_pow]
    have hd : ε ^ d = 1 := by
      calc ε ^ d = (ε ^ (p - 1)) ^ a * ε ^ a * ε ^ d := by rw [e, one_mul]
        _ = (ε ^ (p - 1)) ^ a * ε ^ (a + d) := by rw [mul_assoc, ← pow_add]
        _ = (ε ^ (p - 1)) ^ a * ε ^ a := by rw [← h]
        _ = 1 := e
    by_contra hnd
    have hpd : ¬p ∣ d := fun hdvd =>
      hnd ((Nat.modEq_iff_dvd' (Nat.le_add_right a d)).mpr (by simpa using hdvd))
    have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
    have e2 : p * (d * m / p) + 1 = d * m := by
      have h2 := Nat.div_add_mod (d * m) p
      rwa [hm] at h2
    refine hne ?_
    calc ε = (ε ^ p) ^ (d * m / p) * ε := by rw [h1, one_pow, one_mul]
      _ = ε ^ (d * m) := by rw [← pow_mul, ← pow_succ, e2]
      _ = 1 := by rw [pow_mul, hd, one_pow]
  intro a b h
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact key a d h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (key b d h.symm).symm

section View

variable {R : Type*} [CommRing R] {p n q k : ℕ} [Fact q.Prime]

/-- **One view of the relations.** If the exponents `aⱼ` are different modulo `p`, the
quotient `τ = φ(s)²/φ(P)` is in the list `B`, and the relations read
`K·((τ − g(j))·h(j))^k = H·ε^(aⱼ)` whenever `τ ≠ g(j)`. -/
theorem view (hp : p.Prime) (hq : q - 1 = p * k) (φ : R →+* ZMod q) (c : Fin n → R) (E : Rˣ)
    (g h : Fin n → ZMod q) (hg : ∀ j, φ (c j) = g j) (hh : ∀ j, g j * h j = 1)
    (hε : φ (E : R) ^ k ≠ 1) (B : List (ZMod q))
    (hinf : ∃ i j, i ≠ j ∧ h i ^ k = h j ^ k)
    (htab : ∀ τ : ZMod q, τ ∉ B → ∃ i j, i ≠ j ∧ τ ≠ g i ∧ τ ≠ g j ∧
      ((τ - g i) * h i) ^ k = ((τ - g j) * h j) ^ k)
    (s P : R) (ρ : Fin n → R) (η : Fin n → Rˣ) (hsP : IsCoprime s P)
    (hrel : ∀ j, s ^ 2 - c j * P = c j * (η j * ρ j ^ p))
    (η₀ : Rˣ) (a : Fin n → ℕ) (v : Fin n → Rˣ) (hη : ∀ j, η j = η₀ * E ^ a j * v j ^ p)
    (hdist : ∀ i j, i ≠ j → ¬ a i ≡ a j [MOD p]) :
    ∃ τ ∈ B, ∃ K H : ZMod q, K ≠ 0 ∧
      ∀ j, τ ≠ g j → K * ((τ - g j) * h j) ^ k = H * (φ (E : R) ^ k) ^ a j := by
  have hq1 : ∀ x : ZMod q, x ≠ 0 → (x ^ p) ^ k = 1 := by
    intro x hx
    rw [← pow_mul, ← hq]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hunit : ∀ w : Rˣ, φ (w : R) ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have hεp : (φ (E : R) ^ k) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact hq1 _ (hunit E)
  have hh0 : ∀ j, h j ≠ 0 := fun j h0 => by
    have := hh j
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  -- the relation `j` under `φ`, to the power `k`
  have hrelφ : ∀ j, ((φ s ^ 2 - g j * φ P) * h j) ^ k = 0 ∨
      ((φ s ^ 2 - g j * φ P) * h j) ^ k = φ (η₀ : R) ^ k * (φ (E : R) ^ k) ^ a j := by
    intro j
    have e1 : (φ s ^ 2 - g j * φ P) * h j = φ (η j : R) * φ (ρ j) ^ p := by
      have := congrArg φ (hrel j)
      simp only [map_sub, map_mul, map_pow, hg] at this
      rw [this]
      linear_combination φ (η j : R) * φ (ρ j) ^ p * hh j
    have e2 : φ (η j : R) ^ k = φ (η₀ : R) ^ k * (φ (E : R) ^ k) ^ a j := by
      rw [hη j]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
      rw [mul_pow, mul_pow, hq1 _ (hunit (v j)), mul_one, ← pow_mul, ← pow_mul, mul_comm (a j)]
    rw [e1, mul_pow, e2]
    rcases eq_or_ne (φ (ρ j)) 0 with h0 | h0
    · left
      rw [h0, zero_pow hp.ne_zero, zero_pow, mul_zero]
      rintro rfl
      rw [pow_zero] at hε
      exact hε rfl
    · right
      rw [hq1 _ h0, mul_one]
  -- relations with equal left sides that are not `0` have exponents equal modulo `p`
  have hcoll : ∀ i j, i ≠ j →
      ((φ s ^ 2 - g i * φ P) * h i) ^ k = ((φ s ^ 2 - g j * φ P) * h j) ^ k →
      ((φ s ^ 2 - g i * φ P) * h i) ^ k ≠ 0 → False := by
    intro i j hij heq hne
    have hi := (hrelφ i).resolve_left hne
    have hj := (hrelφ j).resolve_left (heq ▸ hne)
    have hH : φ (η₀ : R) ^ k ≠ 0 := pow_ne_zero _ (hunit η₀)
    have : (φ (E : R) ^ k) ^ a i = (φ (E : R) ^ k) ^ a j :=
      mul_left_cancel₀ hH (by rw [← hi, ← hj, heq])
    exact hdist i j hij (modEq_of_pow_eq_pow hp hεp hε this)
  -- `φ(s)` and `φ(P)` are not both `0`
  obtain ⟨x, y, hxy⟩ := hsP
  have hxyφ : φ x * φ s + φ y * φ P = 1 := by
    have := congrArg φ hxy
    simpa only [map_add, map_mul, map_one] using this
  rcases eq_or_ne (φ P) 0 with hP0 | hP0
  · -- `π = 0`: all left sides are `(A·h(j))^k`, none is `0`, two are equal
    exfalso
    have hs0 : φ s ≠ 0 := by
      rintro h0
      rw [h0, hP0, mul_zero, mul_zero, add_zero] at hxyφ
      exact zero_ne_one hxyφ
    obtain ⟨i, j, hij, hijk⟩ := hinf
    refine hcoll i j hij ?_ ?_
    · rw [hP0, mul_zero, mul_zero, sub_zero, mul_pow, mul_pow, hijk]
    · rw [hP0, mul_zero, sub_zero]
      exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hs0) (hh0 i))
  · -- `π ≠ 0`: the left sides are `π^k·((τ − g(j))·h(j))^k`
    have hfac : ∀ j, ((φ s ^ 2 - g j * φ P) * h j) ^ k =
        φ P ^ k * ((φ s ^ 2 / φ P - g j) * h j) ^ k := by
      intro j
      have hdiv : φ P * (φ s ^ 2 / φ P) = φ s ^ 2 := by field_simp
      rw [← mul_pow]
      congr 1
      linear_combination (-(h j)) * hdiv
    have hPk : φ P ^ k ≠ 0 := pow_ne_zero _ hP0
    refine ⟨φ s ^ 2 / φ P, ?_, φ P ^ k, φ (η₀ : R) ^ k, hPk, ?_⟩
    · by_contra hB
      obtain ⟨i, j, hij, hi, hj, hijk⟩ := htab _ hB
      refine hcoll i j hij ?_ ?_
      · rw [hfac i, hfac j, hijk]
      · rw [hfac i]
        exact mul_ne_zero hPk (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hi) (hh0 i)))
    · intro j hj
      have hne : ((φ s ^ 2 - g j * φ P) * h j) ^ k ≠ 0 := by
        rw [hfac j]
        exact mul_ne_zero hPk (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hj) (hh0 j)))
      rw [← hfac j]
      exact (hrelφ j).resolve_left hne

end View

/-- **An auxiliary prime picks the pair.** See the head of the file. -/
theorem pair_of_two_views {R : Type*} [CommRing R] {p n q k m : ℕ} [Fact q.Prime]
    (hp : p.Prime) (hq : q - 1 = p * k) (φ₀ φ₁ : R →+* ZMod q) (c : Fin n → R) (E : Rˣ)
    (hE : ∀ u : Rˣ, (∃ z : ℤ, (p : R) ∣ (u : R) - z) → ∃ (a : ℕ) (v : Rˣ), u = E ^ a * v ^ p)
    (g₀ g₁ h₀ h₁ : Fin n → ZMod q)
    (hg₀ : ∀ j, φ₀ (c j) = g₀ j) (hg₁ : ∀ j, φ₁ (c j) = g₁ j)
    (hh₀ : ∀ j, g₀ j * h₀ j = 1) (hh₁ : ∀ j, g₁ j * h₁ j = 1)
    (hε : φ₀ (E : R) ^ k ≠ 1) (hε₁ : φ₁ (E : R) ^ k ≠ 1)
    (hm : φ₁ (E : R) ^ k = (φ₀ (E : R) ^ k) ^ m)
    (B₀ B₁ : List (ZMod q))
    (hinf₀ : ∃ i j, i ≠ j ∧ h₀ i ^ k = h₀ j ^ k) (hinf₁ : ∃ i j, i ≠ j ∧ h₁ i ^ k = h₁ j ^ k)
    (htab₀ : ∀ τ : ZMod q, τ ∉ B₀ → ∃ i j, i ≠ j ∧ τ ≠ g₀ i ∧ τ ≠ g₀ j ∧
      ((τ - g₀ i) * h₀ i) ^ k = ((τ - g₀ j) * h₀ j) ^ k)
    (htab₁ : ∀ τ : ZMod q, τ ∉ B₁ → ∃ i j, i ≠ j ∧ τ ≠ g₁ i ∧ τ ≠ g₁ j ∧
      ((τ - g₁ i) * h₁ i) ^ k = ((τ - g₁ j) * h₁ j) ^ k)
    (hcross : ∀ τ₀ ∈ B₀, ∀ τ₁ ∈ B₁, ∃ j l, τ₀ ≠ g₀ j ∧ τ₀ ≠ g₀ l ∧ τ₁ ≠ g₁ j ∧ τ₁ ≠ g₁ l ∧
      (((τ₀ - g₀ j) * h₀ j) ^ k) ^ m * ((τ₁ - g₁ l) * h₁ l) ^ k ≠
        ((τ₁ - g₁ j) * h₁ j) ^ k * (((τ₀ - g₀ l) * h₀ l) ^ k) ^ m)
    (i₀ : Fin n) (s P : R) (ρ : Fin n → R) (η : Fin n → Rˣ) (hsP : IsCoprime s P)
    (hrel : ∀ j, s ^ 2 - c j * P = c j * (η j * ρ j ^ p))
    (hint : ∀ i j, ∃ z : ℤ, (p : R) ∣ ((η i * (η j)⁻¹ : Rˣ) : R) - z) :
    ∃ i j, i ≠ j ∧ ∃ v : Rˣ, η i = η j * v ^ p := by
  by_contra hno
  push Not at hno
  -- the exponents of `E`
  choose a v hav using fun i => hE _ (hint i i₀)
  have hη : ∀ j, η j = η i₀ * E ^ a j * v j ^ p := by
    intro j
    have h1 := hav j
    rw [mul_inv_eq_iff_eq_mul] at h1
    rw [h1]
    ac_rfl
  -- they are different modulo `p`
  have hdist : ∀ i j, i ≠ j → ¬ a i ≡ a j [MOD p] := by
    intro i j hij hmod
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.mp hmod.symm)
    have h1 : E ^ (a i : ℤ) = E ^ (a j : ℤ) * (E ^ t) ^ (p : ℤ) := by
      rw [← zpow_mul, ← zpow_add]
      congr 1
      linear_combination ht
    simp only [zpow_natCast] at h1
    refine hno i j hij (E ^ t * v i * (v j)⁻¹) ?_
    rw [hη i, hη j, h1, mul_pow, mul_pow, inv_pow]
    have h2 : η i₀ * E ^ a j * v j ^ p * ((E ^ t) ^ p * v i ^ p * (v j ^ p)⁻¹) =
        η i₀ * (E ^ a j * (E ^ t) ^ p) * v i ^ p * (v j ^ p * (v j ^ p)⁻¹) := by ac_rfl
    rw [h2, mul_inv_cancel, mul_one]
  -- the two views
  obtain ⟨τ₀, hτ₀, K₀, H₀, hK₀, hv₀⟩ := view hp hq φ₀ c E g₀ h₀ hg₀ hh₀ hε B₀ hinf₀ htab₀
    s P ρ η hsP hrel (η i₀) a v hη hdist
  obtain ⟨τ₁, hτ₁, K₁, H₁, hK₁, hv₁⟩ := view hp hq φ₁ c E g₁ h₁ hg₁ hh₁ hε₁ B₁ hinf₁ htab₁
    s P ρ η hsP hrel (η i₀) a v hη hdist
  -- the third table
  obtain ⟨j, l, hj0, hl0, hj1, hl1, hne⟩ := hcross τ₀ hτ₀ τ₁ hτ₁
  have e0j := hv₀ j hj0
  have e0l := hv₀ l hl0
  have e1j := hv₁ j hj1
  have e1l := hv₁ l hl1
  rw [hm] at e1j e1l
  have key : (K₀ * ((τ₀ - g₀ j) * h₀ j) ^ k) ^ m * (K₁ * ((τ₁ - g₁ l) * h₁ l) ^ k) =
      (K₁ * ((τ₁ - g₁ j) * h₁ j) ^ k) * (K₀ * ((τ₀ - g₀ l) * h₀ l) ^ k) ^ m := by
    rw [e0j, e0l, e1j, e1l]
    ring
  have hK : K₀ ^ m * K₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hK₀) hK₁
  refine hne (mul_left_cancel₀ hK ?_)
  linear_combination key

end Fermat.Kummer

#print axioms Fermat.Kummer.pair_of_two_views
