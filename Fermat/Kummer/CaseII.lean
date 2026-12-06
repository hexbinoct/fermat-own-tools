import Fermat.Scoreboard
import Fermat.Kummer.Descent

/-!
# From the descent to Case II in whole numbers

`Fermat.Kummer.Setting.no_solution` rules out `x^p + y^p = ε·(λ^m·z)^p` in a number system `R`.
Here that is turned into `Fermat.CaseII p` for whole numbers: if `p ∣ z` and `z ≠ 0`, write
`z = p^k·z'` with `p ∤ z'`; since `p` is `λ^(p−1)` up to a unit, the whole-number equation is
one of the excluded kind with `m = (p − 1)·k`.

The second half of the file checks the hypotheses of `Setting` for the numbers built from a
primitive `p`-th root of unity (Mathlib's ring of integers of a cyclotomic field), leaving
exactly two inputs: unique factorisation, and the lemma on units.
-/

open NumberField

namespace Fermat.Kummer

section Abstract

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {p : ℕ} {ζ : R}

/-- Case II with the multiple of `p` in the third place. -/
theorem Setting.caseII_aux (S : Setting p ζ) {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hz : (p : ℤ) ∣ z) : z = 0 := by
  by_contra hz0
  have hp := S.prime
  have hodd : Odd p := hp.odd_of_ne_two S.ne_two
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hz0⟩
  obtain ⟨z', hz', hpz'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set k := multiplicity (p : ℤ) z
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, one_mul] at hz'
      exact absurd (hz' ▸ hz) hpz'
    · exact h0
  obtain ⟨u, hu⟩ := S.assoc
  have hzR : (z : R) = (ζ - 1) ^ ((p - 1) * k) * (↑(u ^ k) * (z' : R)) := by
    rw [hz']
    push_cast
    rw [← hu, pow_mul]
    ring
  refine S.no_solution ((p - 1) * k) (x : R) (y : R) (↑(u ^ k) * (z' : R)) (-1)
    (Nat.mul_pos (by have := S.three_le; omega) hk) (hxy.intCast)
    (fun hd => hpz' (S.int_dvd z' ((Units.dvd_mul_left).mp hd))) ?_
  rw [← hzR]
  have hR := congrArg (Int.cast : ℤ → R) h
  push_cast at hR ⊢
  linear_combination hR

/-- **Case II for the exponent `p`**, from the hypotheses of `Setting`. -/
theorem Setting.caseII (S : Setting p ζ) : CaseII p := by
  intro x y z h hxy hyz hzx hdvd
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp S.prime
  rcases hp.dvd_or_dvd hdvd with hd | hd
  · rcases hp.dvd_or_dvd hd with hd | hd
    · have := S.caseII_aux (x := y) (y := z) (z := x) (by linear_combination h) hyz hd
      simp [this]
    · have := S.caseII_aux (x := z) (y := x) (z := y) (by linear_combination h) hzx hd
      simp [this]
  · have := S.caseII_aux h hxy hd
    simp [this]

end Abstract

section Cyclotomic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

/-- The numbers built from a primitive `p`-th root of unity satisfy the hypotheses of the
descent, as soon as the lemma on units holds for them. Unique factorisation is asked for
separately, by `Setting.no_solution`. -/
theorem setting_of_cyclotomic (hodd : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (kummer : ∀ u : (𝓞 K)ˣ, (∃ n : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - n) → ∃ v : (𝓞 K)ˣ, u = v ^ p) :
    Setting p hζ.toInteger where
  prime := hp.out
  ne_two := hodd
  root := hζ.toInteger_isPrimitiveRoot
  lam_prime := hζ.zeta_sub_one_prime'
  assoc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ
  int_mod x := by
    obtain ⟨f, hf⟩ := hζ.integralPowerBasis.exists_eq_aeval' x
    rw [hζ.integralPowerBasis_gen] at hf
    refine ⟨f.eval 1, ?_⟩
    have := Polynomial.sub_dvd_eval_sub hζ.toInteger 1 (f.map (algebraMap ℤ (𝓞 K)))
    rwa [Polynomial.eval_map_algebraMap, ← hf, Polynomial.eval_map,
      Polynomial.eval₂_at_one, eq_intCast] at this
  int_dvd n := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ).mp
  kummer := kummer

/-- **Case II for a prime exponent `p`**, given unique factorisation and the lemma on units for
the numbers built from a `p`-th root of unity. -/
theorem caseII_of_cyclotomic (hodd : p ≠ 2) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] [IsPrincipalIdealRing (𝓞 K)]
    (kummer : ∀ u : (𝓞 K)ˣ, (∃ n : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - n) → ∃ v : (𝓞 K)ˣ, u = v ^ p) :
    CaseII p :=
  (setting_of_cyclotomic hodd (IsCyclotomicExtension.zeta_spec p ℚ K) kummer).caseII

end Cyclotomic

end Fermat.Kummer

#print axioms Fermat.Kummer.Setting.no_solution
#print axioms Fermat.Kummer.caseII_of_cyclotomic
