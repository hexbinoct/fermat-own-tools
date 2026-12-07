import Fermat.Zeta11.Real
import Fermat.Zeta11.RootsOfUnity
import Fermat.Zeta11.Kummer

/-!
# All units of the ten-component numbers, and the lemma on units

Putting three files together:

* every unit is a power of `ζ` times a real unit (`RootsOfUnity.lean`);
* every real unit is `± η₂^a η₃^b η₄^c η₅^d` (`RealUnits.lean`, carried over by `Real.lean`);
* a unit of that form which is congruent to a whole number modulo 11 is an 11th power
  (`Kummer.lean`).

Hence `unit_form`: **every unit is `± ζ^k η₂^a η₃^b η₄^c η₅^d`**, and `kummer`: **a unit congruent
to a whole number modulo 11 is the 11th power of a unit.** The second statement is the lemma on
units that the descent for exponent 11 needs. In `Fermat/Eleven/Units.lean` it rested on
Dirichlet's unit theorem; here nothing is used beyond whole numbers and remainders modulo 11.
-/

namespace Fermat.Zeta11

namespace Z11

/-- **Every unit is `± ζ^k η₂^a η₃^b η₄^c η₅^d`.** -/
theorem unit_form (u : Z11ˣ) :
    ∃ (s : Z11ˣ) (k a b c d : ℤ), (s = 1 ∨ s = -1) ∧
      u = s * zetaU ^ k * eta2 ^ a * eta3 ^ b * eta4 ^ c * eta5 ^ d := by
  obtain ⟨k, r, -, hr, hu⟩ := exists_real_of_unit u
  obtain ⟨s, a, b, c, d, hs, hr'⟩ := real_unit_form r hr
  refine ⟨s, (k : ℤ), a, b, c, d, hs, ?_⟩
  rw [hu, hr', zpow_natCast]
  generalize zetaU ^ k = z
  generalize eta2 ^ a = p
  generalize eta3 ^ b = q
  generalize eta4 ^ c = w
  generalize eta5 ^ d = t
  rw [mul_assoc s, mul_assoc s, mul_assoc s, mul_assoc s, mul_assoc s, mul_assoc s, mul_assoc s,
    mul_left_comm]
  simp only [mul_assoc]

/-- **The lemma on units**: a unit congruent to a whole number modulo 11 is an 11th power. -/
theorem kummer (u : Z11ˣ) (h : ∃ n : ℤ, (11 : Z11) ∣ (u : Z11) - n) : ∃ v : Z11ˣ, u = v ^ 11 := by
  obtain ⟨s, k, a, b, c, d, hs, hu⟩ := unit_form u
  exact kummer_of_form s hs k a b c d u hu h

end Z11

end Fermat.Zeta11

#print axioms Fermat.Zeta11.Z11.unit_form
#print axioms Fermat.Zeta11.Z11.kummer
