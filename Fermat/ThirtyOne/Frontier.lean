import Fermat.Nineteen.Frontier
import Fermat.TwentyThree.RealMain
import Fermat.TwentyNine.RealMain
import Fermat.ThirtyOne.RealMain

/-!
# The frontier with exponents 23, 29 and 31 included

`Fermat/Nineteen/Frontier.lean` holds exponents 3 to 22 and says that the route used for 13, 17
and 19 ends there, because from 23 on the numbers built from a `p`-th root of unity do not have
unique factorisation. This file adds 23, 29 and 31 by a descent that does not need it: the
descent of `Fermat/Kummer/RealDescent.lean` stays inside the real numbers built from
`ζ + 1/ζ`, and those have unique factorisation for 23, 29 and 31
(`Fermat/TwentyThree/RealPID.lean` and its two neighbours, generated). With them every exponent
from 3 to 36 is done. The first open exponent is 37.

None of this is with Fermat's tools, and nothing here is rebuilt from whole numbers: real
numbers and number fields are under these three proofs, as under 13, 17 and 19.

37 is where this route ends, for a different reason than before. 37 is the first irregular
prime: the lemma on units fails there (the certificate of `tools/gen_unit_cert.py` does not
exist; classical: 37 divides the numerator of the Bernoulli number `B₃₂`). The descent needs
that lemma.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by one of 3, 4, 5, 7, 11, 13, 17, 19,
23, 29, 31. -/
theorem fermatLastTheoremFor_of_dvd''' {n : ℕ}
    (h : (3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n) ∨
      23 ∣ n ∨ 29 ∣ n ∨ 31 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h | h | h
  · exact fermatLastTheoremFor_of_dvd'' h
  · exact FermatLastTheoremFor.mono h TwentyThree.fermatLastTheorem
  · exact FermatLastTheoremFor.mono h TwentyNine.fermatLastTheorem
  · exact FermatLastTheoremFor.mono h ThirtyOne.fermatLastTheorem

/-- **Fermat's Last Theorem for every exponent from 3 to 36.** -/
theorem fermatLastTheoremFor_le_thirtySix {n : ℕ} (h3 : 3 ≤ n) (h36 : n ≤ 36) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd'''
  interval_cases n <;> omega

/-- Case II for a prime from 23 on, given Case II for the primes from 37 on. -/
theorem caseII_of_twentyThree_le {p : ℕ} (hp : p.Prime) (h23 : 23 ≤ p)
    (h : 37 ≤ p → CaseII p) : CaseII p := by
  by_cases h37 : 37 ≤ p
  · exact h h37
  · rw [not_le] at h37
    interval_cases p <;>
      first
      | exact TwentyThree.caseII
      | exact TwentyNine.caseII
      | exact ThirtyOne.caseII
      | exact absurd hp (by decide)

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from: Case II for primes
`37 ≤ p < 1000000`, and the full statement for primes `p ≥ 1000000`. -/
theorem fermatLastTheorem_of_gap_37_1000000
    (h1 : ∀ p : ℕ, p.Prime → 37 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_23_1000000
    (fun p hp h23 hlt => caseII_of_twentyThree_le hp h23 fun h37 => h1 p hp h37 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_thirtySix
#print axioms Fermat.fermatLastTheorem_of_gap_37_1000000
