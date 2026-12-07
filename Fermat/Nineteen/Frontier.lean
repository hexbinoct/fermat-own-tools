import Fermat.Gap
import Fermat.Thirteen.Main
import Fermat.Seventeen.Main
import Fermat.Nineteen.Main

/-!
# The frontier with exponents 13, 17 and 19 included

`Fermat/Eleven/Frontier.lean` holds exponents 3 to 12. This file adds 13, 17 and 19, each by
Kummer's route on Mathlib's ring of integers of the cyclotomic field: unique factorisation
from Minkowski's bound and explicit generators, the lemma on units from Dirichlet's unit
theorem and a matrix of cumulants (`Fermat/Thirteen/`, `Fermat/Seventeen/`, `Fermat/Nineteen/`,
all generated). With them every exponent from 3 to 22 is done. The first open exponent is 23.

None of this is with Fermat's tools, and unlike exponent 11 (`Fermat/Zeta11/`) nothing here is
rebuilt from whole numbers: real numbers and number fields are under these three proofs.

19 is where this route ends. For a prime `p ≥ 23` the numbers built from a `p`-th root of unity
do not have unique factorisation (classical: Uchida, and Masley and Montgomery, 1976; not
proved here).
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17 or 19. -/
theorem fermatLastTheoremFor_of_dvd'' {n : ℕ}
    (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h | h | h | h | h | h | h
  · exact fermatLastTheoremFor_of_dvd' (Or.inl h)
  · exact fermatLastTheoremFor_of_dvd' (Or.inr (Or.inl h))
  · exact fermatLastTheoremFor_of_dvd' (Or.inr (Or.inr (Or.inl h)))
  · exact fermatLastTheoremFor_of_dvd' (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact fermatLastTheoremFor_of_dvd' (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact FermatLastTheoremFor.mono h Thirteen.fermatLastTheorem
  · exact FermatLastTheoremFor.mono h Seventeen.fermatLastTheorem
  · exact FermatLastTheoremFor.mono h Nineteen.fermatLastTheorem

/-- **Fermat's Last Theorem for every exponent from 3 to 22.** -/
theorem fermatLastTheoremFor_le_twentyTwo {n : ℕ} (h3 : 3 ≤ n) (h22 : n ≤ 22) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd''
  interval_cases n <;> omega

/-- Case II for a prime from 13 on, given Case II for the primes from 23 on. -/
theorem caseII_of_thirteen_le {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p)
    (h : 23 ≤ p → CaseII p) : CaseII p := by
  by_cases h23 : 23 ≤ p
  · exact h h23
  · rw [not_le] at h23
    interval_cases p
    · exact Thirteen.caseII
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact Seventeen.caseII
    · exact absurd hp (by decide)
    · exact Nineteen.caseII
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from: Case II for primes
`23 ≤ p < 1000000`, and the full statement for primes `p ≥ 1000000`. -/
theorem fermatLastTheorem_of_gap_23_1000000
    (h1 : ∀ p : ℕ, p.Prime → 23 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_13_1000000
    (fun p hp h13 hlt => caseII_of_thirteen_le hp h13 fun h23 => h1 p hp h23 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_twentyTwo
#print axioms Fermat.fermatLastTheorem_of_gap_23_1000000
