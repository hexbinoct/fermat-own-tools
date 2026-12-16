import Fermat.FortyOne.Twenty.Frontier
import Fermat.FortyThree.TwentyOne.Main

/-!
# The frontier for proofs built from whole numbers, with 43 included

`Fermat/FortyOne/Twenty/Frontier.lean` holds every exponent from 3 to 42 and states the gap
from 43 on. Exponent 43 has a proof built from whole numbers as well
(`Fermat/FortyThree/TwentyOne/Main.lean`: the descent on twenty-one integers with an explicit
multiplication; 43 is a regular prime), so every exponent from 3 to 46 is done and the gap
starts at 47.

As at 41, unique factorisation comes from a table (up to 348,111,258) and, between its reach
and Hermite's bound 3,714,918,624,545,411, the weighted count of short numbers of
`Fermat/Lattice/Blichfeldt.lean`.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17, 19, 23, 29,
31, 37, 41 or 43, by proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole'''''''' {n : ℕ}
    (h : (((((((((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) ∨ 23 ∣ n) ∨
      29 ∣ n) ∨ 31 ∣ n) ∨ 37 ∣ n) ∨ 41 ∣ n) ∨ 43 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole''''''' h
  · exact FermatLastTheoremFor.mono h FortyThree.TwentyOne.fermatLastTheoremFortyThree_twentyOne

/-- **Fermat's Last Theorem for every exponent from 3 to 46**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_fortySix_whole {n : ℕ} (h3 : 3 ≤ n) (h46 : n ≤ 46) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole''''''''
  interval_cases n <;> omega

/-- Case II for a prime from 43 on, given Case II for the primes from 47 on. -/
theorem caseII_of_fortyThree_le_whole {p : ℕ} (hp : p.Prime) (h43 : 43 ≤ p)
    (h : 47 ≤ p → CaseII p) : CaseII p := by
  by_cases h47 : 47 ≤ p
  · exact h h47
  · rw [not_le] at h47
    interval_cases p <;>
      first
      | exact FortyThree.TwentyOne.caseII_fortyThree_twentyOne
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `47 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_47_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 47 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_43_1000000_whole
    (fun p hp h43 hlt => caseII_of_fortyThree_le_whole hp h43 fun h47 => h1 p hp h47 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_fortySix_whole
#print axioms Fermat.fermatLastTheorem_of_gap_47_1000000_whole
