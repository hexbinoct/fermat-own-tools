import Fermat.Nineteen.Nine.Frontier
import Fermat.TwentyThree.Eleven.Main

/-!
# The frontier for proofs built from whole numbers, with 23 included

`Fermat/Nineteen/Nine/Frontier.lean` holds every exponent from 3 to 22 and states the gap
from 23 on. Exponent 23 now has a proof built from whole numbers as well
(`Fermat/TwentyThree/Eleven/Main.lean`: the descent on eleven integers with an explicit
multiplication, unique factorisation from Hermite's inequality and a table of 318 prime
powers, the lemma on units without a list of all units, `Fermat/Kummer/Saturation.lean`), so
every exponent from 3 to 28 is done and the gap starts at 29.

The names end in `_whole` because `Fermat/ThirtyOne/Frontier.lean` has statements of the same
kind for the proofs through Mathlib's number fields.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17, 19 or 23, by
proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole''' {n : ℕ}
    (h : ((((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) ∨ 23 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole'' h
  · exact FermatLastTheoremFor.mono h TwentyThree.Eleven.fermatLastTheoremTwentyThree_eleven

/-- **Fermat's Last Theorem for every exponent from 3 to 28**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_twentyEight_whole {n : ℕ} (h3 : 3 ≤ n) (h28 : n ≤ 28) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole'''
  interval_cases n <;> omega

/-- Case II for a prime from 23 on, given Case II for the primes from 29 on. -/
theorem caseII_of_twentyThree_le_whole {p : ℕ} (hp : p.Prime) (h23 : 23 ≤ p)
    (h : 29 ≤ p → CaseII p) : CaseII p := by
  by_cases h29 : 29 ≤ p
  · exact h h29
  · rw [not_le] at h29
    interval_cases p <;>
      first
      | exact TwentyThree.Eleven.caseII_twentyThree_eleven
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `29 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_29_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 29 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_23_1000000_whole
    (fun p hp h23 hlt => caseII_of_twentyThree_le_whole hp h23 fun h29 => h1 p hp h29 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_twentyEight_whole
#print axioms Fermat.fermatLastTheorem_of_gap_29_1000000_whole
