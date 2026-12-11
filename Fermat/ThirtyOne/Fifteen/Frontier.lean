import Fermat.TwentyNine.Fourteen.Frontier
import Fermat.ThirtyOne.Fifteen.Main

/-!
# The frontier for proofs built from whole numbers, with 31 included

`Fermat/TwentyNine/Fourteen/Frontier.lean` holds every exponent from 3 to 30 and states the gap
from 31 on. Exponent 31 now has a proof built from whole numbers as well
(`Fermat/ThirtyOne/Fifteen/Main.lean`: the descent on fifteen integers with an explicit
multiplication, by the route of 29), so every exponent from 3 to 36 is done and the gap
starts at 37. That is as far as the proofs through Mathlib's number fields reach
(`Fermat/ThirtyOne/Frontier.lean`): 37 is the first prime at which the lemma on units fails.

The names end in `_whole` because `Fermat/ThirtyOne/Frontier.lean` has the same two
statements for the proofs through Mathlib's number fields.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17, 19, 23, 29 or
31, by proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole''''' {n : ℕ}
    (h : ((((((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) ∨ 23 ∣ n) ∨
      29 ∣ n) ∨ 31 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole'''' h
  · exact FermatLastTheoremFor.mono h ThirtyOne.Fifteen.fermatLastTheoremThirtyOne_fifteen

/-- **Fermat's Last Theorem for every exponent from 3 to 36**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_thirtySix_whole {n : ℕ} (h3 : 3 ≤ n) (h36 : n ≤ 36) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole'''''
  interval_cases n <;> omega

/-- Case II for a prime from 31 on, given Case II for the primes from 37 on. -/
theorem caseII_of_thirtyOne_le_whole {p : ℕ} (hp : p.Prime) (h31 : 31 ≤ p)
    (h : 37 ≤ p → CaseII p) : CaseII p := by
  by_cases h37 : 37 ≤ p
  · exact h h37
  · rw [not_le] at h37
    interval_cases p <;>
      first
      | exact ThirtyOne.Fifteen.caseII_thirtyOne_fifteen
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `37 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_37_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 37 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_31_1000000_whole
    (fun p hp h31 hlt => caseII_of_thirtyOne_le_whole hp h31 fun h37 => h1 p hp h37 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_thirtySix_whole
#print axioms Fermat.fermatLastTheorem_of_gap_37_1000000_whole
