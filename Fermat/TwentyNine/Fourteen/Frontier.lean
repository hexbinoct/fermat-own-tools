import Fermat.TwentyThree.Eleven.Frontier
import Fermat.TwentyNine.Fourteen.Main

/-!
# The frontier for proofs built from whole numbers, with 29 included

`Fermat/TwentyThree/Eleven/Frontier.lean` holds every exponent from 3 to 28 and states the gap
from 29 on. Exponent 29 now has a proof built from whole numbers as well
(`Fermat/TwentyNine/Fourteen/Main.lean`: the descent on fourteen integers with an explicit
multiplication; unique factorisation from Hermite's inequality and a table of 68,077 primes
whose norms the kernel certifies from residues, without multiplying fourteen-component
numbers; the lemma on units by saturation, as at 23), so every exponent from 3 to 30 is done
and the gap starts at 31.

The names end in `_whole` because `Fermat/ThirtyOne/Frontier.lean` has statements of the same
kind for the proofs through Mathlib's number fields.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17, 19, 23 or 29,
by proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole'''' {n : ℕ}
    (h : (((((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) ∨ 23 ∣ n) ∨
      29 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole''' h
  · exact FermatLastTheoremFor.mono h TwentyNine.Fourteen.fermatLastTheoremTwentyNine_fourteen

/-- **Fermat's Last Theorem for every exponent from 3 to 30**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_thirty_whole {n : ℕ} (h3 : 3 ≤ n) (h30 : n ≤ 30) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole''''
  interval_cases n <;> omega

/-- Case II for a prime from 29 on, given Case II for the primes from 31 on. -/
theorem caseII_of_twentyNine_le_whole {p : ℕ} (hp : p.Prime) (h29 : 29 ≤ p)
    (h : 31 ≤ p → CaseII p) : CaseII p := by
  by_cases h31 : 31 ≤ p
  · exact h h31
  · rw [not_le] at h31
    interval_cases p <;>
      first
      | exact TwentyNine.Fourteen.caseII_twentyNine_fourteen
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `31 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_31_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 31 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_29_1000000_whole
    (fun p hp h29 hlt => caseII_of_twentyNine_le_whole hp h29 fun h31 => h1 p hp h31 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_thirty_whole
#print axioms Fermat.fermatLastTheorem_of_gap_31_1000000_whole
