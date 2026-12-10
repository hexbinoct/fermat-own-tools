import Fermat.Seventeen.Eight.Frontier
import Fermat.Nineteen.Nine.Main

/-!
# The frontier for proofs built from whole numbers, with 19 included

`Fermat/Seventeen/Eight/Frontier.lean` holds every exponent from 3 to 18 and states the gap
from 19 on. Exponent 19 now has a proof built from whole numbers as well
(`Fermat/Nineteen/Nine/Main.lean`: the descent on nine integers with an explicit
multiplication, unique factorisation from Hermite's inequality, the units from a kernel
search with a certificate for each of 298,418 numbers), so every exponent from 3 to 22 is done
and the gap starts at 23.

The names end in `_whole` because `Fermat/Nineteen/Frontier.lean` has the same two statements
for the proofs through Mathlib's number fields.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17 or 19, by
proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole'' {n : ℕ}
    (h : (((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole' h
  · exact FermatLastTheoremFor.mono h Nineteen.Nine.fermatLastTheoremNineteen_nine

/-- **Fermat's Last Theorem for every exponent from 3 to 22**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_twentyTwo_whole {n : ℕ} (h3 : 3 ≤ n) (h22 : n ≤ 22) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole''
  interval_cases n <;> omega

/-- Case II for a prime from 19 on, given Case II for the primes from 23 on. -/
theorem caseII_of_nineteen_le_whole {p : ℕ} (hp : p.Prime) (h19 : 19 ≤ p)
    (h : 23 ≤ p → CaseII p) : CaseII p := by
  by_cases h23 : 23 ≤ p
  · exact h h23
  · rw [not_le] at h23
    interval_cases p <;>
      first
      | exact Nineteen.Nine.caseII_nineteen_nine
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `23 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_23_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 23 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_19_1000000
    (fun p hp h19 hlt => caseII_of_nineteen_le_whole hp h19 fun h23 => h1 p hp h23 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_twentyTwo_whole
#print axioms Fermat.fermatLastTheorem_of_gap_23_1000000_whole
