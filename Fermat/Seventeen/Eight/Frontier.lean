import Fermat.Thirteen.Six.Frontier
import Fermat.Seventeen.Eight.Main

/-!
# The frontier for proofs built from whole numbers, with 17 included

`Fermat/Thirteen/Six/Frontier.lean` holds every exponent from 3 to 16 and states the gap from
17 on. Exponent 17 now has a proof built from whole numbers as well
(`Fermat/Seventeen/Eight/Main.lean`: the descent on octuples of integers, with unique
factorisation from Hermite's inequality), so every exponent from 3 to 18 is done and the gap
starts at 19.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools: tuples with three, six, eight or ten
components are not his.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13 or 17, by proofs
built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole' {n : ℕ}
    (h : ((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole h
  · exact FermatLastTheoremFor.mono h Seventeen.Eight.fermatLastTheoremSeventeen_eight

/-- **Fermat's Last Theorem for every exponent from 3 to 18**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_eighteen {n : ℕ} (h3 : 3 ≤ n) (h18 : n ≤ 18) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole'
  interval_cases n <;> omega

/-- Case II for a prime from 17 on, given Case II for the primes from 19 on. -/
theorem caseII_of_seventeen_le_whole {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p)
    (h : 19 ≤ p → CaseII p) : CaseII p := by
  by_cases h19 : 19 ≤ p
  · exact h h19
  · rw [not_le] at h19
    interval_cases p <;>
      first
      | exact Seventeen.Eight.caseII_seventeen_eight
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `19 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_19_1000000
    (h1 : ∀ p : ℕ, p.Prime → 19 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_17_1000000
    (fun p hp h17 hlt => caseII_of_seventeen_le_whole hp h17 fun h19 => h1 p hp h19 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_eighteen
#print axioms Fermat.fermatLastTheorem_of_gap_19_1000000
