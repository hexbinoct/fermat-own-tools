import Fermat.ThirtySeven.Eighteen.Frontier
import Fermat.FortyOne.Twenty.Main

/-!
# The frontier for proofs built from whole numbers, with 41 included

`Fermat/ThirtySeven/Eighteen/Frontier.lean` holds every exponent from 3 to 40 and states the
gap from 41 on. Exponent 41 has a proof built from whole numbers as well
(`Fermat/FortyOne/Twenty/Main.lean`: the descent on twenty integers with an explicit
multiplication; 41 is a regular prime, so the descent is that of 31), so every exponent from
3 to 42 is done and the gap starts at 43.

What 41 needed that 31 did not is in `Fermat/Lattice/Blichfeldt.lean`: Hermite's bound for the
twenty-component numbers is 151,470,012,057,424, the count of short numbers of entry 45 would
still ask for a table up to 9.1·10⁹, and a weighted count brings that down to 92,226,135.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17, 19, 23, 29,
31, 37 or 41, by proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole''''''' {n : ℕ}
    (h : ((((((((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) ∨ 23 ∣ n) ∨
      29 ∣ n) ∨ 31 ∣ n) ∨ 37 ∣ n) ∨ 41 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole'''''' h
  · exact FermatLastTheoremFor.mono h FortyOne.Twenty.fermatLastTheoremFortyOne_twenty

/-- **Fermat's Last Theorem for every exponent from 3 to 42**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_fortyTwo_whole {n : ℕ} (h3 : 3 ≤ n) (h42 : n ≤ 42) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole'''''''
  interval_cases n <;> omega

/-- Case II for a prime from 41 on, given Case II for the primes from 43 on. -/
theorem caseII_of_fortyOne_le_whole {p : ℕ} (hp : p.Prime) (h41 : 41 ≤ p)
    (h : 43 ≤ p → CaseII p) : CaseII p := by
  by_cases h43 : 43 ≤ p
  · exact h h43
  · rw [not_le] at h43
    interval_cases p <;>
      first
      | exact FortyOne.Twenty.caseII_fortyOne_twenty
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `43 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_43_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 43 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_41_1000000_whole
    (fun p hp h41 hlt => caseII_of_fortyOne_le_whole hp h41 fun h43 => h1 p hp h43 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_fortyTwo_whole
#print axioms Fermat.fermatLastTheorem_of_gap_43_1000000_whole
