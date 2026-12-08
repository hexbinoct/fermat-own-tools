import Fermat.Gap
import Fermat.Thirteen.Six.Main

/-!
# The frontier for proofs built from whole numbers, with 13 included

`Fermat/Gap.lean` states what is still missing when only proofs built from whole numbers are
used: Case II from 13 on. Exponent 13 now has such a proof
(`Fermat/Thirteen/Six/Main.lean`: the descent on sextuples of integers), so the gap starts
at 17.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools: tuples with three, six or ten components are
not his.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11 or 13, by proofs
built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole {n : ℕ}
    (h : (3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) : FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd' h
  · exact FermatLastTheoremFor.mono h Thirteen.Six.fermatLastTheoremThirteen_six

/-- **Fermat's Last Theorem for every exponent from 3 to 16**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_sixteen {n : ℕ} (h3 : 3 ≤ n) (h16 : n ≤ 16) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole
  interval_cases n <;> omega

/-- Case II for a prime from 13 on, given Case II for the primes from 17 on. -/
theorem caseII_of_thirteen_le_whole {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p)
    (h : 17 ≤ p → CaseII p) : CaseII p := by
  by_cases h17 : 17 ≤ p
  · exact h h17
  · rw [not_le] at h17
    interval_cases p <;>
      first
      | exact Thirteen.Six.caseII_thirteen_six
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `17 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_17_1000000
    (h1 : ∀ p : ℕ, p.Prime → 17 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_13_1000000
    (fun p hp h13 hlt => caseII_of_thirteen_le_whole hp h13 fun h17 => h1 p hp h17 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_sixteen
#print axioms Fermat.fermatLastTheorem_of_gap_17_1000000
