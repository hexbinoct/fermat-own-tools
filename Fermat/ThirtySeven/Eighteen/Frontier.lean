import Fermat.ThirtyOne.Fifteen.Frontier
import Fermat.ThirtySeven.Eighteen.Principal
import Fermat.ThirtySeven.Eighteen.Main

/-!
# Exponent 37, and the frontier for proofs built from whole numbers with 37 included

`Fermat/ThirtySeven/Eighteen/Main.lean` proves Fermat's Last Theorem for the exponent 37 under
one hypothesis: every ideal of the eighteen-component numbers is principal.
`Fermat/ThirtySeven/Eighteen/Principal.lean` proves that hypothesis. This file puts the two
together (`caseII_thirtySeven_eighteen`, `fermatLastTheoremThirtySeven_eighteen`) and moves
the frontier: `Fermat/ThirtyOne/Fifteen/Frontier.lean` holds every exponent from 3 to 36 and
states the gap from 37 on; with 37 every exponent from 3 to 40 is done and the gap starts
at 41.

37 is the first irregular prime. The two things the proof needed beyond the route of 23, 29
and 31:

* the descent without the lemma on units (`Fermat/Kummer/RealDescentPair.lean`), with an
  auxiliary prime, 149, to pick two of the eighteen relations of a descent step
  (`Fermat/Kummer/AuxPrime.lean`, `Pair.lean`);
* a bound for unique factorisation that a table can follow: Hermite's bound is 3.9·10¹¹
  here; counting short numbers (`Fermat/Lattice/Pigeonhole.lean`) brings what has to be
  looked up down to 412,059,375.

The names end in `_whole` as in the earlier frontier files. No proof of the exponent 37
through Mathlib's number fields exists in this project.

"Built from whole numbers" means: the number systems are tuples of integers with an explicit
rule of multiplication, defined in this project, and nothing about real numbers or number
fields is used. It does not mean Fermat's tools.
-/

namespace Fermat

namespace ThirtySeven.Eighteen

/-- **Case II for the exponent 37**, by the descent on eighteen-tuples of whole numbers. -/
theorem caseII_thirtySeven_eighteen : CaseII 37 :=
  caseII_thirtySeven_of_principal inferInstance

/-- **Fermat's Last Theorem for the exponent 37**, from numbers built from whole numbers:
Case I by Sophie Germain's method, Case II by the descent on eighteen-tuples. -/
theorem fermatLastTheoremThirtySeven_eighteen : FermatLastTheoremFor 37 :=
  fermatLastTheoremThirtySeven_of_principal inferInstance

end ThirtySeven.Eighteen

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7, 11, 13, 17, 19, 23, 29,
31 or 37, by proofs built from whole numbers. -/
theorem fermatLastTheoremFor_of_dvd_whole'''''' {n : ℕ}
    (h : (((((((3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨ 13 ∣ n) ∨ 17 ∣ n) ∨ 19 ∣ n) ∨ 23 ∣ n) ∨
      29 ∣ n) ∨ 31 ∣ n) ∨ 37 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h
  · exact fermatLastTheoremFor_of_dvd_whole''''' h
  · exact FermatLastTheoremFor.mono h ThirtySeven.Eighteen.fermatLastTheoremThirtySeven_eighteen

/-- **Fermat's Last Theorem for every exponent from 3 to 40**, by proofs built from whole
numbers. -/
theorem fermatLastTheoremFor_le_forty_whole {n : ℕ} (h3 : 3 ≤ n) (h40 : n ≤ 40) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd_whole''''''
  interval_cases n <;> omega

/-- Case II for a prime from 37 on, given Case II for the primes from 41 on. -/
theorem caseII_of_thirtySeven_le_whole {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p)
    (h : 41 ≤ p → CaseII p) : CaseII p := by
  by_cases h41 : 41 ≤ p
  · exact h h41
  · rw [not_le] at h41
    interval_cases p <;>
      first
      | exact ThirtySeven.Eighteen.caseII_thirtySeven_eighteen
      | exact absurd hp (by decide)

/-- **The gap for proofs built from whole numbers, stated exactly.** Fermat's Last Theorem
follows from: Case II for primes `41 ≤ p < 1000000`, and the full statement for primes
`p ≥ 1000000`. Everything else used is proved in this project on tuples of integers. -/
theorem fermatLastTheorem_of_gap_41_1000000_whole
    (h1 : ∀ p : ℕ, p.Prime → 41 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_37_1000000_whole
    (fun p hp h37 hlt => caseII_of_thirtySeven_le_whole hp h37 fun h41 => h1 p hp h41 hlt) h2

end Fermat

#print axioms Fermat.ThirtySeven.Eighteen.fermatLastTheoremThirtySeven_eighteen
#print axioms Fermat.fermatLastTheoremFor_le_forty_whole
#print axioms Fermat.fermatLastTheorem_of_gap_41_1000000_whole
