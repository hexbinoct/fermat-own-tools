import Fermat.CaseIMillion.Below1000000
import Fermat.Eleven.Frontier

/-!
# The remaining gap

Everything proved in this project, combined into one statement about what is still missing.
Exponent 11 enters here, so these statements are not inside the whole numbers; the versions
that are (starting from 11) are `fermatLastTheorem_of_gap_100000` and
`fermatLastTheorem_of_gap_1000000`.
-/

namespace Fermat

/-- Fermat's Last Theorem follows from: Case II for primes `13 ≤ p < 100000`, and the full
statement for primes `p ≥ 100000`. -/
theorem fermatLastTheorem_of_gap_13_100000
    (h1 : ∀ p : ℕ, p.Prime → 13 ≤ p → p < 100000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 100000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_100000
    (fun p hp h11 hlt => caseII_of_eleven_le hp h11 fun h13 => h1 p hp h13 hlt) h2

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from: Case II for primes
`13 ≤ p < 1000000`, and the full statement for primes `p ≥ 1000000`. -/
theorem fermatLastTheorem_of_gap_13_1000000
    (h1 : ∀ p : ℕ, p.Prime → 13 ≤ p → p < 1000000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 1000000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_1000000
    (fun p hp h11 hlt => caseII_of_eleven_le hp h11 fun h13 => h1 p hp h13 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheorem_of_gap_13_100000
#print axioms Fermat.fermatLastTheorem_of_gap_13_1000000
