import Fermat.CaseI.Below100000

/-!
# The remaining gap

Everything proved in this project, combined into one statement about what is still missing.
-/

namespace Fermat

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from: Case II for primes
`13 ≤ p < 100000`, and the full statement for primes `p ≥ 100000`. -/
theorem fermatLastTheorem_of_gap_13_100000
    (h1 : ∀ p : ℕ, p.Prime → 13 ≤ p → p < 100000 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 100000 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem := by
  refine fermatLastTheorem_of_gap_100000 (fun p hp h11 hlt => ?_) h2
  by_cases h13 : 13 ≤ p
  · exact h1 p hp h13 hlt
  · have hp' : p = 11 := by
      rw [not_le] at h13
      interval_cases p
      · rfl
      · exact absurd hp (by decide)
    subst hp'
    exact caseII_eleven

end Fermat

#print axioms Fermat.fermatLastTheorem_of_gap_13_100000
