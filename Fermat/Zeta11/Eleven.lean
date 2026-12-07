import Fermat.Kummer.CaseII
import Fermat.Zeta11.Euclid
import Fermat.Zeta11.Units

/-!
# Exponent 11 with numbers built from whole numbers only

The descent of `Fermat/Kummer/Descent.lean` asks for a number system with a short list of
properties (`Fermat.Kummer.Setting`). `Fermat/Eleven/` supplied Mathlib's ring of integers of
a cyclotomic field, with unique factorisation from Minkowski's bound and the lemma on units
from Dirichlet's unit theorem. Here the same list is checked for `Z11`, the numbers
`a₀ + a₁ζ + … + a₉ζ⁹` built in `Fermat/Zeta11/` as ten integers with an explicit product:

* unique factorisation: from division with remainder (`Z11.div_rem`, `Euclid.lean`);
* the lemma on units: from the explicit list of all units (`Z11.kummer`, `Units.lean`).

Result: `caseII_eleven'` and `fermatLastTheoremEleven'`, a second proof of exponent 11 in
which no real number, no number field and no theorem about them appears. The outline is still
Kummer's (1847–1850); the tools are a 19th-century kind of number handled with whole-number
arithmetic. It is not a proof Fermat could have had: see `JOURNAL.md`.
-/

namespace Fermat.Zeta11

open Z11

/-- The ten-component numbers satisfy what the descent needs. -/
theorem setting : Fermat.Kummer.Setting 11 ζ where
  prime := by norm_num
  ne_two := by norm_num
  root := by
    refine IsPrimitiveRoot.mk_of_lt ζ (by norm_num) ζ_pow_eleven (fun l hl0 hl => ?_)
    interval_cases l <;> decide +kernel
  lam_prime := by
    have h := prime_lam.neg
    rwa [lam_eq, neg_sub] at h
  assoc := by
    have e : (ζ - 1) ^ (11 - 1) = lam ^ 10 := by rw [lam_eq]; ring
    rw [e]
    exact associated_of_dvd_dvd ⟨_, by exact_mod_cast eleven_eq⟩ ⟨_, by exact_mod_cast lam_pow_ten⟩
  int_mod x := ⟨ev x, by
    have h := lam_dvd_sub_ev x
    rwa [lam_eq, ← neg_sub ζ 1, neg_dvd] at h⟩
  int_dvd n h := by
    have h' : lam ∣ (n : Z11) := by rwa [lam_eq, ← neg_sub ζ 1, neg_dvd]
    exact_mod_cast lam_dvd_intCast.mp h'
  kummer u h := Z11.kummer u (by exact_mod_cast h)

/-- **Case II for the exponent 11**, with ten-component numbers built from whole numbers. -/
theorem caseII_eleven' : CaseII 11 := setting.caseII

/-- **Fermat's Last Theorem for the exponent 11**, second proof. -/
theorem fermatLastTheoremEleven' : FermatLastTheoremFor 11 :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII_eleven'

end Fermat.Zeta11

#print axioms Fermat.Zeta11.fermatLastTheoremEleven'
