import Fermat.Kummer.CaseII
import Fermat.Eleven.PID
import Fermat.Eleven.Units

/-!
# Exponent 11

The three parts, put together for the numbers with ten whole-number components built from an
11th root of unity:

* unique factorisation (`Fermat.Eleven.pid`);
* the lemma on units (`Fermat.Eleven.Units.kummer_lemma`);
* the descent (`Fermat.Kummer.caseII_of_cyclotomic`), which gives Case II.

Case I for 11 was already known here, by Sophie Germain's method with the auxiliary prime 23.

This is not a proof with Fermat's tools. The descent itself is elementary once the number
system is granted, but unique factorisation is proved through Minkowski's bound and the unit
lemma through Dirichlet's unit theorem, both from Mathlib and both 19th-century results.
In outline the whole argument is Kummer's (1847–1850).
-/

open NumberField

namespace Fermat.Eleven

/-- **Case II for the exponent 11.** -/
theorem caseII_eleven : CaseII 11 := by
  have : IsCyclotomicExtension {11} ℚ (CyclotomicField 11 ℚ) := by
    convert CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := 11) (K := ℚ)
    exact Subsingleton.elim _ _
  have := pid (CyclotomicField 11 ℚ)
  exact Kummer.caseII_of_cyclotomic (p := 11) (by norm_num) (CyclotomicField 11 ℚ)
    (fun u h => Units.kummer_lemma u (by simpa using h))

/-- **Fermat's Last Theorem for the exponent 11.** -/
theorem fermatLastTheoremEleven : FermatLastTheoremFor 11 :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII_eleven

end Fermat.Eleven

#print axioms Fermat.Eleven.fermatLastTheoremEleven
