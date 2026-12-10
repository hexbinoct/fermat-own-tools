import Fermat.Thirteen.Six.Principal
import Fermat.Thirteen.Six.Setting

/-!
# Exponent 13 on sextuples, without the division certificate

`Fermat/Thirteen/Six/Main.lean` proves Case II for 13 by the descent on sextuples of whole
numbers, with unique factorisation taken from division with remainder
(`Fermat/Thirteen/Six/Euclid.lean`: a certificate of 70,823 cell inequalities, 129 MB
compiled). This file proves the same statement with unique factorisation taken from
Hermite's inequality instead (`Fermat/Thirteen/Six/Principal.lean`: bound 24, no prime other
than 13 to look at, no certificate). Everything else is shared
(`Fermat/Thirteen/Six/Setting.lean`).

Both are built from whole numbers only. The audit (`tools/Audit.lean`) finds nothing foreign
under either; under this one it reports the bookkeeping of ideals and their indices
(some 2,500 constants about ideals and modules, against some 400 under the other).
-/

namespace Fermat.Thirteen.Six

open Fermat.Kummer

/-- **Case II for the exponent 13**, by the descent on sextuples of whole numbers, with unique
factorisation from Hermite's inequality: no certificate. -/
theorem caseII_thirteen_six_hermite : CaseII 13 := caseII_of_principal

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.caseII_thirteen_six_hermite
