import Fermat.Thirteen.Six.Euclid
import Fermat.Thirteen.Six.Setting

/-!
# Exponent 13, by the descent on sextuples of whole numbers

> **Theorem** (`caseII_thirteen_six`, `fermatLastTheoremThirteen_six`). Case II of Fermat's
> Last Theorem holds for the exponent 13, and so does the theorem itself.

The number system is the one of `Fermat/Thirteen/Six/Basic.lean`: sextuples of integers with an
explicit rule of multiplication (the real numbers built from a 13th root of unity). It is
built from whole numbers only: in this file and in the files on sextuples that it rests on
there are no real numbers, no number fields and no polynomials. The descent is the general
one of `Fermat/Kummer/RealDescent.lean` (`RealSetting.caseII`); this file proves what it asks
of a number system, as `Fermat/Seven/Triple/Main.lean` does for triples at 7 (the proofs are
in `Fermat/Thirteen/Six/Setting.lean`; this file adds unique factorisation by division):

* unique factorisation: division with remainder, `Fermat/Thirteen/Six/Euclid.lean`;
* the lemma on units: `Fermat/Thirteen/Six/Kummer.lean`;
* the prime above 13: `μ = 2 − t₁`, of norm 13, with `μ⁶ = 13·unit` (defined in `Kummer.lean`);
* the six numbers `cⱼ = 2 − tⱼ`, each `μ` times a unit, and so is each difference, and the
  factorisation `x¹³ + y¹³ = (x + y)·∏ⱼ ((x + y)² − cⱼ·xy)`, which is
  `(x + y)(A⁶ − 13A⁵B + 65A⁴B² − 156A³B³ + 182A²B⁴ − 91AB⁵ + 13B⁶)`, `A = (x + y)²`, `B = xy`;
* every number is a whole number modulo `μ`, and `μ` divides a whole number only if 13 does;
* the size `|Nm|` and the one inequality between sizes, from the six conjugations and the
  trace form (`conj6`, through `Fermat/Kummer/Conjugations.lean`).

Case I for 13 comes from Sophie Germain's method.

All of this is classical: it is Kummer's proof for the regular prime 13 run in the real
subfield of the 13th roots of unity. What was worked out for this project is the route that
stays inside whole numbers. The explicit units and quotients below were computed with
`experiments/path_w_log.py` and are checked here by the kernel.
-/

namespace Fermat.Thirteen.Six

open Fermat.Kummer

/-- **Case II for the exponent 13**, by the descent on sextuples of whole numbers, with unique
factorisation from division with remainder. -/
theorem caseII_thirteen_six : CaseII 13 := caseII_of_principal

/-- **Fermat's Last Theorem for the exponent 13**, from numbers built from whole numbers:
Case I by Sophie Germain's method, Case II by the descent on sextuples. -/
theorem fermatLastTheoremThirteen_six : FermatLastTheoremFor 13 :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII_thirteen_six

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.caseII_thirteen_six
#print axioms Fermat.Thirteen.Six.fermatLastTheoremThirteen_six
