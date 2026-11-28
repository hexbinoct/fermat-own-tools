import Fermat.Other.FiveTwoPlain
import Fermat.Zeta5.Descent

/-!
# `x⁵ + y⁵ = 2z⁵`, completely, with whole numbers only

`Fermat/Zeta5/FiveTwo.lean` states the full answer for `x⁵ + y⁵ = 2z⁵`. Its case `5 ∣ z` comes
from `Fermat/Other/FiveTwo.lean`, which uses a quadratic-ring structure of Mathlib as bookkeeping
and takes remainders in `ZMod`. Here the same theorem is assembled from
`Fermat/Other/FiveTwoPlain.lean` (the case `5 ∣ z`, with plain pairs of integers) and
`Fermat/Zeta5/Descent.lean` (the case `5 ∤ z`, `Z5.first_case`, with quadruples of integers built
in this project).

> **Theorem** (`Fermat.Other.Plain.five_add_five_eq_two_five_iff`). `x⁵ + y⁵ = 2z⁵` in integers
> exactly when `x = y = z`, or `x = −y` and `z = 0`.

Classical (Dénes 1952; Darmon and Merel 1997 for all exponents; recalled, not checked). The
statements are those of `Fermat/Zeta5/FiveTwo.lean`; what changes is what the checked proof terms
refer to. `tools/Audit.lean` reports nothing foreign and nothing in the reported tier: no
quadratic ring, no rationals, no `ZMod`, no ideals.
-/

namespace Fermat.Other.Plain

/-- **The case `5 ∤ z`**, from the numbers with four components. -/
theorem firstCase : FiveTwo.FirstCase :=
  fun x y z hxy h hz => Fermat.Zeta5.Z5.first_case x y z hxy h hz

/-- **`x⁵ + y⁵ = 2z⁵` has only the obvious solutions**: `x = y`, or `z = 0`. -/
theorem eq_of_five_add_five_eq_two_five {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 2 * z ^ 5) :
    x = y ∨ z = 0 :=
  eq_of_five_add_five_eq_two_five_of_firstCase firstCase h

/-- **All solutions of `x⁵ + y⁵ = 2z⁵`**: either `x = y = z`, or `x = −y` and `z = 0`. -/
theorem five_add_five_eq_two_five_iff {x y z : ℤ} :
    x ^ 5 + y ^ 5 = 2 * z ^ 5 ↔ (x = z ∧ y = z) ∨ (x = -y ∧ z = 0) :=
  five_add_five_eq_two_five_iff_of_firstCase firstCase

end Fermat.Other.Plain
