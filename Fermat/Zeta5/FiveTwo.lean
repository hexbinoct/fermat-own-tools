import Fermat.Other.FiveTwo
import Fermat.Zeta5.Descent

/-!
# `x⁵ + y⁵ = 2z⁵`, completely

`Fermat/Other/FiveTwo.lean` proved everything about this equation except one case, which it
stated as the proposition `FiveTwo.FirstCase` ("`x`, `y` without common factor, `5 ∤ z`, then
`x = y`"), and proved the full answer conditional on it. `Fermat/Zeta5/Descent.lean` proves that
case, through numbers with four whole-number components. This file puts the two together.

> **Theorem** (`five_add_five_eq_two_five_iff`). `x⁵ + y⁵ = 2z⁵` in integers exactly when
> `x = y = z`, or `x = −y` and `z = 0`.

Said with a picture: three fifth powers are never in arithmetic progression, except trivially.
Classical (Dénes 1952; Darmon and Merel 1997 for all exponents; recalled, not checked).

The two halves use different tools. The case `5 ∣ z` (in `Fermat/Other/FiveTwo.lean`) still
rests on the first exponent 5 proof of this project, which uses a quadratic-ring structure of
Mathlib as bookkeeping; the case `5 ∤ z` (`Z5.first_case`) refers to nothing but integers
(`tools/Audit.lean`).
-/

namespace Fermat.Zeta5

/-- **The case that `Fermat/Other/FiveTwo.lean` left open.** -/
theorem firstCase : Fermat.Other.FiveTwo.FirstCase :=
  fun x y z hxy h hz => Z5.first_case x y z hxy h hz

/-- **`x⁵ + y⁵ = 2z⁵` has only the obvious solutions**: `x = y`, or `z = 0`. -/
theorem eq_of_five_add_five_eq_two_five {x y z : ℤ} (h : x ^ 5 + y ^ 5 = 2 * z ^ 5) :
    x = y ∨ z = 0 :=
  Fermat.Other.eq_of_five_add_five_eq_two_five_of_firstCase firstCase h

/-- **All solutions of `x⁵ + y⁵ = 2z⁵`**: either `x = y = z`, or `x = −y` and `z = 0`. -/
theorem five_add_five_eq_two_five_iff {x y z : ℤ} :
    x ^ 5 + y ^ 5 = 2 * z ^ 5 ↔ (x = z ∧ y = z) ∨ (x = -y ∧ z = 0) :=
  Fermat.Other.five_add_five_eq_two_five_iff_of_firstCase firstCase

end Fermat.Zeta5
