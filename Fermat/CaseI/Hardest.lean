import Fermat.CaseI.Pocklington
import Mathlib.Tactic.NormNum.Prime

/-!
# The two hardest exponents, by name

The generated files prove Case I block by block and give no theorem for a single exponent.
Two exponents are worth having by name: the ones that need the largest multiplier `k` in
`q = 2kp + 1`.

* Below 100,000 it is 88,807, with `k = 113` and `q = 20,070,383`.
* Below 1,000,000 it is 437,077, with `k = 158` and `q = 138,116,333`.

Both are checked here by the same certificate as in the blocks: a primitive root modulo `q`.
-/

namespace Fermat.CaseI

/-- 20,070,383 is an auxiliary prime for the exponent 88,807. -/
theorem aux_88807 : AuxPrime 88807 20070383 :=
  auxPrime_of_auxCheck (p := 88807) (k := 113) (a := 5) (by norm_num) (by decide +kernel)

/-- 138,116,333 is an auxiliary prime for the exponent 437,077. -/
theorem aux_437077 : AuxPrime 437077 138116333 :=
  auxPrime_of_auxCheck (p := 437077) (k := 158) (a := 2) (by norm_num) (by decide +kernel)

end Fermat.CaseI
