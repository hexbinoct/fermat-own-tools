import Fermat
import Fermat.Nineteen.Main
import Fermat.Nineteen.Frontier
import Fermat.TwentyNine.RealMain
import Fermat.ThirtyOne.RealMain
import Fermat.ThirtyOne.Frontier

/-!
# The whole project, with the three large sets of certificates

`Fermat.lean` is the default build target. It leaves out three directories whose compiled
certificates are large and slow to check:

* `Fermat/Nineteen/` (the full system at 19: 558 primes, 1.4 GB compiled; exponent 19 has a
  second, light proof in `Fermat/Nineteen/RealMain.lean`, which is in the default target),
* `Fermat/TwentyNine/` (208 primes, 1.2 GB, about five minutes),
* `Fermat/ThirtyOne/` (543 primes, 3.5 GB, about a quarter of an hour),

and the two files that depend on them: `Fermat/Nineteen/Frontier.lean` (every exponent up to
22) and `Fermat/ThirtyOne/Frontier.lean` (every exponent up to 36, and the remaining gap
from 37).

    lake build Fermat FermatHeavy

checks everything. Run it before any change to these directories or to the files under
`Fermat/Kummer/` they rest on is pushed.
-/
