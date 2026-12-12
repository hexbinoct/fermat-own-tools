"""Generate the table of small primes for the eighteen-component numbers (the real numbers at
37): `Fermat/ThirtySeven/Eighteen/Prime*.lean`. The work is done by
`tools/gen_fourteen_primes.py`; read its docstring.

    python3 tools/gen_eighteen_primes.py [--gens FILE]

The bound is not Hermite's (389,112,747,916 at 37, out of reach of a table) but the one from
counting short numbers, 412,059,375 (experiments/path_ab_count.py 37; journal, entry 45).

The search for the numbers of prescribed norm (experiments/path_z_balanced.gp, PARI/GP) takes
about two hours at 37 for this bound.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_fourteen_primes import generate

M37 = 412059375

if __name__ == "__main__":
    generate(dict(P=37, dirs=("ThirtySeven", "Eighteen"), word="eighteen",
                  script="gen_eighteen_primes.py", M=M37))
