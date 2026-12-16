"""Generate the table of small primes for the twenty-component numbers (the real numbers at
41): `Fermat/FortyOne/Twenty/Prime*.lean`. The work is done by
`tools/gen_fourteen_primes.py`; read its docstring.

    python3 tools/gen_twenty_primes.py [--gens FILE]

The bound is the one from the weighted count of short numbers, 92,226,135
(experiments/path_ac_blichfeldt.py 41; journal, entry 46). Hermite's bound at 41 is
151,470,012,057,424.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_fourteen_primes import generate

M41 = 92226135

if __name__ == "__main__":
    generate(dict(P=41, dirs=("FortyOne", "Twenty"), word="twenty",
                  script="gen_twenty_primes.py", M=M41))
