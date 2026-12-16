"""Generate the table of small primes for the twenty-one-component numbers (the real numbers
at 43): `Fermat/FortyThree/TwentyOne/Prime*.lean`. The work is done by
`tools/gen_fourteen_primes.py`; read its docstring.

    python3 tools/gen_twentyone_primes.py [--gens FILE]

The bound is the one from the weighted count of short numbers, 348,111,258
(experiments/path_ac_blichfeldt.py 43; journal, entry 46). Hermite's bound at 43 is
3,714,918,624,545,411.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_fourteen_primes import generate

M43 = 348111258

if __name__ == "__main__":
    generate(dict(P=43, dirs=("FortyThree", "TwentyOne"), word="twenty-one",
                  script="gen_twentyone_primes.py", M=M43))
