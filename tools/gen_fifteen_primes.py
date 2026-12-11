"""Generate the table of small primes for the fifteen-component numbers (the real numbers at
31): `Fermat/ThirtyOne/Fifteen/Prime*.lean`. The work is done by
`tools/gen_fourteen_primes.py`; read its docstring.

    python3 tools/gen_fifteen_primes.py [--gens FILE]

The search for the numbers of prescribed norm (experiments/path_z_balanced.gp, PARI/GP) takes
about a quarter of an hour at 31.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_fourteen_primes import generate

if __name__ == "__main__":
    generate(dict(P=31, dirs=("ThirtyOne", "Fifteen"), word="fifteen", script="gen_fifteen_primes.py"))
