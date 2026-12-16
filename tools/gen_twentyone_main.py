"""Generate `Fermat/FortyThree/TwentyOne/Main.lean`: the descent on the real numbers at 43
(twenty-one components). The work is done by `tools/gen_eleven_main.py`, whose text is written
for 23; this script supplies the prime and the names.

    python3 tools/gen_twentyone_main.py

Change the generators, not their output.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_eleven_main import generate

REPL = [("Fermat.TwentyThree.Eleven", "Fermat.FortyThree.TwentyOne"),
        ("Fermat/TwentyThree/Eleven", "Fermat/FortyThree/TwentyOne"),
        ("gen_eleven_main.py", "gen_twentyone_main.py"),
        ("twentyThree_eleven", "fortyThree_twentyOne"), ("TwentyThree_eleven", "FortyThree_twentyOne"),
        ("eleven-tuples", "twenty-one-tuples"), ("eleven integers", "twenty-one integers"),
        ("the eleven numbers", "the twenty-one numbers"), ("eleven conjugations", "twenty-one conjugations"),
        ("eleven components", "twenty-one components"), ("The eleven factors", "The twenty-one factors"),
        ("After eleven", "After twenty-one"),
        ("R11", "R21"), ("a 23rd power is the 23rd power", "a 43rd power is the 43rd power"),
        ("23rd", "43rd"), ("Exponent 23", "Exponent 43"), ("exponent 23", "exponent 43"),
        ("prime above 23", "prime above 43"), ("of norm 23", "of norm 43"),
        ("μ¹¹ = 23·unit", "μ²¹ = 43·unit"), ("μ¹¹ = 23·κ", "μ²¹ = 43·κ"), ("x²³ + y²³", "x⁴³ + y⁴³"),
        ("only if 23 does", "only if 43 does"), ("`p = 23`", "`p = 43`"),
        ("regular prime 23", "regular prime 43"), ("Case I for 23", "Case I for 43"),
        ("is the prime 23", "is the prime 43"),
        ("mu_pow_eleven", "mu_pow_twentyOne"), ("μ_pow_eleven", "μ_pow_twentyOne"),
        ("conj11", "conj21"), ("prod_univ_eleven", "prod_univ_twentyOne"), ("h23", "h43"),
        ("Hermite's inequality and a table of 318 prime powers; no division with remainder",
         "a table of 891,144 numbers of prescribed norm, and between its reach\n  and Hermite's bound a weighted count of short numbers"),
        ("Unlike at 13, 17 and 19 it does", "As from 23 on it does")]

if __name__ == "__main__":
    generate(dict(P=43, dirs=("FortyThree", "TwentyOne"), repl=REPL, expmacro=True))
