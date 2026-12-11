"""Generate `Fermat/ThirtyOne/Fifteen/Main.lean`: the descent on the real numbers at 31
(fifteen components). The work is done by `tools/gen_eleven_main.py`, whose text is written
for 23; this script supplies the prime and the names.

    python3 tools/gen_fifteen_main.py

Change the generators, not their output.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_eleven_main import generate

REPL = [("Fermat.TwentyThree.Eleven", "Fermat.ThirtyOne.Fifteen"),
        ("Fermat/TwentyThree/Eleven", "Fermat/ThirtyOne/Fifteen"),
        ("gen_eleven_main.py", "gen_fifteen_main.py"),
        ("twentyThree_eleven", "thirtyOne_fifteen"), ("TwentyThree_eleven", "ThirtyOne_fifteen"),
        ("eleven-tuples", "fifteen-tuples"), ("eleven integers", "fifteen integers"),
        ("the eleven numbers", "the fifteen numbers"), ("eleven conjugations", "fifteen conjugations"),
        ("eleven components", "fifteen components"), ("The eleven factors", "The fifteen factors"),
        ("After eleven", "After fifteen"),
        ("R11", "R15"), ("a 23rd power is the 23rd power", "a 31st power is the 31st power"),
        ("23rd", "31st"), ("Exponent 23", "Exponent 31"), ("exponent 23", "exponent 31"),
        ("prime above 23", "prime above 31"), ("of norm 23", "of norm 31"),
        ("μ¹¹ = 23·unit", "μ¹⁵ = 31·unit"), ("μ¹¹ = 23·κ", "μ¹⁵ = 31·κ"), ("x²³ + y²³", "x³¹ + y³¹"),
        ("only if 23 does", "only if 31 does"), ("`p = 23`", "`p = 31`"),
        ("regular prime 23", "regular prime 31"), ("Case I for 23", "Case I for 31"),
        ("is the prime 23", "is the prime 31"),
        ("mu_pow_eleven", "mu_pow_fifteen"), ("μ_pow_eleven", "μ_pow_fifteen"),
        ("conj11", "conj15"), ("prod_univ_eleven", "prod_univ_fifteen"), ("h23", "h31"),
        ("Hermite's inequality and a table of 318 prime powers; no division with remainder",
         "Hermite's inequality and a table of 565,658 numbers of prescribed norm"),
        ("Unlike at 13, 17 and 19 it does", "As at 23 and 29 it does")]

if __name__ == "__main__":
    generate(dict(P=31, dirs=("ThirtyOne", "Fifteen"), repl=REPL, expmacro=True))
