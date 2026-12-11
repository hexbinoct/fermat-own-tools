"""Generate `Fermat/TwentyNine/Fourteen/Main.lean`: the descent on the real numbers at 29
(fourteen components). The work is done by `tools/gen_eleven_main.py`, whose text is written
for 23; this script supplies the prime and the names.

    python3 tools/gen_fourteen_main.py

Change the generators, not their output.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_eleven_main import generate

REPL = [("Fermat.TwentyThree.Eleven", "Fermat.TwentyNine.Fourteen"),
        ("Fermat/TwentyThree/Eleven", "Fermat/TwentyNine/Fourteen"),
        ("gen_eleven_main.py", "gen_fourteen_main.py"),
        ("twentyThree_eleven", "twentyNine_fourteen"), ("TwentyThree_eleven", "TwentyNine_fourteen"),
        ("eleven-tuples", "fourteen-tuples"), ("eleven integers", "fourteen integers"),
        ("the eleven numbers", "the fourteen numbers"), ("eleven conjugations", "fourteen conjugations"),
        ("eleven components", "fourteen components"), ("The eleven factors", "The fourteen factors"),
        ("After eleven", "After fourteen"),
        ("R11", "R14"), ("a 23rd power is the 23rd power", "a 29th power is the 29th power"),
        ("23rd", "29th"), ("Exponent 23", "Exponent 29"), ("exponent 23", "exponent 29"),
        ("prime above 23", "prime above 29"), ("of norm 23", "of norm 29"),
        ("μ¹¹ = 23·unit", "μ¹⁴ = 29·unit"), ("μ¹¹ = 23·κ", "μ¹⁴ = 29·κ"), ("x²³ + y²³", "x²⁹ + y²⁹"),
        ("only if 23 does", "only if 29 does"), ("`p = 23`", "`p = 29`"),
        ("regular prime 23", "regular prime 29"), ("Case I for 23", "Case I for 29"),
        ("is the prime 23", "is the prime 29"),
        ("mu_pow_eleven", "mu_pow_fourteen"), ("μ_pow_eleven", "μ_pow_fourteen"),
        ("conj11", "conj14"), ("prod_univ_eleven", "prod_univ_fourteen"), ("h23", "h29"),
        ("Hermite's inequality and a table of 318 prime powers; no division with remainder",
         "Hermite's inequality and a table of 68,119 numbers of prescribed norm"),
        ("Unlike at 13, 17 and 19 it does", "As at 23 it does")]

if __name__ == "__main__":
    generate(dict(P=29, dirs=("TwentyNine", "Fourteen"), repl=REPL, expmacro=True))
