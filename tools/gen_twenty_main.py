"""Generate `Fermat/FortyOne/Twenty/Main.lean`: the descent on the real numbers at 41
(twenty components). The work is done by `tools/gen_eleven_main.py`, whose text is written
for 23; this script supplies the prime and the names.

    python3 tools/gen_twenty_main.py

Change the generators, not their output.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_eleven_main import generate

REPL = [("Fermat.TwentyThree.Eleven", "Fermat.FortyOne.Twenty"),
        ("Fermat/TwentyThree/Eleven", "Fermat/FortyOne/Twenty"),
        ("gen_eleven_main.py", "gen_twenty_main.py"),
        ("twentyThree_eleven", "fortyOne_twenty"), ("TwentyThree_eleven", "FortyOne_twenty"),
        ("eleven-tuples", "twenty-tuples"), ("eleven integers", "twenty integers"),
        ("the eleven numbers", "the twenty numbers"), ("eleven conjugations", "twenty conjugations"),
        ("eleven components", "twenty components"), ("The eleven factors", "The twenty factors"),
        ("After eleven", "After twenty"),
        ("R11", "R20"), ("a 23rd power is the 23rd power", "a 41st power is the 41st power"),
        ("23rd", "41st"), ("Exponent 23", "Exponent 41"), ("exponent 23", "exponent 41"),
        ("prime above 23", "prime above 41"), ("of norm 23", "of norm 41"),
        ("μ¹¹ = 23·unit", "μ²⁰ = 41·unit"), ("μ¹¹ = 23·κ", "μ²⁰ = 41·κ"), ("x²³ + y²³", "x⁴¹ + y⁴¹"),
        ("only if 23 does", "only if 41 does"), ("`p = 23`", "`p = 41`"),
        ("regular prime 23", "regular prime 41"), ("Case I for 23", "Case I for 41"),
        ("is the prime 23", "is the prime 41"),
        ("mu_pow_eleven", "mu_pow_twenty"), ("μ_pow_eleven", "μ_pow_twenty"),
        ("conj11", "conj20"), ("prod_univ_eleven", "prod_univ_twenty"), ("h23", "h41"),
        ("Hermite's inequality and a table of 318 prime powers; no division with remainder",
         "a table of 266,941 numbers of prescribed norm, and between its reach\n  and Hermite's bound a weighted count of short numbers"),
        ("Unlike at 13, 17 and 19 it does", "As from 23 on it does")]

if __name__ == "__main__":
    generate(dict(P=41, dirs=("FortyOne", "Twenty"), repl=REPL, expmacro=True))
