#!/usr/bin/env python3
"""Writes Fermat/FortyOne/Twenty/Units.lean and Fermat/FortyThree/TwentyOne/Units.lean: what
the descent at 41 and at 43 needs about the units of the numbers with twenty and with
twenty-one components, without a list of all units.

    python3 tools/gen_real_units.py 41 [output file]
    python3 tools/gen_real_units.py 43 [output file]

tools/gen_eighteen_units.py (eighteen components, exponent 37) made general, with the same
structure and names; the arrangement of two auxiliary primes for the characters (43) is that
of tools/gen_fourteen_units.py (fourteen components, exponent 29). What depends on the
exponent:

* 41: nineteen units `η₂, …, η₂₀`; the degree is even; nineteen characters modulo 83 (cofactor
  2), indexed by `Fin 19`. `T_shift_sum` is proved as in the model, by one `ring`, with four
  times the default limit of heartbeats.
* 43: twenty units `η₂, …, η₂₁`; the degree is odd; nineteen characters modulo 173 (cofactor 4)
  and one modulo 431 (cofactor 10), indexed by `Fin 19 ⊕ Unit` (the twenty-one homomorphisms
  modulo 173 have a table of rank 19 only). `T_shift_sum` is proved in two steps (`T_shift_key`
  and its conjugates): the proof by one `ring` is found, but the kernel refuses it ("deep
  recursion": the 9261 products of each side are a sum nested 9261 deep). `phi_mul` needs
  twice the default limit of heartbeats.

For both, `sq_le_T` keeps the sum of the squares of differences as one number (written out, as
in the model, the proof passes the default limit of heartbeats).

As in the file for 37 the declarations `tauSeq…`, `phi…`, `phiHom`, `rs`, `φ`, `φ_apply` are
public and the instances `Fact (Nat.Prime q)` for the auxiliary primes are global and named:
the file `Principal.lean` of the same directory imports `Units.lean` and uses them.

Both are regular primes; the fourth fact (the logarithm lemma on `C`) and the lemma on units
are in `Kummer.lean` (tools/gen_real_kummer.py).

The constants are computed here with the class `Real` of experiments/path_x_real.py, exactly
(whole numbers), and compared with what experiments/path_y_saturation.py 41 (43) prints, copied
below: the units `η_k` and their inverses, the reducing unit `s`, its conjugates as words in
the `η_k`, the numbers `D(d)`, the characters with the table `A` of exponents and its inverse
`B` modulo the exponent, and the combination that proves that a character respects products.
The generated file checks all of them again inside Lean.
"""
import os
import random
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real
from path_y_saturation import solve_mod

if len(sys.argv) < 2 or sys.argv[1] not in ("41", "43"):
    sys.exit("usage: gen_real_units.py 41|43 [output file]")
P = int(sys.argv[1])
N = (P - 1) // 2
NG = N - 1                           # the number of units eta_2 .. eta_N

# what depends on the exponent in names and words
CFG = {
    41: dict(dir=("FortyOne", "Twenty"), n_id="twenty", n_word="twenty", g_id="nineteen",
             g_word="nineteen", p_id="fortyOne", p_cases="forty-one", ord="41st",
             exp=[1, 6, 5, 11, 16, 14, 2, 12, 10, 19, 9, 13, 4, 17, 20, 3, 18, 15, 8, 7], g=6,
             # `maxHeartbeats` for `T_shift_sum` (the proof of the model: one `ring`; 495996
             # heartbeats used), `maxRecDepth` for the words `S0`, …
             split=False, hb_shift=800000, hb_key=0, hb_phi=0, maxrec=60000),
    43: dict(dir=("FortyThree", "TwentyOne"), n_id="twentyOne", n_word="twenty-one",
             g_id="twenty", g_word="twenty", p_id="fortyThree", p_cases="forty-three",
             ord="43rd",
             exp=[1, 3, 9, 16, 5, 15, 2, 6, 18, 11, 10, 13, 4, 12, 7, 21, 20, 17, 8, 19, 14],
             g=3,
             # `T_shift_sum` in two steps (in one, the kernel refuses the proof of `ring`: "deep
             # recursion"); heartbeats used: `T_shift_key` 202091, `T_shift_sum` 1168653,
             # `phi_mul` 249685
             split=True, hb_shift=2000000, hb_key=400000, hb_phi=400000, maxrec=60000),
}[P]
DIR = CFG["dir"]
RN = f"R{N}"                         # the name of the ring
NS = f"Fermat.{DIR[0]}.{DIR[1]}"     # the namespace
NID, NW, GID, GW, PID = CFG["n_id"], CFG["n_word"], CFG["g_id"], CFG["g_word"], CFG["p_id"]
ORD = CFG["ord"]
SPLIT, HB_SHIFT, HB_KEY, HB_PHI, MAXREC = (CFG[k] for k in ("split", "hb_shift", "hb_key",
                                                           "hb_phi", "maxrec"))
EVEN = N % 2 == 0

R = Real(P)
E = R.EXP
assert R.g == CFG["g"] and E == CFG["exp"]
I = range(N)
KS = list(range(2, N + 1))          # the units eta_2 .. eta_N

# --- what experiments/path_y_saturation.py prints (copied; everything is recomputed below) ---
# WORDS: the reducing unit `s` and its conjugates `sh^j s` as (sign, exponents of eta_2 ..);
# S0, TS0: `s` and `T(s)`; D: the numbers `T(s sh^d s) - T(s)`;
# CHARS: (auxiliary prime, element of order P, images of t_1), in the order of the rows of A;
# A: the table of exponents of the characters on eta_2 ..; B: its inverse modulo P.
DATA = {}
DATA[41] = dict(
    WORDS=[(1, (2, 3, -3, -2, 0, 2, 0, -6, 0, 2, 3, 1, -3, 1, 5, -1, -2, -4, 2)),
           (-1, (-3, 2, 1, 0, 0, 0, 1, -4, 3, -2, 2, -6, 5, -2, 2, -3, 3, 0, -1)),
           (1, (5, -1, -6, 0, 2, 1, -2, 0, 2, 0, -3, -4, 2, 3, -2, 1, 2, 3, -3)),
           (-1, (2, -3, -4, 2, 0, -2, 3, 3, -3, 0, 5, 0, -2, 2, 0, -6, -1, 2, 1)),
           (1, (-2, 1, 0, 0, 1, 3, 2, 2, 5, 2, 2, 3, 0, -1, 0, -4, -3, -3, -6)),
           (1, (0, -6, 3, 1, -2, 2, -1, -3, 2, 0, -2, 2, 0, -3, 2, 0, 1, 5, -4)),
           (1, (0, -4, 2, -2, 3, -1, -3, 5, -2, 1, 0, -3, 2, 1, 0, 3, -6, 2, 0)),
           (-1, (2, 0, -3, 3, 2, -3, 1, 2, 0, -2, 0, 5, 0, -6, 1, 2, -4, -2, 3)),
           (-1, (0, 3, 5, 2, -1, 1, -6, -2, 0, 3, 2, 2, 1, -4, -2, -3, 0, 0, 2)),
           (1, (1, 2, 2, -1, -3, -6, -4, 0, 2, 2, 0, -2, -2, 0, 3, 5, 3, 0, -3)),
           (1, (-2, -3, -2, -3, 1, -4, 0, 0, 0, -1, 1, 0, 3, 3, 2, 2, 2, 2, 5)),
           (-1, (3, 5, 0, 1, -6, 0, 3, 2, 1, -3, -2, 0, 2, 2, -1, -2, -3, 0, 2)),
           (1, (2, 2, 0, -6, -4, 3, 2, 0, -2, 1, 3, 2, -1, -3, -3, 0, 5, 1, -2)),
           (1, (-1, -2, 2, -4, 0, 2, -3, 1, 3, -6, 2, 0, -3, 5, 1, 0, 2, -2, 0)),
           (1, (-3, 0, 0, 0, 3, -3, 5, -2, 2, -4, -1, 1, 1, 2, -6, 2, -2, 3, 0)),
           (1, (1, 0, 1, 3, 2, 5, 2, 3, -1, 0, -3, -2, -6, -2, -4, 0, 0, 2, 2)),
           (-1, (-6, 2, -2, 2, -3, 2, -2, 2, -3, 3, 1, 3, -4, 0, 0, 1, 0, -1, 0)),
           (1, (-4, 0, 3, -3, 5, -2, 0, -1, 1, 2, -6, 2, 0, 0, 3, -2, 2, -3, 1)),
           (-1, (0, 1, 2, 5, 2, 0, 0, -3, -6, -3, -4, -1, 3, 2, 2, 3, 0, 1, -2)),
           (-1, (3, -2, -1, 2, -2, 0, 2, 1, -4, 5, 0, -3, 2, 0, -3, 2, 1, -6, 3))],
    S0=(-913023959780, -795553352932, -24019458403, -651970349771, -495657922271, -1017240879501,
        -417271707783, -726232731967, -93839046767, -958420534202, -1029285951338, -53516180299,
        -993433062102, -858307396064, -341185516608, -269182744579, -6040259240, -202951075646,
        -144042923993, -574506853641),
    TS0=111633634157512735427604265,
    D=[12462068275213394138938277233711654863128201037251324, -75923952659007734873055208,
       -83618997676314308525556750, -98454976272209777765385240, -96753278103230217623762529,
       -108010337840322033291747770, -70068096120406659050670679, -34897005625998397070079711,
       -72472296006961167647156011, -110978138470091754788883370, -110445700725823850870551863,
       -110978138470091754788883370, -72472296006961167647156011, -34897005625998397070079711,
       -70068096120406659050670679, -108010337840322033291747770, -96753278103230217623762529,
       -98454976272209777765385240, -83618997676314308525556750, -75923952659007734873055208],
    CHARS=[(83, 4, [25, 42, 29, 19, 31, 9, 28, 27, 66, 46, 5, 79, 61, 35, 67, 63, 14, 38, 23])],
    A=[[13, 30, 12, 39, 1, 33, 18, 17, 36, 25, 22, 37, 2, 21, 29, 24, 32, 11, 15],
       [40, 29, 5, 23, 9, 30, 16, 19, 2, 39, 11, 8, 24, 12, 4, 20, 26, 17, 28],
       [12, 28, 33, 32, 2, 26, 35, 13, 36, 29, 9, 24, 11, 23, 3, 6, 7, 40, 22],
       [6, 10, 17, 3, 12, 25, 5, 27, 29, 18, 21, 13, 9, 40, 20, 31, 24, 30, 1],
       [38, 23, 17, 31, 27, 3, 2, 14, 19, 4, 13, 26, 24, 35, 15, 32, 20, 39, 34],
       [21, 31, 23, 24, 38, 40, 32, 36, 10, 28, 35, 11, 12, 17, 1, 14, 20, 16, 29],
       [10, 23, 4, 9, 8, 26, 29, 19, 30, 6, 21, 25, 37, 40, 33, 20, 38, 3, 32],
       [11, 6, 40, 23, 15, 3, 14, 18, 36, 24, 25, 34, 7, 12, 21, 19, 38, 4, 35],
       [15, 26, 22, 36, 20, 35, 19, 24, 1, 7, 4, 25, 13, 5, 39, 8, 37, 16, 12],
       [20, 30, 5, 22, 16, 27, 18, 23, 37, 1, 35, 38, 29, 7, 17, 6, 34, 26, 3],
       [27, 34, 5, 18, 4, 14, 17, 40, 12, 29, 33, 31, 11, 16, 38, 7, 8, 28, 37],
       [2, 17, 11, 30, 14, 32, 21, 40, 8, 36, 34, 37, 31, 7, 15, 19, 3, 10, 20],
       [25, 17, 29, 28, 16, 21, 15, 5, 37, 19, 22, 2, 36, 40, 34, 33, 26, 4, 6],
       [35, 39, 19, 20, 11, 27, 23, 28, 22, 34, 10, 30, 15, 37, 9, 16, 40, 13, 31],
       [4, 32, 31, 12, 38, 11, 9, 1, 22, 20, 8, 15, 18, 35, 21, 37, 3, 33, 16],
       [29, 4, 3, 25, 14, 37, 10, 27, 24, 34, 8, 1, 23, 13, 7, 33, 12, 36, 30],
       [9, 12, 19, 6, 32, 29, 13, 1, 18, 8, 17, 5, 35, 34, 38, 30, 28, 15, 39],
       [7, 5, 4, 27, 30, 39, 24, 22, 38, 1, 34, 31, 10, 33, 9, 20, 21, 11, 26],
       [19, 18, 31, 26, 6, 25, 11, 22, 10, 1, 21, 30, 4, 2, 13, 28, 32, 7, 14]],
    B=[[33, 34, 4, 16, 9, 28, 15, 27, 26, 3, 38, 7, 27, 28, 21, 34, 16, 35, 0],
       [3, 7, 37, 31, 30, 29, 6, 10, 18, 24, 19, 38, 36, 3, 37, 19, 12, 31, 30],
       [1, 24, 36, 35, 11, 15, 36, 1, 2, 8, 8, 24, 29, 35, 5, 34, 23, 17, 12],
       [9, 24, 1, 18, 1, 36, 19, 15, 8, 8, 30, 12, 22, 2, 31, 7, 15, 31, 2],
       [4, 28, 26, 7, 21, 35, 0, 16, 28, 38, 27, 9, 34, 33, 16, 15, 3, 27, 34],
       [9, 8, 37, 21, 38, 34, 9, 20, 31, 21, 28, 26, 27, 20, 19, 14, 27, 34, 2],
       [23, 34, 14, 0, 7, 23, 34, 33, 16, 40, 11, 22, 4, 28, 7, 1, 35, 10, 35],
       [7, 40, 29, 8, 7, 1, 11, 23, 14, 30, 21, 0, 18, 14, 1, 17, 35, 6, 30],
       [15, 9, 27, 6, 40, 3, 34, 39, 22, 32, 34, 6, 22, 13, 21, 40, 10, 33, 33],
       [35, 11, 30, 14, 29, 0, 8, 18, 21, 1, 6, 7, 17, 23, 14, 1, 40, 30, 7],
       [24, 3, 31, 12, 34, 5, 29, 11, 23, 37, 30, 40, 12, 30, 23, 24, 37, 17, 22],
       [13, 12, 18, 6, 33, 19, 19, 23, 30, 1, 29, 1, 20, 11, 35, 26, 12, 13, 26],
       [40, 12, 25, 11, 12, 17, 11, 5, 25, 32, 34, 18, 10, 18, 19, 22, 0, 29, 28],
       [40, 34, 6, 10, 29, 29, 39, 13, 0, 28, 13, 40, 22, 7, 16, 17, 6, 20, 5],
       [11, 18, 0, 10, 17, 40, 5, 19, 28, 18, 12, 12, 25, 22, 29, 34, 11, 25, 32],
       [20, 29, 22, 28, 13, 16, 6, 0, 34, 17, 39, 13, 40, 29, 6, 40, 5, 10, 7],
       [33, 1, 35, 16, 23, 34, 7, 10, 40, 34, 23, 28, 35, 11, 14, 7, 4, 0, 22],
       [17, 20, 6, 24, 7, 13, 29, 7, 36, 6, 13, 5, 20, 23, 12, 27, 14, 35, 36],
       [35, 32, 29, 24, 17, 32, 39, 25, 18, 26, 18, 36, 6, 7, 19, 7, 19, 25, 12]],
)
DATA[43] = dict(
    WORDS=[(1, (-2, 0, 1, 1, 2, 1, 2, 3, 2, 4, 1, 0, 2, 0, -2, 0, -3, -3, -3, -4)),
           (1, (0, -2, 0, -2, -2, 1, 0, 0, 4, -3, 1, 2, -3, 1, 3, -3, 2, 2, -4, 1)),
           (-1, (1, 2, 2, 3, 0, 1, -3, -2, -3, 2, 0, 4, 2, -2, 0, -4, -2, 0, 1, 1)),
           (-1, (-2, -3, 4, 0, 1, 0, -4, 2, 2, -2, 2, -3, 0, 3, -2, 1, 0, -3, 1, 1)),
           (1, (3, 2, -3, -2, -2, 2, 1, -3, -2, 0, 4, 2, -3, 0, 2, 1, 1, -4, 1, 0)),
           (-1, (0, 0, 2, 2, 3, 4, 1, 2, 0, 1, -3, -2, -4, -2, -3, 1, -2, 1, 0, 2)),
           (1, (-2, -3, -2, -3, 0, -3, 1, 0, 1, -2, 2, 0, 1, 2, 2, 0, 3, 1, 2, 4)),
           (-1, (2, -4, 0, 2, -2, 2, 0, -3, -2, 3, -2, 1, 1, -3, 0, 2, 0, 1, 4, -3)),
           (-1, (-3, 1, 1, 0, 2, -2, 2, -4, 3, 0, 0, -2, 1, 2, -3, 4, -2, 0, -3, 2)),
           (-1, (2, 1, -2, -3, -3, 0, 4, 1, 0, -2, 1, 3, 0, 0, -4, -3, 2, 2, 2, -2)),
           (1, (0, 1, 3, -4, 2, 1, -3, 1, -2, 2, -2, 0, 2, -3, 1, 2, -3, 4, -2, 0)),
           (1, (-3, 0, 0, 1, 0, -2, 2, 1, 2, -3, 3, -2, 4, -4, 1, -2, 2, -3, 0, 1)),
           (-1, (-4, 2, -2, 1, -3, 3, -2, 0, -3, 2, 0, 2, -3, 1, 1, 0, 0, 2, 1, -2)),
           (-1, (1, 4, 2, 1, -4, 0, 0, 2, 2, 0, -2, -3, 2, 1, 0, 1, -3, -2, -2, 3)),
           (1, (1, -3, -3, 0, 1, -2, 1, 4, 0, -3, 2, 2, -2, 1, 2, -2, -4, 0, 3, 0)),
           (1, (1, 2, 2, 2, 1, 2, -2, -3, -3, -4, -3, 0, 0, 0, 4, 3, 1, 1, 0, -2)),
           (-1, (0, -2, 0, 4, 1, -3, 3, 2, -4, 1, 2, -3, 1, 2, -3, 0, 1, -2, -2, 2)),
           (-1, (2, 0, -3, -3, 0, 2, 0, -2, 1, 1, 0, -4, -2, 4, 2, -2, 1, 3, 2, -3)),
           (-1, (4, 1, -4, 2, 2, 0, -2, 0, 1, 1, -3, 1, 3, -3, -2, 2, 0, 0, -3, 2)),
           (1, (-3, -2, 1, -2, 4, -3, 2, 1, 1, 0, -4, 1, 0, 2, 0, -3, 2, -2, 2, 0)),
           (-1, (2, 3, 1, 0, -3, -4, -3, -2, 0, 2, 1, 1, -2, -2, 1, 2, 4, 2, 0, -3))],
    S0=(-38044221, -337550193, -2667030993, -6047852061, -911164390, -5647243037, -151366038,
        -1286368841, -6683224326, -3700388018, -3179548563, -4722688655, -592628494, -4218448569,
        -1710245016, -7130484723, -7054599263, -6395650061, -2173758730, -6904445710,
        -5202361274),
    TS0=5891344021753979341076,
    D=[34707934382656351807528849892697289791441392, -3434105063914345993268,
       -1820297665759113937511, -5562444906686880884957, -4311221988278178336222,
       -1547729915834089877379, -4223964312015719221510, -5372220673613882135888,
       -2795824133222452226511, -5128809795718020708926, -2232710141319425060934,
       -2232710141319425060934, -5128809795718020708926, -2795824133222452226511,
       -5372220673613882135888, -4223964312015719221510, -1547729915834089877379,
       -4311221988278178336222, -5562444906686880884957, -1820297665759113937511,
       -3434105063914345993268],
    CHARS=[(173, 16,
            [135, 58, 83, 75, 8, 140, 35, 87, 119, 62, 120, 49, 94, 12, 142, 128, 11, 146, 150]),
           (431, 162, [21])],
    A=[[34, 18, 7, 28, 26, 14, 26, 23, 31, 32, 33, 21, 19, 5, 25, 0, 19, 8, 5, 15],
       [16, 35, 35, 40, 42, 28, 34, 28, 14, 24, 17, 9, 14, 30, 41, 32, 23, 37, 27, 9],
       [8, 5, 15, 30, 1, 40, 33, 7, 3, 13, 39, 32, 25, 16, 10, 8, 14, 1, 25, 30],
       [19, 26, 18, 41, 1, 41, 25, 7, 11, 36, 21, 16, 14, 36, 8, 12, 12, 24, 19, 27],
       [3, 20, 20, 34, 36, 41, 33, 6, 29, 5, 15, 30, 40, 4, 41, 15, 22, 38, 34, 23],
       [7, 36, 25, 38, 31, 17, 2, 6, 17, 22, 36, 0, 8, 24, 5, 42, 32, 22, 40, 35],
       [5, 1, 34, 12, 29, 12, 7, 34, 11, 9, 20, 14, 19, 37, 29, 17, 4, 36, 18, 5],
       [42, 25, 6, 35, 2, 38, 32, 36, 0, 8, 5, 36, 17, 40, 17, 31, 22, 22, 7, 24],
       [39, 2, 34, 11, 9, 25, 39, 5, 27, 41, 35, 10, 38, 3, 25, 28, 8, 20, 3, 20],
       [17, 33, 30, 26, 12, 37, 38, 19, 31, 20, 35, 12, 1, 27, 2, 3, 38, 31, 17, 40],
       [26, 42, 11, 1, 16, 34, 2, 32, 19, 37, 29, 30, 30, 25, 18, 16, 11, 37, 39, 36],
       [18, 24, 38, 10, 29, 1, 41, 25, 33, 28, 15, 35, 17, 36, 15, 42, 10, 31, 29, 36],
       [22, 29, 2, 37, 5, 7, 41, 12, 22, 41, 4, 40, 10, 27, 36, 5, 30, 11, 13, 27],
       [29, 24, 2, 6, 15, 14, 24, 42, 13, 0, 31, 12, 32, 9, 4, 29, 7, 7, 39, 38],
       [16, 29, 38, 27, 2, 3, 18, 21, 10, 9, 21, 0, 23, 26, 14, 13, 28, 20, 38, 14],
       [7, 3, 33, 1, 6, 18, 18, 23, 8, 25, 23, 32, 41, 37, 9, 37, 39, 36, 26, 1],
       [23, 26, 19, 0, 25, 31, 14, 8, 34, 5, 32, 26, 5, 18, 19, 33, 28, 15, 7, 21],
       [38, 13, 0, 31, 39, 42, 29, 12, 7, 24, 24, 32, 7, 14, 2, 9, 29, 15, 6, 4],
       [20, 11, 23, 15, 40, 42, 40, 35, 11, 18, 13, 24, 18, 17, 10, 7, 26, 35, 6, 25],
       [39, 26, 42, 20, 5, 7, 29, 25, 39, 41, 27, 5, 4, 14, 13, 38, 33, 24, 9, 19]],
    B=[[37, 38, 12, 15, 15, 22, 7, 32, 33, 42, 4, 5, 38, 11, 20, 26, 28, 16, 11, 8],
       [29, 2, 4, 10, 39, 41, 41, 40, 5, 1, 3, 38, 20, 38, 15, 1, 31, 42, 7, 3],
       [7, 15, 9, 34, 13, 37, 12, 3, 20, 40, 16, 21, 3, 36, 7, 14, 32, 0, 38, 32],
       [19, 28, 10, 14, 30, 25, 16, 29, 18, 32, 1, 0, 5, 20, 2, 37, 4, 12, 1, 37],
       [26, 39, 16, 11, 31, 28, 20, 34, 15, 22, 40, 35, 15, 6, 23, 6, 42, 42, 15, 12],
       [42, 32, 11, 19, 6, 25, 41, 0, 23, 37, 4, 20, 5, 23, 19, 41, 17, 7, 14, 29],
       [22, 39, 9, 28, 8, 27, 34, 30, 30, 20, 14, 17, 1, 1, 26, 12, 31, 37, 30, 42],
       [26, 29, 14, 5, 20, 28, 14, 15, 29, 2, 31, 5, 36, 1, 39, 23, 14, 12, 10, 26],
       [42, 15, 29, 5, 38, 34, 40, 13, 30, 31, 34, 27, 31, 25, 2, 17, 36, 25, 2, 19],
       [19, 13, 16, 12, 32, 37, 7, 12, 34, 22, 30, 1, 21, 39, 36, 36, 21, 31, 27, 27],
       [29, 11, 21, 20, 35, 30, 41, 37, 3, 11, 41, 16, 7, 35, 11, 42, 28, 6, 14, 5],
       [41, 38, 42, 25, 36, 16, 20, 8, 22, 14, 2, 32, 24, 36, 19, 32, 27, 34, 27, 7],
       [41, 37, 22, 31, 37, 17, 8, 42, 25, 12, 38, 42, 27, 8, 36, 7, 35, 19, 35, 30],
       [0, 4, 28, 6, 31, 14, 16, 37, 0, 16, 28, 18, 9, 27, 11, 3, 2, 7, 2, 34],
       [27, 39, 2, 30, 40, 24, 28, 42, 26, 6, 9, 29, 29, 35, 32, 13, 25, 19, 0, 39],
       [37, 2, 36, 16, 5, 15, 22, 33, 23, 16, 37, 40, 36, 18, 19, 0, 1, 38, 37, 28],
       [37, 32, 11, 1, 18, 17, 30, 28, 11, 34, 19, 19, 11, 1, 38, 39, 6, 11, 12, 18],
       [26, 38, 15, 23, 24, 18, 42, 3, 15, 30, 29, 33, 34, 13, 35, 12, 7, 13, 40, 20],
       [10, 41, 26, 20, 42, 42, 11, 7, 21, 4, 11, 27, 10, 37, 24, 30, 14, 5, 15, 33],
       [42, 4, 27, 14, 28, 3, 9, 15, 4, 8, 32, 8, 23, 16, 40, 38, 11, 26, 28, 22]],
)
DAT = DATA[P]
WORDS, A, B = DAT["WORDS"], DAT["A"], DAT["B"]

# --- data ----------------------------------------------------------------------------------
ETA = {k: R.eta(k) for k in KS}
ETAI = {k: R.inverse(ETA[k]) for k in KS}
for k in KS:
    assert R.mul(ETA[k], ETAI[k]) == R.ONE


def word(sign, e):
    u = R.ONE
    for k, a in zip(KS, e):
        g = ETA[k] if a >= 0 else ETAI[k]
        for _ in range(abs(a)):
            u = R.mul(u, g)
    return R.scal(sign, u)


assert len(WORDS) == N and WORDS[0][0] == +1
S0 = word(*WORDS[0])
assert S0 == DAT["S0"] and R.T(S0) == DAT["TS0"]
SJ = [R.sh(S0, j) for j in I]
for j in I:
    assert word(*WORDS[j]) == SJ[j]
D = [R.T(R.mul(S0, SJ[d])) - R.T(S0) for d in I]
assert D == DAT["D"]
assert all(x < 0 for x in D[1:])
C0 = min(-x for x in D[1:])
BOUND = N * (D[0] + C0) // C0
assert C0 * (BOUND + 1) > N * (D[0] + C0)
SMALL = BOUND // N
assert N * (SMALL + 1) > BOUND
assert (C0, BOUND, SMALL) == {
    41: (34897005625998397070079711, 7142199195411257639333382675,
         357109959770562881966669133),
    43: (1547729915834089877379, 470926234983956217171014, 22425058808759819865286)}[P]

# the characters: (prime, element of order P, its inverse, cofactor, images of t_1)
FAMS = []
for q, z, rs in DAT["CHARS"]:
    assert q > 1 and all(q % d for d in range(2, q) if d * d <= q)       # q is prime
    dq, zi = (q - 1) // P, pow(z, -1, q)
    assert q - 1 == P * dq and dq % 2 == 0 and z * zi % q == 1 and z != 1 and pow(z, P, q) == 1
    FAMS.append(dict(q=q, z=z, zi=zi, d=dq, rs=rs,
                     all=[(pow(z, j, q) + pow(z, -j, q)) % q for j in range(1, N + 1)]))
TWO = len(FAMS) == 2                 # two auxiliary primes (43), arranged as at 29
F1 = FAMS[0]
Q, Z, ZI, DQ, RS = F1["q"], F1["z"], F1["zi"], F1["d"], F1["rs"]
NC1 = len(RS)
assert RS == F1["all"][:NC1]         # the characters j = 1, …, NC1 of the first prime
if TWO:
    F2 = FAMS[1]
    Q2, Z2, ZI2, DQ2 = F2["q"], F2["z"], F2["zi"], F2["d"]
    assert NC1 == NG - 1 and len(F2["rs"]) == 1
    RL = F2["rs"][0]
    assert RL == F2["all"][0] == (Z2 + ZI2) % Q2
else:
    assert len(FAMS) == 1 and NC1 == NG
assert {41: [(83, 4, 21, 2)], 43: [(173, 16, 119, 4), (431, 162, 290, 10)]}[P] == [
    (f["q"], f["z"], f["zi"], f["d"]) for f in FAMS]
# (prime, image of t_1, element of order P, cofactor), in the order of the rows of A
CHARS = [(f["q"], r, f["z"], f["d"]) for f in FAMS for r in f["rs"]]
assert len(CHARS) == NG


def tau_seq(r, m, q):
    t = [2 % q, r % q]
    while len(t) <= m:
        t.append((r * t[-1] - t[-2]) % q)
    return t


def exponents(q, r, z, dq):
    """The row of the table of a character: its exponents on eta_2 .. eta_N."""
    t = tau_seq(r, N + 1, q)
    assert t[N + 1] == t[N] and (1 + sum(t[1:N + 1])) % q == 0
    dl = {pow(z, i, q): i for i in range(P)}
    return [dl[pow(sum(ETA[k][i] * t[E[i]] for i in I) % q, dq, q)] for k in KS]


assert A == [exponents(*c) for c in CHARS]
# the rank modulo P of the table of all N characters of each prime
RANKS = [solve_mod([exponents(f["q"], r, f["z"], f["d"]) for r in f["all"]], P)[0]
         for f in FAMS]
# 41: one prime is enough, as at 23, 31 and 37; 43: the twenty-one characters modulo 173 have a
# table of rank 19 only, as at 29 the fourteen modulo 59 had rank 12 (the twenty-one modulo
# 431 alone have rank 20: one prime would do with another table; the arrangement here is the
# one that path_y_saturation.py prints)
assert RANKS == {41: [19], 43: [19, 20]}[P]
assert solve_mod(A, P) == (NG, B)
for i in range(NG):
    for k in range(NG):
        assert (sum(B[i][j] * A[j][k] for j in range(NG)) - (1 if i == k else 0)) % P == 0

# the combination of `phi_mul`: which relations, with which coefficients
IDX = {k: i for i, k in enumerate(E)}
m_terms = []                       # (name, statement, proof, coefficient)
f_coeff = {k: [] for k in range(N + 1, P)}
for a in range(1, N + 1):
    for b in range(a, N + 1):      # the relation tau_b * tau_a = tau_(a+b) + tau_(b-a)
        i, j = IDX[a], IDX[b]
        co = f'p{i} * q{i}' if a == b else f'(p{i} * q{j} + p{j} * q{i})'
        m_terms.append((f'm{a}_{b}', f'τ {b} * τ {a} = τ {a + b} + τ {b - a}',
                        f'hmul {a} {b - a}', co))
for i in I:
    for j in I:
        if E[i] + E[j] >= N + 1:
            f_coeff[E[i] + E[j]].append(f'p{i} * q{j}')

# check of the combination on random values (tau as free numbers is not possible, so the
# bookkeeping is checked: the product rule of `Real.mul` against the relations)
random.seed(P)
for _ in range(20):
    x = tuple(random.randint(-9, 9) for _ in I)
    y = tuple(random.randint(-9, 9) for _ in I)
    acc = {k: 0 for k in range(0, P)}
    for i in I:
        for j in I:
            acc[E[i] + E[j]] += x[i] * y[j]
            acc[abs(E[i] - E[j])] += x[i] * y[j]
    for k in range(N + 1, P):
        acc[P - k] += acc[k]
    sq = sum(x[i] * y[i] for i in I)
    assert acc[0] == sq
    z = R.mul(x, y)
    assert all(z[IDX[k]] == acc[k] - 2 * sq for k in range(1, N + 1))

# --- writing -------------------------------------------------------------------------------
NB = "\x00"


def cut(s, ops, top=False):
    """Cuts s after every ` op` (op one of the characters of ops, between spaces; with `top`
    only outside all brackets); with ops == " ", at the spaces outside all brackets."""
    out, depth, start, i = [], 0, 0, 0
    while i < len(s):
        ch = s[i]
        if ch in "([⟨{":
            depth += 1
        elif ch in ")]⟩}":
            depth -= 1
        elif ch == " ":
            if ops == " ":
                if depth == 0:
                    out.append(s[start:i])
                    start = i + 1
            elif (i + 2 < len(s) and s[i + 1] in ops and s[i + 2] == " "
                  and (depth == 0 or not top)):
                out.append(s[start:i + 2])
                start = i + 3
                i += 2
        i += 1
    out.append(s[start:])
    return out


def wrap(s, indent, ops=None, width=100):
    """Breaks s into lines of at most `width` characters; continuation lines get `indent`
    spaces. Without `ops`: at spaces, but a line never starts with an operator, with `:=` or
    with `_`, and never breaks at `^` or at the colon of a type. With `ops`: only after these
    operators (a piece that is still too long is cut after its outermost `*`, and continued
    two spaces further in); with ops == " ": only at spaces outside all brackets."""
    if ops is None:
        out = []
        s = s.replace(" ^ ", f"{NB}^{NB}").replace(" := by", f"{NB}:={NB}by")
        s = s.replace(" :=", f"{NB}:=").replace(" : ", f"{NB}:{NB}").replace(" _", f"{NB}_")
        for op in "+*-∧=":
            s = s.replace(f" {op} ", f"{NB}{op} ")
        for para in s.split("\n"):
            lead = len(para) - len(para.lstrip(" "))
            words = para.strip(" ").split(" ")
            cur = " " * lead + words[0]
            for w in words[1:]:
                if len(cur) + 1 + len(w) > width:
                    out.append(cur)
                    cur = " " * indent + w
                else:
                    cur += " " + w
            out.append(cur)
        return "\n".join(out).replace(NB, " ")
    lead = len(s) - len(s.lstrip(" "))

    def fit(c, extra):
        """A piece that is too long is cut after its outermost `*`; if it has none, after its
        first `*`; and if a part is still too long (twenty conjugations in a row), at a
        space."""
        if indent + extra + len(c) <= width:
            return [(c, extra)]
        sub = cut(c, "*", top=True)
        if len(sub) > 1:
            return fit(sub[0], extra) + [y for x in sub[1:] for y in fit(x, max(extra, 2))]
        i = c.find(" * ")
        if i >= 0:
            return fit(c[:i + 2], extra) + fit(c[i + 3:], extra)
        # (not in front of an operator that ends the piece)
        i = c.rfind(" ", 0, min(width - indent - extra + 1, len(c) - 2))
        if i < 0:
            return [(c, extra)]
        return [(c[:i], extra)] + fit(c[i + 1:], max(extra, 2))

    pieces = []
    for c in cut(s.strip(" "), ops):
        pieces += fit(c, 0)
    out, cur = [], " " * lead + pieces[0][0]
    for c, extra in pieces[1:]:
        if len(cur) + 1 + len(c) > width or extra:
            out.append(cur)
            cur = " " * (indent + extra) + c
        else:
            cur += " " + c
    out.append(cur)
    return "\n".join(out)


def tup(x):
    return "⟨" + ", ".join(str(a) for a in x) + "⟩"


def shs(x, d):
    """`sh` applied d times to the term x."""
    if d == 0:
        return x
    return "sh (" * (d - 1) + "sh " + x + ")" * (d - 1)


def par(s, d):
    """A term in argument position."""
    return s if d == 0 else f"({s})"


def lit(c):
    return f"({c})" if c < 0 else str(c)


SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")


def sub(n):
    return str(n).translate(SUB)


def sup(n):
    return str(n).translate(SUP)


def eta_reading(k):
    ks = list(range(k - 1, 0, -2))[::-1]
    return " + ".join((["1"] if k % 2 == 1 else []) + [f"t{a}" for a in ks])


def eta_reading_doc(k):
    ks = list(range(k - 1, 0, -2))[::-1]
    return " + ".join((["1"] if k % 2 == 1 else []) + [f"t{sub(a)}" for a in ks])


def word_doc(sign, e):
    fs = [f"η{sub(k)}" + ("" if a == 1 else sup(a)) for k, a in zip(KS, e) if a != 0]
    return ("−" if sign < 0 else "") + "·".join(fs)


def para(s, width=100):
    """A paragraph of the head of the file, filled to the width."""
    out = []
    for blk in s.split("\n\n"):
        # no break inside a span of code
        parts = blk.split("`")
        blk = "`".join(x.replace(" ", NB) if n % 2 else x for n, x in enumerate(parts))
        words = blk.split(" ")
        cur = words[0]
        for w in words[1:]:
            if len(cur) + 1 + len(w) > width:
                out.append(cur)
                cur = ("  " if blk.startswith("* ") else "") + w
            else:
                cur += " " + w
        out.append(cur)
        out.append("")
    return "\n".join(out[:-1]).replace(NB, " ")


o = []
w = o.append

S_DOC = wrap('    s = ' + word_doc(*WORDS[0]), 8) + '\n' + wrap('      = ' + tup(S0), 9)
LAST = f"η{sub(N)}"
if TWO:
    ZMODS = (f"the whole numbers modulo {Q} and modulo {Q2} (`ZMod {Q}`, `ZMod {Q2}`, in one "
             "section)")
    MODS = f"modulo {Q} and modulo {Q2}"
else:
    ZMODS = f"the whole numbers modulo {Q} (`ZMod {Q}`, in one section)"
    MODS = f"modulo {Q}"
POWER = {2: "square", 4: "fourth power", 10: "tenth power"}
NUMW = {19: "nineteen", 20: "twenty"}
HEAD_TAU = (f"For `r` in a commutative ring the sequence `τ_0 = 2`, `τ_1 = r`, "
            f"`τ_(k+1) = r·τ_k − τ_(k−1)` satisfies `τ_a·τ_b = τ_(a+b) + τ_(a−b)` "
            f"(`tauSeq_mul`); if `τ_{N + 1} = τ_{N}` then `τ_({P}−k) = τ_k` (`tauSeq_fold`), "
            f"and if also `1 + τ_1 + … + τ_{N} = 0` then `t_k ↦ τ_k` is a ring homomorphism "
            f"(`phi_mul`, `phiHom`).")
if TWO:
    CHAR_DOC = para(
        f"**Characters modulo {Q} and modulo {Q2}** (`hsat`). `{Q} = {DQ}·{P} + 1` and "
        f"`{Q2} = {DQ2}·{P} + 1`. {HEAD_TAU} Modulo {Q} the {NW} numbers "
        f"`r = {Z}^j + {Z}^(−j)`, `j = 1, …, {N}`, qualify (computed). On units each gives a "
        f"homomorphism to the units modulo {Q}, whose {POWER[DQ]} "
        f"is a power `{Z}^a` of `{Z}`, which has order {P}; `a` is `0` modulo {P} on a {ORD} "
        f"power. But the table of these exponents on `η₂, …, {LAST}` has rank {RANKS[0]} modulo "
        f"{P} for all {NW} (computed), one less than is needed. So {NUMW[NC1]} of them are used "
        f"(`rs`, `j = 1, …, {NC1}`), and one homomorphism modulo {Q2}, with "
        f"`r = {Z2} + {Z2}⁻¹ = {RL}` (`r{Q2}`): on units its {POWER[DQ2]} is a power of "
        f"`{Z2}`, which has order {P} modulo {Q2}. The table `Amat` of the exponents of these "
        f"{GW} characters on `η₂, …, {LAST}` (`hA_val`, `hA_val{Q2}`, checked by computation) "
        f"is invertible modulo {P} (`Bmat`, `hBA`). So a word in the `η_k` that is a {ORD} "
        f"power has all exponents divisible by {P} "
        f"(`Fermat.Kummer.Saturation.saturated_of_characters`; the {GW} characters `ψ` are "
        f"indexed by `Fin {NC1} ⊕ Unit`, so that the auxiliary prime of each is seen by "
        f"computation). This is the arrangement of the file for 29 (twelve characters modulo "
        f"59 and one modulo 233); at 23, 31, 37 and 41 one auxiliary prime was enough. "
        f"(Computed and not used: the {NW} homomorphisms modulo {Q2} alone give a table of "
        f"rank {RANKS[1]}.)")
    SIGN_DOC = f"`(−1){sup(DQ)} = 1`, `(−1){sup(DQ2)} = 1` (the characters)"
    PUB_DOC = para(
        f"**Public names.** As in the file for 37, and unlike in the files for 29 and 31, the "
        f"declarations from `tauSeq` to `phiHom` are public, with `rs`, `r{Q2}` and the "
        f"homomorphisms `φ j` to the whole numbers modulo {Q} and `φ{Q2}` to those modulo "
        f"{Q2} (`φ_apply`: `φ j x = phi (tauSeq (rs j)) x`, and `φ{Q2}_apply`: sums that "
        f"`decide` evaluates for an explicit `x`), and `fact_prime_{Q}`, `fact_prime_{Q2}` "
        f"({Q} and {Q2} are prime numbers) are instances for every file that imports this one: "
        f"the file `Principal.lean` of this directory uses them.")
else:
    CHAR_DOC = para(
        f"**Characters modulo {Q}** (`hsat`). `{Q} = {DQ}·{P} + 1`. {HEAD_TAU} Modulo {Q} the "
        f"{NW} numbers `r = {Z}^j + {Z}^(−j)`, `j = 1, …, {N}`, qualify (computed); {GW} of "
        f"them are used (`rs`, `j = 1, …, {NG}`). On units each gives a homomorphism `ψ j` to "
        f"the units modulo {Q}, and `(ψ j u){sup(DQ)}` is a power `{Z}^a` of `{Z}`, which has "
        f"order {P} modulo {Q}; `a` is `0` modulo {P} when `u` is a {ORD} power. The table "
        f"`Amat` of these exponents on `η₂, …, {LAST}` (`hA_val`, checked by computation) is "
        f"invertible modulo {P} (`Bmat`, `hBA`). So a word in the `η_k` that is a {ORD} power "
        f"has all exponents divisible by {P} "
        f"(`Fermat.Kummer.Saturation.saturated_of_characters`). One auxiliary prime is enough "
        f"here, as at 23 (with 47), at 31 (with 311) and at 37 (with 149); at 29 the characters "
        f"modulo 59 had a table of rank 12 only and a second prime was needed.")
    SIGN_DOC = f"`(−1){sup(DQ)} = 1` (the characters)"
    PUB_DOC = para(
        f"**Public names.** As in the file for 37, and unlike in the files for 29 and 31, the "
        f"declarations from `tauSeq` to `phiHom` are public, with `rs` and the homomorphisms "
        f"`φ j` to the whole numbers modulo {Q} (`φ_apply`: `φ j x = phi (tauSeq (rs j)) x`, a "
        f"sum that `decide` evaluates for an explicit `x`), and `fact_prime_{Q}` ({Q} is a "
        f"prime number) is an instance for every file that imports this one: the file "
        f"`Principal.lean` of this directory uses them.")
if EVEN:
    PARITY_DOC = para(
        f"**The even degree.** As for fourteen and eighteen components, and unlike for eleven "
        f"and fifteen, the norm of {NW} components does not see the sign (`Nm (−x) = Nm x`). "
        f"Nothing in this file depends on the parity of the degree: units enter through "
        f"`Nm w = ±1`, squared (`{NID}_le_T`), and the sign `−1` of `C` through {SIGN_DOC} and "
        f"`(−1){sup(P)} = −1`.")
else:
    PARITY_DOC = para(
        f"**The odd degree.** As for eleven and fifteen components, and unlike for fourteen, "
        f"eighteen and twenty, the norm of {NW} components sees the sign "
        f"(`Nm (−x) = −Nm x`). Nothing in this file depends on the parity of the degree: units "
        f"enter through `Nm w = ±1`, squared (`{NID}_le_T`), and the sign `−1` of `C` through "
        f"{SIGN_DOC} and `(−1){sup(P)} = −1`.")
OTHER = {41: "`Fermat/FortyThree/TwentyOne/Units.lean` (twenty-one components, exponent 43)",
         43: "`Fermat/FortyOne/Twenty/Units.lean` (twenty components, exponent 41)"}[P]
# what the size changes in the proofs (measured; see the report in the head of the Lean file)
def comment(s):
    return "-- " + wrap(s, 0, width=97).replace("\n", "\n-- ")


if SPLIT:
    HB_KEY_COMMENT = comment(
        f"`maxHeartbeats`: the {N * N} products on each side take `ring` just more than the "
        f"default limit of 200000")
    HB_COMMENT = comment(
        f"`maxHeartbeats`: the conjugates of `T_shift_key` and the {2 * N * N} products of the "
        f"last step take six times the default limit of 200000 (most of it is the `ring` of "
        f"the last step)")
else:
    HB_COMMENT = comment(
        f"`maxHeartbeats`: the {N ** 3} products on each side take `ring` more than the default "
        f"limit of 200000 (the 5832 products at 37 needed 400000, the 3375 at 31 stay below the "
        f"default)")
MAXREC_COMMENT = comment(
    f"`maxRecDepth` in front of the {NW} definitions: when Lean prepares the unfolding lemma "
    f"of a definition (for `rw [S0]`) it compares the two sides with the rule of "
    f"multiplication unfolded; for a product of {GW} units that is nested deeper than the "
    f"default limit allows (8000 was enough for ten units and not for thirteen; 30000 was "
    f"enough for fourteen and not for seventeen, nor for {GW}; {MAXREC} is enough here)")
PHI_MUL_OPT = ""
if HB_PHI:
    PHI_MUL_OPT = comment(
        f"`maxHeartbeats`: the combination of the {N * (N + 1) // 2} relations takes `ring` "
        f"more than the default limit of 200000 (the 210 relations at 41 stay below it)") + (
        f"\nset_option maxHeartbeats {HB_PHI} in\n")
if SPLIT:
    SHIFT_DOC = (
        f"`T_shift_sum` is proved in two steps: its {N ** 3} products on each side, written "
        f"out in one piece as in the models, give a proof that `ring` finds and the kernel "
        f"refuses (\"deep recursion\": a sum nested {N ** 3} deep; the 8000 of twenty "
        f"components still pass). So the identity `T_shift_key` with {N * N} products is "
        f"proved first (`maxHeartbeats {HB_KEY}`), and `T_shift_sum` is the combination of its "
        f"{NW} conjugates with the squares of the conjugates of `u` as coefficients "
        f"(`maxHeartbeats {HB_SHIFT}`)")
    PHI_DOC = (f"; `phi_mul` is checked with `maxHeartbeats {HB_PHI}` (its {N * (N + 1) // 2} "
               f"relations are just too many for the default)")
    COUNT = "four"
else:
    SHIFT_DOC = (
        f"`T_shift_sum` is checked with a higher limit of heartbeats ({HB_SHIFT}; its "
        f"{N ** 3} products on each side are too many for the default, and for the 400000 of "
        f"eighteen components)")
    PHI_DOC = ""
    COUNT = "three"
SIZE_DOC = (
    f"**What {NW} components change in the proofs.** The statements are those of the file for "
    f"eighteen components, and the proofs too, with {COUNT} adjustments. {SHIFT_DOC}; in "
    f"`sq_le_T` the sum of the {N * (N - 1) // 2} squares of differences of `T_eq_sumSq` is "
    f"kept as one number instead of being written out (written out, the proof passes the "
    f"default limit); the words `S0`, …, `S{N - 1}` need a higher `maxRecDepth` "
    f"({MAXREC}){PHI_DOC}.")

w(f'''import Fermat.Kummer.Saturation
import Fermat.{DIR[0]}.{DIR[1]}.Basic

/-!
# The units of the numbers with {NW} components: what the descent needs

Generated by `tools/gen_real_units.py {P}`; change the generator, not this file.
''')
w(para(
    f"The numbers are the {N}-tuples of integers of `Fermat/{DIR[0]}/{DIR[1]}/Basic.lean`. "
    f"Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the {N}-tuples, the "
    f"group of {N}-tuples that have an inverse, and {ZMODS}. No real numbers, no number "
    f"fields, no polynomials, no logarithms.\n\n"
    f"It is the companion, for the exponent {P}, of `Fermat/ThirtySeven/Eighteen/Units.lean` "
    f"(eighteen components, exponent 37), of `Fermat/ThirtyOne/Fifteen/Units.lean` (fifteen "
    f"components, exponent 31), of `Fermat/TwentyNine/Fourteen/Units.lean` (fourteen "
    f"components, exponent 29) and of `Fermat/TwentyThree/Eleven/Units.lean` (eleven "
    f"components, exponent 23), and follows them section by section with the same names; "
    f"{OTHER} is written by the same generator.\n\n"
    f"## What is proved, and what is not\n\n"
    f"For 13, 17 and 19 the companion of this file proves that every unit is a signed product "
    f"of powers of the \"circular\" units `η_k` (`unit_eq` in "
    f"`Fermat/Nineteen/Nine/Units.lean`), with a search by the kernel through all small "
    f"numbers. **This file does not prove that for {P}**, as its models do not for 23, 29, 31 "
    f"and 37: there is no list of all units here and no search. It proves three weaker facts "
    f"about the subgroup"))
w(f'''
    C = {{ ± η₂^a₂ · η₃^a₃ ⋯ {LAST}^a{sub(N)} }}

of the known units (`C`, `mem_C_iff`), where, in the usual reading,
`η_k = (ζ^k − ζ^(−k)) / (ζ − ζ⁻¹) = ζ^(k−1) + ζ^(k−3) + … + ζ^(−(k−1))`:

* `htors`: **every unit has a positive power in `C`**;
* `hsat`: **an element of `C` that is the {ORD} power of a unit is the {ORD} power of an element
  of `C`**;
* `hroot`: **`1` is the only unit whose {ORD} power is `1`**.
''')
w(para(
    f"With the logarithm lemma on `C` (`hlog`, in `Kummer.lean`) these give the lemma on units "
    f"by `Fermat.Kummer.Saturation.kummer_of_saturated`, and that lemma is all the descent "
    f"uses of the units.\n\n"
    f"All three are classical. In the usual language the first says that the circular units "
    f"have finite index in the units of the real field of the {ORD} roots of unity, and the "
    f"second that this index is prime to {P}. (Recalled, not proved and not used here: the "
    f"index is the class number of that field, which is 1, so `C` is in fact the whole group "
    f"of units.) Whether `C` is the whole group of units is left open by this file: it proves "
    f"only what the descent needs.\n\n"
    f"## How\n\n"
    f"**One reducing unit** (`reduction_identity`, `T_mul_T_le`). `T x` is the sum of the "
    f"{NW} conjugates of `x²` (`tr_sq`), so for any `s`, with `σ` the conjugation `sh`,"))
w(f'''
    Σ_j [T(u·σ^j s) − T(u)]·T(σ^j s·y) = Σ_d [T(s·σ^d s) − T(s)]·T(u·σ^d y)

(`red_generic`, from `T_mul_T` and `T_shift_sum`: both sides are the same sum of products of
conjugates of `u²`, `s²`, `y²`). For the unit

{S_DOC}
''')
w(para(
    f"the {NW} numbers `D(d) = T(s·σ^d s) − T(s)` are negative for `d ≠ 0` (at most "
    f"`−{C0}`). So if `u·w = 1` and no conjugate of `s` lowers `T(u)`, the left side with "
    f"`y = w` is `≥ 0`, and with `T(u)·T(w) = Σ_d T(u·σ^d w)` and `T(1) = {N}` this gives "
    f"`T(u)·T(w) ≤ {BOUND}`. At 19 eight reducing units with weights from a linear programme "
    f"were used, to get a bound small enough for a search; here, as at 23, 29, 31 and 37, any "
    f"bound will do, and one unit is enough. (`s` was found by "
    f"`experiments/path_y_saturation.py`, which also prints the other constants of this "
    f"file.)\n\n"
    f"**Finitely many classes** (`exists_small`, `htors`). A unit `w` has `T(w) ≥ {N}` "
    f"(`{NID}_le_T`, from the inequality of the means `amgm` and `Nm w = ±1`). Among the "
    f"numbers `T(u·c)`, `c ∈ C`, take the least: no conjugate of `s` lowers it, because the "
    f"conjugates of `s` are in `C` (`S0`, …, `S{N - 1}`: explicit words, the values checked by "
    f"the kernel). So every class `u·C` contains a number with `T ≤ {SMALL}`. There are "
    f"finitely many numbers below a bound (`finite_T_le`: `x_i² ≤ T(x)`), and the pigeonhole "
    f"principle (`Fermat.Kummer.Saturation.exists_pow_mem_of_finite`) gives a power of `u` in "
    f"`C`."))
w('')
w(CHAR_DOC)
w('')
w(para(
    f"**No root of one** (`hroot`). `{P} = μ{sup(N)}·(unit)` with `μ` of norm {P} "
    f"(`Basic.lean`). A unit `x` is congruent to a whole number `k` modulo `μ`; if "
    f"`x{sup(P)} = 1` then `{P} ∣ k{sup(P)} − 1`, so `{P} ∣ k − 1` (Fermat's little theorem, "
    f"`{PID}_dvd_pow_sub`) and `x ≡ 1` modulo `μ`; then `x = 1` by the binomial theorem "
    f"(`Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one`)."))
w('')
w(PARITY_DOC)
w('')
w(PUB_DOC)
w('')
w(para(SIZE_DOC))
w(f'''-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace {NS}

/-! ### 1. The {GW} units and the subgroup `C` -/
''')
for k in KS:
    w(f'/-- `η{sub(k)} = {eta_reading_doc(k)}`. -/')
    w(wrap(f'def η{k} : {RN} := {tup(ETA[k])}', 2))
for k in KS:
    w(f'/-- The inverse of `η{sub(k)}`. -/')
    w(wrap(f'def η{k}i : {RN} := {tup(ETAI[k])}', 2))
w('')
for k in KS:
    w(f'theorem η{k}_eq : η{k} = {eta_reading(k)} := by decide')
w('')
for k in KS:
    w(f'/-- The unit `η{sub(k)}`. -/')
    w(f'def H{k} : {RN}ˣ := ⟨η{k}, η{k}i, by decide, by decide⟩')
w('')
for k in KS:
    w(f'@[simp] theorem val_H{k} : (H{k} : {RN}) = η{k} := rfl')
for k in KS:
    w(f'theorem val_H{k}_inv : ((H{k}⁻¹ : {RN}ˣ) : {RN}) = η{k}i := rfl')
Hs = [f'H{k}' for k in KS]
NUM = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
       "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen",
       "eighteen", "nineteen"]
As = [f'a{k}' for k in KS]
w(f'''
/-- The {GW} known units. -/
def gens : Fin {NG} → {RN}ˣ :=
{wrap("  ![" + ", ".join(Hs) + "]", 4)}

/-- **The known units**: the signed products of powers of `η₂, …, {LAST}`. -/
def C : Subgroup {RN}ˣ := Fermat.Kummer.Saturation.std gens (-1) (by simp)

{chr(10).join(f"theorem gens_{NUM[i]} : gens {i} = H{k} := rfl" for i, k in enumerate(KS))}

/-- A product over {GW} indices, written out (Mathlib stops at eight). -/
theorem prod_univ_{GID} {{M : Type*}} [CommMonoid M] (f : Fin {NG} → M) :
    ∏ i, f i =''')
w(wrap('      ' + ' * '.join(f'f {i}' for i in range(NG)) + ' := by', 8))
w(wrap('  rw [' + ', '.join(['Fin.prod_univ_castSucc'] * (NG - 8)) + ', Fin.prod_univ_eight]', 4))
w(f'''  rfl

/-- A word of `Fermat/Kummer/Saturation.lean` in the {GW} units, written out. -/
theorem word_gens (ε : {RN}ˣ) (e : Fin {NG} → ℤ) :
    Fermat.Kummer.Saturation.word gens ε e =''')
w(wrap('      ε * (' + ' * '.join(f'H{k} ^ e {i}' for i, k in enumerate(KS)) + ') := by', 8))
w(wrap(f'  rw [Fermat.Kummer.Saturation.word, prod_univ_{GID}, ' +
       ', '.join(f'gens_{NUM[i]}' for i in range(NG)) + ']', 4))
w(f'''
/-- A signed product of powers of the {GW} units is in `C`. -/
theorem word_mem_C {{ε : {RN}ˣ}} (hε : ε = 1 ∨ ε = -1)''')
w(wrap(f'    ({" ".join(As)} : ℤ) :', 6))
w(wrap('    ε * (' + ' * '.join(f'H{k} ^ a{k}' for k in KS) + ') ∈ C := by', 6))
w(f'''  rw [C, Fermat.Kummer.Saturation.mem_std]''')
w(wrap(f'  refine ⟨ε, ![{", ".join(As)}], hε, ?_⟩', 4))
w(f'''  rw [word_gens]
  simp only [Matrix.cons_val]

/-- **The elements of `C`**, written out. -/
theorem mem_C_iff (u : {RN}ˣ) :''')
w(wrap(f'    u ∈ C ↔ ∃ (ε : {RN}ˣ) ({" ".join(As)} : ℤ),', 8))
w(wrap('      (ε = 1 ∨ ε = -1) ∧ u = ε * (' + ' * '.join(f'H{k} ^ a{k}' for k in KS) + ') := by',
       8))
w('''  constructor
  · rw [C, Fermat.Kummer.Saturation.mem_std]
    rintro ⟨ε, e, hε, rfl⟩''')
w(wrap(f'    exact ⟨ε, {", ".join(f"e {i}" for i in range(NG))}, hε, word_gens ε e⟩', 6))
w(wrap(f'  · rintro ⟨ε, {", ".join(As)}, hε, rfl⟩', 6))
w(wrap(f'    exact word_mem_C hε {" ".join(As)}', 6))
w(f'''
theorem neg_one_mem_C : (-1 : {RN}ˣ) ∈ C := Fermat.Kummer.Saturation.sign_mem_std

/-! ### 2. One reducing unit -/

/-- `T (u * s)` under a name of its own. The proofs by linear arithmetic below work with
dozens of numbers of this shape, and must tell them apart without unfolding the rule of
multiplication. -/
def TM (u s : {RN}) : ℤ := T (u * s)

theorem T_mul_eq (u s : {RN}) : T (u * s) = TM u s := rfl

/-- The product of two values of the trace form: `T u · T y = Σ_d T (u · σ^d y)`. Both sides are
sums of the {N * N} products of a conjugate of `u²` with a conjugate of `y²` (`tr_sq`). -/
theorem T_mul_T (u y : {RN}) :''')
w(wrap('    T u * T y = ' + ' + '.join(f'T (u * {shs("y", d)})' for d in I) + ' := by', 6, '+'))
w(f'''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_{NID}]
  ring
''')
if SPLIT:
    w(HB_KEY_COMMENT)
    w(f'''set_option maxHeartbeats {HB_KEY} in
/-- The middle of `T_shift_sum`, without the fourth number:
`Σ_j (σ^j s)² · T (σ^j v · y) = Σ_d T (s · σ^d v) · (σ^d y)²`. Both sides are the sum of the {N * N}
products `(σ^j s)² · (σ^(l+j) v)² · (σ^l y)²` (`tr_sq`). (Written with `TM`, so that the next proof
can tell the {2 * N} values of the trace form apart without unfolding the rule of multiplication.) -/
theorem T_shift_key (s v y : {RN}) :''')
    klhs = [f'{shs("s", j)} * {shs("s", j)} * ((TM {par(shs("v", j), j)} y : ℤ) : {RN})' for j in I]
    krhs = [f'((TM s {par(shs("v", d), d)} : ℤ) : {RN}) * ({shs("y", d)} * {shs("y", d)})' for d in I]
    w(wrap('    ' + ' + '.join(klhs) + ' =', 6, '+'))
    w(wrap('      ' + ' + '.join(krhs) + ' := by', 6, '+'))
    w(f'''  simp only [TM, ← tr_sq, map_mul, sh_{NID}]
  ring
''')
    w(HB_COMMENT)
    w(f'''set_option maxHeartbeats {HB_SHIFT} in
/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum
of the {N ** 3} products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). The proof does not
write them out in one piece: with `h_k` the conjugate `σ^k` of `T_shift_key s v y`, the
difference of the two sides is `Σ_k (σ^k u)² · h_k`. -/
theorem T_shift_sum (u s v y : {RN}) :''')
    lhs = [f'T (u * {shs("s", j)}) * T ({shs("v", j)} * y)' for j in I]
    rhs = [f'T (s * {shs("v", d)}) * T (u * {shs("y", d)})' for d in I]
    w(wrap('    ' + ' + '.join(lhs) + ' =', 6, '+'))
    w(wrap('      ' + ' + '.join(rhs) + ' := by', 6, '+'))
    w('  have h0 := T_shift_key s v y')
    for k in range(1, N):
        w(f'  have h{k} := congrArg sh h{k - 1}')
        w(f'  simp only [map_add, map_mul, sh_intCast, sh_{NID}] at h{k}')
    w(wrap(f'  have eu : ∀ a : {RN}, ((T (u * a) : ℤ) : {RN}) = ' +
           ' + '.join(shs('(u * a * (u * a))', k) for k in I) + ' :=', 6, '+'))
    w('    fun a => (tr_sq (u * a)).symm')
    w(f'''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, eu, map_mul, sh_{NID}]
  simp only [T_mul_eq]''')
    w(wrap('  linear_combination ' +
           ' + '.join(f'{shs("u", k)} * {shs("u", k)} * h{k}' for k in I), 4, '+'))
else:
    w(HB_COMMENT)
    w(f'''set_option maxHeartbeats {HB_SHIFT} in
/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum
of the {N ** 3} products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). -/
theorem T_shift_sum (u s v y : {RN}) :''')
    lhs = [f'T (u * {shs("s", j)}) * T ({shs("v", j)} * y)' for j in I]
    rhs = [f'T (s * {shs("v", d)}) * T (u * {shs("y", d)})' for d in I]
    w(wrap('    ' + ' + '.join(lhs) + ' =', 6, '+'))
    w(wrap('      ' + ' + '.join(rhs) + ' := by', 6, '+'))
    w(f'''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_{NID}]
  ring''')
w(f'''
/-- **A reducing unit against its own conjugates.** For any `s`, with conjugates `s_j = σ^j s`
and the whole numbers `d_k = T (s · σ^k s) − T s`:

    Σ_j [T (u · s_j) − T u] · T (s_j · y) = Σ_k d_k · T (u · σ^k y).

The conjugates and the {NW} numbers are parameters, so that for an explicit `s` the two
hypotheses are closed statements, checked by computation. -/''')
ss = [f's{j}' for j in I]
ds = [f'd{j}' for j in I]
w(wrap(f'theorem red_generic {{{" ".join(ss)} : {RN}}}', 4))
w(wrap(f'    {{{" ".join(ds)} : ℤ}}', 6))
w(wrap('    (hs : ' + ' ∧ '.join(f's{j + 1} = sh s{j}' for j in range(N - 1)) + ')', 6, '∧'))
w(wrap('    (hd : ' + ' ∧ '.join(f'T (s0 * s{j}) - T s0 = d{j}' for j in I) + f') (u y : {RN}) :',
       6, '∧'))
w(wrap('    ' + ' + '.join(f'(T (u * s{j}) - T u) * T (s{j} * y)' for j in I) + ' =', 6, '+'))
w(wrap('      ' + ' + '.join(f'd{d} * T (u * {shs("y", d)})' for d in I) + ' := by', 6, '+'))
w(wrap(f'  obtain ⟨{", ".join(["rfl"] * (N - 1))}⟩ := hs', 4))
w(wrap(f'  obtain ⟨{", ".join(["rfl"] * N)}⟩ := hd', 4))
w('''  have h1 := T_shift_sum u s0 s0 y
  have h2 := T_mul_T y s0
  have h3 := T_mul_T u y
  simp only [mul_comm y] at h2
  simp only [T_mul_eq] at h1 h2 h3 ⊢
  linear_combination h1 + T u * h2 - T s0 * h3
''')
for j in I:
    doc = (f'The reducing unit `s = {word_doc(*WORDS[0])}`.' if j == 0 else
           f'The conjugate `σ{sup(j)} s = {word_doc(*WORDS[j])}` of the reducing unit.')
    w(wrap(f'/-- {doc} -/', 0))
    w(wrap(f'def s{j} : {RN} := {tup(SJ[j])}', 2))
w(f'''
/-- **The reduction identity**: an identity between integer polynomials in the {2 * N} components
of `u` and `y`. The coefficients on the right are `D(d) = T (s · σ^d s) − T s`; all but the first
are negative. -/
theorem reduction_identity (u y : {RN}) :''')
w(wrap('    ' + ' + '.join(f'(T (u * s{j}) - T u) * T (s{j} * y)' for j in I) + ' =', 6, '+'))
w(wrap('      ' + ' + '.join(f'{lit(D[d])} * T (u * {shs("y", d)})' for d in I) + ' :=', 6, '+'))
w('''  red_generic (by decide +kernel) (by decide +kernel) u y

/-- **Reduced units are small**: if no conjugate of `s` lowers `T u`, then''')
w(f'`T u · T u⁻¹ ≤ {BOUND}`. -/')
w(f'theorem T_mul_T_le {{u w : {RN}}} (huw : u * w = 1)')
w(wrap('    ' + ' '.join(f'(h{j} : T u ≤ T (u * s{j}))' for j in I) + ' :', 4, ' '))
w(f'    T u * T w ≤ {BOUND} := by')
w(f'''  have key := reduction_identity u w
  have hT := T_mul_T u w
  have e1 : T (u * w) = {N} := by rw [huw, T_one]''')
# (the hypotheses of one `at` must stand to the right of the column of that `at`: two lines)
w('  simp only [T_mul_eq] at key hT e1')
w('  simp only [T_mul_eq] at ' + ' '.join(f'h{j}' for j in I))
for j in I:
    w(f'  have a{j} : 0 ≤ (TM u s{j} - T u) * TM s{j} w :=')
    w(f'    mul_nonneg (sub_nonneg.2 h{j}) (T_nonneg _)')
for d in range(1, N):
    w(wrap(f'  have b{d} : 0 ≤ TM u {par(shs("w", d), d)} := T_nonneg _', 4))
w(f'''  linarith

/-! ### 3. Finitely many classes, hence torsion -/

/-- **A unit has `T ≥ {N}`**: the inequality of the means, with norm `±1`. (The norm enters
squared, so the parity of the degree plays no part.) -/
theorem {NID}_le_T (w : {RN}ˣ) : {N} ≤ T (w : {RN}) := by
  have h := amgm (w : {RN})
  have hN : Nm (w : {RN}) ^ 2 = 1 := by
    rcases (isUnit_iff_Nm _).mp w.isUnit with hn | hn <;> rw [hn] <;> norm_num
  rw [hN, mul_one] at h
  by_contra hlt
  have h1 : T (w : {RN}) ≤ {N - 1} := by omega
  have h2 : T (w : {RN}) ^ {N} ≤ {N - 1} ^ {N} := pow_le_pow_left₀ (T_nonneg _) h1 {N}
  have h3 : ({N - 1} : ℤ) ^ {N} < {N} ^ {N} := by norm_num
  linarith

/-- The square of every component is at most the trace form. (In the proof the sum of the
{N * (N - 1) // 2} squares of differences of `T_eq_sumSq` is kept as one number `S`, of which only `0 ≤ S` is used:
with the squares written out, as in the file for eighteen components, the proof passes the
default limit of heartbeats.) -/
theorem sq_le_T (x : {RN}) :''')
w(wrap('    ' + ' ∧ '.join(f'x.x{i} ^ 2 ≤ T x' for i in I) + ' := by', 6, '∧'))
w(wrap('  obtain ⟨S, hS, hS0⟩ : ∃ S : ℤ, T x = ' + ' + '.join(f'x.x{i} ^ (2 : ℕ)' for i in I) +
       ' + 2 * S ∧ 0 ≤ S :=', 6, '+'))
w('    ⟨_, T_eq_sumSq x, by positivity⟩')
for i in I:
    w(f'  have h{i} := sq_nonneg x.x{i}')
w(wrap(f'  refine ⟨{", ".join(["?_"] * N)}⟩ <;> linarith', 4))
xs = ", ".join(f"x.x{i}" for i in I)
w(f"""
/-- The {NW} components of a number, as a function. -/
def comps (x : {RN}) : Fin {N} → ℤ :=
{wrap("  ![" + xs + "]", 4)}

/-- The number with given components. -/
def ofComps (v : Fin {N} → ℤ) : {RN} :=
{wrap("  ⟨" + ", ".join(f"v {i}" for i in I) + "⟩", 4)}

theorem ofComps_comps (x : {RN}) : ofComps (comps x) = x := rfl

/-- **There are finitely many numbers with trace form below a bound.** -/
theorem finite_T_le (B : ℤ) : {{x : {RN} | T x ≤ B}}.Finite := by
  have hfin : (ofComps '' Set.Icc (fun _ => -B) (fun _ => B)).Finite :=
    (Set.finite_Icc _ _).image _
  refine hfin.subset fun x hx => ?_
  have hx' : T x ≤ B := hx
{wrap("  obtain ⟨" + ", ".join(f"h{i}" for i in I) + "⟩ :=", 4)}
    sq_le_T x
  have b : ∀ a : ℤ, a ^ 2 ≤ T x → -B ≤ a ∧ a ≤ B := by
    intro a ha
    have e1 := Int.le_self_sq a
    have e2 := Int.le_self_sq (-a)
    rw [neg_sq] at e2
    constructor <;> linarith
  have hall : ∀ i : Fin {N}, -B ≤ comps x i ∧ comps x i ≤ B := by
    intro i
    fin_cases i""")
w(wrap('    exacts [' + ', '.join(f'b _ h{i}' for i in I) + ']', 6))
w("""  exact (Set.mem_image _ _ _).mpr ⟨comps x,
    Set.mem_Icc.mpr ⟨fun i => (hall i).1, fun i => (hall i).2⟩, ofComps_comps x⟩
""")
w(MAXREC_COMMENT)
for j in I:
    sg, e = WORDS[j]
    w(f'set_option maxRecDepth {MAXREC} in')
    w(f'/-- The conjugate `σ{sup(j)} s` of the reducing unit, as a word in the '
      f'{GW} units. -/' if j else
      f'/-- The reducing unit, as a word in the {GW} units. -/')
    w(f'def S{j} : {RN}ˣ :=')
    w(wrap('  ' + ('1' if sg > 0 else '-1') + ' * (' +
           ' * '.join(f'H{k} ^ ({a} : ℤ)' for k, a in zip(KS, e)) + ')', 4, '*'))
w('')
for j in I:
    sg, e = WORDS[j]
    w(f'theorem S{j}_mem : S{j} ∈ C := by')
    w(f'  rw [S{j}]')
    w(f'  exact word_mem_C ({"Or.inl" if sg > 0 else "Or.inr"} rfl) ' + ' '.join(['_'] * NG))
    w('')
w('''/-- Brings the value of a word to a product of powers of the `η_k` and of their inverses. -/
macro "val_word" : tactic =>''')
w(wrap('  `(tactic| simp only [Units.val_mul, Units.val_neg, Units.val_one, zpow_neg, zpow_ofNat, '
       'zpow_zero, zpow_one, ← inv_pow, Units.val_pow_eq_pow_val, ' +
       ', '.join(f'val_H{k}' for k in KS) + ', ' +
       ', '.join(f'val_H{k}_inv' for k in KS) + '])', 4))
w('')
for j in I:
    w(f'theorem val_S{j} : (S{j} : {RN}) = s{j} := by')
    w(f'  rw [S{j}]')
    w('  val_word')
    w('  decide +kernel')
    w('')
w('''/-- **Every class modulo `C` contains a small number**: the least `T (u · c)`, `c ∈ C`, is not
lowered by any conjugate of the reducing unit. -/''')
w(wrap(f'theorem exists_small (u : {RN}ˣ) : ∃ c ∈ C, T ((u * c : {RN}ˣ) : {RN}) ≤ {SMALL} '
       ':= by', 4))
w(f'''  classical
  have hP : ∃ n : ℕ, ∃ c ∈ C, (T ((u * c : {RN}ˣ) : {RN})).toNat = n := ⟨_, 1, C.one_mem, rfl⟩
  obtain ⟨c₀, hc₀, h0⟩ := Nat.find_spec hP
  have hmin : ∀ c ∈ C, T ((u * c₀ : {RN}ˣ) : {RN}) ≤ T ((u * c : {RN}ˣ) : {RN}) := by
    intro c hc
    have h1 : Nat.find hP ≤ (T ((u * c : {RN}ˣ) : {RN})).toNat := Nat.find_min' hP ⟨c, hc, rfl⟩
    have h2 := T_nonneg ((u * c₀ : {RN}ˣ) : {RN})
    have h3 := T_nonneg ((u * c : {RN}ˣ) : {RN})
    omega
  refine ⟨c₀, hc₀, ?_⟩
  have key : ∀ t ∈ C, T ((u * c₀ : {RN}ˣ) : {RN}) ≤ T (((u * c₀ : {RN}ˣ) : {RN}) * (t : {RN})) := by
    intro t ht
    have h1 := hmin (c₀ * t) (C.mul_mem hc₀ ht)
    rwa [← mul_assoc, Units.val_mul (u * c₀) t] at h1
  have hinv : ((u * c₀ : {RN}ˣ) : {RN}) * (((u * c₀)⁻¹ : {RN}ˣ) : {RN}) = 1 := Units.mul_inv _''')
w('  have h1 := T_mul_T_le hinv')
for j in I:
    w(f'    (by rw [← val_S{j}]; exact key _ S{j}_mem)')
w(f'''  have h2 := {NID}_le_T (u * c₀)⁻¹
  have h3 := T_nonneg ((u * c₀ : {RN}ˣ) : {RN})
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  omega

/-- **Every unit has a positive power in `C`.** -/
theorem htors : ∀ u : {RN}ˣ, ∃ m : ℕ, 0 < m ∧ u ^ m ∈ C :=''')
w(wrap(f'  Fermat.Kummer.Saturation.exists_pow_mem_of_finite C {{x : {RN} | T x ≤ {SMALL}}}', 4))
w(f'''    (finite_T_le _) exists_small

/-! ### 4. Characters {MODS}
''')
w(para(
    f"The homomorphisms to a commutative ring `A` that send `t₁` to `r`: the sequence "
    f"`τ_0 = 2`, `τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies "
    f"`τ_a·τ_b = τ_(a+b) + τ_(a−b)` (`tauSeq_mul`), which is the rule for the products "
    f"`t_a·t_b`; if moreover `τ_{N + 1} = τ_{N}` it has `τ_({P}−k) = τ_k` (`tauSeq_fold`), and "
    f"if `1 + τ_1 + … + τ_{N} = 0` then `t_k ↦ τ_k` respects the rule for the number one. So "
    f"`phi` below respects sums, products and one. (The lemmas about `tauSeq` are those of "
    f"`Fermat/TwentyThree/Eleven/Units.lean`, proved again here for {NW} components. The "
    f"declarations from `tauSeq` to `phiHom` are public here, as in the file for 37 and unlike "
    f"in the files for 29 and 31: the files after this one compute with them.) -/"))
w(f'''
/-- The sequence `τ_0 = 2`, `τ_1 = r`, `τ_(k+2) = r·τ_(k+1) − τ_k` in a commutative ring. -/
def tauSeq {{A : Type*}} [CommRing A] (r : A) : ℕ → A
  | 0 => 2
  | 1 => r
  | n + 2 => r * tauSeq r (n + 1) - tauSeq r n

theorem tauSeq_zero {{A : Type*}} [CommRing A] (r : A) : tauSeq r 0 = 2 := rfl

theorem tauSeq_one {{A : Type*}} [CommRing A] (r : A) : tauSeq r 1 = r := rfl

theorem tauSeq_add_two {{A : Type*}} [CommRing A] (r : A) (n : ℕ) :
    tauSeq r (n + 2) = r * tauSeq r (n + 1) - tauSeq r n := rfl

/-- **The rule of the products**: `τ_a · τ_b = τ_(a+b) + τ_(a−b)`, written with `a = d + b`. -/
theorem tauSeq_mul {{A : Type*}} [CommRing A] (r : A) :
    ∀ b d : ℕ, tauSeq r (d + b) * tauSeq r b = tauSeq r (d + b + b) + tauSeq r d
  | 0, d => by
    change tauSeq r d * 2 = tauSeq r d + tauSeq r d
    ring
  | 1, d => by
    have e : tauSeq r (d + 1 + 1) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    rw [e, tauSeq_one]
    ring
  | b + 2, d => by
    have h1 : tauSeq r (d + (b + 2)) * tauSeq r (b + 1) =
        tauSeq r (d + (b + 2) + (b + 1)) + tauSeq r (d + 1) := by
      have h := tauSeq_mul r (b + 1) (d + 1)
      rw [show d + 1 + (b + 1) = d + (b + 2) by omega] at h
      exact h
    have h0 : tauSeq r (d + (b + 2)) * tauSeq r b =
        tauSeq r (d + (b + 2) + b) + tauSeq r (d + 2) := by
      have h := tauSeq_mul r b (d + 2)
      rw [show d + 2 + b = d + (b + 2) by omega] at h
      exact h
    have e1 : tauSeq r (b + 2) = r * tauSeq r (b + 1) - tauSeq r b := rfl
    have e2 : tauSeq r (d + (b + 2) + (b + 2)) =
        r * tauSeq r (d + (b + 2) + (b + 1)) - tauSeq r (d + (b + 2) + b) := rfl
    have e3 : tauSeq r (d + 2) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    linear_combination tauSeq r (d + (b + 2)) * e1 + r * h1 - h0 - e2 - e3

/-- If the sequence turns round between the term {N} and the term {N + 1}, it runs backwards from
there: `τ_({P}−k) = τ_k`. -/
theorem tauSeq_fold {{A : Type*}} [CommRing A] (r : A)
    (f{N + 1} : tauSeq r {N + 1} = tauSeq r {N}) :''')
w(wrap('    ' + ' ∧ '.join(f'tauSeq r {k} = tauSeq r {P - k}' for k in range(N + 2, P)) + ' := by',
       6, '∧'))
for k in range(3, P):
    w(f'  have r{k} : tauSeq r {k} = r * tauSeq r {k - 1} - tauSeq r {k - 2} := rfl')
w(f'  have f{N + 2} : tauSeq r {N + 2} = tauSeq r {N - 1} := by')
w(f'    linear_combination r{N + 2} - r{N + 1} + r * f{N + 1} + f{N + 1}')
for k in range(N + 3, P):
    w(f'  have f{k} : tauSeq r {k} = tauSeq r {P - k} := by')
    w(f'    linear_combination r{k} - r{P + 2 - k} + r * f{k - 1} - f{k - 2}')
w(wrap(f'  exact ⟨{", ".join(f"f{k}" for k in range(N + 2, P))}⟩', 4))
w(f'''
/-- The map `t_k ↦ τ k` on the {NW} components, which belong to''')
w(wrap('`' + ', '.join('t' + sub(k) for k in E) + '` in this order. -/', 0))
w(f'def phi {{A : Type*}} [CommRing A] (τ : ℕ → A) (x : {RN}) : A :=')
w(wrap('  ' + ' + '.join(f'x.x{i} * τ {E[i]}' for i in I), 4, '+'))
sum_tau = '1 + ' + ' + '.join(f'τ {k}' for k in range(1, N + 1)) + ' = 0'
w('''
theorem phi_zero {A : Type*} [CommRing A] (τ : ℕ → A) : phi τ 0 = 0 := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'zero_x{i}' for i in I) +
       ', Int.cast_zero, zero_mul, add_zero]', 4))
w(f'''
theorem phi_add {{A : Type*}} [CommRing A] (τ : ℕ → A) (x y : {RN}) :
    phi τ (x + y) = phi τ x + phi τ y := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'add_x{i}' for i in I) + ']', 4))
w(f'''  push_cast
  ring

/-- `phi` sends one to one, because one is `−t₁ − … − t{sub(N)}`. -/
theorem phi_one {{A : Type*}} [CommRing A] (τ : ℕ → A)''')
w(wrap(f'    (hsum : {sum_tau}) : phi τ 1 = 1 := by', 6, '+'))
w(wrap('  simp only [phi, ' + ', '.join(f'one_x{i}' for i in I) + ']', 4))
w(f'''  push_cast
  linear_combination -hsum

{PHI_MUL_OPT}/-- **`phi` respects products.** The difference `phi (x * y) − phi x * phi y` is a combination,
with the products of a component of `x` and a component of `y` as coefficients, of the {len(m_terms)}
relations `τ_a·τ_b = τ_(a+b) + τ_(b−a)` (`1 ≤ a ≤ b ≤ {N}`), of the relations `τ_k = τ_({P}−k)`,
of `τ_0 = 2` and of `1 + τ_1 + … + τ_{N} = 0`. -/
theorem phi_mul {{A : Type*}} [CommRing A] (τ : ℕ → A) (h0 : τ 0 = 2)
    (hmul : ∀ b d : ℕ, τ (d + b) * τ b = τ (d + b + b) + τ d)''')
w(wrap('    ' + ' '.join(f'(f{k} : τ {k} = τ {P - k})' for k in range(N + 1, P)), 4, ' '))
w(wrap(f'    (hsum : {sum_tau}) (x y : {RN}) :', 6, '+'))
w('    phi τ (x * y) = phi τ x * phi τ y := by')
for name, stmt, prf, co in m_terms:
    w(f'  have {name} : {stmt} := {prf}')
w(wrap(f'  obtain ⟨{", ".join(f"a{i}" for i in I)}⟩ := x', 4))
w(wrap(f'  obtain ⟨{", ".join(f"b{i}" for i in I)}⟩ := y', 4))
w(wrap('  simp only [phi, ' + ', '.join(f'mul_x{i}' for i in I) + ']', 4))
w('  push_cast')
for i in I:
    w(f'  generalize ((a{i} : ℤ) : A) = p{i}')
for i in I:
    w(f'  generalize ((b{i} : ℤ) : A) = q{i}')
sq = '(' + ' + '.join(f'p{i} * q{i}' for i in I) + ')'
lc = ('-' + ' - '.join(f'{co} * {name}' for name, stmt, prf, co in m_terms) + ' - ' +
      ' - '.join(f'({" + ".join(f_coeff[k])}) * f{k}' for k in range(N + 1, P)) +
      f' - 2 * {sq} * hsum - {sq} * h0')
w(wrap('  linear_combination ' + lc, 4))
w(f'''
/-- **The ring homomorphism that sends `t₁` to `r`**, for `r` with `τ_{N + 1} = τ_{N}` and
`1 + τ_1 + … + τ_{N} = 0`. -/
def phiHom {{A : Type*}} [CommRing A] (r : A) (f{N + 1} : tauSeq r {N + 1} = tauSeq r {N})''')
sum_seq = '1 + ' + ' + '.join(f'tauSeq r {k}' for k in range(1, N + 1)) + ' = 0'
w(wrap(f'    (hsum : {sum_seq}) : {RN} →+* A where', 6, '+'))
w('''  toFun := phi (tauSeq r)
  map_one' := phi_one _ hsum
  map_mul' := by''')
fs = ' '.join(f'f{k}' for k in range(N + 2, P))
w(wrap(f'    obtain ⟨{", ".join(f"f{k}" for k in range(N + 2, P))}⟩ := tauSeq_fold r f{N + 1}',
       6))
w(wrap(f'    exact phi_mul _ (tauSeq_zero r) (tauSeq_mul r) f{N + 1} {fs} hsum', 6))
w('''  map_zero' := phi_zero _
  map_add' := phi_add _
''')


def sum_of(r):
    return '1 + ' + ' + '.join(f'tauSeq {r} {k}' for k in range(1, N + 1)) + ' = 0'


def z_block(q, z, zi):
    w(f'''/-- `{z}` modulo {q}, of order {P}. -/
def z{q} : (ZMod {q})ˣ := ⟨{z}, {zi}, by decide, by decide⟩

theorem z{q}_ne_one : z{q} ≠ 1 := by decide

theorem z{q}_pow : z{q} ^ {P} = 1 := by decide +kernel
''')


def neg_one(d):
    """`(-1) ^ d = 1` for the even number d."""
    return 'neg_one_sq' if d == 2 else f'Even.neg_one_pow (n := {d}) ⟨{d // 2}, rfl⟩'


if not TWO:
    w(f'''/-- {Q} is a prime number: the whole numbers modulo {Q} are a field. (An instance for every file
that imports this one, as in the file for 37; in the files for 29 and 31 the corresponding
instances are local.) -/
instance fact_prime_{Q} : Fact (Nat.Prime {Q}) := ⟨by norm_num⟩

/-- The images of `t₁` under {GW} of the {NW} homomorphisms to the whole numbers modulo
{Q}: `{Z}^j + {Z}^(−j)` for `j = 1, …, {NG}` (the order of `experiments/path_y_saturation.py`; `{Z}`
has order {P} modulo {Q}). -/''')
    w(wrap(f'def rs : Fin {NG} → ZMod {Q} := ![{", ".join(str(r) for r in RS)}]', 2))
    w(f'''
theorem rs_fold : ∀ j, tauSeq (rs j) {N + 1} = tauSeq (rs j) {N} := by decide +kernel
''')
    w(wrap(f'theorem rs_sum : ∀ j, {sum_of("(rs j)")} := by', 4, '+'))
    w(f'''  decide +kernel

/-- The {GW} ring homomorphisms to the whole numbers modulo {Q}. -/
def φ (j : Fin {NG}) : {RN} →+* ZMod {Q} := phiHom (rs j) (rs_fold j) (rs_sum j)

/-- The value of `φ j`, as the sum that `decide` evaluates for an explicit number. -/
theorem φ_apply (j : Fin {NG}) (x : {RN}) : φ j x = phi (tauSeq (rs j)) x := rfl

/-- The {GW} characters: the homomorphisms on the units. -/
def ψ (j : Fin {NG}) : {RN}ˣ →* (ZMod {Q})ˣ := Units.map (φ j : {RN} →* ZMod {Q})

theorem val_ψ (j : Fin {NG}) (u : {RN}ˣ) :
    ((ψ j u : (ZMod {Q})ˣ) : ZMod {Q}) = phi (tauSeq (rs j)) (u : {RN}) := rfl
''')
    z_block(Q, Z, ZI)
    w(f'/-- The {GW} units as {N}-tuples. -/')
    w(wrap(f'def ηs : Fin {NG} → {RN} := ![{", ".join(f"η{k}" for k in KS)}]', 2))
    w(f'''
theorem val_gens : ∀ k, ((gens k : {RN}ˣ) : {RN}) = ηs k := by decide

/-- The table of exponents: `(ψ j η_k){sup(DQ)} = {Z} ^ Amat j k`. Rows: the characters; columns:
`η₂, …, {LAST}`. -/
def Amat : Fin {NG} → Fin {NG} → ℕ :=''')
    w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in A) + ']')
    w(f'''
/-- The inverse of `Amat` modulo {P}. -/
def Bmat : Fin {NG} → Fin {NG} → ℤ :=''')
    w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in B) + ']')
    w(f'''
/-- The table, checked: {NG * NG} equalities modulo {Q}. -/
theorem hA_val : ∀ j k, phi (tauSeq (rs j)) (ηs k) ^ {DQ} = ({Z} : ZMod {Q}) ^ Amat j k := by
  decide +kernel

theorem hA : ∀ j k, ψ j (gens k) ^ {DQ} = z{Q} ^ ((Amat j k : ℕ) : ℤ) := by
  intro j k
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_ψ, val_gens]
  exact hA_val j k

theorem hBA : ∀ i k, (({P} : ℕ) : ℤ) ∣
    (∑ j, Bmat i j * ((Amat j k : ℕ) : ℤ)) - (if i = k then 1 else 0) := by
  decide +kernel

theorem ψ_neg_one (j : Fin {NG}) : ψ j (-1) ^ {DQ} = 1 := by
  rw [← map_pow, {neg_one(DQ)}, map_one]

/-- **`C` is saturated at {P}**: an element of `C` that is the {ORD} power of a unit is the {ORD}
power of an element of `C`. -/
theorem hsat : ∀ c ∈ C, (∃ w : {RN}ˣ, c = w ^ {P}) → ∃ v ∈ C, c = v ^ {P} :=
  Fermat.Kummer.Saturation.saturated_of_characters (p := {P}) (by norm_num) (by decide) gens
    (fun _ : Fin {NG} => {Q}) ψ (fun _ => z{Q}) (fun _ => z{Q}_ne_one) (fun _ => z{Q}_pow)
    (fun _ => {DQ}) (fun _ => rfl) (fun j k => ((Amat j k : ℕ) : ℤ)) hA Bmat hBA (-1) (by simp)
    ψ_neg_one''')
else:
    w(f'''/-- {Q} is a prime number: the whole numbers modulo {Q} are a field. (An instance for every file
that imports this one, as in the file for 37; in the files for 29 and 31 the corresponding
instances are local.) -/
instance fact_prime_{Q} : Fact (Nat.Prime {Q}) := ⟨by norm_num⟩

/-- {Q2} is a prime number. (An instance for every file that imports this one.) -/
instance fact_prime_{Q2} : Fact (Nat.Prime {Q2}) := ⟨by norm_num⟩

/-- The images of `t₁` under {NUM[NC1]} of the {NW} homomorphisms to the whole numbers modulo
{Q}: `{Z}^j + {Z}^(−j)` for `j = 1, …, {NC1}` (the order of `experiments/path_y_saturation.py`; `{Z}`
has order {P} modulo {Q}). -/''')
    w(wrap(f'def rs : Fin {NC1} → ZMod {Q} := ![{", ".join(str(r) for r in RS)}]', 2))
    w(f'''
theorem rs_fold : ∀ j, tauSeq (rs j) {N + 1} = tauSeq (rs j) {N} := by decide +kernel
''')
    w(wrap(f'theorem rs_sum : ∀ j, {sum_of("(rs j)")} := by', 4, '+'))
    w(f'''  decide +kernel

/-- The image of `t₁` under the homomorphism to the whole numbers modulo {Q2} that is used:
`{Z2} + {Z2}⁻¹` (`{Z2}` has order {P} modulo {Q2}). -/
def r{Q2} : ZMod {Q2} := {RL}

theorem r{Q2}_fold : tauSeq r{Q2} {N + 1} = tauSeq r{Q2} {N} := by decide +kernel
''')
    w(wrap(f'theorem r{Q2}_sum : {sum_of(f"r{Q2}")} := by', 4, '+'))
    w(f'''  decide +kernel

/-- The {NUM[NC1]} ring homomorphisms to the whole numbers modulo {Q}. -/
def φ (j : Fin {NC1}) : {RN} →+* ZMod {Q} := phiHom (rs j) (rs_fold j) (rs_sum j)

/-- The value of `φ j`, as the sum that `decide` evaluates for an explicit number. -/
theorem φ_apply (j : Fin {NC1}) (x : {RN}) : φ j x = phi (tauSeq (rs j)) x := rfl

/-- The ring homomorphism to the whole numbers modulo {Q2}. -/
def φ{Q2} : {RN} →+* ZMod {Q2} := phiHom r{Q2} r{Q2}_fold r{Q2}_sum

/-- The value of `φ{Q2}`, as the sum that `decide` evaluates for an explicit number. -/
theorem φ{Q2}_apply (x : {RN}) : φ{Q2} x = phi (tauSeq r{Q2}) x := rfl

/-- The {NUM[NC1]} characters modulo {Q}: the homomorphisms on the units. -/
def ψ{Q} (j : Fin {NC1}) : {RN}ˣ →* (ZMod {Q})ˣ := Units.map (φ j : {RN} →* ZMod {Q})

/-- The character modulo {Q2}. -/
def ψ{Q2} : {RN}ˣ →* (ZMod {Q2})ˣ := Units.map (φ{Q2} : {RN} →* ZMod {Q2})

theorem val_ψ{Q} (j : Fin {NC1}) (u : {RN}ˣ) :
    ((ψ{Q} j u : (ZMod {Q})ˣ) : ZMod {Q}) = phi (tauSeq (rs j)) (u : {RN}) := rfl

theorem val_ψ{Q2} (u : {RN}ˣ) :
    ((ψ{Q2} u : (ZMod {Q2})ˣ) : ZMod {Q2}) = phi (tauSeq r{Q2}) (u : {RN}) := rfl
''')
    z_block(Q, Z, ZI)
    z_block(Q2, Z2, ZI2)
    w(f'/-- The {GW} units as {N}-tuples. -/')
    w(wrap(f'def ηs : Fin {NG} → {RN} := ![{", ".join(f"η{k}" for k in KS)}]', 2))
    w(f'''
theorem val_gens : ∀ k, ((gens k : {RN}ˣ) : {RN}) = ηs k := by decide

/-- The table of exponents. Rows 0 to {NC1 - 1}: the {NUM[NC1]} characters modulo {Q}, with
`(ψ{Q} j η_k){sup(DQ)} = {Z} ^ Amat j k`; row {NC1}: the character modulo {Q2}, with
`(ψ{Q2} η_k){sup(DQ2)} = {Z2} ^ Amat {NC1} k`. Columns: `η₂, …, {LAST}`. -/
def Amat : Fin {NG} → Fin {NG} → ℕ :=''')
    w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in A) + ']')
    w(f'''
/-- The inverse of `Amat` modulo {P}. -/
def Bmat : Fin {NG} → Fin {NG} → ℤ :=''')
    w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in B) + ']')
    w(f'''
/-- The table, checked for the characters modulo {Q}: {NC1 * NG} equalities modulo {Q}. -/
theorem hA_val : ∀ (j : Fin {NC1}) (k : Fin {NG}),
    phi (tauSeq (rs j)) (ηs k) ^ {DQ} = ({Z} : ZMod {Q}) ^ Amat j.castSucc k := by
  decide +kernel

/-- The table, checked for the character modulo {Q2}: {NG} equalities modulo {Q2}. -/
theorem hA_val{Q2} : ∀ k : Fin {NG},
    phi (tauSeq r{Q2}) (ηs k) ^ {DQ2} = ({Z2} : ZMod {Q2}) ^ Amat (Fin.last {NC1}) k := by
  decide +kernel

theorem hA{Q} (j : Fin {NC1}) (k : Fin {NG}) :
    ψ{Q} j (gens k) ^ {DQ} = z{Q} ^ ((Amat j.castSucc k : ℕ) : ℤ) := by
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_ψ{Q}, val_gens]
  exact hA_val j k

theorem hA{Q2} (k : Fin {NG}) :
    ψ{Q2} (gens k) ^ {DQ2} = z{Q2} ^ ((Amat (Fin.last {NC1}) k : ℕ) : ℤ) := by
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_ψ{Q2}, val_gens]
  exact hA_val{Q2} k

/-- The {GW} characters are indexed by `Fin {NC1} ⊕ Unit`: {NUM[NC1]} modulo {Q} and one modulo
{Q2}. This is the auxiliary prime of each. -/
def qs : Fin {NC1} ⊕ Unit → ℕ := Sum.elim (fun _ => {Q}) (fun _ => {Q2})

local instance fact_prime_qs : ∀ j, Fact (Nat.Prime (qs j))
  | .inl _ => fact_prime_{Q}
  | .inr _ => fact_prime_{Q2}

/-- The {GW} characters. -/
def ψ : ∀ j : Fin {NC1} ⊕ Unit, {RN}ˣ →* (ZMod (qs j))ˣ
  | .inl j => ψ{Q} j
  | .inr _ => ψ{Q2}

/-- The element of order {P} that belongs to each character. -/
def zs : ∀ j : Fin {NC1} ⊕ Unit, (ZMod (qs j))ˣ
  | .inl _ => z{Q}
  | .inr _ => z{Q2}

/-- The cofactors: `{Q} − 1 = {P}·{DQ}` and `{Q2} − 1 = {P}·{DQ2}`. -/
def ds : Fin {NC1} ⊕ Unit → ℕ := Sum.elim (fun _ => {DQ}) (fun _ => {DQ2})

/-- The row of the table that belongs to each character. -/
def row : Fin {NC1} ⊕ Unit → Fin {NG} := Sum.elim Fin.castSucc (fun _ => Fin.last {NC1})

theorem zs_ne_one : ∀ j, zs j ≠ 1
  | .inl _ => z{Q}_ne_one
  | .inr _ => z{Q2}_ne_one

theorem zs_pow : ∀ j, zs j ^ {P} = 1
  | .inl _ => z{Q}_pow
  | .inr _ => z{Q2}_pow

theorem hds : ∀ j, qs j - 1 = {P} * ds j
  | .inl _ => rfl
  | .inr _ => rfl

theorem hA : ∀ j k, ψ j (gens k) ^ ds j = zs j ^ ((Amat (row j) k : ℕ) : ℤ)
  | .inl j, k => hA{Q} j k
  | .inr _, k => hA{Q2} k

theorem hBA : ∀ i k : Fin {NG}, (({P} : ℕ) : ℤ) ∣
    (∑ j, Bmat i (row j) * ((Amat (row j) k : ℕ) : ℤ)) - (if i = k then 1 else 0) := by
  decide +kernel

theorem ψ{Q}_neg_one (j : Fin {NC1}) : ψ{Q} j (-1) ^ {DQ} = 1 := by
  rw [← map_pow, {neg_one(DQ)}, map_one]

theorem ψ{Q2}_neg_one : ψ{Q2} (-1) ^ {DQ2} = 1 := by
  rw [← map_pow, {neg_one(DQ2)}, map_one]

theorem ψ_neg_one : ∀ j, ψ j (-1) ^ ds j = 1
  | .inl j => ψ{Q}_neg_one j
  | .inr _ => ψ{Q2}_neg_one

/-- **`C` is saturated at {P}**: an element of `C` that is the {ORD} power of a unit is the {ORD}
power of an element of `C`. -/
theorem hsat : ∀ c ∈ C, (∃ w : {RN}ˣ, c = w ^ {P}) → ∃ v ∈ C, c = v ^ {P} :=
  Fermat.Kummer.Saturation.saturated_of_characters (p := {P}) (by norm_num) (by decide) gens
    qs ψ zs zs_ne_one zs_pow ds hds (fun j k => ((Amat (row j) k : ℕ) : ℤ)) hA
    (fun i j => Bmat i (row j)) hBA (-1) (by simp) ψ_neg_one''')
w(f'''
/-! ### 5. No {ORD} root of one except one -/

/-- `μ` has no inverse: its norm is {P}. -/
theorem not_isUnit_μ : ¬ IsUnit μ := by
  rw [isUnit_iff_Nm, Nm_μ]
  omega

/-- **Fermat's little theorem for {P}**, in the form `{P} ∣ k{sup(P)} − k`, by the {CFG["p_cases"]} cases. -/
theorem {PID}_dvd_pow_sub (k : ℤ) : ({P} : ℤ) ∣ k ^ {P} - k := by
  have h0 : ({P} : ℤ) ∣ k - k % {P} := ⟨k / {P}, by omega⟩
  have h1 : ({P} : ℤ) ∣ k ^ {P} - (k % {P}) ^ {P} := h0.trans (sub_dvd_pow_sub_pow k (k % {P}) {P})''')
w(wrap('  have h2 : ' + ' ∨ '.join(f'k % {P} = {i}' for i in range(P)) + ' := by', 6, '∨'))
w(f'''    omega
  have h3 : ({P} : ℤ) ∣ (k % {P}) ^ {P} - k % {P} := by''')
w(wrap('    rcases h2 with ' + ' | '.join(['h'] * P) + ' <;>', 6, '|'))
w(f'''      rw [h] <;> decide +kernel
  have h4 := dvd_sub (dvd_add h1 h3) h0
  have e : k ^ {P} - (k % {P}) ^ {P} + ((k % {P}) ^ {P} - k % {P}) - (k - k % {P}) = k ^ {P} - k := by
    ring
  rwa [e] at h4

/-- A unit whose {ORD} power is `1` is congruent to `1` modulo `μ`. -/
theorem μ_dvd_sub_one_of_pow {{x : {RN}}} (hx : x ^ {P} = 1) : μ ∣ x - 1 := by
  have hc := μ_dvd_sub x
  generalize 2 * sumc x = k at hc
  have h1 : μ ∣ x ^ {P} - (k : {RN}) ^ {P} := hc.trans (sub_dvd_pow_sub_pow _ _ {P})
  rw [hx] at h1
  have h2 : ({P} : ℤ) ∣ 1 - k ^ {P} := by
    rw [← μ_dvd_intCast]
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_pow] using h1
  have h3 : ({P} : ℤ) ∣ k - 1 := by
    have h4 := dvd_add h2 ({PID}_dvd_pow_sub k)
    have e : 1 - k ^ {P} + (k ^ {P} - k) = -(k - 1) := by ring
    rw [e] at h4
    exact (dvd_neg).mp h4
  have h5 : μ ∣ ((k - 1 : ℤ) : {RN}) := (μ_dvd_intCast _).mpr h3
  have h6 := dvd_add hc h5
  have e : x - (k : {RN}) + ((k - 1 : ℤ) : {RN}) = x - 1 := by push_cast; ring
  rwa [e] at h6

/-- **`1` is the only unit whose {ORD} power is `1`.** -/
theorem hroot : ∀ x : {RN}ˣ, x ^ {P} = 1 → x = 1 := by
  intro x hx
  have hx' : (x : {RN}) ^ {P} = 1 := by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  refine Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one (p := {P}) (n := {N})
    (by norm_num) (by norm_num) (by norm_num) μ not_isUnit_μ ?_ ?_ x
    (μ_dvd_sub_one_of_pow hx') hx
  · refine ⟨⟨κi, κ, ?_, κ_mul_κi⟩, ?_⟩
    · rw [mul_comm]
      exact κ_mul_κi
    · rw [Nat.cast_ofNat]
      exact {PID}_eq.symm
  · rw [Nat.cast_ofNat]
    decide

end {NS}

#print axioms {NS}.mem_C_iff
#print axioms {NS}.htors
#print axioms {NS}.hsat
#print axioms {NS}.hroot''')

text = "\n".join(o) + "\n"
bad = [(n + 1, len(l)) for n, l in enumerate(text.split("\n")) if len(l) > 100]
assert not bad, [(n, text.split("\n")[n - 1]) for n, _ in bad]
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(
    ROOT, "Fermat", DIR[0], DIR[1], "Units.lean")
with open(out, "w", encoding="utf8") as f:
    f.write(text)
print("written", out, len(text.split("\n")) - 1, "lines")
