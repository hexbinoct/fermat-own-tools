"""Writes `Basic.lean` for the real numbers at a prime `p` on `n = (p − 1)/2` whole-number
components: a commutative ring, with conjugation, trace form, norm, the prime above `p`, no zero
divisors, units and the inequality of the means.

    python3 tools/gen_real_basic.py 41 [output file]    # Fermat/FortyOne/Twenty/Basic.lean
    python3 tools/gen_real_basic.py 43 [output file]    # Fermat/FortyThree/TwentyOne/Basic.lean
    python3 tools/gen_real_basic.py 37 --check          # compares, writes nothing

It is tools/gen_eighteen_basic.py (eighteen components, exponent 37, even degree, a tower of
three steps) made general, with the odd degree taken from tools/gen_fifteen_basic.py (fifteen
components, exponent 31). With 37 it writes the text of `Fermat/ThirtySeven/Eighteen/Basic.lean`
again, byte for byte (`--check` says so; that file itself is never written by this generator
unless an output file is named). What is general:

* the names (`R20`, `r20`, `sh_twenty`, `fortyOne_eq`, `conj20`, …) and the numbers in the text;
* the order of the basis: each index is `g` times the previous one modulo `p`, up to sign, for
  the primitive root `g` of experiments/path_x_real.py (2 for 37, 6 for 41, 3 for 43);
* the parity of the degree: `prodConj_neg`, `Nm_neg` and what the text says about the sign;
* the tower of `Core.lean` (`prodConj_eq_tower`, `Nm_eq_nmf`): any chain of prime steps, as
  tools/gen_real_core.py writes it (2 · 3 · 3 for 18, 2 · 2 · 5 for 20, 3 · 7 for 21);
* the inequality of the means, from thirty-two terms with `32 − n` of them filled up
  (`Fermat/Kummer/AmGmEighteen.lean`, `Fermat/Kummer/AmGmTwenty.lean`);
* what is said about the prime 2 (from the order of 2 modulo `p`, computed here).

The four devices of the file for eighteen components are kept for every `n`: the associativity
of the product by `ring` for one component only and by the shift for the others (`shf_mul`), the
table of multiplication `tk_mul` row by row, the trace of the square `tr_sq` with one component
computed, and the exponents `(2 : ℕ)` in `T_eq_sumSq`; `eq_components` and `μ_dvd_sub` use a
smaller set of rewriting rules than the macro. Where a proof needs more than the default limits
for a larger `n`, the option is set for that declaration only (`LIMITS` below) and the generated
file says so.

The constants (the table of multiplication, the unit `κ = μⁿ/p` and its inverse, the quotients
`(e_i − 2)/μ`, the norms of the basis numbers) are computed here with the class `Real` of
experiments/path_x_real.py, asserted, and checked again inside Lean by the generated file.

The text of the comments is the one of the file for 37, with its line breaks, when `p = 37`;
for the other primes the comments are broken into lines again by `reflow` (the words are of
different lengths), and a few sentences that compare with the earlier files or report a
measurement are written for the prime (`PROSE_N` and the block after the tower, below).
"""
import difflib
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real

CFG = {
    37: dict(dirs=("ThirtySeven", "Eighteen"), pid="thirtySeven", amgm="AmGmEighteen", g=2,
             exp=[1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 18]),
    41: dict(dirs=("FortyOne", "Twenty"), pid="fortyOne", amgm="AmGmTwenty", g=6,
             exp=[1, 6, 5, 11, 16, 14, 2, 12, 10, 19, 9, 13, 4, 17, 20, 3, 18, 15, 8, 7]),
    43: dict(dirs=("FortyThree", "TwentyOne"), pid="fortyThree", amgm="AmGmTwenty", g=3,
             exp=[1, 3, 9, 16, 5, 15, 2, 6, 18, 11, 10, 13, 4, 12, 7, 21, 20, 17, 8, 19, 14]),
}
# the limits that are set for single declarations: `maxrec` for the definitions of `prodConj` and
# `adj`, `assoc_hb` for the one use of `ring` in the associativity (None: the default 200,000 is
# enough; measured 144,000 heartbeats for 37, 193,000 for 41 and 221,000 for 43)
LIMITS = {
    37: dict(maxrec="32000", assoc_hb=None),
    41: dict(maxrec="32000", assoc_hb=400000),   # 192,923 measured: too close to the default
    43: dict(maxrec="32000", assoc_hb=400000),
}
# the unit `κ = μⁿ/p` and its inverse: recomputed below and compared with these
KAPPA = {
    37: ((-477638700, -47763870, -142671300, -238404012, -245273910, -307727700,
          -244456080, -245273928, -395757780, -211444800, -245221284, -245284116,
          -245499540, -245274120, -261511908, -245272335, -247818340, -245273927),
         (-157939075897047671346741836, -627212683932695858169412089,
          -2437194754226578251401850283, -8666838826341431039742409509,
          -20985524206111038237726725445, -3725833327739693694050691336,
          -12374794461560273899570012924, -21605950097872273267942309730,
          -1394320676805502678299471349, -5223164611797969480295581689,
          -15923415721449771383512517007, -17509268666645132196801471089,
          -14195353249407621193614581917, -20077261142976550399305400689,
          -6886113111538229146856693790, -18907289983120316258967215313,
          -10514113519548891119928154872, -21920690294964164839655875497)),
    41: ((-6564120420, -2796087780, -4343216436, -3368779700, -3362108230, -3362016840,
          -596738220, -3360234735, -3341435812, -3362110460, -3418495860, -3362565180,
          -1829132370, -3362110700, -3362110459, -5526314820, -3362110440, -3362126508,
          -3225845740, -3655603700),
         (-9356293418102267321772298118418, -314368926532349994795339639570648,
          -223120864209115418343032304730368, -889904634846034132167368614830862,
          -1414263813187663531537834834078166, -1232303168455087458476299856058966,
          -37205870084712668103646572012630, -1009894716427329399712957447836438,
          -767768529708232525380555649846103, -1575694646085187230667394447880988,
          -646349167800590911554382295970642, -1124926308638736453891657793559733,
          -145355624773444113001024533304338, -1484582594814082057678005107659138,
          -1594352326471096699066604698099718, -82895959526964748279482773332473,
          -1538816605528092170159710726300524, -1329508473290707899827786027196303,
          -528492516055949359459014609532673, -416961034500545251184405741744878)),
    43: ((-24466267020, -20743139430, -12774790496, -12517605204, -16389944094, -12517746982,
          -2127501480, -10222917368, -12517624720, -12551844591, -12418077048, -12520369875,
          -6595254588, -12507255410, -13746932640, -12517624987, -12517624986, -12517627590,
          -11924166120, -12517625007, -12516997584),
         (-2673011163744968032642732664479731, -23716491149729253560274070667536916,
          -187387293002346237432400141590598548, -424925930439318847086301093222714083,
          -64018989267202410803430751582227531, -396778885726247972393711611651286260,
          -10635074062773397448958544527974888, -90381092521534612683554756072740398,
          -469567589677032455693888962652286520, -259991614482626108287865683744369320,
          -223397103281502773842916730676977754, -331819107122604587293018770227176480,
          -41638454730708443763481780107253425, -296390878133032897891237078211490314,
          -120162902031409154859126212162235170, -500992389487142495662829792239434003,
          -495660628830761370879185645715030517, -449362439007809162089395995745847067,
          -152729670232817089440044513403348848, -485110744739652106487312376246566432,
          -365521210259156601695971322229690270)),
}
# sentences of the generated file that report what was measured for the prime (for 37 they are
# part of the text of that file, further down)
PROSE_N = {
    41: dict(
        ASSOCNOTE_N=("(about 193,000 heartbeats, just under the 200,000 that are the default "
                     "limit)"),
        DISTRHB_N=("They take about 118,000, 119,000 and 54,000 heartbeats, and the instance "
                   "about 141,000."),
        HDEPTH_N=("(The files for up to fourteen components have 8000 there, the file for "
                  "fifteen 16000 and the file for eighteen 32000; that is enough for the twenty "
                  "factors of `prodConj` as well.)"),
        DEPTHNOTE_N=("(the value is the one of the file for eighteen components, and enough for "
                     "twenty factors as well)")),
    43: dict(
        ASSOCNOTE_N=("(about 221,000 heartbeats: more than the 200,000 that are the default "
                     "limit, which is raised for this one declaration)"),
        DISTRHB_N=("They take about 135,000, 136,000 and 61,000 heartbeats, and the instance "
                   "about 158,000."),
        HDEPTH_N=("(The files for up to fourteen components have 8000 there, the file for "
                  "fifteen 16000 and the file for eighteen 32000; that is enough for the "
                  "twenty-one factors of `prodConj` as well.)"),
        DEPTHNOTE_N=("(the value is the one of the file for eighteen components, and enough for "
                     "twenty-one factors as well)")),
}
NUM = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
       "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen",
       "nineteen", "twenty", "twenty-one"]
ORD = {18: "eighteenth", 20: "twentieth", 21: "twenty-first"}
IDENT = {18: "eighteen", 20: "twenty", 21: "twentyOne"}
# the earlier files of the same kind, the latest first
EARLIER = [(41, "FortyOne/Twenty", 20), (37, "ThirtySeven/Eighteen", 18),
           (31, "ThirtyOne/Fifteen", 15), (29, "TwentyNine/Fourteen", 14),
           (23, "TwentyThree/Eleven", 11), (19, "Nineteen/Nine", 9), (17, "Seventeen/Eight", 8),
           (13, "Thirteen/Six", 6)]

ARGS = [a for a in sys.argv[1:] if a != "--check"]
CHECK = "--check" in sys.argv[1:]
if not ARGS or not ARGS[0].isdigit() or int(ARGS[0]) not in CFG:
    sys.exit("usage: gen_real_basic.py <37 | 41 | 43> [output file | --check]")
P = int(ARGS[0])
C = CFG[P]
R = Real(P)
n = R.n
g = R.g
EVEN = n % 2 == 0
MODEL = P == 37          # the text of the file for 37, line for line
NB = "\x00"
assert g == C["g"] and R.EXP == C["exp"] and n in ORD
I = range(n)
RN = f"R{n}"
NS = f"Fermat.{C['dirs'][0]}.{C['dirs'][1]}"
DIR = f"Fermat/{C['dirs'][0]}/{C['dirs'][1]}"


def sub(k):
    return "".join("₀₁₂₃₄₅₆₇₈₉"[int(c)] for c in str(k))


def sup(k):
    return "".join("⁰¹²³⁴⁵⁶⁷⁸⁹"[int(c)] for c in str(k))


SUB = {k: sub(k) for k in range(1, n + 1)}
SUP = {k: sup(k) if k > 1 else "" for k in range(1, n + 1)}
TOK = {}


def fill(s):
    """Put the values in the places `@name@` (a value may contain such places itself)."""
    for _ in range(3):
        for k, v in TOK.items():
            s = s.replace(f"@{k}@", v)
    return s


def wrap(s, indent, width=100):
    """Break at spaces; the first line keeps its own leading spaces."""
    out = []
    s = fill(s)
    for op in "+*-∧∨":
        s = s.replace(f" {op} ", f"{NB}{op} ")
    for para in s.split("\n"):
        lead = len(para) - len(para.lstrip(" "))
        words = [q for w in para.strip(" ").split(" ") for q in pieces(w, width - indent)]
        cur = " " * lead + words[0]
        for w in words[1:]:
            if len(cur) + 1 + len(w) > width:
                out.append(cur)
                cur = " " * indent + w
            else:
                cur += " " + w
        out.append(cur)
    return "\n".join(out).replace(NB, " ")


def pieces(w, room):
    """A word held together by unbreakable spaces that is longer than a line (a chain
    `sh (sh (… x))` of twenty shifts) is broken at those spaces after all."""
    if len(w) <= room:
        return [w]
    parts = w.split(NB)
    out, cur = [], parts[0]
    for q in parts[1:]:
        if len(cur) + 1 + len(q) > room:
            out.append(cur)
            cur = q
        else:
            cur += NB + q
    out.append(cur)
    return out


def S(k, a="x"):
    """sh applied k times to a, with unbreakable spaces."""
    a = a.replace(" ", NB)
    for _ in range(k):
        a = f"sh{NB}{a}" if (NB not in a and " " not in a) else f"sh{NB}({a})"
    return a


def names(prefix, lo=0):
    return ", ".join(f"{prefix}_x{i}" for i in range(lo, n))


def unit(i):
    return tuple(int(k == i) for k in I)


def flat(s):
    return " ".join(s.split())


table = {(i, j): R.mul(unit(i), unit(j)) for i in I for j in I}
# component 0 of the product, for the description at the head of the file
SQ2 = [i for i in I if table[(i, i)][0] == -2]
SQ1 = [i for i in I if table[(i, i)][0] == -1]
PAIRS0 = [(i, j) for i in I for j in range(i + 1, n) if table[(i, j)][0]]
assert len(SQ1) == 1 and len(SQ2) == n - 1 and len(PAIRS0) == n - 1
COMP0 = wrap("Component 0 of `x·y` is `−2("
             + " + ".join(f"x{i}y{i}" for i in SQ2)
             + f"){NB}−{NB}x{SQ1[0]}y{SQ1[0]}` plus the {NUM[n - 1]} symmetric pairs `"
             + ", ".join(f"({i},{j})" for i, j in PAIRS0)
             + "`; the other components are the same formula with all indices shifted (the "
             "conjugation is a shift).", 0)
# the chain of the indices: each is g times the previous one modulo p, up to sign
assert all(R.fold(g * R.EXP[i]) == R.EXP[(i + 1) % n] for i in I)
# the same chain, written out for the head of the file: `1 → 2 → … → 32 = −5`, `5 → 10 → …`
# (a new piece begins where the sign changes; `k = r` where only a multiple of p is taken off)
CH, seg = [], "1"
for i in I:
    k = g * R.EXP[i]
    nxt = R.EXP[(i + 1) % n]
    r = k % P
    if k <= n:
        seg += f"{NB}→{NB}{k}"
    elif r <= n:
        assert nxt == r
        seg += f"{NB}→{NB}{k}{NB}={NB}{nxt}"
    else:
        assert nxt == P - r
        CH.append(f"`{seg}{NB}→{NB}{k}{NB}={NB}−{nxt}`")
        seg = str(nxt)
if seg != "1":
    assert seg.endswith(f"={NB}1")
    CH.append(f"`{seg}`")
CHAIN = wrap(f"modulo {P}, up to sign (" + ", ".join(CH) + "):", 0)
READ = wrap("    " + " + ".join(f"x{i}·t{SUB[R.EXP[i]]}" for i in I) + ",", 6)
ELIST = ",\n".join("    " + ",  ".join(f"e{i} = t{SUB[R.EXP[i]]}"
                                       for i in range(lo, min(lo + 6, n)))
                   for lo in range(0, n, 6)) + "."
SHIFT = "(" + ", ".join(f"x{(i - 1) % n}" for i in I) + ")"
SHIFTD = wrap(f"    (x0, …, x{n - 1}) ↦ {SHIFT}.", 6)
# `μ = 2 − t₁`, of norm p
mu = (-3,) + (-2,) * (n - 1)
assert R.sub(R.int(2), R.tk(1)) == mu and R.norm(mu) == P
MUDEF = wrap(f"def μ : {RN} := ⟨" + ", ".join(map(str, mu)) + "⟩", 2)
# the norms of the basis numbers: all the same, 1 or −1
NME = [R.norm(unit(i)) for i in I]
assert NME[0] in (1, -1) and NME == [NME[0]] * n
NMS = "1" if NME[0] == 1 else "−1"

# --- the prime 2: the order of 2 modulo p, and the number of classes of its powers up to sign
ORD2 = next(k for k in range(1, P) if pow(2, k, P) == 1)
F2 = len({R.fold(pow(2, k, P)) for k in range(P)})
assert n % F2 == 0 and ORD2 in (F2, 2 * F2)
if MODEL:
    # 2 is a primitive root modulo 37: its powers up to sign are all eighteen classes
    assert F2 == n and ORD2 == P - 1
    TWO = ("That would be available here as well, because 2 stays\n"
           "prime in these numbers: `2` is a primitive root modulo 37, so its powers up to sign "
           "are all\neighteen classes.")
elif F2 == n:
    TWO = ("That would be available here as well, because 2 stays prime in these numbers: the "
           f"powers of `2` modulo {P}, up to sign, are all {NUM[n]} classes.")
else:
    if ORD2 == 2 * F2:
        assert pow(2, F2, P) == P - 1
        how = (f"`2` has order {ORD2} modulo {P} and `2{sup(F2)} ≡ −1`, so its powers up to "
               f"sign are only {NUM[F2]} of the {NUM[n]} classes, and")
    else:
        how = f"`2` has order {ORD2} modulo {P}, and `−1` is not among its powers, so"
    TWO = ("That is not available here, because 2 does not stay prime in these numbers: "
           f"{how} 2 is a product of {NUM[n // F2]} primes of norm `2{sup(F2)}`.")

# --- the tower of `Core.lean`: the prime factors of n in increasing order, as in
# tools/gen_real_core.py; the letters x, y, z are the numbers of the successive steps
FAC, m_, r_ = [], n, 2
while m_ > 1:
    while m_ % r_ == 0:
        FAC.append(r_)
        m_ //= r_
    r_ += 1
assert len(FAC) in (2, 3)
STEPS = []          # (new letter, old letter, number of factors r, shift d): new = ∏ sh^(j·d) old
d_ = n
for lv, r_ in enumerate(FAC[:-1]):
    d_ //= r_
    STEPS.append(("yz"[lv], "xy"[lv], r_, d_))
LASTV, LASTR = "xyz"[len(FAC) - 1], FAC[-1]


def step_expr(old, r, d, sp):
    return " · ".join([old] + [f"sh{sup(j * d)}{sp}{old}" for j in range(1, r)])


def tower_head():
    s = (f"which takes the product in {NUM[len(FAC)]} steps along the chain of subfields "
         f"`{n} = {' · '.join(map(str, FAC))}`: first ")
    s += ", then ".join(f"`{v} = {step_expr(o, r, d, ' ')}`, a number fixed by `sh{sup(d)}`"
                        for v, o, r, d in STEPS)
    lst = (f"{LASTV}, sh {LASTV}, sh² {LASTV}" if LASTR == 3 else
           f"{LASTV}, sh {LASTV}, …, sh{sup(LASTR - 1)} {LASTV}")
    return s + f", then the product of the {NUM[LASTR]} conjugates `{lst}` (`prodConj_eq_tower`)."


def tower_doc():
    s = (f"/-- The product of the {NUM[n]} conjugates, taken in {NUM[len(FAC)]} steps along the "
         "chain of subfields: ")
    s += ", then ".join(f"`{v} = {step_expr(o, r, d, '')}` (fixed by `sh{sup(d)}`: a number of "
                        f"the subfield of degree {NUM[d]})" for v, o, r, d in STEPS)
    prod = (f"{LASTV} · sh {LASTV} · sh²{LASTV}" if LASTR == 3 else
            f"{LASTV} · sh {LASTV} ⋯ sh{sup(LASTR - 1)}{LASTV}")
    return s + (f", and then the product `{prod}` of the {NUM[LASTR]} conjugates of "
                f"`{LASTV}`. -/")


def nmf_doc():
    total = sum(r - 1 for r in FAC)
    s = ("/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with "
         f"{NUM[total]} multiplications instead of {NUM[n - 1]}: ")
    s += ", ".join(f"{NUM[r - 1]} for `{v} = {step_expr(o, r, d, '')}`" for v, o, r, d in STEPS)
    return s + (f", and {NUM[LASTR - 1]} for the product of the {NUM[LASTR]} conjugates of "
                f"`{LASTV}`. -/")


# the same tower as a Lean term
E_ = "x"
for v_, o_, r_, d_ in STEPS:
    E_ = " * ".join([E_] + [S(j * d_, E_) for j in range(1, r_)])
E_ = " * ".join([E_] + [S(j, E_) for j in range(1, LASTR)])
TOWER = wrap("      " + E_.replace(f"{NB}*{NB}", " * "), 8)

# --- the sentences that are written for the prime. For 37 they are the ones of the file for
# eighteen components, with its line breaks.
OTHER = "nine, eleven and fifteen" if EVEN else "six, eight, fourteen, eighteen and twenty"
if MODEL:
    GEN = "`tools/gen_eighteen_basic.py`"
    COMPANION = """It is the companion, for the exponent 37, of `Fermat/ThirtyOne/Fifteen/Basic.lean` (fifteen
components, exponent 31), of `Fermat/TwentyNine/Fourteen/Basic.lean` (fourteen components,
exponent 29), of `Fermat/TwentyThree/Eleven/Basic.lean` (eleven components, exponent 23), of
`Fermat/Nineteen/Nine/Basic.lean` (nine components, exponent 19), of
`Fermat/Seventeen/Eight/Basic.lean` (eight components, exponent 17) and of
`Fermat/Thirteen/Six/Basic.lean` (six components, exponent 13), and follows the second section
by section with the same names. As for fourteen components the degree is even, and the norm can
be taken along a chain of subfields, here in three steps."""
    FOUR = """Four proofs are arranged differently from those files, because eighteen components are too
many for the direct way; each says why where it stands: the associativity of the product (only
one component by `ring`, the others by the shift, `shf_mul`), the table of multiplication
`tk_mul` (one row at a time), the trace of the square `tr_sq` (only one component computed) and
the way the exponents are written in `T_eq_sumSq`. The statements are the same."""
    HPARITY = """**The degree is even**, as for
  six, eight and fourteen components and unlike nine, eleven and fifteen: `Nm (−x) = Nm x`
  (`Nm_neg`) and the norm of the whole number `n` is `n¹⁸` (`Nm_intCast`). The eighteen basis
  numbers have norm `−1` (`Nm_e0`, …, `Nm_e17`), as for fourteen components. The norm is also
  the function `nmf` of `Core.lean` (`Nm_eq_nmf`), which takes the product in three steps along
  the chain of subfields `18 = 2 · 3 · 3`: first `y = x · sh⁹ x`, a number fixed by `sh⁹`, then
  `z = y · sh³ y · sh⁶ y`, a number fixed by `sh³`, then the product of the three conjugates
  `z, sh z, sh² z` (`prodConj_eq_tower`)."""
    assert flat(HPARITY).endswith(tower_head()) and NMS == "−1"
    ASFOR1 = "as for\n  eight, nine, eleven, fourteen and fifteen components"
    ASFOR2 = "As for eight, nine, eleven, fourteen and fifteen components"
    ASFOR3 = "as for fifteen components"
    HDEPTH = ("(The files for up to fourteen components have 8000 there, the file for fifteen\n"
              "16000; for the eighteen factors of `prodConj` and the seventeen of `adj` that is "
              "not enough.)")
    HSIGN = """Because the degree is even, the norm does not see the sign of a number (`Nm (−x) = Nm x`): do
not copy from the files for nine, eleven and fifteen components a step that replaces `Nm (−x)`
by `−Nm x`."""
    ASSOCNOTE = "(about 144,000 heartbeats, of the\n200,000 that are the default limit)"
    ASSOCWHY = """(In the files for up to fifteen components each component is proved by `ring`. Here that would
be eighteen proofs of a quarter of a minute, and each of them leaves about 0.4 GB of memory
occupied until the end of the file: measured, 7.5 GB for the eighteen. With the table of
multiplication below computed in one piece as well, the file did not get through on a machine
with 15 GB.)"""
    DISTRHB = ("They take about 88,000, 89,000 and 41,000 heartbeats, and the instance about "
               "112,000.")
    TKWHY = """(In the files for fewer components the whole table is one computation. Here that one takes a
minute and, while it runs, almost 8 GB of memory, which the kernel gives back only at the end of
the declaration: measured. Row by row it is the same minute of work, a second and a half at a
time, and the memory does not grow.)"""
    SUMSQDOC = """/-- The trace form as a sum of squares. (The exponents are written `(2 : ℕ)`: with the 171 exponents
`2` of this statement left to be read as natural numbers one after the other, Lean does not finish
reading it. The statement is the same.) -/"""
    TRWHY = ("Computing all eighteen, as the files for fewer components do, is eighteen\n"
             "times the work and more than the default limit of 200,000 heartbeats.")
    DEPTHNOTE = "(and for eighteen factors deeper than the values that were enough up to fifteen)"
    TOWERDOC = """/-- The product of the eighteen conjugates, taken in three steps along the chain of subfields:
`y = x · sh⁹x` (fixed by `sh⁹`: a number of the subfield of degree nine), then
`z = y · sh³y · sh⁶y` (fixed by `sh³`: a number of the subfield of degree three), and then the
product `z · sh z · sh²z` of the three conjugates of `z`. -/"""
    NMFDOC = """/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with five
multiplications instead of seventeen: one for `y = x · sh⁹x`, two for `z = y · sh³y · sh⁶y`,
and two for the product of the three conjugates of `z`. -/"""
    assert flat(TOWERDOC) == tower_doc() and flat(NMFDOC) == nmf_doc()
else:
    GEN = f"`tools/gen_real_basic.py {P}`"
    items = [f"`Fermat/{d}/Basic.lean` ({NUM[k]} components, exponent {q})"
             for q, d, k in EARLIER if q < P]
    model = "eighteen" if EVEN else "fifteen"
    COMPANION = (f"It is the companion, for the exponent {P}, of " + ", of ".join(items[:-1])
                 + " and of " + items[-1] + ", and follows the file for eighteen components "
                 "section by section with the same names (the generator of this file is the "
                 "generator of that one, made general). ")
    if EVEN:
        COMPANION += ("As for eighteen components the degree is even, and the norm can be taken "
                      f"along a chain of subfields in {NUM[len(FAC)]} steps.")
    else:
        COMPANION += ("Unlike there the degree is odd, as for nine, eleven and fifteen "
                      "components; as for nine and fifteen it is not prime, and the norm can be "
                      f"taken along a chain of subfields, here in {NUM[len(FAC)]} steps.")
    FOUR = ("As in the file for eighteen components, four proofs are arranged differently from "
            f"the files for up to fifteen components, because {NUM[n]} components are too many "
            "for the direct way; each says why where it stands: the associativity of the "
            "product (only one component by `ring`, the others by the shift, `shf_mul`), the "
            "table of multiplication `tk_mul` (one row at a time), the trace of the square "
            "`tr_sq` (only one component computed) and the way the exponents are written in "
            "`T_eq_sumSq`. The statements are the same.")
    was = -1 if EVEN else 1       # the norm of the basis numbers in the file of the same parity
    cmp_ = (f", as for {model} components" if NME[0] == was else
            f"; for {model} components it was `{'1' if was == 1 else '−1'}`")
    if EVEN:
        HPARITY = ("**The degree is even**, as for six, eight, fourteen and eighteen components "
                   f"and unlike {OTHER}: `Nm (−x) = Nm x` (`Nm_neg`)")
    else:
        HPARITY = ("**The degree is odd**, as for nine, eleven and fifteen components and unlike "
                   f"{OTHER}: `Nm (−x) = −Nm x` (`Nm_neg`)")
    HPARITY += (f" and the norm of the whole number `n` is `n{sup(n)}` (`Nm_intCast`). The "
                f"{NUM[n]} basis numbers have norm `{NMS}` (`Nm_e0`, …, `Nm_e{n - 1}`){cmp_}. "
                "The norm is also the function `nmf` of `Core.lean` (`Nm_eq_nmf`), "
                + tower_head())
    ASFOR1 = "as for every number of components from eight on"
    ASFOR2 = "As for every number of components from eight on"
    ASFOR3 = "as for fifteen and eighteen components"
    HDEPTH = "@HDEPTH_N@"
    if EVEN:
        HSIGN = ("Because the degree is even, the norm does not see the sign of a number "
                 "(`Nm (−x) = Nm x`): do not copy from the files for nine, eleven, fifteen and "
                 "twenty-one components a step that replaces `Nm (−x)` by `−Nm x`.")
    else:
        HSIGN = ("Because the degree is odd, the sign of a number is seen by its norm "
                 "(`Nm (−x) = −Nm x`): do not copy from the files for six, eight, fourteen, "
                 "eighteen and twenty components a step that replaces `Nm (−x)` by `Nm x`.")
    ASSOCNOTE = "@ASSOCNOTE_N@"
    ASSOCWHY = ("(In the files for up to fifteen components each component is proved by `ring`. "
                "For eighteen components that was measured to leave 7.5 GB of memory occupied "
                "until the end of the file; the arrangement here is the one of that file.)")
    DISTRHB = "@DISTRHB_N@"
    TKWHY = ("(In the files for up to fifteen components the whole table is one computation. "
             "For eighteen components that one was measured to need almost 8 GB of memory "
             "while it runs, which the kernel gives back only at the end of the declaration; "
             "row by row the work is the same and the memory does not grow.)")
    SUMSQDOC = ("/-- The trace form as a sum of squares. (The exponents are written `(2 : ℕ)`, "
                "as for eighteen components: there, with the 171 exponents `2` of the statement "
                "left to be read as natural numbers one after the other, Lean did not finish "
                f"reading it, and here there are {n + n * (n - 1) // 2}. The statement is the "
                "same.) -/")
    TRWHY = (f"Computing all {NUM[n]}, as the files for up to fifteen components do, is "
             f"{NUM[n]} times the work; for eighteen components that was already more than the "
             "default limit of 200,000 heartbeats.")
    DEPTHNOTE = "@DEPTHNOTE_N@"
    TOWERDOC = tower_doc()
    NMFDOC = nmf_doc()

if EVEN:
    NEGDOC = ("/-- The degree is even: the product of the @word@ conjugates does not change "
              "with the sign of\nthe number. -/")
    NEGRHS, NMNEGRHS, NMNEGSIMP = "prodConj x", "Nm x", "prodConj_neg"
    NMNEGDOC = ("/-- The norm has even degree: it does not change with the sign of its "
                "argument. -/")
else:
    NEGDOC = ("/-- The degree is odd: the product of the @word@ conjugates changes sign with "
              "the number. -/")
    NEGRHS, NMNEGRHS, NMNEGSIMP = "-prodConj x", "-Nm x", "prodConj_neg, neg_x0"
    NMNEGDOC = "/-- The norm has odd degree: it changes sign with its argument. -/"

GWORD = {2: "doubled", 3: "tripled"}.get(g, f"multiplied by {g}")
GDOC = {2: "The conjugation doubles the index", 3: "The conjugation triples the index"}.get(
    g, f"The conjugation multiplies the index by {g}")
LIM = LIMITS[P]
TOK.update({
    "P": str(P), "n": str(n), "n1": str(n - 1), "n2": str(n - 2), "R": RN, "r": f"r{n}",
    "word": NUM[n], "Word": NUM[n].capitalize(), "word1": NUM[n - 1], "nth": ORD[n],
    "id": IDENT[n], "pid": C["pid"], "Pth": f"{P}{'st' if P % 10 == 1 else 'rd' if P % 10 == 3 else 'th'}",
    "NS": NS, "DIR": DIR, "tuple": f"{n}-tuple",
    "atuple": f"{'an' if n in (8, 11, 18) else 'a'} {n}-tuple",
    "sn": sup(n), "sn1": sup(n - 1), "subn": sub(n), "n3": str(3 * n),
    "nexp": str(n + n * (n - 1) // 2), "npairs": str(n * (n - 1) // 2), "PP": str(P * P),
    "g": str(g), "sg": sup(g), "gword": GWORD, "gdoc": GDOC,
    "k": str(32 - n), "sk": sup(32 - n), "AMGM": C["amgm"], "GEN": GEN,
    "COMP0": COMP0, "READ": READ, "CHAIN": CHAIN, "ELIST": ELIST, "SHIFT": SHIFT,
    "SHIFTD": SHIFTD, "TWO": TWO, "TOWER": TOWER, "COMPANION": COMPANION, "FOUR": FOUR,
    "HPARITY": HPARITY, "ASFOR1": ASFOR1, "ASFOR2": ASFOR2, "ASFOR3": ASFOR3, "HDEPTH": HDEPTH,
    "HSIGN": HSIGN, "ASSOCNOTE": ASSOCNOTE, "ASSOCWHY": ASSOCWHY, "DISTRHB": DISTRHB,
    "TKWHY": TKWHY, "SUMSQDOC": SUMSQDOC, "TRWHY": TRWHY, "DEPTHNOTE": DEPTHNOTE,
    "TOWERDOC": TOWERDOC, "NMFDOC": NMFDOC, "NEGDOC": NEGDOC, "NEGRHS": NEGRHS,
    "NMNEGRHS": NMNEGRHS, "NMNEGSIMP": NMNEGSIMP, "NMNEGDOC": NMNEGDOC, "NMS": NMS,
    "MAXREC": LIM["maxrec"], "MUDEF": MUDEF,
})
TOK.update(PROSE_N.get(P, {}))

L = []


def A(s):
    L.append(fill(s))


HEADER = r'''import Fermat.Kummer.@AMGM@
import Fermat.Kummer.Conjugations
import @NS@.Core

/-!
# Numbers with @word@ whole-number components (the real numbers at @P@)

Generated by @GEN@; change the generator, not this file.

A number of this file is @word@ integers `(x0, x1, …, x@n1@)`, read as

@READ@

where `t_k = ζ^k + ζ^(−k)` for a @Pth@ root of unity `ζ`. Neither `ζ` nor any real or complex
number appears below: a number *is* the @tuple@, and the only thing taken from that reading is
the rule for multiplying two @tuple@s. Everything here is built from whole numbers only: `ℤ`,
`ℕ` and the structure `@R@`. No real numbers, no number fields, no polynomials.

@COMPANION@

@FOUR@

## The order of the @word@ basis numbers

The basis is ordered so that each basis number is the previous one with its index @gword@
@CHAIN@

@ELIST@

Then the conjugation `ζ ↦ ζ@sg@` is the cyclic shift `sh`:

@SHIFTD@

## The rule of multiplication

It comes from `t_i·t_j = t_(i+j) + t_(i−j)`, with `t_k = t_(−k) = t_(@P@−k)`, `t₀ = 2` and
`t₁ + … + t@subn@ = −1`. So `2 = −2(t₁ + … + t@subn@)`: **the number one is the @tuple@ of @word@
`−1`**, and the whole number `n` is `(−n, …, −n)`. The @word@ formulas of the product are
written by `tools/gen_real_core.py @P@` into `@DIR@/Core.lean` (which
imports nothing, so that files of kernel computations can be checked without loading Mathlib),
and the whole table is checked inside Lean by `tk_mul` below.

@COMP0@

## What is in this file

* The arithmetic of `@R@`, with a `CommRing` instance in which every axiom is an identity
  between integer polynomials (`ring` on each of the @word@ components).
* The conjugation `sh`, a ring homomorphism with `sh@sn@ = id` (`sh_@id@`); its underlying
  function is `shf` of `Core.lean` (`sh_eq_shf`).
* The form `T x = @P@·(x0² + … + x@n1@²) − 2·(x0 + … + x@n1@)²` (`T_eq`). It is never negative,
  vanishes only at zero, and is "the trace of the square": the @word@ conjugates of `x²` add
  up to `T x` (`tr_sq`).
* The norm `Nm x`, **defined without writing down a form of degree @word@**: the product
  `prodConj x` of the @word@ conjugates of `x` is fixed by the shift, so its @word@
  components are equal, and `Nm x` is minus the first of them: `prodConj x = Nm x`
  (`prodConj_eq_Nm`). The norm is multiplicative (`Nm_mul`). @HPARITY@
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent through the prime above @P@, @ASFOR1@. The number `μ = 2 − t₁` has norm @P@
  (`Nm_μ`), its @nth@ power is @P@ times a unit (`μ_pow_@id@`), and `μ` divides a
  number exactly when @P@ divides the sum of its components (`μ_dvd_iff`). The sum of the
  components of a product is twice the product of the sums, modulo @P@ (`sumc_mul`); so a number
  of norm zero has a sum of components divisible by @P@, is divisible by `μ`, and the quotient
  again has norm zero. @Word@ steps give a divisor @P@, and dividing by @P@ divides the trace
  form by `@P@²`. Hence no zero divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides @atuple@
  exactly when it divides the @word@ components (`intCast_dvd_iff`).
* The @word@ conjugations as a `Fermat.Kummer.Conjugations @R@ @n@` (`conj@n@`).
* **The inequality of the means** `@n@@sn@·Nm² ≤ T@sn@` (`amgm`): the @word@ conjugates of `x²`
  are squares, with sum `T` and product `Nm²`, so by `Fermat.Kummer.isSumSq_amgm_@id@` the
  whole number `32³²·T@sk@·(T@sn@ − @n@@sn@Nm²)` is a sum of squares; a whole number that is a sum of
  squares is `≥ 0` (`Fermat.Kummer.Conjugations.intCast_nonneg_of_isSumSq`), and `T > 0` unless
  `x = 0`.

All of this is classical: in the usual language these are the integers of the real subfield of
the field of @Pth@ roots of unity (the cyclic field of degree @word@ and conductor @P@), with
its norm and its trace form; that @P@ is the @nth@ power of a prime of norm @P@ there, up to
a unit, is the usual statement that @P@ is totally ramified.

## A note for proofs that use this file

Do not ask Lean to see by computation (`rfl`, or `exact` up to unfolding) that two products of
several numbers are equal when they are not written the same way: it then unfolds the rule of
multiplication, and for a product of @word@ factors (such as `prodConj`) it does not finish.
Rewrite to the same written form with `rw` or `simp only` (as in `conj@n@` below), or use `ring`
in `@R@` with the factors as atoms; `@r@` (components, then `ring`) is for identities with few
multiplications, and `decide +kernel` for identities between closed numbers.

A definition whose value is a product of six or more numbers needs
`set_option maxRecDepth @MAXREC@ in` in front of it (see `prodConj`); otherwise `rw` and
`simp only` with the name of the definition fail with "maximum recursion depth has been
reached". @HDEPTH@

@HSIGN@
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace @NS@
'''
A(HEADER)

# --- component lemmas
for i in I:
    A(f"@[simp] theorem zero_x{i} : (0 : @R@).x{i} = 0 := rfl")
for i in I:
    A(f"@[simp] theorem one_x{i} : (1 : @R@).x{i} = -1 := rfl")
for i in I:
    A(f"@[simp] theorem add_x{i} (x y : @R@) : (x + y).x{i} = x.x{i} + y.x{i} := rfl")
for i in I:
    A(f"@[simp] theorem neg_x{i} (x : @R@) : (-x).x{i} = -x.x{i} := rfl")
for i in I:
    A(f"@[simp] theorem sub_x{i} (x y : @R@) : (x - y).x{i} = x.x{i} - y.x{i} := rfl")

for c in I:
    terms = []
    for i in I:
        co = table[(i, i)][c]
        assert co in (-2, -1)
        t = f"x.x{i}{NB}*{NB}y.x{i}"
        if co == -2:
            terms.append(f"2{NB}*{NB}({t})" if i else f"-2{NB}*{NB}({t})")
        else:
            terms.append(t if i else f"-({t})")
    s = f"{NB}- ".join(terms)
    for i in I:
        for j in range(i + 1, n):
            co = table[(i, j)][c]
            assert co in (0, 1) and table[(j, i)][c] == co
            if co:
                s += f"{NB}+ (x.x{i}{NB}*{NB}y.x{j}{NB}+{NB}x.x{j}{NB}*{NB}y.x{i})"
    A(f"@[simp] theorem mul_x{c} (x y : @R@) :")
    A(wrap(f"    (x * y).x{c} = {s} := rfl", 6))
for i in I:
    A(f"@[simp] theorem natCast_x{i} (n : ℕ) : (n : @R@).x{i} = -(n : ℤ) := rfl")
for i in I:
    A(f"@[simp] theorem intCast_x{i} (n : ℤ) : (n : @R@).x{i} = -n := rfl")
# the components of the shift `shf` of `Core.lean`: needed already for the associativity
for i in I:
    A(f"@[simp] theorem shf_x{i} (x : @R@) : (shf x).x{i} = x.x{(i - 1) % n} := rfl")

BASE = ", ".join(names(p) for p in ("zero", "one", "add", "neg", "sub", "mul", "natCast",
                                    "intCast"))
A("")
A("/-- Reduce an identity between numbers to @word@ identities between integers. -/")
A('macro "@r@_ext" : tactic =>')
A("  `(tactic| (ext <;>")
A(wrap(f"    simp only [{BASE}]))", 6))
A("")
A("/-- **The shift is multiplicative.** (It is the conjugation `sh` below; the statement is "
  "needed")
A("before the ring is there, for the associativity of the product.) -/")
A("theorem shf_mul (x y : @R@) : shf (x * y) = shf x * shf y := by")
A(wrap(f"  ext <;> simp only [{names('shf')}, {names('mul')}] <;> ring", 4))
A(r'''
/-! The product is associative: @word@ identities between integer polynomials in @n3@ variables,
one for each component. Only the first is proved by `ring` @ASSOCNOTE@. The other @word1@ follow from it, because the shift is
multiplicative and moves the components: component @n1@ of a product is component 0 of the product
of the shifted numbers, component @n2@ is component @n1@ of it, and so on.

@ASSOCWHY@ -/
''')
if LIM["assoc_hb"]:
    A(f"set_option maxHeartbeats {LIM['assoc_hb']} in")
A("private theorem mul_assoc_x0 (x y z : @R@) : (x * y * z).x0 = (x * (y * z)).x0 := by")
A(wrap(f"  simp only [{names('mul')}]; ring", 4))
prev = 0
for c in range(n - 1, 0, -1):
    A("")
    A(f"private theorem mul_assoc_x{c} (x y z : @R@) : (x * y * z).x{c} = (x * (y * z)).x{c} "
      ":= by")
    A(f"  have h := mul_assoc_x{prev} (shf x) (shf y) (shf z)")
    A(f"  simp only [← shf_mul, shf_x{prev}] at h")
    A("  exact h")
    prev = c
A("")
A("/-- The product is associative. -/")
A("private theorem mul_assoc_aux (x y z : @R@) : x * y * z = x * (y * z) := by")
A("  ext")
for c in I:
    A(f"  · exact mul_assoc_x{c} x y z")
A(r'''
/-! The two laws of distribution and the commutativity of the product are declarations of their
own as well, @ASFOR3@ (for fourteen everything fitted into the instance).
@DISTRHB@ -/

private theorem left_distrib_aux (x y z : @R@) : x * (y + z) = x * y + x * z := by
  @r@_ext <;> ring

private theorem right_distrib_aux (x y z : @R@) : (x + y) * z = x * z + y * z := by
  @r@_ext <;> ring

private theorem mul_comm_aux (x y : @R@) : x * y = y * x := by
  @r@_ext <;> ring

instance : CommRing @R@ where
  add_assoc x y z := by @r@_ext <;> ring
  zero_add x := by @r@_ext <;> ring
  add_zero x := by @r@_ext <;> ring
  add_comm x y := by @r@_ext <;> ring
  neg_add_cancel x := by @r@_ext <;> ring
  sub_eq_add_neg x y := by @r@_ext <;> ring
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul x := by @r@_ext <;> ring
  mul_zero x := by @r@_ext <;> ring
  mul_assoc := mul_assoc_aux
  one_mul x := by @r@_ext <;> ring
  mul_one x := by @r@_ext <;> ring
  mul_comm := mul_comm_aux
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by @r@_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

-- stated with `ofNat(n)`, so that `simp only` finds them for the numerals `2`, `@P@`, …''')
for i in I:
    A(wrap(f"@[simp] theorem ofNat_x{i} (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : @R@).x{i} = "
           f"-ofNat(n){NB}:={NB}rfl", 4))
A("")
A("/-- Reduce an identity between numbers to @word@ identities between integers, unfolding "
  "numerals")
A("and powers as well, and prove them by `ring`. -/")
A('macro "@r@" : tactic =>')
A("  `(tactic| (ext <;>")
A(wrap(f"    simp only [pow_succ, pow_zero, {BASE}, {names('ofNat')}] <;> ring))", 6))
A("")
A("/-- **Multiplying by a whole number multiplies the @word@ components.** (The whole number "
  "`m`")
A("is the @tuple@ `(−m, …, −m)`, so this is a statement about the rule of multiplication.) -/")
A("theorem intCast_mul (m : ℤ) (x : @R@) :")
A(wrap("    (m : @R@) * x = ⟨" + ", ".join(f"m{NB}*{NB}x.x{i}" for i in I) + "⟩ := by", 6))
A("  @r@")
A("")
for i in I:
    A(f"@[simp] theorem intCast_mul_x{i} (m : ℤ) (x : @R@) : ((m : @R@) * x).x{i} = m * x.x{i} "
      ":= by")
    A("  rw [intCast_mul]")
A(r'''
/-- Different whole numbers are different @tuple@s. -/
instance : CharZero @R@ where
  cast_injective m n h := by
    have := congrArg @R@.x0 h
    simp only [natCast_x0] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → @R@) := by
  intro m n h
  have := congrArg @R@.x0 h
  simp only [intCast_x0] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : @R@) :
    (m : @R@) ∣ x ↔''')
A(wrap("      " + " ∧ ".join(f"m{NB}∣{NB}x.x{i}" for i in I) + " := by", 8))
A("  constructor")
A("  · rintro ⟨y, rfl⟩")
A(wrap(f"    simp only [{names('intCast_mul')}]", 6))
A(wrap("    exact ⟨" + ", ".join(f"⟨y.x{i},{NB}rfl⟩" for i in I) + "⟩", 6))
A(wrap("  · rintro ⟨" + ", ".join(f"⟨a{i},{NB}h{i}⟩" for i in I) + "⟩", 6))
A(wrap("    refine ⟨⟨" + ", ".join(f"a{i}" for i in I) + "⟩, ?_⟩", 6))
A("    rw [intCast_mul]")
A("    ext")
for i in I:
    A(f"    · exact h{i}")
A("")
A("theorem @pid@_dvd_iff (x : @R@) :")
A(wrap("    (@P@ : @R@) ∣ x ↔ " + " ∧ ".join(f"(@P@{NB}:{NB}ℤ){NB}∣{NB}x.x{i}" for i in I)
       + " := by", 6))
A("  have h := intCast_dvd_iff @P@ x")
A("  rwa [Int.cast_ofNat] at h")
A("")
A("/-! ### The special numbers -/")
A("")
for i in I:
    k = R.EXP[i]
    assert R.tk(k) == unit(i)
    A(f"/-- `t{SUB[k]} = ζ{SUP[k]} + ζ⁻{SUP[k] or '¹'}`, the basis number `e{i}`. -/")
    A(f"abbrev t{k} : @R@ := e{i}")
A("")
A("/-- `t_k` for `k` modulo @P@: `t₀ = 2` and `t_k = t_(@P@−k)`. -/")
A("def tk : Fin @P@ → @R@ :=")
A(wrap("  ![2, " + ", ".join(f"t{k}" for k in list(range(1, n + 1)) + list(range(n, 0, -1)))
       + "]", 4))
assert R.mul(R.tk(1), R.tk(1)) == R.add(R.tk(2), R.int(2))
assert R.mul(R.tk(1), R.tk(2)) == R.add(R.tk(3), R.tk(1))
assert R.mul(R.tk(n), R.tk(n)) == R.add(R.tk(1), R.int(2))
assert R.tk(*range(1, n + 1)) == R.int(-1)
A(r'''
/-! The table of multiplication, one row at a time: @P@ kernel computations of @P@ products each.
@TKWHY@ -/
''')
for k in range(P):
    A(f"private theorem tk_mul_row{k} : ∀ i : Fin @P@, i.val = {k} → ∀ j : Fin @P@,")
    A("    tk i * tk j = tk (i + j) + tk (i - j) := by decide +kernel")
A(r'''
/-- **The whole table of multiplication, checked**: `t_i · t_j = t_(i+j) + t_(i−j)` for all
indices modulo @P@ (@PP@ products). -/
theorem tk_mul : ∀ i j : Fin @P@, tk i * tk j = tk (i + j) + tk (i - j) := by
  intro i
  have hi := i.isLt''')
A(wrap("  have h : " + " ∨ ".join(f"i.val{NB}={NB}{k}" for k in range(P)) + " := by", 6))
A("    omega")
A(wrap("  rcases h with " + " | ".join(["h"] * P), 4))
for k in range(P):
    A(f"  · exact tk_mul_row{k} i h")
A(r'''
theorem tk_neg : ∀ i : Fin @P@, tk (-i) = tk i := by decide +kernel

theorem t1_sq : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t3 + t1 := by decide
theorem t@n@_sq : t@n@ * t@n@ = t1 + 2 := by decide
theorem t_sum :''')
A(wrap("    " + " + ".join(f"t{k}" for k in range(1, n + 1)) + f"{NB}={NB}-1 := by", 6))
A(r'''  decide

/-- Every number is `x0·e0 + x1·e1 + … + x@n1@·e@n1@`. -/
theorem eq_components (x : @R@) :''')
A(wrap("    x = " + " + ".join(f"(x.x{i}{NB}:{NB}@R@){NB}*{NB}e{i}" for i in I) + " := by", 6))
ES = ", ".join(f"e{i}" for i in I)
A(wrap(f"  ext <;> simp only [{ES}, {names('add')}, {names('intCast_mul')}] <;> ring", 4))
A("")
A("/-! ### The conjugation -/")
A("")
A(r'''
/-- The conjugation `ζ ↦ ζ@sg@`: the cyclic shift
`(x0, …, x@n1@) ↦ @SHIFT@`.
Its underlying function is `shf` of `Core.lean`. -/
def sh : @R@ →+* @R@ where
  toFun := shf
  map_one' := by decide
  map_zero' := by decide''')
A(wrap(f"  map_add' x y := by ext <;> simp only [{names('shf')}, {names('add')}]", 4))
A("  map_mul' := shf_mul")
A("")
A("theorem sh_eq_shf (x : @R@) : sh x = shf x := rfl")
A("")
for i in I:
    A(f"@[simp] theorem sh_x{i} (x : @R@) : (sh x).x{i} = x.x{(i - 1) % n} := rfl")
A("")
for i in I:
    assert R.sh(unit(i)) == unit((i + 1) % n)
    A(f"theorem sh_e{i} : sh e{i} = e{(i + 1) % n} := by decide")
A(r'''
/-- @gdoc@: it takes `t_k` to `t_(@g@k)`. -/
theorem sh_tk : ∀ k : Fin @P@, sh (tk k) = tk (@g@ * k) := by decide +kernel

/-- @Word@ shifts are the identity. -/''')
A(wrap(f"theorem sh_@id@ (x : @R@) : {S(n)}{NB}={NB}x := rfl", 4))
A(r'''
theorem sh_intCast (n : ℤ) : sh (n : @R@) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h''')
A(wrap(f"  have := congrArg (fun z => {S(n - 1, 'z')}) h", 4))
A("  simpa only [sh_@id@] using this")
A(r'''
/-- A number fixed by the shift is a whole number: its @word@ components are equal. -/
theorem eq_intCast_of_sh_eq {z : @R@} (h : sh z = z) : z = ((-z.x0 : ℤ) : @R@) := by''')
for i in range(1, n):
    A(f"  have h{i} := congrArg @R@.x{i} h")
A(wrap(f"  simp only [{names('sh', 1)}] at{NB}" + NB.join(f"h{i}" for i in range(1, n)), 4))
A(wrap(f"  ext <;> simp only [{names('intCast')}] <;> omega", 4))
A("")
A("/-! ### The trace form -/")
A("")
SQ = " + ".join(f"x.x{i}{NB}^{NB}2" for i in I)
SM = " + ".join(f"x.x{i}" for i in I)
N2 = f"(2{NB}:{NB}ℕ)"
SQN = " + ".join(f"x.x{i}{NB}^{NB}{N2}" for i in I)
PAIRS = " + ".join(f"(x.x{i}{NB}-{NB}x.x{j}){NB}^{NB}{N2}" for i in I for j in range(i + 1, n))
A("/-- The trace form of `Core.lean` (the sum of the squares of the @word@ conjugates, as a "
  "form in")
A("the components), written with squares. -/")
A("theorem T_eq (x : @R@) :")
A(wrap(f"    T x = @P@ * ({SQ}) - 2 * ({SM}) ^ 2 := by", 8))
A("  simp only [T]; ring")
A("")
A("@SUMSQDOC@")
A("theorem T_eq_sumSq (x : @R@) :")
A(wrap(f"    T x = {SQN} +", 6))
A(wrap(f"      2 * ({PAIRS}) := by", 8))
A("  simp only [T]; ring")
A(r'''
theorem T_nonneg (x : @R@) : 0 ≤ T x := by
  rw [T_eq_sumSq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = @n@ := by decide

/-- The trace form is at least the sum of the squares of the components. (A step of its own,
@ASFOR3@ and unlike for fourteen: with the @npairs@ squares of differences among its
hypotheses, each of the @word@ uses of `linarith` below would be expensive.) -/
private theorem sumSq_le_T (x : @R@) :''')
A(wrap(f"    {SQ} ≤ T{NB}x := by", 6))
A(r'''  rw [T_eq_sumSq]
  exact le_add_of_nonneg_right (by positivity)

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : @R@) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hS := sumSq_le_T x
    rw [h] at hS''')
for i in I:
    A(f"    have h{i} := sq_nonneg x.x{i}")
for i in I:
    A(f"    have e{i} : x.x{i} ^ 2 = 0 := by linarith")
A("    ext")
for i in I:
    A(f"    · exact pow_eq_zero_iff two_ne_zero |>.mp e{i}")
A(r'''  · rintro rfl
    exact T_zero

theorem T_pos {x : @R@} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : @R@) : T (sh x) = T x := by''')
A(wrap(f"  simp only [T, {names('sh')}]; ring", 4))
A("")
A("theorem T_neg (x : @R@) : T (-x) = T x := by")
A(wrap(f"  simp only [T, {names('neg')}]; ring", 4))
A("")
A("theorem T_intCast (n : ℤ) : T (n : @R@) = @n@ * n ^ 2 := by")
A(wrap(f"  simp only [T, {names('intCast')}]; ring", 4))
A("")
A("theorem T_intCast_mul (m : ℤ) (x : @R@) : T ((m : @R@) * x) = m ^ 2 * T x := by")
A(wrap(f"  simp only [T, {names('intCast_mul')}]", 4))
A("  ring")
A("")
A("/-- **The form `T` is the trace of the square**: the @word@ conjugates of `x²` add up to "
  "`T x`.")
A("(The sum is fixed by the shift, so it is a whole number, minus its first component; only "
  "that")
A("component is computed. @TRWHY@) -/")
A("theorem tr_sq (x : @R@) :")
TRSUM = " + ".join(S(k, "x * x") for k in I)
A(wrap(f"    {TRSUM} = ((T{NB}x{NB}:{NB}ℤ){NB}:{NB}@R@) := by", 6))
A("  refine (eq_intCast_of_sh_eq ?_).trans ?_")
A("  · simp only [map_add, sh_@id@]; ring")
A("  · congr 1")
A(wrap(f"    simp only [T, add_x0, sh_x0, {names('sh', 2)}, {names('mul')}]", 6))
A("    ring")
A("")
A("/-! ### The norm -/")
A("")
PROD = " * ".join(S(k) for k in I)
ADJ = " * ".join(S(k) for k in range(1, n))
A(r'''-- `maxRecDepth`: when Lean prepares the unfolding lemma of a definition (for `rw [prodConj]`,
-- `simp only [prodConj]`) it compares the two sides with the rule of multiplication unfolded;
-- for a product of six or more numbers that is nested deeper than the default limit allows
-- @DEPTHNOTE@
set_option maxRecDepth @MAXREC@ in
/-- The product of the @word@ conjugates of a number. -/
def prodConj (x : @R@) : @R@ :=''')
A(wrap(f"  {PROD}", 4))
A(r'''
theorem prodConj_mul (x y : @R@) : prodConj (x * y) = prodConj x * prodConj y := by
  simp only [prodConj, map_mul]; ring

theorem prodConj_sh (x : @R@) : prodConj (sh x) = prodConj x := by
  simp only [prodConj, sh_@id@]; ring

@NEGDOC@
theorem prodConj_neg (x : @R@) : prodConj (-x) = @NEGRHS@ := by
  simp only [prodConj, map_neg]; ring

/-- The product of the @word@ conjugates is fixed by the conjugation. -/
theorem sh_prodConj (x : @R@) : sh (prodConj x) = prodConj x := by
  simp only [prodConj, map_mul, sh_@id@]; ring

/-- The norm: the product of the @word@ conjugates, which is a whole number. No form of
degree @word@ is written down: the product is fixed by the shift, so its @word@ components
are equal, and the norm is minus the first of them (the whole number `n` is the @tuple@
`(−n, …, −n)`). -/
def Nm (x : @R@) : ℤ := -(prodConj x).x0

/-- **The norm is the product of the @word@ conjugates.** -/
theorem prodConj_eq_Nm (x : @R@) : prodConj x = ((Nm x : ℤ) : @R@) :=
  eq_intCast_of_sh_eq (sh_prodConj x)

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : @R@) : Nm (x * y) = Nm x * Nm y := by
  apply intCast_injective
  rw [Int.cast_mul, ← prodConj_eq_Nm, ← prodConj_eq_Nm, ← prodConj_eq_Nm, prodConj_mul]

theorem Nm_zero : Nm 0 = 0 := by decide +kernel
theorem Nm_one : Nm 1 = 1 := by decide +kernel''')
for i in I:
    nm = R.norm(unit(i))
    assert nm == NME[i]
    A(f"theorem Nm_e{i} : Nm e{i} = {nm} := by decide +kernel")
A(r'''
theorem Nm_sh (x : @R@) : Nm (sh x) = Nm x := by
  simp only [Nm, prodConj_sh]

@NMNEGDOC@
theorem Nm_neg (x : @R@) : Nm (-x) = @NMNEGRHS@ := by
  simp only [Nm, @NMNEGSIMP@]

theorem Nm_intCast (n : ℤ) : Nm (n : @R@) = n ^ @n@ := by
  apply intCast_injective
  rw [← prodConj_eq_Nm, Int.cast_pow]
  simp only [prodConj, sh_intCast]
  ring

theorem Nm_intCast_mul (m : ℤ) (x : @R@) : Nm ((m : @R@) * x) = m ^ @n@ * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : @R@) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : @R@} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

set_option maxRecDepth @MAXREC@ in
/-- The product of the other @word1@ conjugates: `x · adj x = Nm x`. -/
def adj (x : @R@) : @R@ :=''')
A(wrap(f"  {ADJ}", 4))
A(r'''
theorem mul_adj (x : @R@) : x * adj x = ((Nm x : ℤ) : @R@) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : @R@) : Nm (adj x) = Nm x ^ @n1@ := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-- Congruent numbers have congruent products of conjugates. -/
theorem prodConj_sub_dvd (m : ℤ) {x y : @R@} (h : (m : @R@) ∣ x - y) :
    (m : @R@) ∣ prodConj x - prodConj y := by
  have hs : ∀ {u v : @R@}, (m : @R@) ∣ u - v → (m : @R@) ∣ sh u - sh v := by
    intro u v huv
    have := map_dvd sh huv
    rwa [sh_intCast, map_sub] at this
  have h1 := hs h''')
for i in range(2, n):
    A(f"  have h{i} := hs h{i - 1}")
A("  simp only [prodConj]")
nest = "h"
for i in range(1, n):
    nest = f"(dvd_mul_sub_mul{NB if i == 1 else ' '}{nest}{NB}h{i})"
A(wrap("  exact " + nest[1:-1], 4))
A(r'''
/-- **Congruent numbers have congruent norms.** -/
theorem Nm_sub_dvd (m : ℤ) {x y : @R@} (h : (m : @R@) ∣ x - y) : m ∣ Nm x - Nm y := by
  have h1 := prodConj_sub_dvd m h
  rw [prodConj_eq_Nm, prodConj_eq_Nm, ← Int.cast_sub, intCast_dvd_iff] at h1
  have h2 := h1.1
  rw [intCast_x0] at h2
  exact (dvd_neg).mp h2

@TOWERDOC@
theorem prodConj_eq_tower (x : @R@) :
    prodConj x =
@TOWER@ := by
  simp only [prodConj, map_mul]; ring

@NMFDOC@
theorem Nm_eq_nmf (x : @R@) : Nm x = nmf x := by
  unfold nmf
  simp only [← sh_eq_shf]
  rw [Nm, prodConj_eq_tower]

/-! ### The norm vanishes only at zero

@ASFOR2@, the descent goes through the prime
above @P@: the number `μ = 2 − t₁` of norm @P@, whose @nth@ power is @P@ times a unit. Modulo
`μ` every basis number is 2, so a number is congruent to twice the sum of its components, and
`μ` divides it exactly when @P@ divides that sum. (For six components the descent used the prime
2: an even norm forces even components. @TWO@ This is classical, recalled and neither proved nor used in this file; the
argument through `μ` is the one that works for every prime.) -/

/-- `μ = 2 − t₁`: a number of norm @P@. -/
@MUDEF@

theorem μ_eq : μ = 2 - t1 := by decide

theorem Nm_μ : Nm μ = @P@ := by decide +kernel
''')
ok, kap = R.divides(R.int(P), R.pow(mu, n))
assert ok and R.mul(R.int(P), kap) == R.pow(mu, n) and kap == KAPPA[P][0]
kapi = R.inverse(kap)
assert kapi == KAPPA[P][1]
assert R.mul(kap, kapi) == R.ONE
A("/-- The unit `μ@sn@/@P@`. -/")
A("def κ : @R@ :=")
A(wrap("  ⟨" + ", ".join(map(str, kap)) + "⟩", 4))
A("")
A("/-- The inverse of `κ`. -/")
A("def κi : @R@ :=")
A(wrap("  ⟨" + ", ".join(map(str, kapi)) + "⟩", 4))
A(r'''
theorem κ_mul_κi : κ * κi = 1 := by decide +kernel

/-- **@P@ is the @nth@ power of `μ`, up to a unit** (@P@ is totally ramified). -/
theorem μ_pow_@id@ : μ ^ @n@ = @P@ * κ := by decide +kernel

theorem @pid@_eq : (@P@ : @R@) = μ ^ @n@ * κi := by
  rw [μ_pow_@id@, mul_assoc, κ_mul_κi, mul_one]

theorem prime_@pid@ : Prime (@P@ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The sum of the @word@ components. -/''')
A(wrap(f"def sumc (x : @R@) : ℤ := {SM}", 2))
A(r'''
theorem sumc_zero : sumc 0 = 0 := by decide

/-- The sum of the components of a product: twice the product of the sums, up to a multiple
of @P@. -/
theorem sumc_mul (x y : @R@) :
    sumc (x * y) = 2 * sumc x * sumc y -''')
DOT = " + ".join(f"x.x{i}{NB}*{NB}y.x{i}" for i in I)
A(wrap(f"      @P@ * ({DOT}) := by", 8))
A(wrap(f"  simp only [sumc, {names('mul')}]", 4))
A("  ring")
A("")
A("theorem sumc_sh (x : @R@) : sumc (sh x) = sumc x := by")
A(wrap(f"  simp only [sumc, {names('sh')}]", 4))
A("  ring")
A(r'''
/-- Modulo @P@, the sum of the components of a product is twice the product of the sums. -/
theorem sumc_mul_modEq (x y : @R@) : sumc (x * y) ≡ 2 * sumc x * sumc y [ZMOD @P@] := by
  rw [Int.modEq_iff_dvd, sumc_mul]''')
A(wrap(f"  exact ⟨{DOT}, by{NB}ring⟩", 4))
A(r'''
/-- One step of the product of the conjugates: multiplying by a number with the same sum of
components as `x`. -/
theorem sumc_mul_modEq_step {a x y : @R@} {m : ℤ} (h : sumc a ≡ m [ZMOD @P@])
    (hy : sumc y = sumc x) : sumc (a * y) ≡ 2 * m * sumc x [ZMOD @P@] := by
  have h1 := sumc_mul_modEq a y
  rw [hy] at h1
  exact h1.trans ((h.mul_left 2).mul_right _)

/-- Modulo @P@, the sum of the components of the product of the @word@ conjugates of `x` is
`2@sn1@` times the @nth@ power of the sum of the components of `x`. -/
theorem sumc_prodConj (x : @R@) : sumc (prodConj x) ≡ 2 ^ @n1@ * sumc x ^ @n@ [ZMOD @P@] := by
  have s : ∀ y : @R@, sumc y = sumc x → sumc (sh y) = sumc x := fun y h => (sumc_sh y).trans h
  have s1 := s x rfl''')
for i in range(2, n):
    A(f"  have s{i} := s _ s{i - 1}")
nest = "(Int.ModEq.refl (sumc x))".replace(" ", NB)
for i in range(1, n):
    nest = f"(sumc_mul_modEq_step {nest} s{i})"
A(wrap("  have c := " + nest[1:-1], 4))
e = f"sumc{NB}x"
for i in range(1, n):
    e = f"2 * {e} * sumc{NB}x" if i == 1 else f"2 * ({e}) * sumc{NB}x"
A("  have e : 2 ^ @n1@ * sumc x ^ @n@ =")
A(wrap(f"      {e} := by", 8))
A("    ring")
A("  rw [prodConj, e]")
A("  exact c")
A("")
A("/-! Every basis number is congruent to 2 modulo `μ`. The @word@ quotients `(e_i − 2)/μ` "
  "were")
A("computed outside Lean (`experiments/path_x_real.py`); each identity is checked here. -/")
A("")
for i in I:
    ok, w = R.divides(mu, R.sub(unit(i), R.int(2)))
    # the quotient has the smaller of the two indices in each place
    assert ok and w == tuple(min(R.EXP[i], R.EXP[j]) for j in I)
    assert R.mul(mu, w) == R.sub(unit(i), R.int(2))
    A(wrap(f"theorem e{i}_sub_two : e{i} - 2 = μ * ⟨" + ", ".join(map(str, w))
           + f"⟩ := by{NB}decide", 4))
A(r'''
/-- **Modulo `μ` every number is twice the sum of its components** (every basis number is
congruent to 2, because `t_k − 2` is `t₁ − 2` times a number). -/
theorem μ_dvd_sub (x : @R@) : μ ∣ x - ((2 * sumc x : ℤ) : @R@) := by
  have e : x - ((2 * sumc x : ℤ) : @R@) =''')
A(wrap("      " + " + ".join(f"(x.x{i}{NB}:{NB}@R@){NB}*{NB}(e{i}{NB}-{NB}2)" for i in I)
       + " := by", 8))
A(wrap(f"    ext <;> simp only [sumc, {ES}, {names('add')}, {names('sub')}, {names('intCast')}, "
       f"{names('intCast_mul')}, {names('ofNat')}] <;> ring", 6))
A("  rw [e]")
for i in I:
    A(wrap(f"  have d{i} : μ ∣ (x.x{i} : @R@) * (e{i} - 2) := "
           f"(Dvd.intro{NB}_{NB}e{i}_sub_two.symm).mul_left{NB}_", 4))
nest = "d0"
for i in range(1, n):
    nest = f"(dvd_add{NB if i == 1 else ' '}{nest}{NB}d{i})"
A(wrap("  exact " + nest[1:-1], 4))
A(r'''
/-- `μ` divides a whole number exactly when @P@ does. -/
theorem μ_dvd_intCast (m : ℤ) : μ ∣ (m : @R@) ↔ (@P@ : ℤ) ∣ m := by
  constructor
  · intro h
    have h1 := Nm_dvd h
    rw [Nm_μ, Nm_intCast] at h1
    exact prime_@pid@.dvd_of_dvd_pow h1
  · rintro ⟨k, rfl⟩
    refine ⟨μ ^ @n1@ * κi * (k : @R@), ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, @pid@_eq]
    ring

/-- **`μ` divides a number exactly when @P@ divides the sum of its components.** -/
theorem μ_dvd_iff (x : @R@) : μ ∣ x ↔ (@P@ : ℤ) ∣ sumc x := by
  rw [dvd_iff_dvd_of_dvd_sub (μ_dvd_sub x), μ_dvd_intCast]
  omega

/-- A number of norm zero is divisible by `μ`. -/
theorem μ_dvd_of_Nm_eq_zero {x : @R@} (h : Nm x = 0) : μ ∣ x := by
  rw [μ_dvd_iff]
  have h0 : prodConj x = 0 := by rw [prodConj_eq_Nm, h, Int.cast_zero]
  have h1 := sumc_prodConj x
  rw [h0, sumc_zero, Int.modEq_iff_dvd, sub_zero] at h1
  have h2 : (@P@ : ℤ) ∣ sumc x ^ @n@ := by
    generalize sumc x ^ @n@ = t at h1
    omega
  exact prime_@pid@.dvd_of_dvd_pow h2

/-- A number of norm zero is divisible by every power of `μ`, with a quotient of norm zero. -/
theorem exists_μ_pow_mul (k : ℕ) :
    ∀ x : @R@, Nm x = 0 → ∃ y : @R@, x = μ ^ k * y ∧ Nm y = 0 := by
  induction k with
  | zero =>
    intro x h
    exact ⟨x, by rw [pow_zero, one_mul], h⟩
  | succ k ih =>
    intro x h
    obtain ⟨y, hx, hy⟩ := ih x h
    obtain ⟨z, hz⟩ := μ_dvd_of_Nm_eq_zero hy
    refine ⟨z, by rw [hx, hz, pow_succ, mul_assoc], ?_⟩
    rw [hz, Nm_mul, Nm_μ] at hy
    omega

/-- Descent: a number of norm zero is @P@ times a number of norm zero (it is divisible by
`μ@sn@`, which is @P@ times a unit), and the trace form of the quotient is smaller by the factor
`@P@²`. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : @R@, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨y, hx, hy⟩ := exists_μ_pow_mul @n@ x hN
    have hx' : x = ((@P@ : ℤ) : @R@) * (κ * y) := by
      rw [hx, μ_pow_@id@, Int.cast_ofNat, mul_assoc]
    have hN' : Nm (κ * y) = 0 := by rw [Nm_mul, hy, mul_zero]
    have hT' : T x = @P@ ^ 2 * T (κ * y) := by rw [hx', T_intCast_mul]
    have h0 := T_nonneg (κ * y)
    have hz : κ * y = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      omega
    rw [hx', hz, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : @R@) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : @R@} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; units -/

instance : Nontrivial @R@ := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors @R@ where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain @R@ := NoZeroDivisors.to_isDomain @R@

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : @R@) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : @R@) * Nm ((u⁻¹ : @R@ˣ) : @R@) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The @word@ conjugations -/
''')


def univ(kind, sym, cls):
    """`Fin.prod_univ_eight` of Mathlib carried up to n indices, one at a time."""
    nm = "prod" if kind == "product" else "sum"
    A(f"/-- A {kind} over @word@ indices, written out (Mathlib stops at eight). -/")
    A(f"theorem {nm}_univ_@id@ {{M : Type*}} [{cls} M] (f : Fin @n@ → M) :")
    A(f"    {sym} i, f i =")
    op = "*" if kind == "product" else "+"
    A(wrap("      " + f" {op} ".join(f"f{NB}{i}" for i in I) + " := by", 8, 96))
    steps = [f"Fin.{nm}_univ_castSucc"] * (n - 8) + [f"Fin.{nm}_univ_eight"]
    rows = [", ".join(steps[lo:lo + 3]) for lo in range(0, len(steps), 3)]
    A("  rw [" + ",\n    ".join(rows) + "]")
    A("  rfl")
    A("")


univ("product", "∏", "CommMonoid")
univ("sum", "∑", "AddCommMonoid")
A(r'''/-- The @word@ conjugations: the powers of the shift. -/
def conjs : Fin @n@ → @R@ →+* @R@ :=''')


def comp(k):
    if k == 0:
        return f"RingHom.id{NB}@R@"
    s = "sh"
    for _ in range(k - 1):
        s = f"sh.comp{NB}({s})" if "comp" in s else f"sh.comp{NB}{s}"
    return s


def comp_line(k):
    """The deepest compositions are longer than a line: they get lines of their own."""
    c = comp(k)
    if len(c) < 90:
        return c
    parts = c.split(NB)
    rows = [NB.join(parts[lo:lo + 8]) for lo in range(0, len(parts), 8)]
    return "\n    " + "\n      ".join(rows)


A(wrap("  ![" + ", ".join(comp_line(k) for k in I) + "]", 4))
A("")
WORD = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen",
        "nineteen", "twenty"][:n]
for k in I:
    A(wrap(f"@[simp] theorem conjs_{WORD[k]} (x : @R@) : conjs {k} x = {S(k)}{NB}:={NB}rfl", 4))
CJ = ", ".join(f"conjs_{w}" for w in WORD)
A(r'''
/-- The @word@ conjugations, the norm and the trace form, in the form used by
`Fermat/Kummer/Conjugations.lean`. -/
def conj@n@ : Fermat.Kummer.Conjugations @R@ @n@ where
  σ := conjs
  N := Nm
  norm_eq a := by''')
A(wrap(f"    rw [prod_univ_@id@, {CJ}, ←{NB}prodConj_eq_Nm{NB}a, prodConj]", 6))
A("  tr_sq_nonneg x := ⟨T x, T_nonneg x, by")
A(wrap(f"    rw [sum_univ_@id@, {CJ}, tr_sq]⟩", 6))
A(r'''
@[simp] theorem conj@n@_N (x : @R@) : conj@n@.N x = Nm x := rfl
@[simp] theorem conj@n@_σ (i : Fin @n@) : conj@n@.σ i = conjs i := rfl

/-! ### The inequality of the means -/

/-- **The inequality of the means**: `@n@@sn@·Nm² ≤ T@sn@`. Read with real numbers: the product of
the squares of the @word@ conjugates is at most the @nth@ power of their mean. Here: the
@word@ conjugates of `x²` are squares, with sum `T x` and product `Nm x ^ 2`, so
`32³²·T@sk@·(T@sn@ − @n@@sn@·Nm²)` is a sum of squares (`Fermat.Kummer.isSumSq_amgm_@id@`); it is a
whole number, and a whole number that is a sum of squares is not negative. If `T x > 0` the
factors `32³²` and `T@sk@` are divided out; otherwise `x = 0` and both sides are zero. -/
theorem amgm (x : @R@) : @n@ ^ @n@ * Nm x ^ 2 ≤ T x ^ @n@ := by
  have h0 : IsSumSq (x * x) := .mul_self x''')
for i in range(1, n):
    A(f"  have h{i} := Fermat.Kummer.isSumSq_map sh h{i - 1}")
A(wrap("  have h := Fermat.Kummer.isSumSq_amgm_@id@ " + " ".join(f"h{i}" for i in I), 4))
PRSQ = " * ".join(S(k, "x * x") for k in I)
A(wrap(f"  have hp : {PRSQ} =", 6))
A(r'''      ((Nm x ^ 2 : ℤ) : @R@) := by
    have e := prodConj_eq_Nm (x * x)
    rw [Nm_mul] at e
    rw [pow_two]
    exact e
  have e : 32 ^ 32 * (((T x : ℤ) : @R@) ^ @k@ *
      (((T x : ℤ) : @R@) ^ @n@ - @n@ ^ @n@ * ((Nm x ^ 2 : ℤ) : @R@))) =
      ((32 ^ 32 * (T x ^ @k@ * (T x ^ @n@ - @n@ ^ @n@ * Nm x ^ 2)) : ℤ) : @R@) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [tr_sq, hp, e] at h
  have h@n@ := conj@n@.intCast_nonneg_of_isSumSq (by norm_num) h
  rcases (T_nonneg x).eq_or_lt with hT | hT
  · have hx : x = 0 := (T_eq_zero_iff x).mp hT.symm
    rw [hx, Nm_zero, T_zero]
    norm_num
  · have hm : 0 ≤ T x ^ @k@ * (T x ^ @n@ - @n@ ^ @n@ * Nm x ^ 2) :=
      nonneg_of_mul_nonneg_right h@n@ (by norm_num)
    have hd : 0 ≤ T x ^ @n@ - @n@ ^ @n@ * Nm x ^ 2 :=
      nonneg_of_mul_nonneg_right hm (pow_pos hT @k@)
    exact sub_nonneg.mp hd

end @NS@

#print axioms @NS@.instCommRing@R@
#print axioms @NS@.prodConj_eq_Nm
#print axioms @NS@.Nm_eq_nmf
#print axioms @NS@.Nm_eq_zero_iff
#print axioms @NS@.amgm''')

txt = "\n".join(L) + "\n"
assert NB not in txt and "@" not in txt.replace("@[", ""), "a place `@name@` was left"


# --- the comments are broken into lines again when the words are not those of 37
def greedy(words, first, indent, width=100):
    # a short piece of code between backticks is not broken
    joined, cur = [], None
    for w in words:
        cur = w if cur is None else cur + NB + w
        if cur.count("`") % 2 == 0 or len(cur) > 60:
            joined.extend(cur.split(NB) if cur.count("`") % 2 else [cur])
            cur = None
    if cur is not None:
        joined.extend(cur.split(NB))
    out, line = [], first + joined[0]
    for w in joined[1:]:
        if len(line) + 1 + len(w) > width:
            out.append(line)
            line = indent + w
        else:
            line += " " + w
    out.append(line)
    return [l.replace(NB, " ") for l in out]


def flow(lines, indent):
    lead = len(lines[0]) - len(lines[0].lstrip(" "))
    words = " ".join(l.strip(" ") for l in lines).split(" ")
    return greedy(words, " " * lead, indent)


def reflow(text):
    """Break the lines of the comments again, greedily, at 100 columns: block comments (a
    paragraph at a time; a line that begins with `* ` begins an item, whose further lines are
    indented by two; headings and lines indented by four or more are kept) and runs of `-- `."""
    src = text.split("\n")
    out, i = [], 0
    while i < len(src):
        l = src[i]
        if l.startswith("/--") or l.startswith("/-!"):
            j = i
            while not src[j].endswith("-/"):
                j += 1
            item, ind = [], ""
            for b in src[i:j + 1]:
                if b in ("", "/-!", "-/") or b.startswith("#") or b.startswith("    "):
                    if item:
                        out.extend(flow(item, ind))
                    item = []
                    out.append(b)
                elif b.startswith("* "):
                    if item:
                        out.extend(flow(item, ind))
                    item, ind = [b], "  "
                else:
                    if not item:
                        ind = ""
                    item.append(b)
            if item:
                out.extend(flow(item, ind))
            i = j + 1
        elif l.startswith("-- "):
            j = i
            while j < len(src) and src[j].startswith("-- "):
                j += 1
            out.extend(flow([src[i]] + [x[3:] for x in src[i + 1:j]], "-- "))
            i = j
        else:
            out.append(l)
            i += 1
    return "\n".join(out)


if not MODEL:
    txt = reflow(txt)
lines = txt.splitlines()
default = os.path.join(ROOT, DIR, "Basic.lean")
if CHECK:
    with open(default, encoding="utf8") as f:
        old = f.read()
    if old == txt:
        print(f"{default}: the same, byte for byte ({len(lines)} lines)")
    else:
        d = list(difflib.unified_diff(old.split("\n"), txt.split("\n"), "file", "generator",
                                      lineterm="", n=0))
        print(f"{default}: DIFFERENT ({len(d)} lines of difference)")
        print("\n".join(d[:200]))
        sys.exit(1)
else:
    if len(ARGS) > 1:
        out = ARGS[1]
    elif MODEL:
        sys.exit("37: name an output file, or use --check (the file for 37 belongs to "
                 "tools/gen_eighteen_basic.py)")
    else:
        out = default
    with open(out, "w", encoding="utf8") as f:
        f.write(txt)
    print(out, len(lines), "lines; longest", max(len(l) for l in lines))
for k, l in enumerate(lines, 1):
    if len(l) > 100:
        print("LONG", k, len(l), l[:60])
