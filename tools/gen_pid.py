#!/usr/bin/env python3
"""Unique factorisation for the numbers built from a p-th root of unity, as Lean files.

Runs experiments/path_s_principal.gp (PARI/GP) for the exponent p and writes

    Fermat/<Name>/Primes<k>.lean   one theorem per prime q on the list: a principal prime
                                   factor of q, from polynomial identities
    Fermat/<Name>/PID.lean         Minkowski's bound, the primes not on the list, and the
                                   theorem `pid`: every ideal is principal
    Fermat/<Name>/Main.lean        Case II and Fermat's Last Theorem for the exponent p

Nothing computed here is trusted: Lean re-checks every identity, the bound, and the two finite
statements about the remaining primes. The general theorems the files apply are in
Fermat/Kummer/PrincipalPrime.lean and Fermat/Kummer/ClassNumber.lean.

Usage:  python3 tools/gen_pid.py 13 Thirteen [--chunk 20]
(needs `gp` on the PATH, and Fermat/<Name>/Units.lean from tools/gen_unit_cert.py)
"""
import os
import subprocess
import sys
from fractions import Fraction
from math import factorial, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def run_gp(p):
    script = open(os.path.join(ROOT, "experiments", "path_s_principal.gp")).read()
    res = subprocess.run(["gp", "-q", "--default", "colors=no"], input=f"p = {p}\n" + script,
                         capture_output=True, text=True)
    rows = []
    for line in res.stdout.splitlines():
        if " | " not in line:
            continue
        parts = [x.strip() for x in line.split("|")]
        q, f = int(parts[0]), int(parts[1])
        polys = [[int(x) for x in part.strip("[]").split(",")] for part in parts[2:]]
        rows.append((q, f, polys))
    if not rows:
        sys.exit("no data from gp:\n" + res.stdout + res.stderr)
    return rows


# --- exact checks of the data, before anything is written ------------------------------------
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def padd(a, b):
    n = max(len(a), len(b))
    r = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def check(p, q, polys):
    g, h, k, A, B, G, Q1, Q2, s, t = polys
    phi = [1] * p
    assert padd(pmul(g, h), pmul([q], k)) == phi, (q, "h1")
    assert padd(pmul(A, B), []) == padd([q], pmul(Q1, phi)), (q, "h2")
    assert padd(pmul(A, G), []) == padd(g, pmul(Q2, phi)), (q, "h3")
    assert padd(A, []) == padd(pmul([q], s), pmul(g, t)), (q, "h4")
    assert g[-1] == 1


# --- Lean text -------------------------------------------------------------------------------
def coeffs(v):
    return "(ofCoeffs [" + ", ".join(str(x) for x in v) + "])"


def literal(g):
    """A monic polynomial of degree >= 2 written with X and C."""
    d = len(g) - 1
    terms = []
    for i in range(d, -1, -1):
        a = g[i]
        if a == 0:
            continue
        if i == 0:
            terms.append(f"C {a}")
        else:
            xi = "X" if i == 1 else f"X ^ {i}"
            terms.append(xi if a == 1 else f"C {a} * {xi}")
    return " + ".join(terms)


def prime_theorem(p, q, f, polys):
    g, h, k, A, B, G, Q1, Q2, s, t = polys
    head = f"""/-- A principal prime factor of {q} (its norm is {q}{'' if f == 1 else '^' + str(f)}). -/
theorem principal_{q} (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] :
    ∃ P ∈ primesOver (span {{(({q} : ℕ) : ℤ)}}) (𝓞 K), Submodule.IsPrincipal P := by
"""
    args = "\n    ".join(coeffs(v) for v in (h, k, A, B, G, Q1, Q2, s, t))
    tail = """  all_goals
    simp only [ofCoeffs, cyclotomic_prime, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.cast_ofNat, map_neg, map_ofNat, map_one, map_zero]
    ring
"""
    if f == 1:
        c = -g[0]
        lit, monic, deg = f"X - C {c}", f"exact monic_X_sub_C {c}", f"exact natDegree_X_sub_C {c}"
    else:
        lit, monic, deg = literal(g), "monicity!", "compute_degree!"
    return head + f"""  refine exists_isPrincipal_mem_primesOver_of_orderOf (p := {p}) K {q} (by norm_num)
    ({lit})
    {args}
    ?_ {f} ?_ (by norm_num) (by decide +kernel) ?_ ?_ ?_ ?_
  · {monic}
  · {deg}
""" + tail


def minkowski(p, M):
    n = p - 1
    # sqrt(p) from above, to six decimals
    si = isqrt(p * 10**12) + 1
    s = Fraction(si, 10**6)
    assert s * s > p
    pi_lo = Fraction(3141592, 10**6)
    val = (4 / pi_lo) ** (n // 2) * Fraction(factorial(n), n**n) * p ** ((p - 3) // 2) * s
    if not val < M + 1:
        sys.exit(f"{p}: the rational bound {float(val)} is not below {M + 1}; sharpen the constants")
    sdec = f"{si // 10**6}.{si % 10**6:06d}"
    pw = p ** ((p - 3) // 2)
    return f"""/-- Minkowski's bound for the {p}th cyclotomic field is below {M + 1}. -/
theorem minkowski : (4 / Real.pi) ^ (({p} - 1) / 2) * (((({p} - 1).factorial : ℕ) : ℝ) /
    (({p} - 1 : ℕ) : ℝ) ^ ({p} - 1) * √((({p} : ℕ) : ℝ) ^ ({p} - 2))) < (({M} : ℕ) : ℝ) + 1 := by
  have hsqrt : √((({p} : ℕ) : ℝ) ^ ({p} - 2)) < {pw} * {sdec} := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : 4 / Real.pi < 4 / 3.141592 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d6
  have hpos : (0 : ℝ) < 4 / Real.pi := by positivity
  refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ hpos.le hpi.le _)
    (mul_le_mul_of_nonneg_left hsqrt.le (by positivity)) (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]
"""


def smallest_factor(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return None


def wrap_list(xs, width=96, indent="   "):
    out, line = [], indent
    for i, x in enumerate(xs):
        piece = str(x) + ("," if i + 1 < len(xs) else "")
        if len(line) + len(piece) + 1 > width:
            out.append(line.rstrip())
            line = indent
        line += piece + " "
    out.append(line.rstrip())
    return "\n".join(out)


def main():
    p = int(sys.argv[1])
    name = sys.argv[2]
    chunk = int(sys.argv[sys.argv.index("--chunk") + 1]) if "--chunk" in sys.argv else 20
    rows = run_gp(p)
    for q, f, polys in rows:
        check(p, q, polys)
    L = [q for q, _, _ in rows]
    n = p - 1
    # M: floor of Minkowski's bound, by exact comparison of squares: bound^2 = c^2 * p^(p-2)
    # with c = (4/pi)^(n/2) n!/n^n; use a generous decimal expansion of pi.
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    pi = Decimal("3.14159265358979323846264338327950288419716939937510582097494459")
    bound = (4 / pi) ** (n // 2) * Decimal(factorial(n)) / Decimal(n) ** n * Decimal(p ** (p - 2)).sqrt()
    M = int(bound)
    B = isqrt(M)
    assert (B + 1) ** 2 > M
    fac = []
    for j in range(M // p + 1):
        m = 1 + p * j
        if j == 0 or m in L:
            fac.append(0)
        else:
            d = smallest_factor(m)
            assert d is not None, f"{m} is prime, congruent to 1, and not on the list"
            fac.append(d)

    d = os.path.join(ROOT, "Fermat", name)
    os.makedirs(d, exist_ok=True)
    for old in os.listdir(d):
        if old.startswith("Primes") and old.endswith(".lean"):
            os.remove(os.path.join(d, old))
    nchunks = (len(rows) + chunk - 1) // chunk
    for c in range(nchunks):
        part = rows[c * chunk:(c + 1) * chunk]
        body = "\n".join(prime_theorem(p, q, f, polys) for q, f, polys in part)
        insts = "\n".join(f"instance fact_prime_{q} : Fact (Nat.Prime {q}) := ⟨by norm_num⟩"
                          for q, _, _ in part)
        with open(os.path.join(d, f"Primes{c + 1}.lean"), "w") as fh:
            fh.write(f"""import Fermat.Kummer.PrincipalPrime

/-!
# Principal prime factors for exponent {p}: primes {part[0][0]} to {part[-1][0]}

Generated by `tools/gen_pid.py {p} {name}`; change the generator, not this file.

For each prime `q` below: a monic `g` irreducible modulo `q` that divides the {p}th cyclotomic
polynomial modulo `q`, a polynomial `A` with `A(ζ)` generating the prime `(q, g(ζ))`, and the
cofactors of the four identities of `Fermat.Kummer.exists_isPrincipal_mem_primesOver`.
That `g` is irreducible modulo `q` follows from its degree being the order of `q` modulo {p}. The
data come from PARI/GP (`experiments/path_s_principal.gp`); Lean checks the identities.
-/

set_option linter.unusedSimpArgs false

namespace Fermat.{name}

open NumberField Polynomial Ideal Fermat.Kummer

instance fact_prime_{p}_{c + 1} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩

{insts}

{body}
/-- The primes of this file. -/
def list{c + 1} : List ℕ := [{", ".join(str(q) for q, _, _ in part)}]

theorem principal_list{c + 1} (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {{{p}}} ℚ K] :
    ∀ q ∈ list{c + 1}, ∃ P ∈ primesOver (span {{(q : ℤ)}}) (𝓞 K), Submodule.IsPrincipal P := by
  intro q hq
  simp only [list{c + 1}, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with {" | ".join(["rfl"] * len(part))}
  exacts [{", ".join(f"principal_{q} K" for q, _, _ in part)}]

end Fermat.{name}
""")

    imports = "\n".join(f"import Fermat.{name}.Primes{c + 1}" for c in range(nchunks))
    cases = " | ".join(["h"] * nchunks)
    exacts = ", ".join(f"principal_list{c + 1} K q h" for c in range(nchunks))
    lists = " ++ (".join(f"list{c + 1}" for c in range(nchunks)) + ")" * (nchunks - 1)
    if nchunks == 1:
        assemble = "  exact principal_list1 K q hq"
    else:
        assemble = f"""  simp only [smallNorm, List.mem_append] at hq
  rcases hq with {cases}
  exacts [{exacts}]"""
    with open(os.path.join(d, "PID.lean"), "w") as fh:
        fh.write(f"""import Fermat.Kummer.ClassNumber
{imports}

/-!
# Unique factorisation for the numbers with {p - 1} components (exponent {p})

Generated by `tools/gen_pid.py {p} {name}`; change the generator, not this file.

Every ideal of the ring of integers of the {p}th cyclotomic field is principal. Minkowski's
bound for the field is {str(bound)[:10]}…, so only primes up to {M} matter. Of these,
{len(L)} have prime factors of norm at most {M}: {", ".join(str(q) for q in L)}; each gets an
explicit generator (`Primes*.lean`). The prime above {p} is `(ζ - 1)`. Every other prime up
to {M} has prime factors of norm above {M}.

Classical (class number one; Minkowski's bound from Mathlib). Not a tool Fermat had.
-/

set_option linter.unusedSimpArgs false

namespace Fermat.{name}

open NumberField Ideal Fermat.Kummer

/-- The primes up to {M} with a prime factor of norm at most {M}. -/
def smallNorm : List ℕ :=
  {lists}

/-- For `j ≥ 1`: a proper divisor of `1 + {p}·j`, or `0` if that number is on the list. -/
def facTab : List ℕ :=
  [
{wrap_list(fac)}]

theorem hlen : {M} / {p} + 1 ≤ facTab.length := by decide +kernel

theorem hfac : checkFrom {p} smallNorm 0 facTab = true := by decide +kernel

theorem hsmall : ∀ q < {B} + 1, q ≠ {p} → SmallGood {p} {M} smallNorm q := by
  decide +kernel

{minkowski(p, M)}
/-- **The numbers with {p - 1} components have unique factorisation**: every ideal of the ring
of integers of the {p}th cyclotomic field is principal. -/
theorem pid (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  refine pid_of_certificates {p} K {M} minkowski smallNorm ?_
    (other_primes {p} {M} smallNorm {B} (by norm_num) facTab hlen hfac hsmall)
  intro q hq
{assemble}

end Fermat.{name}

#print axioms Fermat.{name}.pid
""")

    with open(os.path.join(d, "Main.lean"), "w") as fh:
        fh.write(f"""import Fermat.Kummer.CaseII
import Fermat.{name}.PID
import Fermat.{name}.Units

/-!
# Exponent {p}

Generated by `tools/gen_pid.py {p} {name}`; change the generator, not this file.

The three parts, for the numbers with {p - 1} whole-number components built from a {p}th root
of unity (Mathlib's ring of integers of the cyclotomic field):

* unique factorisation (`Fermat.{name}.pid`);
* the lemma on units (`Fermat.{name}.Units.kummer_lemma`);
* the descent (`Fermat.Kummer.caseII_of_cyclotomic`), which gives Case II.

Case I for {p} was already known here, by Sophie Germain's method.

This is not a proof with Fermat's tools: it is Kummer's proof (1847–1850) for a regular prime
whose numbers have unique factorisation, with Minkowski's bound and Dirichlet's unit theorem
taken from Mathlib.
-/

open NumberField

namespace Fermat.{name}

/-- **Case II for the exponent {p}.** -/
theorem caseII : CaseII {p} := by
  have : IsCyclotomicExtension {{{p}}} ℚ (CyclotomicField {p} ℚ) := by
    convert CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := {p}) (K := ℚ)
    exact Subsingleton.elim _ _
  have := pid (CyclotomicField {p} ℚ)
  exact Kummer.caseII_of_cyclotomic (p := {p}) (by norm_num) (CyclotomicField {p} ℚ)
    (fun u h => Units.kummer_lemma u h)

/-- **Fermat's Last Theorem for the exponent {p}.** -/
theorem fermatLastTheorem : FermatLastTheoremFor {p} :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII

end Fermat.{name}

#print axioms Fermat.{name}.fermatLastTheorem
""")
    print(f"p = {p}: bound {str(bound)[:12]}, M = {M}, B = {B}, {len(L)} primes on the list "
          f"({nchunks} file(s)), table of {len(fac)} entries")


if __name__ == "__main__":
    main()
