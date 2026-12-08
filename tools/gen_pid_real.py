#!/usr/bin/env python3
"""Unique factorisation for the REAL numbers built from a p-th root of unity, as Lean files.

The real descent (Fermat/Kummer/RealDescent.lean, RealCyclotomic.lean) needs unique
factorisation only for the numbers built from zeta + 1/zeta. This script runs
experiments/path_t_principal.gp (PARI/GP) for the exponent p and writes

    Fermat/<Name>/RealPrimes<k>.lean  one theorem per prime q on the list: a principal prime
                                      factor of q among the real numbers
    Fermat/<Name>/RealPID.lean        Minkowski's bound for the real numbers, the primes not on
                                      the list, and `Real.pid`: every ideal is principal
    Fermat/<Name>/RealMain.lean       Case II and Fermat's Last Theorem for the exponent p

Nothing computed here is trusted: Lean re-checks every identity, the bound, and the finite
statements about the remaining primes. The general theorems the files apply are in
Fermat/Kummer/RealPrincipalPrime.lean and Fermat/Kummer/RealClassNumber.lean.

Usage:  python3 tools/gen_pid_real.py 23 TwentyThree [--chunk 20] [--suffix "'"]
(needs `gp` on the PATH, and Fermat/<Name>/Units.lean from tools/gen_unit_cert.py;
`--suffix` is appended to the names `caseII` and `fermatLastTheorem`, for an exponent that
already has them from tools/gen_pid.py)
"""
import os
import subprocess
import sys
from fractions import Fraction
from math import factorial, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from gen_pid import pmul, padd, coeffs, smallest_factor, wrap_list  # noqa: E402


def run_gp(p):
    script = open(os.path.join(ROOT, "experiments", "path_t_principal.gp")).read()
    res = subprocess.run(["gp", "-q", "--default", "colors=no"], input=f"p = {p}\n" + script,
                         capture_output=True, text=True)
    rows = []
    for line in res.stdout.splitlines():
        if " | " not in line or line.startswith("#"):
            continue
        parts = [x.strip() for x in line.split("|")]
        q, f, typ = int(parts[0]), int(parts[1]), int(parts[2])
        polys = [[int(x) for x in part.strip("[]").split(",")] for part in parts[3:]]
        rows.append((q, f, typ, polys))
    if "class number of the real system 1" not in res.stdout:
        sys.exit("no data from gp, or the class number is not 1:\n" + res.stdout + res.stderr)
    return rows


def literal(g):
    """A monic polynomial of degree >= 2 written with X and C (negative coefficients allowed)."""
    d = len(g) - 1
    terms = []
    for i in range(d, -1, -1):
        c = g[i]
        if c == 0:
            continue
        cc = f"C {c}" if c >= 0 else f"C ({c})"
        if i == 0:
            terms.append(cc)
        else:
            xi = "X" if i == 1 else f"X ^ {i}"
            terms.append(xi if c == 1 else f"{cc} * {xi}")
    return " + ".join(terms)


def sym(p, a):
    """The polynomial sum a_k (x^k + x^(p-k)), k = 0..len(a)-1, as a coefficient list."""
    r = [0] * (p + 1)
    for k, c in enumerate(a):
        r[k] += c
        r[p - k] += c
    return padd(r, [])


def check(p, q, typ, polys):
    if typ == 3:
        g, h, k, a, B, G, Q1, Q2, s, t, U, V, W = polys
        ruw = None
    else:
        g, h, k, a, B, G, Q1, Q2, s, t, ruw = polys
    phi = [1] * p
    A = sym(p, a)
    assert a[0] == 0 and len(a) == (p - 1) // 2 + 1
    assert g[-1] == 1
    assert padd(pmul(g, h), pmul([q], k)) == phi, (q, "h1")
    assert padd(pmul(A, B), []) == padd([q], pmul(Q1, phi)), (q, "h2")
    assert padd(A, []) == padd(pmul([q], s), pmul(g, t)), (q, "h4")
    if typ == 1:
        assert padd(pmul(A, G), []) == padd(g, pmul(Q2, phi)), (q, "h3")
    elif typ == 3:
        gr = g[::-1]
        assert padd(pmul(A, G), []) == padd(pmul(g, gr), pmul(Q2, phi)), (q, "h3")
        assert padd(padd(pmul([q], U), pmul(g, V)), pmul(gr, W)) == [1], (q, "h5")
    else:
        r, u, w = ruw
        assert g == [-r, 1]
        gb = [-r] + [0] * (p - 2) + [1]
        assert padd(pmul(A, G), []) == padd(pmul(g, gb), pmul(Q2, phi)), (q, "h3")
        assert u * q + w * (1 - r * r) == 1, (q, "h5")


TAIL = """  all_goals
    simp only [symPoly, symPolyAux, ofCoeffs, cyclotomic_prime, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_ofNat, map_neg, map_ofNat, map_one, map_zero, zero_add,
      Nat.reduceAdd, Nat.reduceSub]
    ring
"""


def prime_theorem(p, q, f, typ, polys):
    if typ == 3:
        g, h, k, a, B, G, Q1, Q2, s, t, U, V, W = polys
    else:
        g, h, k, a, B, G, Q1, Q2, s, t, ruw = polys
    lst = "[" + ", ".join(str(x) for x in a) + "]"
    head = f"""/-- A principal prime factor of {q} among the real numbers (its norm is \
{q}{'' if f == 1 else '^' + str(f)}). -/
theorem principal_{q} (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] :
    ∃ P ∈ primesOver (span {{(({q} : ℕ) : ℤ)}}) (𝓞 (maximalRealSubfield K)),
      Submodule.IsPrincipal P := by
"""
    args = "\n    ".join(coeffs(v) for v in (h, k, B, G, Q1, Q2, s, t))
    if typ == 1:
        d = len(g) - 1
        return head + f"""  refine exists_isPrincipal_mem_primesOver_real (p := {p}) K (by norm_num) {q} (by norm_num)
    ({literal(g)})
    {args}
    {lst} (by decide) ?_ {d} ?_ (by norm_num) (by decide +kernel) ?_ ?_ ?_ ?_
  · monicity!
  · compute_degree!
""" + TAIL
    if typ == 3:
        d = len(g) - 1
        args3 = "\n    ".join(coeffs(v) for v in (h, k, B, G, Q1, Q2, s, t, U, V, W))
        lg = "[" + ", ".join(str(x) for x in g) + "]"
        lgr = "[" + ", ".join(str(x) for x in g[::-1]) + "]"
        return head + f"""  refine exists_isPrincipal_mem_primesOver_real_conj (p := {p}) K (by norm_num) {q} (by norm_num)
    ({literal(g)})
    {args3}
    {lg} {lgr}
    {lst} (by decide) ?_ {d} ?_ (by norm_num) (by decide +kernel) ?_ (by decide) ?_ ?_ ?_ ?_ ?_
  · monicity!
  · compute_degree!
""" + TAIL
    r, u, w = ruw
    return head + f"""  refine exists_isPrincipal_mem_primesOver_real_split (p := {p}) K (by norm_num) {q} {r}
    {args}
    {lst} (by decide) ({u}) ({w}) ?_ ?_ ?_ ?_ (by norm_num)
""" + TAIL


def minkowski(p, M):
    n = (p - 1) // 2
    e = n - 1
    if e % 2 == 0:
        pw, s, sdec = p ** (e // 2), Fraction(1000001, 10**6), "1.000001"
    else:
        si = isqrt(p * 10**12) + 1
        s = Fraction(si, 10**6)
        assert s * s > p
        pw, sdec = p ** (e // 2), f"{si // 10**6}.{si % 10**6:06d}"
    val = Fraction(factorial(n), n**n) * pw * s
    if not val < M + 1:
        sys.exit(f"{p}: the rational bound {float(val)} is not below {M + 1}; sharpen the constants")
    return f"""/-- Minkowski's bound for the real subfield of the {p}th cyclotomic field is below {M + 1}. -/
theorem minkowski : (((({p} - 1) / 2).factorial : ℕ) : ℝ) / ((({p} - 1) / 2 : ℕ) : ℝ) ^ (({p} - 1) / 2) *
      √((({p} : ℕ) : ℝ) ^ (({p} - 1) / 2 - 1)) < (({M} : ℕ) : ℝ) + 1 := by
  have hsqrt : √((({p} : ℕ) : ℝ) ^ (({p} - 1) / 2 - 1)) < {pw} * {sdec} := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsqrt.le (by positivity)) ?_
  norm_num [Nat.factorial]
"""


def table(p, c, M, L):
    """Entries for the numbers c + p*j <= M: 0 if below 2 or on the list, else a divisor."""
    fac, j = [], 0
    while c + p * j <= M:
        m = c + p * j
        if m < 2 or m in L:
            fac.append(0)
        else:
            d = smallest_factor(m)
            assert d is not None, f"{m} is prime, congruent to {c}, and not on the list"
            fac.append(d)
        j += 1
    return fac


def main():
    p = int(sys.argv[1])
    name = sys.argv[2]
    chunk = int(sys.argv[sys.argv.index("--chunk") + 1]) if "--chunk" in sys.argv else 20
    suffix = sys.argv[sys.argv.index("--suffix") + 1] if "--suffix" in sys.argv else ""
    rows = run_gp(p)
    for q, f, typ, polys in rows:
        check(p, q, typ, polys)
    L = [q for q, _, _, _ in rows]
    n = (p - 1) // 2
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    bound = Decimal(factorial(n)) / Decimal(n) ** n * Decimal(p ** (n - 1)).sqrt()
    M = int(bound)
    B = isqrt(M)
    assert (B + 1) ** 2 > M
    fac1 = table(p, 1, M, L)
    fac2 = table(p, p - 1, M, L)
    assert len(fac1) >= (M + p - 1) // p and len(fac2) >= (M + 1) // p
    # every prime up to M is on the list or has q^f > M, f the residue degree in the real numbers
    for q in range(2, M + 1):
        if q == p or smallest_factor(q) is not None or q in L:
            continue
        o = next(m for m in range(1, p) if pow(q, m, p) == 1)
        fr = o // 2 if o % 2 == 0 else o
        assert q ** fr > M, (q, fr)

    d = os.path.join(ROOT, "Fermat", name)
    os.makedirs(d, exist_ok=True)
    for old in os.listdir(d):
        if old.startswith("RealPrimes") and old.endswith(".lean"):
            os.remove(os.path.join(d, old))
    nchunks = (len(rows) + chunk - 1) // chunk
    for c in range(nchunks):
        part = rows[c * chunk:(c + 1) * chunk]
        body = "\n".join(prime_theorem(p, q, f, typ, polys) for q, f, typ, polys in part)
        insts = "\n".join(f"instance fact_prime_{q} : Fact (Nat.Prime {q}) := ⟨by norm_num⟩"
                          for q, _, _, _ in part)
        with open(os.path.join(d, f"RealPrimes{c + 1}.lean"), "w") as fh:
            fh.write(f"""import Fermat.Kummer.RealPrincipalPrime{"Conj" if any(r[2] == 3 for r in part) else ""}

/-!
# Principal prime factors among the real numbers, exponent {p}: primes {part[0][0]} to {part[-1][0]}

Generated by `tools/gen_pid_real.py {p} {name}`; change the generator, not this file.

The real numbers are those built from `ζ + 1/ζ`, `ζ` a {p}th root of unity. For each prime `q`
below: the coordinates `a₁, …, a_{n}` of a real number `A` on `ζ^k + ζ^({p}−k)` that generates a
prime factor of `q` among the real numbers, and the cofactors of the identities of
`Fermat.Kummer.exists_isPrincipal_mem_primesOver_real` (when `q` has even order modulo {p}) or
`exists_isPrincipal_mem_primesOver_real_split` (when `q ≡ 1` modulo {p}), or
`exists_isPrincipal_mem_primesOver_real_conj` (other odd orders). The data come from
PARI/GP (`experiments/path_t_principal.gp`); Lean checks the identities.
-/

set_option linter.unusedSimpArgs false

namespace Fermat.{name}.Real

open NumberField Polynomial Ideal Fermat.Kummer

instance fact_prime_{p}_{c + 1} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩

{insts}

{body}
/-- The primes of this file. -/
def list{c + 1} : List ℕ := [{", ".join(str(q) for q, _, _, _ in part)}]

theorem principal_list{c + 1} (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {{{p}}} ℚ K] :
    ∀ q ∈ list{c + 1}, ∃ P ∈ primesOver (span {{(q : ℤ)}}) (𝓞 (maximalRealSubfield K)),
      Submodule.IsPrincipal P := by
  intro q hq
  simp only [list{c + 1}, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with {" | ".join(["rfl"] * len(part))}
  exacts [{", ".join(f"principal_{q} K" for q, _, _, _ in part)}]

end Fermat.{name}.Real
""")

    imports = "\n".join(f"import Fermat.{name}.RealPrimes{c + 1}" for c in range(nchunks))
    cases = " | ".join(["h"] * nchunks)
    exacts = ", ".join(f"principal_list{c + 1} K q h" for c in range(nchunks))
    if nchunks == 0:
        lists = "[]"
        assemble = "  simp [smallNorm] at hq"
    elif nchunks == 1:
        lists = "list1"
        assemble = "  exact principal_list1 K q hq"
    else:
        lists = " ++ (".join(f"list{c + 1}" for c in range(nchunks)) + ")" * (nchunks - 1)
        assemble = f"""  simp only [smallNorm, List.mem_append] at hq
  rcases hq with {cases}
  exacts [{exacts}]"""
    listed = (f"{len(L)} have prime factors of norm at most {M}: {', '.join(str(q) for q in L)}; "
              f"each gets an explicit generator (`RealPrimes*.lean`)") if L else \
        f"none has a prime factor of norm at most {M}"
    with open(os.path.join(d, "RealPID.lean"), "w") as fh:
        fh.write(f"""import Fermat.Kummer.RealClassNumber
{imports}

/-!
# Unique factorisation for the real numbers with {n} components (exponent {p})

Generated by `tools/gen_pid_real.py {p} {name}`; change the generator, not this file.

Every ideal of the ring of integers of the real subfield of the {p}th cyclotomic field is
principal. Minkowski's bound for that field is {str(bound)[:10]}…, so only primes up to {M}
matter. Of these, {listed}. The prime above {p} is generated by `(1 − ζ)(1 − 1/ζ)`. Every
other prime up to {M} has prime factors of norm above {M}.

Classical (the real subfield has class number one; Minkowski's bound from Mathlib). Not a
tool Fermat had.
-/

set_option linter.unusedSimpArgs false

namespace Fermat.{name}.Real

open NumberField Ideal Fermat.Kummer

instance fact_prime_{p}_pid : Fact (Nat.Prime {p}) := ⟨by norm_num⟩

/-- The primes up to {M} with a prime factor of norm at most {M} among the real numbers. -/
def smallNorm : List ℕ :=
  {lists}

/-- For the numbers `1 + {p}·j` up to {M}: a proper divisor, or `0` if the number is 1 or on the
list. -/
def facTab1 : List ℕ :=
  [
{wrap_list(fac1)}]

/-- For the numbers `{p - 1} + {p}·j` up to {M}: a proper divisor, or `0` if the number is on the
list. -/
def facTab2 : List ℕ :=
  [
{wrap_list(fac2)}]

theorem hlen1 : ({M} + {p} - 1) / {p} ≤ facTab1.length := by decide +kernel

theorem hlen2 : ({M} + 1) / {p} ≤ facTab2.length := by decide +kernel

theorem hfac1 : checkFromC {p} 1 smallNorm 0 facTab1 = true := by decide +kernel

theorem hfac2 : checkFromC {p} ({p} - 1) smallNorm 0 facTab2 = true := by decide +kernel

theorem hsmall : ∀ q < {B} + 1, q ≠ {p} → SmallGoodReal {p} {M} smallNorm q := by
  decide +kernel

{minkowski(p, M)}
/-- **The real numbers with {n} components have unique factorisation**: every ideal of the
ring of integers of the real subfield of the {p}th cyclotomic field is principal. -/
theorem pid (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] :
    IsPrincipalIdealRing (𝓞 (maximalRealSubfield K)) := by
  refine pid_real_of_certificates {p} (by norm_num) K {M} minkowski smallNorm ?_
    (other_primes_real {p} {M} (by norm_num) smallNorm {B} (by norm_num) facTab1 facTab2
      hlen1 hlen2 hfac1 hfac2 hsmall)
  intro q hq
{assemble}

end Fermat.{name}.Real

#print axioms Fermat.{name}.Real.pid
""")

    with open(os.path.join(d, "RealMain.lean"), "w") as fh:
        fh.write(f"""import Fermat.Kummer.RealCyclotomic
import Fermat.{name}.RealPID
import Fermat.{name}.Units

/-!
# Exponent {p}, by the descent on the real numbers

Generated by `tools/gen_pid_real.py {p} {name}`; change the generator, not this file.

The three parts:

* unique factorisation for the real numbers built from `ζ + 1/ζ`, `ζ` a {p}th root of unity
  (`Fermat.{name}.Real.pid`); nothing is asked of the full system with {p - 1} components;
* the lemma on units (`Fermat.{name}.Units.kummer_lemma`);
* the descent on the real numbers (`Fermat.Kummer.caseII_of_real`), which gives Case II.

Case I for {p} was already known here, by Sophie Germain's method.

This is not a proof with Fermat's tools: it is Kummer's proof for a regular prime, run on the
real subfield (classical in substance), with Minkowski's bound and Dirichlet's unit theorem
taken from Mathlib.
-/

open NumberField

namespace Fermat.{name}

/-- **Case II for the exponent {p}**, by the descent on the real numbers. -/
theorem caseII{suffix} : CaseII {p} := by
  have : IsCyclotomicExtension {{{p}}} ℚ (CyclotomicField {p} ℚ) := by
    convert CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := {p}) (K := ℚ)
    exact Subsingleton.elim _ _
  have := Real.pid (CyclotomicField {p} ℚ)
  exact Kummer.caseII_of_real (p := {p}) (by norm_num) (CyclotomicField {p} ℚ)
    (fun u h => Units.kummer_lemma u h)

/-- **Fermat's Last Theorem for the exponent {p}.** -/
theorem fermatLastTheorem{suffix} : FermatLastTheoremFor {p} :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII{suffix}

end Fermat.{name}

#print axioms Fermat.{name}.fermatLastTheorem{suffix}
""")
    print(f"p = {p}: real bound {str(bound)[:12]}, M = {M}, B = {B}, {len(L)} primes on the "
          f"list ({nchunks} file(s)), tables of {len(fac1)} and {len(fac2)} entries")


if __name__ == "__main__":
    main()
