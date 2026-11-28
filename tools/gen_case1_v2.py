"""Generate Lean certificates for Case I, second format: whole blocks, Pocklington primality.

For each odd prime p in [LO, HI) find the smallest k such that q = 2kp + 1 is prime and
    C1: no h with h^(2k) = 1 and (h+1)^(2k) = 1 modulo q
    C2: p^(2k) != 1 modulo q
(the same search as tools/gen_case1.py), and the smallest primitive root a modulo q.
The triple (p, k, a) is the whole certificate: Fermat/CaseI/Pocklington.lean proves q prime
from a (Pocklington: q - 1 = 2k * p with p prime and 2k < p + 2) and checks C1, C2 with
g = a^p, which has exact order 2k. One kernel evaluation (`rangeCheck`) settles a block of
consecutive numbers: listed numbers by their certificate; the others are even or fail
b^(n-1) = 1 modulo n for a base b from a short list 2, 3, 5, ... chosen per block.
Lean re-checks all of it; this script is only a search. Standard library only.

usage: python tools/gen_case1_v2.py LO HI [options]
  --dir DIR        output directory, relative to the repository   (default Fermat/CaseIMillion)
  --prefix NAME    module prefix and namespace                     (default: DIR with dots)
  --block N        numbers per kernel check                        (default 1000)
  --file N         numbers per Lean file                           (default 10000)
  --ranges-only    do not write the summary file Below<HI>.lean
  --stats          print statistics only, write nothing

Files: DIR/Range_<a>_<b>.lean for each stretch of --file numbers, and DIR/Below<HI>.lean with
the final theorems. If LO > 3 the summary imports Fermat.CaseI.Below<LO> for the exponents
below LO (LO = 100000 is the range already in the repository); with LO = 0 or 3 it stands
alone.

The million:   python tools/gen_case1_v2.py 100000 1000000
"""
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# ---------------------------------------------------------------- primality (search only)

_SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
# witness sets known to be sufficient below the given bounds (recalled: Jaeschke; Sorenson
# and Webster). Lean does not rely on this: it proves q prime from the certificate.
_BASES = [
    (3215031751, (2, 3, 5, 7)),
    (3474749660383, (2, 3, 5, 7, 11, 13)),
    (3825123056546413051, (2, 3, 5, 7, 11, 13, 17, 19, 23)),
]


def is_prime(n):
    if n < 2:
        return False
    for s in _SMALL:
        if n % s == 0:
            return n == s
    if n < 37 * 37:
        return True
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for bound, bases in _BASES:
        if n < bound:
            break
    else:
        raise ValueError("number too large for the witness sets")
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_in(lo, hi):
    """odd primes in [lo, hi), by a segmented sieve."""
    lo = max(lo, 3)
    if hi <= lo:
        return []
    r = math.isqrt(hi) + 1
    base = bytearray([1]) * (r + 1)
    base[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(r) + 1):
        if base[i]:
            base[i * i::i] = bytearray(len(base[i * i::i]))
    seg = bytearray([1]) * (hi - lo)
    for i in range(2, r + 1):
        if base[i]:
            start = max(i * i, (lo + i - 1) // i * i)
            if start < hi:
                seg[start - lo::i] = bytearray(len(seg[start - lo::i]))
    return [lo + i for i in range(hi - lo) if seg[i] and (lo + i) % 2 == 1]


_pf = {}


def prime_factors(n):
    if n not in _pf:
        m, fs, d = n, [], 2
        while d * d <= m:
            if m % d == 0:
                fs.append(d)
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            fs.append(m)
        _pf[n] = fs
    return _pf[n]


# ---------------------------------------------------------------- the search

def primitive_root(q, p, k):
    """smallest primitive root modulo the prime q = 2kp + 1."""
    rs = sorted(set(prime_factors(2 * k) + [p]))
    a = 2
    while any(pow(a, (q - 1) // r, q) == 1 for r in rs):
        a += 1
    return a


def aux_check(p, k, a):
    """the same computation as `Fermat.Pock.auxCheck` in Fermat/CaseI/Pocklington.lean."""
    n = 2 * k
    q = n * p + 1
    if not (0 < k and n < p + 2):
        return False
    if math.gcd(max(pow(a, n, q) - 1, 0), q) != 1 or pow(p, n, q) == 1:
        return False
    g = pow(a, p, q)
    h = 1
    for j in range(n, 0, -1):
        if pow(h + 1, n, q) == 1:
            return False
        h = h * g % q
        if (h == 1) != (j == 1):
            return False
    return True


def bases_for(lo, hi, primes):
    """shortest list 2, 3, 5, ... such that every odd composite n in [lo, hi) has a base a < n
    on it with a^(n-1) != 1 modulo n (as `Fermat.Pock.notPrime` demands)."""
    listed = set(primes)
    need, cand = 1, [2]
    for n in range(lo | 1, hi, 2):
        if n in listed or n < 3:
            continue
        i = 0
        while True:
            if i == len(cand):
                c = cand[-1] + 1
                while not is_prime(c):
                    c += 1
                cand.append(c)
            a = cand[i]
            if a >= n:
                raise ValueError(f"no base below {n} shows that it is composite")
            if pow(a, n - 1, n) != 1:
                break
            i += 1
        need = max(need, i + 1)
    return cand[:need]


def find(p):
    """smallest k with 2kp + 1 an auxiliary prime, and the smallest primitive root."""
    k = 1
    while True:
        q = 2 * k * p + 1
        # 3 | k never works (cube roots of unity); the check below would reject it anyway
        if k % 3 and is_prime(q):
            a = primitive_root(q, p, k)
            if aux_check(p, k, a):
                return k, a
            if 2 * k >= p + 2:
                # Pocklington's size condition fails: test the two conditions directly
                g = pow(a, p, q)
                roots, h = set(), 1
                for _ in range(2 * k):
                    roots.add(h)
                    h = h * g % q
                if all((h + 1) % q not in roots for h in roots) and pow(p, 2 * k, q) != 1:
                    raise ValueError(f"p = {p}: the smallest k = {k} has 2k >= p + 2; "
                                     "this exponent needs the old certificate")
        k += 1


# ---------------------------------------------------------------- Lean output

def wrap_list(items, indent, width=100):
    if not items:
        return [" " * indent + "[]"]
    lines, cur = [], " " * indent + "["
    for i, it in enumerate(items):
        piece = it + ("," if i + 1 < len(items) else "]")
        if len(cur) + len(piece) + 1 > width and cur.strip() != "[":
            lines.append(cur.rstrip())
            cur = " " * (indent + 1) + piece
        else:
            cur += piece if cur.endswith("[") else " " + piece
    lines.append(cur)
    return lines


def glue(name, pieces, lo, hi, qualify=""):
    """a theorem for [lo, hi) from theorems for consecutive pieces [(a, b, thm)]."""
    out = [
        f"theorem {name} {{p : ℕ}} (hp : p.Prime) (hlo : {lo} ≤ p)",
        f"    (hhi : p < {hi}) : ∃ q, AuxPrime p q := by",
    ]
    for a, b, thm in pieces[:-1]:
        out += [
            f"  rcases Nat.lt_or_ge p {b} with h | hlo'",
            f"  · exact {qualify}{thm} hp hlo h",
            "  replace hlo := hlo'",
        ]
    out += [f"  exact {qualify}{pieces[-1][2]} hp hlo hhi"]
    return out


def emit_file(lo, hi, block, outdir, prefix, namespace, write=True):
    """one Lean file for the primes in [lo, hi); returns the table [(p, k, a)]."""
    table = []
    out = [
        "import Fermat.CaseI.Pocklington",
        "",
        "/-!",
        f"# Germain auxiliary primes for the prime exponents in [{lo}, {hi})",
        "",
        "GENERATED by `tools/gen_case1_v2.py`; change the generator, not this file.",
        "",
        "An entry `(p, k, a)` says: `q = 2kp + 1` is an auxiliary prime for the exponent `p`, and",
        "`a` is a primitive root modulo `q`. For each block the kernel evaluates `rangeCheck` once:",
        "it re-checks every entry (`auxCheck`, which includes the proof that `q` is prime) and shows",
        "that every number of the block that is not listed is composite: it is even, or one of the",
        "bases in the first list (`[2]`, `[2, 3]`, …) contradicts Fermat's little theorem for it.",
        "-/",
        "",
        f"namespace {namespace}",
        "",
    ]
    pieces = []
    a0 = lo
    while a0 < hi:
        b0 = min((a0 // block + 1) * block, hi)
        rows = []
        for p in primes_in(a0, b0):
            k, a = find(p)
            rows.append((p, k, a))
        table += rows
        bases = bases_for(a0, b0, [r[0] for r in rows])
        name = f"exists_auxPrime_{a0}_{b0}"
        pieces.append((a0, b0, name))
        out += [
            f"theorem {name} {{p : ℕ}} (hp : p.Prime) (hlo : {a0} ≤ p)",
            f"    (hhi : p < {b0}) : ∃ q, AuxPrime p q :=",
            f"  exists_auxPrime_of_rangeCheck {bases} {a0} {b0}",
        ]
        out += wrap_list([f"({p}, {k}, {a})" for p, k, a in rows], 4)
        out += ["    (by decide +kernel) hp hlo hhi", ""]
        a0 = b0
    if len(pieces) > 1:
        out += [f"/-- Every prime `p` with `{lo} ≤ p < {hi}` has a Germain auxiliary prime. -/"]
        out += glue(f"exists_auxPrime_{lo}_{hi}", pieces, lo, hi)
        out += [""]
    out += [f"end {namespace}", ""]
    if write:
        path = ROOT / outdir / f"Range_{lo}_{hi}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(out), encoding="utf-8", newline="\n")
    return table


def emit_summary(lo, hi, files, total, outdir, prefix, namespace):
    out = [f"import {prefix}.Range_{a}_{b}" for a, b in files]
    standalone = lo <= 3
    if not standalone:
        out += [f"import Fermat.CaseI.Below{lo}"]
    out += [
        "import Fermat.Frontier",
        "",
        "/-!",
        f"# Case I of Fermat's Last Theorem for every prime exponent below {hi}",
        "",
        "GENERATED by `tools/gen_case1_v2.py`; change the generator, not this file.",
        "",
        f"{total} exponents from {max(lo, 3)} up, one auxiliary prime each, its primality proved by",
        "Pocklington's criterion (`Fermat/CaseI/Pocklington.lean`)."
        + ("" if standalone else f" The exponents below {lo} are"),
    ]
    if not standalone:
        out += [f"those of `Fermat/CaseI/Below{lo}.lean`."]
    out += [
        "-/",
        "",
        "namespace Fermat",
        "",
        f"/-- Every odd prime below {hi} has a Germain auxiliary prime. -/",
        f"theorem exists_auxPrime_of_lt_{hi} {{p : ℕ}} (hp : p.Prime) (hodd : Odd p)",
        f"    (hlt : p < {hi}) : ∃ q, AuxPrime p q := by",
    ]
    first = files[0][0]
    if standalone:
        out += [
            f"  have hlo : {first} ≤ p := by",
            "    have h2 := hp.two_le",
            "    rcases Nat.lt_or_ge p 3 with h | h",
            "    · have h2' : p = 2 := by omega",
            "      subst h2'",
            "      exact absurd hodd (by decide)",
            "    · exact h",
        ]
    else:
        out += [
            f"  rcases Nat.lt_or_ge p {lo} with h | hlo",
            f"  · exact exists_auxPrime_of_lt_{lo} hp hodd h",
        ]
    short = namespace.removeprefix("Fermat.")
    for a, b in files[:-1]:
        out += [
            f"  rcases Nat.lt_or_ge p {b} with h | hlo'",
            f"  · exact {short}.exists_auxPrime_{a}_{b} hp hlo h",
            "  replace hlo := hlo'",
        ]
    a, b = files[-1]
    out += [
        f"  exact {short}.exists_auxPrime_{a}_{b} hp hlo hlt",
        "",
        f"/-- **Case I for all prime exponents below {hi}**, integer form. -/",
        f"theorem caseI_lt_{hi} {{p : ℕ}} (hp : p.Prime) (hodd : Odd p) (hlt : p < {hi})",
        "    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)",
        "    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :",
        "    (p : ℤ) ∣ x * y * z := by",
        f"  obtain ⟨q, aux⟩ := exists_auxPrime_of_lt_{hi} hp hodd hlt",
        "  exact caseI hp hodd aux h hxy hyz hzx",
        "",
        "/-- The same in Fermat's own formulation: if `x ^ p + y ^ p = z ^ p` in coprime natural",
        f"numbers and `p < {hi}` is an odd prime, then `p` divides one of `x`, `y`, `z`. -/",
        f"theorem caseI_nat_lt_{hi} {{p : ℕ}} (hp : p.Prime) (hodd : Odd p) (hlt : p < {hi})",
        "    {x y z : ℕ} (h : x ^ p + y ^ p = z ^ p) (hxy : Nat.Coprime x y) : p ∣ x * y * z := by",
        f"  obtain ⟨q, aux⟩ := exists_auxPrime_of_lt_{hi} hp hodd hlt",
        "  exact caseI_nat hp hodd aux h hxy",
        "",
        "/-- **The gap, stated exactly.** Fermat's Last Theorem follows from: Case II for primes",
        f"`11 ≤ p < {hi}`, and the full statement for primes `p ≥ {hi}`. -/",
        f"theorem fermatLastTheorem_of_gap_{hi}",
        f"    (h1 : ∀ p : ℕ, p.Prime → 11 ≤ p → p < {hi} → CaseII p)",
        f"    (h2 : ∀ p : ℕ, p.Prime → {hi} ≤ p → FermatLastTheoremFor p) : FermatLastTheorem := by",
        "  apply FermatLastTheorem.of_odd_primes",
        "  intro p hp hodd",
        f"  rcases Nat.lt_or_ge p {hi} with hlt | hge",
        "  · rcases Nat.lt_or_ge p 11 with h11 | h11",
        "    · interval_cases p",
        "      all_goals first",
        "        | (apply fermatLastTheoremFor_of_dvd; omega)",
        "        | (norm_num at hp; done)",
        "        | (have h2 : ¬ Odd 2 := by decide",
        "           exact absurd hodd h2)",
        f"    · obtain ⟨q, aux⟩ := exists_auxPrime_of_lt_{hi} hp hodd hlt",
        "      exact fermatLastTheoremFor_of_auxPrime hp hodd aux (h1 p hp h11 hlt)",
        "  · exact h2 p hp hge",
        "",
        "end Fermat",
        "",
        f"#print axioms Fermat.caseI_nat_lt_{hi}",
        f"#print axioms Fermat.fermatLastTheorem_of_gap_{hi}",
        "",
    ]
    path = ROOT / outdir / f"Below{hi}.lean"
    path.write_text("\n".join(out), encoding="utf-8", newline="\n")


def main(argv):
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default

    if len(argv) < 2 or not argv[0].isdigit():
        sys.exit(__doc__)
    lo, hi = int(argv[0]), int(argv[1])
    outdir = opt("--dir", "Fermat/CaseIMillion").rstrip("/")
    block = int(opt("--block", 1000))
    width = int(opt("--file", 10000))
    stats = "--stats" in argv
    prefix = opt("--prefix", outdir.replace("/", "."))
    namespace = prefix
    first = max(lo, 3)                 # 0, 1 are not prime and 2 is not odd
    files = [(a, min(a + width, hi)) for a in range(first, hi, width)]
    if first != lo:                    # keep round boundaries after a start at 3
        files = [(first, min(lo + width, hi))] + \
                [(a, min(a + width, hi)) for a in range(lo + width, hi, width)]
    total, kmax, hist = 0, (0, 0), {}
    for a, b in files:
        table = emit_file(a, b, block, outdir, prefix, namespace, write=not stats)
        total += len(table)
        for p, k, _ in table:
            hist[k] = hist.get(k, 0) + 1
        if table:
            m = max(table, key=lambda t: t[1])
            kmax = max(kmax, (m[1], m[0]))
            print(f"[{a}, {b}): {len(table)} primes, largest k = {m[1]} at p = {m[0]} "
                  f"(q = {2 * m[1] * m[0] + 1}), largest a = {max(t[2] for t in table)}",
                  flush=True)
    if not stats and "--ranges-only" not in argv:
        emit_summary(lo, hi, files, total, outdir, prefix, namespace)
    mean = sum(k * c for k, c in hist.items()) / max(total, 1)
    print(f"total: {total} odd primes in [{first}, {hi}); largest k = {kmax[0]} at p = {kmax[1]}; "
          f"mean k = {mean:.2f}")


if __name__ == "__main__":
    main(sys.argv[1:])
