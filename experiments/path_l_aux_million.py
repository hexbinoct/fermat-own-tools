"""Smallest Germain auxiliary prime for every odd prime exponent in a range (Q11, Q5).

For an odd prime p, q = 2kp + 1 is an auxiliary prime when q is prime and
  (a) no h with h^(2k) = 1 and (h+1)^(2k) = 1   (mod q)
  (b) (2k)^(2k) != 1 (mod q)        [same as: p^(2k) != 1, because 2k*p = -1 mod q]
Everything here is COMPUTED, nothing is proved.  Only the standard library is used.

Which k can work at all:
  * k = 0 (mod 3): never.  Then 6 | 2k | q - 1, so there is w with w^2 + w + 1 = 0; h = w has
    h^(2k) = 1 and h + 1 = -w^2 has (h+1)^(2k) = 1.  Condition (a) fails for every q.
  * k = p (mod 3), p != 3: never, because then 2kp + 1 = 2p^2 + 1 = 0 (mod 3).
  So for p != 3 only k = 2p (mod 3) is tried by the fast search.  `verify3` re-checks both
  statements by brute force instead of trusting them.

modes
  search LO HI [--table FILE] [--json FILE]   smallest k for each odd prime p in [LO, HI)
  verify3 HI KMAX      for all odd primes p < HI and all k <= KMAX with 3 | k and q prime,
                       confirm that (a) fails; and that the fast search = the naive search
  density HI KMAX [--json FILE]   for every k <= KMAX: how many p < HI have q prime, and for
                       how many of those (a) resp. (b) fails (with the list of failures)
  sample X COUNT [--json FILE]   the COUNT primes following the integer X (2kX < 3.3e24)
"""
import json
import math
import sys
import time

# ---------------------------------------------------------------- primality (deterministic MR)

_SMALL = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
          89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
          179, 181, 191, 193, 197, 199, 211]
_PRIMORIAL = math.prod(_SMALL)
_SMALLSET = set(_SMALL) | {2}
# witness sets proved sufficient below the given bounds (Jaeschke; Sorenson-Webster) -- recalled
_BASES = [
    (3215031751, (2, 3, 5, 7)),
    (2152302898747, (2, 3, 5, 7, 11)),
    (3474749660383, (2, 3, 5, 7, 11, 13)),
    (341550071728321, (2, 3, 5, 7, 11, 13, 17)),
    (3825123056546413051, (2, 3, 5, 7, 11, 13, 17, 19, 23)),
    (318665857834031151167461, (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)),
    (3317044064679887385961981, (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)),
]


def is_prime(n):
    if n < 212:
        return n in _SMALLSET
    if n % 2 == 0 or math.gcd(n, _PRIMORIAL) != 1:
        return False
    if n < 44521:                       # 211^2
        return True
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for bound, bases in _BASES:
        if n < bound:
            break
    else:
        raise ValueError("n too large for the deterministic witness sets")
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
    """odd primes in [lo, hi) by a segmented sieve."""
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


# ---------------------------------------------------------------- the two conditions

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


def roots_of_unity(q, p, n):
    """the n = 2k solutions of h^n = 1 mod the prime q = n*p + 1, as powers of one of them."""
    fs = prime_factors(n)
    a = 2
    while True:
        g = pow(a, p, q)                               # g^n = a^(q-1) = 1
        if all(pow(g, n // r, q) != 1 for r in fs):    # exact order n
            break
        a += 1
    out, cur = [], 1
    for _ in range(n):
        out.append(cur)
        cur = cur * g % q
    return out


def cond_a(q, p, k):
    H = roots_of_unity(q, p, 2 * k)
    S = set(H)
    for h in H:
        if h + 1 in S:
            return False
    return True


def cond_b(q, k):
    return pow(2 * k, 2 * k, q) != 1


def min_aux(p, kmax=100000, rejected=None):
    """smallest k with 2kp+1 an auxiliary prime (fast: only k = 2p mod 3 unless p = 3).
    If `rejected` is a list, every earlier k with 2kp+1 prime but (a) or (b) false is
    appended to it as (p, k, "a" / "b" / "ab")."""
    if p == 3:
        ks = (k for k in range(1, kmax + 1) if k % 3)
    else:
        ks = range(2 if p % 3 == 1 else 1, kmax + 1, 3)
    for k in ks:
        q = 2 * k * p + 1
        if is_prime(q):
            b_ok = cond_b(q, k)
            a_ok = cond_a(q, p, k)
            if a_ok and b_ok:
                return k, q
            if rejected is not None:
                rejected.append((p, k, ("" if a_ok else "a") + ("" if b_ok else "b")))
    return None


def min_aux_naive(p, kmax=100000):
    """the same with no shortcut at all: every k = 1, 2, 3, ..."""
    for k in range(1, kmax + 1):
        q = 2 * k * p + 1
        if is_prime(q) and cond_b(q, k) and cond_a(q, p, k):
            return k, q
    return None


# ---------------------------------------------------------------- modes

def quantile(sorted_vals, f):
    return sorted_vals[min(len(sorted_vals) - 1, int(f * len(sorted_vals)))]


def search(lo, hi, table=None, jsonfile=None, chunk=2_000_000):
    t0 = time.time()
    hist = {}
    missing = []
    records = []              # successive records of k
    best = 0
    top = []                  # (k, p, q) for the largest k seen
    maxq = (0, 0, 0)          # (q, p, k)
    n = 0
    sum_k = 0
    sum_k2logq = 0.0          # cost proxy for the Lean certificate: k^2 log2 q
    sum_sqrtq = 0.0           # cost proxy for primality of q by trial division
    rejected = []             # (p, k, which): 2kp+1 prime, k below the smallest good one
    out = open(table, "w") if table else None
    a = lo
    while a < hi:
        b = min(a + chunk, hi)
        for p in primes_in(a, b):
            r = min_aux(p, rejected=rejected)
            n += 1
            if r is None:
                missing.append(p)
                continue
            k, q = r
            hist[k] = hist.get(k, 0) + 1
            sum_k += k
            sum_k2logq += k * k * math.log2(q)
            sum_sqrtq += math.sqrt(q)
            if out:
                out.write(f"{p} {k}\n")
            if k > best:
                best = k
                records.append((p, k, q))
                print(f"  record k={k} at p={p} (q={q})  [{time.time() - t0:.0f}s]", flush=True)
            if q > maxq[0]:
                maxq = (q, p, k)
            if len(top) < 30 or k > top[-1][0]:
                top.append((k, p, q))
                top.sort(key=lambda t: (-t[0], t[1]))
                del top[30:]
        a = b
    if out:
        out.close()
    ks = sorted(k for k, c in hist.items() for _ in range(c))
    res = {
        "lo": lo, "hi": hi, "odd_primes": n, "missing": missing,
        "seconds": round(time.time() - t0, 1),
        "max_k": top[0] if top else None, "top30_k_p_q": top, "records_p_k_q": records,
        "max_q_p_k": maxq, "mean_k": sum_k / max(1, len(ks)),
        "quantiles_k": {str(f): quantile(ks, f) for f in
                        (0.25, 0.5, 0.75, 0.9, 0.99, 0.999, 0.9999)} if ks else {},
        "sum_k2_log2q": sum_k2logq, "sum_sqrt_q": sum_sqrtq,
        "rejected_p_k_which": rejected,
        "hist": {str(k): hist[k] for k in sorted(hist)},
    }
    print(f"[{lo}, {hi}): {n} odd primes, {len(missing)} without auxiliary prime, "
          f"max k = {res['max_k']}, mean k = {res['mean_k']:.3f}, max q = {maxq}, "
          f"{res['seconds']} s", flush=True)
    print(f"   2kp+1 prime but (a) or (b) false, for a k below the smallest good one: "
          f"{len(rejected)} times; those with p > 1000: {[r for r in rejected if r[0] > 1000]}",
          flush=True)
    if jsonfile:
        with open(jsonfile, "w") as f:
            json.dump(res, f)
    return res


def verify3(hi, kmax):
    t0 = time.time()
    tested = bad = 0
    for p in primes_in(3, hi):
        for k in range(3, kmax + 1, 3):
            q = 2 * k * p + 1
            if is_prime(q):
                tested += 1
                if cond_a(q, p, k):
                    bad += 1
                    print(f"  COUNTEREXAMPLE: p={p} k={k} q={q} satisfies (a)")
    print(f"k = 0 mod 3: {tested} pairs (p < {hi}, k <= {kmax}, q prime) tested, "
          f"{bad} satisfy (a)   [{time.time() - t0:.0f}s]")
    cmp_hi = min(hi, 200000)
    diff = sum(1 for p in primes_in(3, cmp_hi) if min_aux(p) != min_aux_naive(p))
    print(f"fast search vs naive search (every k) for p < {cmp_hi}: {diff} differences "
          f"[{time.time() - t0:.0f}s]")


def density(hi, kmax, jsonfile=None):
    t0 = time.time()
    ps = primes_in(3, hi)
    rows = {}
    for k in range(1, kmax + 1):
        if k % 3 == 0:
            continue
        nprime = fa = fb = 0
        fails = []
        for p in ps:
            q = 2 * k * p + 1
            if is_prime(q):
                nprime += 1
                b_ok = cond_b(q, k)
                a_ok = cond_a(q, p, k)
                if not a_ok:
                    fa += 1
                if not b_ok:
                    fb += 1
                if not (a_ok and b_ok):
                    fails.append((p, ("a" if not a_ok else "") + ("b" if not b_ok else "")))
        rows[k] = {"q_prime": nprime, "fail_a": fa, "fail_b": fb, "fails": fails}
        print(f"k={k:4d}  q prime for {nprime:6d} of {len(ps)} p   (a) fails {fa:3d}  (b) fails "
              f"{fb:3d}   {fails[:12]}{' ...' if len(fails) > 12 else ''}", flush=True)
    print(f"[{time.time() - t0:.0f}s]")
    if jsonfile:
        with open(jsonfile, "w") as f:
            json.dump({"hi": hi, "primes": len(ps), "rows": rows}, f)


def sample(x, count, jsonfile=None):
    t0 = time.time()
    p = x | 1
    hist = {}
    top = []
    last = p
    n = 0
    while n < count:
        if is_prime(p):
            k, q = min_aux(p)
            hist[k] = hist.get(k, 0) + 1
            top.append((k, p))
            if len(top) > 2000:
                top = sorted(top, reverse=True)[:20]
            last = p
            n += 1
        p += 2
    top = sorted(top, reverse=True)[:20]
    ks = sorted(k for k, c in hist.items() for _ in range(c))
    res = {"x": x, "last": last, "count": count, "mean_k": sum(ks) / count,
           "median_k": ks[count // 2], "q99": quantile(ks, 0.99), "max_k": top[0],
           "top20_k_p": top, "hist": {str(k): hist[k] for k in sorted(hist)},
           "seconds": round(time.time() - t0, 1)}
    print(f"{count} primes from {x} to {last}: mean k = {res['mean_k']:.3f}, median "
          f"{res['median_k']}, max k = {top[0][0]} at p = {top[0][1]}   [{res['seconds']}s]",
          flush=True)
    if jsonfile:
        with open(jsonfile, "w") as f:
            json.dump(res, f)
    return res


def _opt(name):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else None


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "search":
        search(int(float(sys.argv[2])), int(float(sys.argv[3])), _opt("--table"), _opt("--json"))
    elif mode == "verify3":
        verify3(int(float(sys.argv[2])), int(sys.argv[3]))
    elif mode == "density":
        density(int(float(sys.argv[2])), int(sys.argv[3]), _opt("--json"))
    elif mode == "sample":
        sample(int(sys.argv[2]), int(sys.argv[3]), _opt("--json"))
    else:
        sys.exit(__doc__)
