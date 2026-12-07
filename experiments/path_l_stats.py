"""Statistics on the smallest auxiliary prime, and a heuristic to compare with (Q5, Q11).

Reads what `path_l_aux_million.py search` wrote (tables "p k" and json summaries) from the
directory given as argument, and prints the tables.  COMPUTED, not proved.  Needs numpy.

Heuristic ("random model").  Fix a prime p > 3.  Only k = 2p (mod 3) can work (see
path_l_aux_million.py), and for those q = 2kp + 1 is odd and prime to 3, so
    P(q prime) ~ 3 / ln q            (2 * 3/2 = 3: the weight of the primes 2 and 3)
For large p conditions (a), (b) fail only for finitely many p per k, so the smallest k is
(apart from those exceptions) the first prime in the progression q = 1 (mod 2p), q = 2 (mod 3).
  model M0: the tries k are independent, each succeeds with probability 3 / ln(2kp)
  model M1: as M0, but the divisibility of q by the primes 5..47 is taken exactly for each p
            (those k are skipped; the others get the factor prod r/(r-1))
Then  E #{p : kmin(p) > K} = sum over p of prod_{k <= K admissible} (1 - P_k(p)).

usage: python experiments/path_l_stats.py SCRATCHDIR
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

D = Path(sys.argv[1])
SMALL = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
KS = [8, 20, 30, 50, 75, 100, 125, 150, 175, 200, 225, 250, 300]


def load_table(name):
    a = np.loadtxt(D / name, dtype=np.int64)
    return a[:, 0], a[:, 1]


def survival_model(p, kmax, exact_small):
    """for K = 1..kmax: expected number of p with kmin > K (array index K)."""
    out = np.zeros(kmax + 1)
    out[0] = len(p)
    surv = np.ones(len(p))
    boost = math.prod(r / (r - 1) for r in SMALL) if exact_small else 1.0
    r3 = p % 3
    for k in range(1, kmax + 1):
        if k % 3:
            adm = (r3 == (2 * k) % 3)          # k = 2p mod 3  <=>  p = 2k mod 3
            q = 2 * k * p + 1
            pr = 3.0 * boost / np.log(q)
            if exact_small:
                for r in SMALL:
                    adm &= (q % r != 0)
            surv = np.where(adm, surv * (1 - pr), surv)
        out[k] = surv.sum()
    return out


def survival_integral(lo, hi, kmax, steps=400):
    """model M0 with the primes replaced by density 1/ln x on [lo, hi)."""
    out = np.zeros(kmax + 1)
    xs = np.exp(np.linspace(math.log(lo), math.log(hi), steps + 1))
    for a, b in zip(xs[:-1], xs[1:]):
        x = math.sqrt(a * b)
        w = (b - a) / math.log(x)                 # primes in [a, b), half in each class mod 3
        for k0 in (1, 2):
            s = 1.0
            ks = np.arange(1, kmax + 1)
            adm = (ks % 3 == k0)
            pr = np.where(adm, 3.0 / np.log(2.0 * ks * x + 1), 0.0)
            cum = np.cumprod(1 - pr)
            out[1:] += 0.5 * w * cum
        out[0] += w
    return out


def merge(parts):
    """one summary from the summaries of adjacent ranges."""
    if len(parts) == 1:
        return parts[0]
    hist = {}
    for s in parts:
        for k, c in s["hist"].items():
            hist[int(k)] = hist.get(int(k), 0) + c
    n = sum(hist.values())
    ks = sorted(hist)

    def qt(f):
        target, cum = min(n - 1, int(f * n)), 0
        for k in ks:
            cum += hist[k]
            if cum > target:
                return k

    top = sorted((t for s in parts for t in s["top30_k_p_q"]), key=lambda t: (-t[0], t[1]))[:30]
    return {
        "lo": parts[0]["lo"], "hi": parts[-1]["hi"],
        "odd_primes": sum(s["odd_primes"] for s in parts),
        "missing": [p for s in parts for p in s["missing"]],
        "seconds": sum(s["seconds"] for s in parts),
        "max_k": top[0], "top30_k_p_q": top,
        "max_q_p_k": max(s["max_q_p_k"] for s in parts),
        "mean_k": sum(k * c for k, c in hist.items()) / n,
        "quantiles_k": {str(f): qt(f) for f in (0.25, 0.5, 0.75, 0.9, 0.99, 0.999, 0.9999)},
        "hist": {str(k): hist[k] for k in ks},
    }


def survival_mc(lo, hi, kmax, steps=120, patterns=1500, seed=1):
    """model M1 for primes that have not been enumerated: prime density 1/ln x on [lo, hi),
    and for each prime r in 5..199 the one class of k mod r with r | q drawn at random
    (it is -(2p)^(-1) mod r, uniform over the nonzero classes as p varies)."""
    rng = np.random.default_rng(seed)
    rs = [r for r in range(5, 200) if all(r % d for d in range(2, int(r ** 0.5) + 1))]
    boost = math.prod(r / (r - 1) for r in rs)
    ks = np.arange(1, kmax + 1)
    masks = []
    for k0 in (1, 2):
        m = np.tile(ks % 3 == k0, (patterns, 1))
        for r in rs:
            c = rng.integers(1, r, size=(patterns, 1))
            m &= (ks[None, :] % r != c)
        masks.append(m)
    out = np.zeros(kmax + 1)
    xs = np.exp(np.linspace(math.log(lo), math.log(hi), steps + 1))
    for a, b in zip(xs[:-1], xs[1:]):
        x = math.sqrt(a * b)
        w = (b - a) / math.log(x)
        logs = np.log1p(-np.minimum(0.999, 3.0 * boost / np.log(2.0 * ks * x + 1)))
        for m in masks:
            cum = np.exp(np.cumsum(np.where(m, logs[None, :], 0.0), axis=1))
            out[1:] += 0.5 * w * cum.mean(axis=0)
        out[0] += w
    return out


def prime_factors_small(n):
    return [r for r in range(2, n + 1) if n % r == 0 and all(r % d for d in range(2, r))]


def first_below(arr, level):
    for k in range(len(arr)):
        if arr[k] < level:
            return k
    return None


def main():
    # ---------------------------------------------------------------- per-range summaries
    decades = [[("0", "1000")], [("1000", "10000")], [("10000", "100000")],
               [("100000", "1000000")], [("1e6", "1e7")], [("1e7", "1e8")],
               [("1e8", "5e8"), ("5e8", "1e9")]]
    summ = []
    for pieces in decades:
        fs = [D / f"s_{a}_{b}.json" for a, b in pieces]
        if all(f.exists() for f in fs):
            summ.append(merge([json.loads(f.read_text()) for f in fs]))
    print("== per range ==")
    print("range                      primes  none  mean k  med  q90  q99 q99.9   max k  at p"
          "          largest q (p, k)")
    for s in summ:
        qu = s["quantiles_k"]
        print(f"[{s['lo']:>10}, {s['hi']:>10}) {s['odd_primes']:>9} {len(s['missing']):>4} "
              f"{s['mean_k']:>7.3f} {qu['0.5']:>4} {qu['0.9']:>4} {qu['0.99']:>4} {qu['0.999']:>5} "
              f"{s['max_k'][0]:>7}  {s['max_k'][1]:<12} {s['max_q_p_k'][0]} "
              f"({s['max_q_p_k'][1]}, {s['max_q_p_k'][2]})")
    print()
    print("== cumulative: record of max k below x, against (ln x)^2 ==")
    best = (0, 0, 0)
    n = 0
    for s in summ:
        n += s["odd_primes"]
        if s["max_k"][0] > best[0]:
            best = tuple(s["max_k"])
        x = s["hi"]
        print(f"x = {x:>10}: pi = {n:>9}  max k = {best[0]:>4} at p = {best[1]:<10} "
              f"max k / ln(x)^2 = {best[0] / math.log(x) ** 2:.3f}   "
              f"max k / (ln pi(x) * ln q) = {best[0] / (math.log(n) * math.log(best[2])):.3f}")
    print()
    print("== top 15 exponents by k in each range ==")
    for s in summ:
        print(f"[{s['lo']}, {s['hi']}): " + ", ".join(f"{p}:{k}" for k, p, q in s["top30_k_p_q"][:15]))
    print()

    # ---------------------------------------------------------------- distribution below 10^6
    p6, k6 = load_table("t_0_1000000.txt")
    N = len(p6)
    print(f"== distribution of the smallest k, {N} odd primes below 10^6 ==")
    vals, counts = np.unique(k6, return_counts=True)
    cum = 0
    line = []
    for v, c in zip(vals, counts):
        cum += c
        if v <= 50:
            line.append(f"k={v}: {c} ({100 * cum / N:.2f}%)")
    for i in range(0, len(line), 4):
        print("   " + "   ".join(line[i:i + 4]))
    for K in (1, 2, 8, 16, 50, 100, 150):
        c = int((k6 <= K).sum())
        print(f"   k <= {K:>3}: {c:>6} of {N}  ({100 * c / N:.3f}%)   not covered: {N - c}")
    sel = (p6 > 100000)
    print(f"   mean {k6.mean():.3f}, median {int(np.median(k6))}, quartiles "
          f"{np.percentile(k6, [25, 50, 75, 90, 99, 99.9]).tolist()}")
    for name, m in (("p < 10^5", ~sel), ("10^5 < p < 10^6", sel)):
        kk = k6[m]
        pp = p6[m]
        qq = 2.0 * kk * pp + 1
        print(f"   {name}: n = {len(kk)}, sum k = {kk.sum()}, sum k^2 = {(kk * kk).sum()}, "
              f"sum k^2 log2 q = {(kk * kk * np.log2(qq)).sum():.4g}, "
              f"sum k^3 (log2 q)^2 = {(kk ** 3 * np.log2(qq) ** 2).sum():.4g}, "
              f"sum sqrt q = {np.sqrt(qq).sum():.4g}, "
              f"max k^2 log2 q = {(kk * kk * np.log2(qq)).max():.4g}, max sqrt q = {np.sqrt(qq).max():.0f}")
    print()

    # ---------------------------------------------------------------- one k at a time
    dj = D / "density_1e6.json"
    if dj.exists():
        d = json.loads(dj.read_text())
        C2 = 0.6601618158468696
        lp = np.log(p6.astype(float))
        print(f"== fixed k, all {d['primes']} odd primes p < {d['hi']}: is 2kp+1 prime, and do "
              "(a), (b) hold? ==")
        print("   prediction (Bateman-Horn): sum over p of 2 C2 prod_{odd r | k} (r-1)/(r-2) "
              "/ ln(2kp)")
        print("     k  q prime  predicted  ratio  (a) or (b) fails for p =")
        tot_obs = tot_pred = 0
        nfail = 0
        for ks, row in d["rows"].items():
            k = int(ks)
            f = 2 * C2
            for r in prime_factors_small(k):
                if r > 2:
                    f *= (r - 1) / (r - 2)
            pred = float((f / (lp + math.log(2 * k))).sum())
            tot_obs += row["q_prime"]
            tot_pred += pred
            nfail += len(row["fails"])
            if k <= 50:
                fl = ", ".join(f"{p}({w})" for p, w in row["fails"]) or "-"
                print(f"   {k:>3} {row['q_prime']:>8} {pred:>10.1f} {row['q_prime'] / pred:>6.3f}  {fl}")
        allf = [(int(ks), p, w) for ks, row in d["rows"].items() for p, w in row["fails"]]
        kall = max(int(ks) for ks in d["rows"])
        print(f"   all k <= {kall}, 3 not dividing k: q prime {tot_obs} times, predicted "
              f"{tot_pred:.0f}, ratio {tot_obs / tot_pred:.4f}")
        print(f"   (a) or (b) failed {nfail} times in all; with p > 1000: "
              f"{sum(1 for f in allf if f[1] > 1000)}; with p > 10^5: "
              f"{sum(1 for f in allf if f[1] > 10 ** 5)}; only (b): "
              f"{sum(1 for f in allf if f[2] == 'b')}")
        # for which p did a failure of (a)/(b) actually delay the smallest k?
        kmin = dict(zip(p6.tolist(), k6.tolist()))
        hit = sorted({(p, k, w) for k, p, w in allf if k < kmin[p]})
        print(f"   exponents whose smallest k is NOT simply the first k (3 not dividing k) "
              f"with 2kp+1 prime: {len(hit)}: {hit}")
        print()

    # ---------------------------------------------------------------- heuristic, per range
    tabs = [("p < 10^6", p6, k6)]
    if (D / "t_1e6_1e7.txt").exists():
        p7, k7 = load_table("t_1e6_1e7.txt")
        tabs.append(("10^6 < p < 10^7", p7, k7))
    kmax = 400
    for name, p, k in tabs:
        keep = p > 3
        p, k = p[keep], k[keep]
        m0 = survival_model(p, kmax, False)
        m1 = survival_model(p, kmax, True)
        print(f"== heuristic against the count, {name} ({len(p)} primes) ==")
        mean0 = m0[:-1].sum() / len(p)          # E[kmin] = sum_{K >= 0} P(kmin > K)
        mean1 = m1[:-1].sum() / len(p)
        print(f"   mean k: observed {k.mean():.3f}, model M0 {mean0:.3f}, model M1 {mean1:.3f}")
        print("   number of p with smallest k > K:")
        print("      K     observed    M0 (independent)   M1 (small primes exact)")
        for K in KS:
            print(f"   {K:>4} {int((k > K).sum()):>12} {m0[K]:>16.2f} {m1[K]:>20.2f}")
        print(f"   observed max k = {k.max()};  K where the model expects 1 exponent beyond: "
              f"M0 {first_below(m0, 1)}, M1 {first_below(m1, 1)};  expects 0.1: "
              f"M0 {first_below(m0, 0.1)}, M1 {first_below(m1, 0.1)}")
        print()

    # ---------------------------------------------------------------- extrapolation
    print("== max k below x: K at which the model expects 1 / 0.5 / 0.1 exponents beyond ==")
    print("   (M0: independent tries; M1: divisibility of q by 5..199 as a random sieve)")
    obs = {}
    best = 0
    for s in summ:
        best = max(best, s["max_k"][0])
        obs[s["hi"]] = best
    for e in (5, 6, 7, 8, 9, 10, 12, 15, 18):
        x = 10 ** e
        kmax = 3000 if e > 12 else 1500
        sv = survival_integral(5, x, kmax)
        s1 = survival_mc(5, x, kmax)
        print(f"   x = 10^{e:<2}: M0 {first_below(sv, 1)} / {first_below(sv, 0.5)} / "
              f"{first_below(sv, 0.1)}    M1 {first_below(s1, 1)} / {first_below(s1, 0.5)} / "
              f"{first_below(s1, 0.1)}    (ln x)^2 = {math.log(x) ** 2:.0f}    "
              f"observed: {obs.get(x, '-')}")
    print()
    # how unlikely were the observed records under M1?
    for s in summ:
        if s["hi"] >= 10 ** 5:
            s1 = survival_mc(max(5, s["lo"]), s["hi"], 1500)
            print(f"   [{s['lo']}, {s['hi']}): observed max k = {s['max_k'][0]}; M1 expects "
                  f"{s1[s['max_k'][0] - 1]:.2f} exponents with k >= that, "
                  f"mean k {s1[:-1].sum() / s1[0]:.3f} (observed {s['mean_k']:.3f})")
    print()

    # ---------------------------------------------------------------- samples of large p
    files = sorted(D.glob("sample_*.json"), key=lambda f: int(f.stem.split("_")[1]))
    if files:
        print("== samples: consecutive primes starting at x (no exponent without auxiliary "
              "prime in any sample) ==")
    for f in files:
        s = json.loads(f.read_text())
        s1 = survival_mc(s["x"], s["last"] + 1, 3000, steps=1)
        s1 *= s["count"] / s1[0]
        print(f"   x = {s['x']:.0e}: {s['count']} primes, mean k {s['mean_k']:.3f} "
              f"(M1 {s1[:-1].sum() / s['count']:.3f}), median {s['median_k']}, 99% {s['q99']}, "
              f"max k {s['max_k'][0]} at p = {s['max_k'][1]} (M1 expects 1 beyond K = "
              f"{first_below(s1, 1)}),  ln x = {math.log(s['x']):.2f}")


if __name__ == "__main__":
    main()
