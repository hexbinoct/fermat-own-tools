"""Generate Fermat/CaseI/Families.lean: Case I for whole families of exponents (Legendre).

For q = 2kp + 1 prime the p-th powers modulo q are the 2k-th roots of unity, so Germain's two
conditions on q become
    (a) no h with h^(2k) = 1 and (h+1)^(2k) = 1 modulo q,
    (b) (2k)^(2k) != 1 modulo q.
For a fixed k not divisible by 3 the polynomials X^(2k) - 1 and (X+1)^(2k) - 1 are coprime over
the rationals, so there are integer polynomials A, B and a positive integer N_k with
    A * (X^(2k) - 1) + B * ((X+1)^(2k) - 1) = N_k.
Hence (a) can fail only if q divides N_k, and (b) only if q divides (2k)^(2k) - 1.

This script computes, for each k in the list KS:
  * the Bezout identity with the least possible N_k (extended Euclid over the rationals),
  * the primes dividing N_k * ((2k)^(2k) - 1),
  * the exceptional exponents p (those with 2kp + 1 among these primes),
  * for each odd exception, a nontrivial solution of u^p + v^p + w^p = 0 modulo q and another
    family that settles Case I for that p,
and writes the Lean file. Lean re-checks everything; this script is only a search.
It needs nothing beyond the Python standard library.

usage: python tools/gen_families.py            writes Fermat/CaseI/Families.lean
       python tools/gen_families.py --table    prints the table only
"""
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# k = 1 is Sophie Germain's own case (already in Fermat/Germain.lean); it is regenerated here
# as a test of the method. Legendre: k = 2, 4, 5, 7, 8. The rest is the same method further on.
KS = [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16]
LEGENDRE = [1, 2, 4, 5, 7, 8]


# ---------------------------------------------------------------- polynomials over Q
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def pdivmod(a, b):
    a = a[:]
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 0)
    while len(a) >= len(b):
        c = a[-1] / b[-1]
        d = len(a) - len(b)
        q[d] = c
        for i, y in enumerate(b):
            a[i + d] -= c * y
        trim(a)
    return trim(q), a


def bezout(n):
    """Integer polynomials A, B (lists, lowest degree first) and the least N > 0 with
    A * (X^n - 1) + B * ((X+1)^n - 1) = N. Returns None if the two are not coprime."""
    f = [Fraction(-1)] + [Fraction(0)] * (n - 1) + [Fraction(1)]
    g = [Fraction(1)]
    for _ in range(n):
        g = padd([Fraction(0)] + g, g)          # multiply by X + 1
    g = padd(g, [Fraction(-1)])
    r0, r1, s0, s1, t0, t1 = f, g, [Fraction(1)], [], [], [Fraction(1)]
    while r1:
        q, r = pdivmod(r0, r1)
        neg = [-c for c in q]
        r0, r1 = r1, r
        s0, s1 = s1, padd(s0, pmul(neg, s1))
        t0, t1 = t1, padd(t0, pmul(neg, t1))
    if len(r0) != 1:
        return None
    c = r0[0]
    u = [x / c for x in s0]
    v = [x / c for x in t0]
    N = 1
    for x in u + v:
        N = N * x.denominator // gcd(N, x.denominator)
    A = [int(x * N) for x in u]
    B = [int(x * N) for x in v]
    assert pmul([Fraction(x) for x in A], f) and padd(
        pmul([Fraction(x) for x in A], f), pmul([Fraction(x) for x in B], g)) == [Fraction(N)]
    return A, B, N


# ---------------------------------------------------------------- integers
def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    for s in small:
        if n % s == 0:
            return n == s
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in small:                     # deterministic below 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    c = 1
    while True:
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def prime_factors(n):
    out = set()
    d = 2
    while d < 10000 and d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if is_prime(m):
            out.add(m)
        else:
            d = rho(m)
            stack += [d, m // d]
    return sorted(out)


def is_aux(p, k):
    """Germain's two conditions for q = 2kp + 1, checked directly."""
    q = 2 * k * p + 1
    if not is_prime(q):
        return False
    roots = [h for h in range(1, q) if pow(h, 2 * k, q) == 1]
    return all(pow(h + 1, 2 * k, q) != 1 for h in roots) and pow(p, 2 * k, q) != 1


def witness(p, q):
    """u, v, w, all nonzero modulo q, with u^p + v^p + w^p = 0 modulo q."""
    powers = {}
    for u in range(1, q):
        powers.setdefault(pow(u, p, q), u)
    for a, u in sorted(powers.items()):
        b = (-1 - a) % q
        if b in powers:
            return u, powers[b], 1
    return None


def data(k):
    n = 2 * k
    A, B, N = bezout(n)
    M = n ** n - 1
    primes = prime_factors(N * M)
    exc = []
    for r in primes:
        if r % n == 1 and is_prime((r - 1) // n):
            p = (r - 1) // n
            exc.append(p)
            assert not is_aux(p, k)
    # the criterion is sharp: below a bound, every other prime exponent does get an auxiliary prime
    for p in range(2, 2000):
        if is_prime(p) and is_prime(n * p + 1):
            assert is_aux(p, k) == (p not in exc), (k, p)
    return dict(k=k, n=n, A=A, B=B, N=N, M=M, primes=primes, exc=exc,
                which={p: ("a" if N % (n * p + 1) == 0 else "") + ("b" if M % (n * p + 1) == 0 else "")
                       for p in exc})


# ---------------------------------------------------------------- Lean text
def poly(c):
    terms = []
    for i, x in enumerate(c):
        if x == 0:
            continue
        mono = "" if i == 0 else ("h" if i == 1 else f"h ^ {i}")
        mag = abs(x)
        body = str(mag) if not mono else (mono if mag == 1 else f"{mag} * {mono}")
        terms.append((x < 0, body))
    if not terms:
        return "0"
    s = ("-" if terms[0][0] else "") + terms[0][1]
    for neg, body in terms[1:]:
        s += (" - " if neg else " + ") + body
    return s


def wrap(s, indent, width=100, cont=None):
    """Break `s` at spaces; continuation lines get the indent `cont`."""
    cont = indent + "  " if cont is None else cont
    words, lines, cur = s.split(" "), [], ""
    for w in words:
        ind = indent if not lines else cont
        if cur and len(ind) + len(cur) + 1 + len(w) > width:
            lines.append(ind + cur)
            cur = w
        else:
            cur = (cur + " " + w) if cur else w
    lines.append((indent if not lines else cont) + cur)
    return "\n".join(lines)


def factor_str(N):
    parts = []
    for r in prime_factors(N):
        e = 0
        while N % r == 0:
            N //= r
            e += 1
        parts.append(str(r) if e == 1 else f"{r}^{e}")
    return " · ".join(parts)


HEADER = r'''import Fermat.Germain

/-!
# Case I for whole families of exponents (Legendre's extension of Sophie Germain)

GENERATED by `tools/gen_families.py`; change the generator, not this file.

Sophie Germain: if `p` and `2p + 1` are prime, Case I holds for `p`. This file does the same
for `q = 2kp + 1` with `k = 2, 4, 5, 7, 8` (Legendre's list `4p+1, 8p+1, 10p+1, 14p+1, 16p+1`)
and, by the same method, for `k = 10, 11, 13, 14, 16`. The theorems are about *all* `p` at
once; nothing is checked one exponent at a time.

**The result is classical.** Legendre 1823 for `k ≤ 8`; the criterion "`q` does not divide the
resultant of `X^(2k) - 1` and `(X+1)^(2k) - 1`" is Wendt 1894. Nothing here is new.

## The argument

Modulo a prime `q = 2kp + 1` the `p`-th powers of nonzero residues are `2k`-th roots of unity
(Fermat's little theorem). So Germain's two conditions (`AuxPrime`) follow from
* (a) there is no `h` with `h ^ (2k) = 1` and `(h + 1) ^ (2k) = 1` modulo `q`;
* (b) `p ^ (2k) ≠ 1` modulo `q`; as `2k · p = -1` modulo `q`, this says `(2k) ^ (2k) ≠ 1`.

For a fixed `k` not divisible by 3, the polynomials `X^(2k) - 1` and `(X+1)^(2k) - 1` have no
common root, so some integer combination of them is a nonzero constant:
`A · (X^(2k) - 1) + B · ((X+1)^(2k) - 1) = N_k`. This is one explicit polynomial identity
(`wendt_n` below, checked by `linear_combination`); no resultant theory is used. It shows that
(a) can fail only if `q ∣ N_k`, and (b) can fail only if `q ∣ (2k)^(2k) - 1`. So `q` works
unless it is one of the finitely many primes dividing `N_k · ((2k)^(2k) - 1)`, and each of
those is `2kp + 1` for at most one `p`.

(When `3 ∣ k` there is no such identity: a primitive cube root of unity `ω` has
`ω ^ 6 = (ω + 1) ^ 6 = 1`, and it exists modulo every prime `q ≡ 1 (mod 3)`. That is the
third barrier of `Fermat/Barriers.lean` again.)

The finite bookkeeping (the listed numbers are prime, they are all the primes dividing
`N_k · ((2k)^(2k) - 1)`, and which of them have the form `2kp + 1` with `p` prime) is done by
one boolean function `famCheck`, evaluated by the kernel (`decide +kernel`). The largest prime
that has to be recognised is `44479210368001`, a factor of `32^32 - 1`.

## Results (computed by the generator, then proved here)

@TABLE@

"Exceptions" are the primes `p` for which `2kp + 1` is prime but is *not* an auxiliary prime;
for each odd one this is proved (`not_auxPrime_p_q`), so the lists are exact. Case I still
holds for these `p` through another family, so the final theorems `caseI_of_legendre_n` have
no exceptions.
-/

namespace Fermat

/-! ### Trial division that the kernel can run -/

/-- No number among `d, d + 2, d + 4, …` whose square is at most `r` divides `r`.
The first argument is fuel. (The second is matched as a successor only to make the kernel
evaluate it at every step, instead of dragging along an unevaluated `3 + 2 + 2 + …`.) -/
def trial (r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | f + 1, d + 1 =>
    if r < (d + 1) * (d + 1) then true else r % (d + 1) != 0 && trial r f (d + 3)

/-- Primality by trial division. -/
def isPrimeTD (r : ℕ) : Bool :=
  decide (2 ≤ r) && (r == 2 || (r % 2 == 1 && trial r r 3))

theorem trial_true {r : ℕ} : ∀ f d, 0 < d → trial r f d = true →
    ∀ m, d ≤ m → m < d + 2 * f → (m - d) % 2 = 0 → m * m ≤ r → ¬ m ∣ r := by
  intro f
  induction f with
  | zero => intro d _ _ m h1 h2; omega
  | succ f ih =>
    intro d hd ht m h1 h2 h3 h4
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [trial] at ht
    split at ht
    · next hlt =>
      exact absurd (lt_of_lt_of_le hlt ((Nat.mul_le_mul h1 h1).trans h4)) (lt_irrefl _)
    · rw [Bool.and_eq_true, bne_iff_ne] at ht
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact fun hd => ht.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (d + 3) (by omega) ht.2 m (by omega) (by omega) (by omega) h4

theorem trial_false {r : ℕ} : ∀ f d, trial r f d = false →
    ∃ m, d ≤ m ∧ m * m ≤ r ∧ m ∣ r := by
  intro f
  induction f with
  | zero => intro d h; simp [trial] at h
  | succ f ih =>
    intro d ht
    cases d with
    | zero => simp [trial] at ht
    | succ d =>
      rw [trial] at ht
      split at ht
      · exact absurd ht (by simp)
      · next hlt =>
        rw [Bool.and_eq_false_iff] at ht
        rcases ht with ht | ht
        · refine ⟨d + 1, le_rfl, Nat.le_of_not_lt hlt, Nat.dvd_of_mod_eq_zero ?_⟩
          simpa using ht
        · obtain ⟨m, h1, h2, h3⟩ := ih (d + 3) ht
          exact ⟨m, by omega, h2, h3⟩

theorem isPrimeTD_iff (r : ℕ) : isPrimeTD r = true ↔ r.Prime := by
  constructor
  · intro h
    simp only [isPrimeTD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h2, h | ⟨hodd, ht⟩⟩ := h
    · rw [h]; exact Nat.prime_two
    · by_contra hnp
      have hf : (Nat.minFac r).Prime := Nat.minFac_prime (by omega)
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hdvd := Nat.minFac_dvd r
      have hle := Nat.minFac_le (n := r) (by omega)
      have hf2 : Nat.minFac r ≠ 2 := by
        intro h2'
        rw [h2'] at hdvd
        omega
      have hfodd := hf.eq_two_or_odd.resolve_left hf2
      have := hf.two_le
      exact trial_true r 3 (by norm_num) ht (Nat.minFac r) (by omega) (by omega) (by omega)
        (by rw [← sq]; exact hsq) hdvd
  · intro hr
    have h2 := hr.two_le
    simp only [isPrimeTD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨h2, ?_⟩
    rcases hr.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      by_contra ht
      rw [Bool.not_eq_true] at ht
      obtain ⟨m, hm3, hmm, hmd⟩ := trial_false r 3 ht
      rcases (Nat.dvd_prime hr).mp hmd with h1 | h1
      · omega
      · subst h1
        nlinarith

/-! ### Germain's conditions from a Bézout identity -/

/-- If the two polynomial equations `h ^ (2k) = 1`, `(h + 1) ^ (2k) = 1` force a fixed number
`N` to vanish, then `q = 2kp + 1` is an auxiliary prime for `p` unless it divides `N` or
`(2k) ^ (2k) - 1`. -/
theorem auxPrime_of_bezout {p k : ℕ} (N : ℕ) (hp : p.Prime) (hq : (2 * k * p + 1).Prime)
    (hN : ∀ h : ZMod (2 * k * p + 1), h ^ (2 * k) = 1 → (h + 1) ^ (2 * k) = 1 →
      ((N : ℕ) : ZMod (2 * k * p + 1)) = 0)
    (h1 : ¬ 2 * k * p + 1 ∣ N) (h2 : ¬ 2 * k * p + 1 ∣ (2 * k) ^ (2 * k) - 1) :
    AuxPrime p (2 * k * p + 1) := by
  refine auxPrime_of_check hp hq ?_ ?_
  · intro h hh hh1
    exact h1 ((ZMod.natCast_eq_zero_iff _ _).mp (hN h hh hh1))
  · intro hpk
    apply h2
    -- `2k · p = -1`, so `(2k)^(2k) · p^(2k) = 1`, so `(2k)^(2k) = 1`
    have hneg : ((2 * k : ℕ) : ZMod (2 * k * p + 1)) * (p : ZMod (2 * k * p + 1)) = -1 := by
      have : ((2 * k * p + 1 : ℕ) : ZMod (2 * k * p + 1)) = 0 := ZMod.natCast_self _
      push_cast at this ⊢
      linear_combination this
    have hpow : ((2 * k : ℕ) : ZMod (2 * k * p + 1)) ^ (2 * k) = 1 := by
      have := congrArg (· ^ (2 * k)) hneg
      simp only [mul_pow, hpk, mul_one, Even.neg_pow (even_two_mul k), one_pow] at this
      exact this
    rw [← (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd hq (by simpa using Nat.not_prime_one)
      · omega))), ← ZMod.natCast_eq_natCast_iff]
    rw [Nat.cast_one, Nat.cast_pow]
    exact hpow.symm

/-- The finite bookkeeping for one `k`, as a function the kernel evaluates:
every number in `L` is prime; every prime dividing `N · ((2k)^(2k) - 1)` is in `L`; and whenever
`r ∈ L` has the form `2k · c + 1`, either `c` is a listed exception or `c` is not prime. -/
def famCheck (k N : ℕ) (L E : List ℕ) : Bool :=
  L.all isPrimeTD && decide (N * ((2 * k) ^ (2 * k) - 1) ∣ L.prod ^ (2 * k)) &&
    L.all fun r =>
      r % (2 * k) != 1 || E.contains ((r - 1) / (2 * k)) || !isPrimeTD ((r - 1) / (2 * k))

/-- **Legendre's theorem, general form.** Given the Bézout identity for `k` (as its
consequence `hN`) and the bookkeeping `famCheck`, the prime `q = 2kp + 1` is an auxiliary prime
for every prime `p` outside the exception list `E`. -/
theorem auxPrime_of_cert {p k N : ℕ} {L E : List ℕ} (hc : famCheck k N L E = true)
    (hp : p.Prime) (hq : (2 * k * p + 1).Prime)
    (hN : ∀ h : ZMod (2 * k * p + 1), h ^ (2 * k) = 1 → (h + 1) ^ (2 * k) = 1 →
      ((N : ℕ) : ZMod (2 * k * p + 1)) = 0)
    (hE : p ∉ E) : AuxPrime p (2 * k * p + 1) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd hq (by simpa using Nat.not_prime_one)
    · exact hk
  simp only [famCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hprime, hdvd⟩, hcand⟩ := hc
  -- a prime `q = 2kp + 1` dividing `N · ((2k)^(2k) - 1)` is impossible
  have key : ¬ 2 * k * p + 1 ∣ N * ((2 * k) ^ (2 * k) - 1) := by
    intro hd
    have hq' : Prime (2 * k * p + 1) := Nat.prime_iff.mp hq
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq').mp (hq'.dvd_of_dvd_pow (hd.trans hdvd))
    have hrp : r.Prime := (isPrimeTD_iff r).mp (hprime r hr)
    have hqr' : 2 * k * p + 1 = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    have hc := hcand r hr
    have hmod : r % (2 * k) = 1 := by
      rw [← hqr', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (r - 1) / (2 * k) = p := by
      rw [← hqr', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
    rw [hmod, hdiv] at hc
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    rcases hc with hc | hc
    · exact hE hc
    · rw [(isPrimeTD_iff p).mpr hp] at hc
      exact absurd hc (by simp)
  exact auxPrime_of_bezout N hp hq hN (fun hd => key (hd.mul_right _))
    (fun hd => key (hd.mul_left _))

/-- A nontrivial solution modulo `q` shows that `q` is not an auxiliary prime. -/
theorem not_auxPrime_of_solution {p q : ℕ} (u v w : ℕ) (h0 : (u ^ p + v ^ p + w ^ p) % q = 0)
    (h1 : u * v * w % q ≠ 0) : ¬ AuxPrime p q := by
  intro aux
  have h : (u : ZMod q) ^ p + (v : ZMod q) ^ p + (w : ZMod q) ^ p = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
    exact_mod_cast this
  have h' := aux.c1 _ _ _ h
  apply h1
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  exact_mod_cast h'
'''


def emit_family(d, all_data):
    k, n, N = d["k"], d["n"], d["N"]
    exc = d["exc"]
    odd_exc = [p for p in exc if p != 2]
    out = []
    title = f"`q = {n}p + 1` (`k = {k}`)"
    if k == 1:
        title += ": Sophie Germain's own case, as a test of the method"
    out.append(f"/-! ### {title} -/")
    out.append("")
    out.append(f"/-- Bézout identity for `X^{n} - 1` and `(X+1)^{n} - 1`: a combination of the two "
               f"equals\n`{N} = {factor_str(N)}`. -/")
    out.append(f"theorem wendt_{n} {{R : Type*}} [CommRing R] (h : R) (h1 : h ^ {n} = 1) "
               f"(h2 : (h + 1) ^ {n} = 1) :\n    (({N} : ℕ) : R) = 0 := by")
    out.append("  push_cast")
    out.append("  linear_combination")
    out.append(wrap(f"({poly(d['A'])}) * h1 +", "    "))
    out.append(wrap(f"({poly(d['B'])}) * h2", "    "))
    out.append("")
    L = ", ".join(map(str, d["primes"]))
    E = ", ".join(map(str, exc))
    if exc:
        tail = (f"those of the form `{n}p + 1` with `p` prime are "
                + ", ".join(f"`{n * p + 1}` (`p = {p}`)" for p in exc))
    else:
        tail = f"none of them is `{n}p + 1` with `p` prime"
    out.append(wrap(f"/-- The primes dividing `{N} · ({n}^{n} - 1)`; {tail}. -/", "", cont=""))
    out.append(wrap(f"theorem cert_{n} : famCheck {k} {N} [{L}] [{E}] = true := by", "",
                    cont="    "))
    out.append("  decide +kernel")
    out.append("")
    # the auxiliary prime theorem
    hyps = "(hp : p.Prime)"
    if 2 in exc:
        hyps += " (hodd : Odd p)"
    hyps += f" (hq : ({n} * p + 1).Prime)"
    for p in odd_exc:
        hyps += f" (h{p} : p ≠ {p})"
    if not exc:
        hE = ["    List.not_mem_nil"]
    else:
        hE = ["    (by"]
        if 2 in exc:
            hE.append("      obtain ⟨m, hm⟩ := hodd")
        hE += ["      intro hmem",
               "      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem",
               "      omega)"]
    doc = f"`{n}p + 1`, when prime, is an auxiliary prime for the prime `p`"
    if odd_exc:
        doc += ", except for `p = " + "`, `p = ".join(map(str, odd_exc)) + "`"
    if 2 in exc:
        doc += (" (and `p = 2`)" if odd_exc else ", except for `p = 2`")
    out.append(wrap(f"/-- {doc}. -/", "", cont=""))
    out.append(wrap(f"theorem auxPrime_legendre_{n} {{p : ℕ}} {hyps} :", "", cont="    "))
    out.append(f"    AuxPrime p ({n} * p + 1) :=")
    out.append(f"  auxPrime_of_cert (k := {k}) cert_{n} hp hq (fun h => wendt_{n} h)")
    out += hE
    out.append("")
    # exceptions are genuine
    for p in odd_exc:
        q = n * p + 1
        u, v, w = witness(p, q)
        assert (pow(u, p, q) + pow(v, p, q) + pow(w, p, q)) % q == 0 and u * v * w % q
        out.append(f"/-- The exception is genuine: `{u}^{p} + {v}^{p} + {w}^{p} ≡ 0 (mod {q})`. -/")
        out.append(f"theorem not_auxPrime_{p}_{q} : ¬ AuxPrime {p} {q} :=")
        out.append(f"  not_auxPrime_of_solution {u} {v} {w} (by decide +kernel) (by decide +kernel)")
        out.append("")
    # Case I
    doc = f"**Case I whenever `{n}p + 1` is prime**"
    if k == 1:
        doc += " (Sophie Germain's theorem again, by the method of this file)"
    elif k in LEGENDRE:
        doc += " (Legendre)"
    if odd_exc:
        doc += (". No exception: for `p = " + "`, `p = ".join(map(str, odd_exc))
                + "` another family applies")
    out.append(wrap(f"/-- {doc}. -/", "", cont=""))
    out.append(f"theorem caseI_of_legendre_{n} {{p : ℕ}} (hp : p.Prime) (hodd : Odd p) "
               f"(hq : ({n} * p + 1).Prime)\n"
               "    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)\n"
               "    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :\n"
               "    (p : ℤ) ∣ x * y * z := by")
    for p in odd_exc:
        # an earlier family that settles this exponent
        alt = next(e for e in all_data if e["k"] < k and is_prime(e["n"] * p + 1)
                   and p not in e["exc"])
        out.append(f"  rcases eq_or_ne p {p} with rfl | h{p}")
        out.append(f"  · exact caseI_of_legendre_{alt['n']} hp hodd (by norm_num) h hxy hyz hzx")
    args = "hp" + (" hodd" if 2 in exc else "") + " hq" + "".join(f" h{p}" for p in odd_exc)
    out.append(f"  exact caseI hp hodd (auxPrime_legendre_{n} {args}) h hxy hyz hzx")
    out.append("")
    return "\n".join(out)


def table(all_data):
    rows = ["| `k` | `q` | `N_k` | primes `r ≡ 1 (mod 2k)` dividing `N_k · ((2k)^(2k) - 1)` | "
            "exceptions `p` (`q`) |", "|---|---|---|---|---|"]
    for d in all_data:
        n = d["n"]
        cong = [r for r in d["primes"] if r % n == 1]
        ex = ", ".join(f"{p} ({n * p + 1})" for p in d["exc"]) or "none"
        rows.append(f"| {d['k']} | `{n}p + 1` | {factor_str(d['N'])} | "
                    f"{', '.join(map(str, cong)) or 'none'} | {ex} |")
    return "\n".join(rows)


FOOTER = r'''/-! ### Summary -/

/-- **Legendre's theorem** (1823): Case I of Fermat's Last Theorem holds for the odd prime `p`
as soon as one of `2p + 1`, `4p + 1`, `8p + 1`, `10p + 1`, `14p + 1`, `16p + 1` is prime. -/
theorem caseI_of_legendre {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : (2 * p + 1).Prime ∨ (4 * p + 1).Prime ∨ (8 * p + 1).Prime ∨ (10 * p + 1).Prime ∨
      (14 * p + 1).Prime ∨ (16 * p + 1).Prime)
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z := by
  rcases hq with hq | hq | hq | hq | hq | hq
  · exact caseI_of_legendre_2 hp hodd hq h hxy hyz hzx
  · exact caseI_of_legendre_4 hp hodd hq h hxy hyz hzx
  · exact caseI_of_legendre_8 hp hodd hq h hxy hyz hzx
  · exact caseI_of_legendre_10 hp hodd hq h hxy hyz hzx
  · exact caseI_of_legendre_14 hp hodd hq h hxy hyz hzx
  · exact caseI_of_legendre_16 hp hodd hq h hxy hyz hzx

/-- The same for every multiplier treated in this file: Case I holds for the odd prime `p` as
soon as `n * p + 1` is prime for one `n` in the list. -/
theorem caseI_of_family {p n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hn : n ∈ [@NS@]) (hq : (n * p + 1).Prime)
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with @RFLS@
@CASES@

end Fermat
'''


def main():
    all_data = [data(k) for k in KS]
    tab = table(all_data)
    if "--table" in sys.argv:
        print(tab)
        return
    parts = [HEADER.replace("@TABLE@", tab)]
    for d in all_data:
        parts.append(emit_family(d, all_data))
    ns = [d["n"] for d in all_data]
    footer = (FOOTER.replace("@NS@", ", ".join(map(str, ns)))
              .replace("@RFLS@", " | ".join(["rfl"] * len(ns)))
              .replace("@CASES@", "\n".join(
                  f"  · exact caseI_of_legendre_{n} hp hodd hq h hxy hyz hzx" for n in ns)))
    parts.append(footer)
    path = ROOT / "Fermat" / "CaseI" / "Families.lean"
    path.write_text("\n".join(parts), encoding="utf-8")
    print(f"wrote {path}")
    print(tab)


if __name__ == "__main__":
    main()
