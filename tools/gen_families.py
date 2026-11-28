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
  * the primes dividing N_k * ((2k)^(2k) - 1), with Lucas certificates for the large ones,
  * the exceptional exponents p (those with 2kp + 1 among these primes),
  * for each exception, a witness that 2kp + 1 really fails (a nontrivial solution of
    u^p + v^p + w^p = 0 modulo q, or u with u^p = p) and another auxiliary prime for that p,
and writes the Lean file. Lean re-checks everything; this script is only a search.
It needs nothing beyond the Python standard library.

usage: python tools/gen_families.py            writes Fermat/CaseI/Families.lean
       python tools/gen_families.py --table    prints the table only
"""
import re
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# k = 1 is Sophie Germain's own case (already in Fermat/Germain.lean); it is regenerated here
# as a test of the method. Legendre: k = 2, 4, 5, 7, 8. The rest is the same method further on.
# Multiples of 3 are impossible (cube roots of unity). Beyond 22 the pure-Python factoring of
# (2k)^(2k) - 1 below gets slow; nothing else stands in the way.
KS = [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22]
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


def cyclotomic_values(n):
    """The values Phi_d(n) for d | n; their product is n^n - 1."""
    vals = {}
    for d in range(1, n + 1):
        if n % d == 0:
            v = n ** d - 1
            for e, w in vals.items():
                if d % e == 0:
                    v //= w
            vals[d] = v
    return list(vals.values())


TRIAL_LIMIT = 10 ** 7       # primes above this get a Lucas certificate instead of trial division


def pratt(r, done):
    """Lucas certificates (r, a, primes dividing r - 1) for r and, before it, for every large
    prime the certificate of r depends on. `done` collects the primes already certified."""
    out = []
    if r in done:
        return out
    S = prime_factors(r - 1)
    for s_ in S:
        if s_ > TRIAL_LIMIT:
            out += pratt(s_, done)
    a = 2
    while not all(pow(a, (r - 1) // s_, r) != 1 for s_ in S):
        a += 1
    assert pow(a, r - 1, r) == 1
    done.add(r)
    out.append((r, a, S))
    return out


def is_aux(p, k):
    """Germain's two conditions for q = 2kp + 1, checked directly."""
    q = 2 * k * p + 1
    if not is_prime(q):
        return False
    roots = [h for h in range(1, q) if pow(h, 2 * k, q) == 1]
    return all(pow(h + 1, 2 * k, q) != 1 for h in roots) and pow(p, 2 * k, q) != 1


def witness(p, q):
    """u, v, w, all nonzero modulo q, with u^p + v^p + w^p = 0 modulo q; None if there is none."""
    powers = {}
    for u in range(1, q):
        powers.setdefault(pow(u, p, q), u)
    for a, u in sorted(powers.items()):
        b = (-1 - a) % q
        if b in powers:
            return u, powers[b], 1
    return None


def root_witness(p, q):
    """u with u^p = p modulo q; None if there is none."""
    for u in range(1, q):
        if pow(u, p, q) == p % q:
            return u
    return None


def data(k):
    n = 2 * k
    A, B, N = bezout(n)
    M = n ** n - 1
    primes = set(prime_factors(N))
    for v in cyclotomic_values(n):
        primes |= set(prime_factors(v))
    primes = sorted(primes)
    rest = N * M
    for r in primes:
        while rest % r == 0:
            rest //= r
    assert rest == 1
    exc = []
    for r in primes:
        if r % n == 1 and is_prime((r - 1) // n):
            p = (r - 1) // n
            exc.append(p)
            assert not is_aux(p, k)
    # the criterion is sharp: below a bound, every other prime exponent does get an auxiliary prime
    for p in range(2, 1000):
        if is_prime(p) and is_prime(n * p + 1):
            assert is_aux(p, k) == (p not in exc), (k, p)
    done, certs = set(), []
    for r in primes:
        if r > TRIAL_LIMIT:
            certs += pratt(r, done)
    return dict(k=k, n=n, A=A, B=B, N=N, M=M, primes=primes, exc=exc, certs=certs)


# ---------------------------------------------------------------- Lean text
def poly(c):
    terms = []
    for i, x in enumerate(c):
        if x == 0:
            continue
        mono = "" if i == 0 else ("h" if i == 1 else f"h~^~{i}")      # '~': no line break here
        mag = abs(x)
        body = str(mag) if not mono else (mono if mag == 1 else f"{mag}~*~{mono}")
        terms.append((x < 0, body))
    if not terms:
        return "0"
    s = ("-" if terms[0][0] else "") + terms[0][1]
    for neg, body in terms[1:]:
        s += (" - " if neg else " + ") + body
    return s


def wrap(s, indent, width=100, cont=None):
    """Break `s` at spaces (never inside backticks, never at a '~', which is then turned into
    a space); continuation lines get the indent `cont`."""
    cont = indent + "  " if cont is None else cont
    words, lines, cur = re.findall(r"(?:`[^`]*`|[^ `])+", s), [], ""
    for w in words:
        ind = indent if not lines else cont
        if cur and len(ind) + len(cur) + 1 + len(w) > width:
            lines.append(ind + cur)
            cur = w
        else:
            cur = (cur + " " + w) if cur else w
    lines.append((indent if not lines else cont) + cur)
    return "\n".join(lines).replace("~", " ")


def factor_str(N):
    parts = []
    for r in prime_factors(N):
        e = 0
        while N % r == 0:
            N //= r
            e += 1
        parts.append(str(r) if e == 1 else f"{r}^{e}")
    return " · ".join(parts)


HEADER = r'''import Fermat.CaseI.Certificate

/-!
# Case I for whole families of exponents (Legendre's extension of Sophie Germain)

GENERATED by `tools/gen_families.py`; change the generator, not this file.

Sophie Germain: if `p` and `2p + 1` are prime, Case I holds for `p`. This file does the same
for `q = 2kp + 1` with `k = 2, 4, 5, 7, 8` (Legendre's list `4p+1, 8p+1, 10p+1, 14p+1, 16p+1`)
and, by the same method, for every further `k ≤ 22` not divisible by 3
(`k = 10, 11, 13, 14, 16, 17, 19, 20, 22`). The theorems are about *all* `p` at once; nothing
is checked one exponent at a time. Summary: `caseI_of_legendre`, `caseI_of_family`.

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
one boolean function `famCheck`, evaluated by the kernel (`decide +kernel`). Primes below
`10^7` are recognised by trial division, the larger ones (up to
`29604281041250521291043`, a factor of `38^38 - 1`) by Lucas' test.

The method does not stop at `k = 22`; the generator does, because it factors `(2k)^(2k) - 1`
with nothing but the Python standard library.

## Results (computed by the generator, then proved here)

@TABLE@

"Exceptions" are the primes `p` for which `2kp + 1` is prime but is *not* an auxiliary prime.
Both directions are proved: `auxPrime_legendre_n` (every other prime `p` with `2kp + 1` prime
gets `2kp + 1` as auxiliary prime) and `not_auxPrime_p_q` (the listed ones do not). Case I
still holds for the exceptional `p`, through another auxiliary prime, so the final theorems
`caseI_of_legendre_n` have no exceptions. All exceptions but one are settled by an earlier
family; `p = 3313` (`k = 17`) is not, and gets the auxiliary prime `76 · 3313 + 1`.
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

/-! ### Lucas' primality test with modular powers, for the larger primes

Trial division is hopeless for a number like `325703497841450045153`. Lucas' test (1876) is the
converse of Fermat's little theorem: `r` is prime if some `a` has `a ^ (r - 1) = 1` but
`a ^ ((r - 1) / s) ≠ 1` modulo `r` for every prime `s` dividing `r - 1`. -/

/-- `strict n f = f n`, written so that the kernel evaluates `n` before going on. -/
def strict (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem strict_eq (n : ℕ) (f : ℕ → ℕ) : strict n f = f n := by
  cases n <;> rfl

/-- `a ^ e % m` by repeated squaring. The first argument is fuel. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e =>
    if e = 0 then 1 % m
    else strict (powModAux m f a (e / 2)) fun t =>
      if e % 2 = 0 then t * t % m else t * t % m * a % m

/-- `a ^ e % m` by repeated squaring. -/
def powMod (m a e : ℕ) : ℕ := powModAux m e a e

theorem powModAux_eq (m : ℕ) : ∀ f a e, e < 2 ^ f → powModAux m f a e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro a e he
    have : e = 0 := by simpa using he
    subst this
    simp [powModAux]
  | succ f ih =>
    intro a e he
    rw [powModAux]
    split
    · next h0 => subst h0; simp
    · have ih' := ih a (e / 2) (by rw [pow_succ] at he; omega)
      rw [strict_eq, ih']
      split
      · next h2 =>
        rw [← Nat.mul_mod, ← pow_add]
        congr 2
        omega
      · next h2 =>
        rw [← Nat.mul_mod, ← pow_add, Nat.mod_mul_mod, ← pow_succ]
        congr 2
        omega

theorem powMod_eq (m a e : ℕ) : powMod m a e = a ^ e % m :=
  powModAux_eq m e a e Nat.lt_two_pow_self

/-- One Lucas certificate `(r, a, S)`: `S` lists the primes dividing `r - 1` (each either
already known to be prime, or small enough for trial division) and `a` is a witness. -/
def prattStep (known : List ℕ) (c : ℕ × ℕ × List ℕ) : Bool :=
  decide (1 < c.1) && powMod c.1 c.2.1 (c.1 - 1) == 1 &&
    decide (c.1 - 1 ∣ c.2.2.prod ^ c.1.log2) &&
    c.2.2.all fun s =>
      (known.contains s || isPrimeTD s) && powMod c.1 c.2.1 ((c.1 - 1) / s) != 1

/-- A chain of Lucas certificates; each may use the primes certified before it. -/
def prattAll : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | known, c :: cs => prattStep known c && prattAll (c.1 :: known) cs

theorem prattStep_prime {known : List ℕ} (hk : ∀ s ∈ known, s.Prime) {c : ℕ × ℕ × List ℕ}
    (h : prattStep known c = true) : c.1.Prime := by
  obtain ⟨r, a, S⟩ := c
  simp only [prattStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_eq_mem, bne_iff_ne, ne_eq, powMod_eq] at h
  obtain ⟨⟨⟨h1, hpow⟩, hdvd⟩, hS⟩ := h
  have cast_eq_one : ∀ x : ℕ, ((x : ZMod r) = 1 ↔ x % r = 1) := by
    intro x
    have := ZMod.natCast_eq_natCast_iff' x 1 r
    rw [Nat.cast_one, Nat.mod_eq_of_lt h1] at this
    exact this
  refine lucas_primality r (a : ZMod r) ?_ ?_
  · rw [← Nat.cast_pow, cast_eq_one]
    exact hpow
  · intro q hq hqd
    have hq' := Nat.prime_iff.mp hq
    obtain ⟨s, hs, hqs⟩ := (Prime.dvd_prod_iff hq').mp (hq'.dvd_of_dvd_pow (hqd.trans hdvd))
    obtain ⟨hsp, hne⟩ := hS s hs
    have hsprime : s.Prime := by
      rcases hsp with h | h
      · exact hk s h
      · exact (isPrimeTD_iff s).mp h
    have hqs' : q = s := (Nat.prime_dvd_prime_iff_eq hq hsprime).mp hqs
    subst hqs'
    rw [← Nat.cast_pow, Ne, cast_eq_one]
    exact hne

theorem prattAll_prime : ∀ (cs : List (ℕ × ℕ × List ℕ)) (known : List ℕ),
    (∀ s ∈ known, s.Prime) → prattAll known cs = true → ∀ c ∈ cs, c.1.Prime := by
  intro cs
  induction cs with
  | nil => intro _ _ _ c hc; simp at hc
  | cons c cs ih =>
    intro known hk h d hd
    rw [prattAll, Bool.and_eq_true] at h
    have hc := prattStep_prime hk h.1
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · refine ih (c.1 :: known) ?_ h.2 d hd
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hc
      · exact hk s hs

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
every number in `L` is prime (by a Lucas certificate in `C`, or else by trial division); every
prime dividing `N · ((2k)^(2k) - 1)` is in `L`; and whenever `r ∈ L` has the form `2k · c + 1`,
either `c` is a listed exception or `c` is not prime. -/
def famCheck (k N : ℕ) (L E : List ℕ) (C : List (ℕ × ℕ × List ℕ)) : Bool :=
  prattAll [] C && (L.all fun r => (C.map (·.1)).contains r || isPrimeTD r) &&
    decide (N * ((2 * k) ^ (2 * k) - 1) ∣ L.prod ^ (2 * k)) &&
    L.all fun r =>
      r % (2 * k) != 1 || E.contains ((r - 1) / (2 * k)) || !isPrimeTD ((r - 1) / (2 * k))

/-- **Legendre's theorem, general form.** Given the Bézout identity for `k` (as its
consequence `hN`) and the bookkeeping `famCheck`, the prime `q = 2kp + 1` is an auxiliary prime
for every prime `p` outside the exception list `E`. -/
theorem auxPrime_of_cert {p k N : ℕ} {L E : List ℕ} {C : List (ℕ × ℕ × List ℕ)}
    (hc : famCheck k N L E C = true) (hp : p.Prime) (hq : (2 * k * p + 1).Prime)
    (hN : ∀ h : ZMod (2 * k * p + 1), h ^ (2 * k) = 1 → (h + 1) ^ (2 * k) = 1 →
      ((N : ℕ) : ZMod (2 * k * p + 1)) = 0)
    (hE : p ∉ E) : AuxPrime p (2 * k * p + 1) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd hq (by simpa using Nat.not_prime_one)
    · exact hk
  simp only [famCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hC, hprime⟩, hdvd⟩, hcand⟩ := hc
  have hL : ∀ r ∈ L, r.Prime := by
    intro r hr
    rcases Bool.or_eq_true _ _ ▸ hprime r hr with h | h
    · obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      exact prattAll_prime C [] (by simp) hC c hcC
    · exact (isPrimeTD_iff r).mp h
  -- a prime `q = 2kp + 1` dividing `N · ((2k)^(2k) - 1)` is impossible
  have key : ¬ 2 * k * p + 1 ∣ N * ((2 * k) ^ (2 * k) - 1) := by
    intro hd
    have hq' : Prime (2 * k * p + 1) := Nat.prime_iff.mp hq
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq').mp (hq'.dvd_of_dvd_pow (hd.trans hdvd))
    have hqr' : 2 * k * p + 1 = r := (Nat.prime_dvd_prime_iff_eq hq (hL r hr)).mp hqr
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

/-- If `p` is a `p`-th power modulo `q`, then `q` is not an auxiliary prime. -/
theorem not_auxPrime_of_power {p q : ℕ} (u : ℕ) (h : u ^ p % q = p % q) : ¬ AuxPrime p q := by
  intro aux
  apply aux.c2 u
  have := (ZMod.natCast_eq_natCast_iff (u ^ p) p q).mpr h
  exact_mod_cast this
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
    out.append(wrap(f"/-- Bézout identity for `X^{n} - 1` and `(X+1)^{n} - 1`: a combination of "
                    f"the two equals `{N}`" + ("" if is_prime(N) else f" `= {factor_str(N)}`")
                    + ". -/", "", cont=""))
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
    C = ", ".join(f"({r}, {a}, [{', '.join(map(str, S))}])" for r, a, S in d["certs"])
    out.append(wrap(f"theorem cert_{n} : famCheck {k} {N} [{L}] [{E}] [{C}] = true := by", "",
                    cont="    "))
    out.append("  decide +kernel")
    out.append("")
    # the auxiliary prime theorem
    hyps = "(hp~:~p.Prime)"
    if 2 in exc:
        hyps += " (hodd~:~Odd~p)"
    hyps += f" (hq~:~({n}~*~p~+~1).Prime)"
    for p in odd_exc:
        hyps += f" (h{p}~:~p~≠~{p})"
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
        doc += ", except for `p = " + "`, `".join(map(str, odd_exc)) + "`"
    if 2 in exc:
        doc += (" (and `p = 2`)" if odd_exc else ", except for `p = 2`")
    out.append(wrap(f"/-- {doc}. -/", "", cont=""))
    out.append(wrap(f"theorem auxPrime_legendre_{n} {{p : ℕ}} {hyps} :", "", cont="    "))
    out.append(f"    AuxPrime p ({n} * p + 1) :=")
    out.append(f"  auxPrime_of_cert (k := {k}) cert_{n} hp hq (fun h => wendt_{n} h)")
    out += hE
    out.append("")
    # exceptions are genuine
    for p in exc:
        q = n * p + 1
        wit = witness(p, q)
        if wit:
            u, v, w = wit
            assert (pow(u, p, q) + pow(v, p, q) + pow(w, p, q)) % q == 0 and u * v * w % q
            out.append(f"/-- The exception is genuine: "
                       f"`{u}^{p} + {v}^{p} + {w}^{p} ≡ 0 (mod {q})`. -/")
            out.append(f"theorem not_auxPrime_{p}_{q} : ¬ AuxPrime {p} {q} :=")
            out.append(f"  not_auxPrime_of_solution {u} {v} {w} (by decide +kernel) "
                       "(by decide +kernel)")
        else:
            u = root_witness(p, q)
            assert pow(u, p, q) == p
            out.append(f"/-- The exception is genuine: `{u}^{p} ≡ {p} (mod {q})`. "
                       "(Here the first of Germain's\nconditions does hold.) -/")
            out.append(f"theorem not_auxPrime_{p}_{q} : ¬ AuxPrime {p} {q} :=")
            out.append(f"  not_auxPrime_of_power {u} (by decide +kernel)")
        out.append("")
    # exceptions that no earlier family settles: one auxiliary prime found by search
    direct = {}
    for p in odd_exc:
        if not any(e["k"] < k and is_prime(e["n"] * p + 1) and p not in e["exc"]
                   for e in all_data):
            k2 = next(j for j in range(1, 1000) if is_aux(p, j))
            q2 = 2 * k2 * p + 1
            g = min(h for h in range(2, q2) if pow(h, 2 * k2, q2) == 1
                    and all(pow(h, j, q2) != 1 for j in range(1, 2 * k2)))
            direct[p] = q2
            out.append("set_option maxRecDepth 100000 in")
            out.append(f"/-- An auxiliary prime for `p = {p}` outside the families of this file "
                       f"(`k = {k2}`), by the\ncertificate of `Fermat/CaseI/Certificate.lean`. -/")
            out.append(f"theorem auxPrime_{p}_{q2} : AuxPrime {p} {q2} :=")
            out.append(f"  auxPrime_of_root (p := {p}) (k := {k2}) {g} (by norm_num) (by norm_num)")
            out.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) "
                       "(by decide +kernel)")
            out.append("")
    # Case I
    doc = f"**Case I whenever `{n}p + 1` is prime**"
    if k == 1:
        doc += " (Sophie Germain's theorem again, by the method of this file)"
    elif k in LEGENDRE:
        doc += " (Legendre)"
    if odd_exc:
        doc += (". No exception: `p = " + "`, `".join(map(str, odd_exc))
                + "` " + ("is" if len(odd_exc) == 1 else "are") + " settled by another auxiliary prime")
    out.append(wrap(f"/-- {doc}. -/", "", cont=""))
    out.append(f"theorem caseI_of_legendre_{n} {{p : ℕ}} (hp : p.Prime) (hodd : Odd p) "
               f"(hq : ({n} * p + 1).Prime)\n"
               "    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)\n"
               "    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :\n"
               "    (p : ℤ) ∣ x * y * z := by")
    for p in odd_exc:
        # an earlier family that settles this exponent
        alt = next((e for e in all_data if e["k"] < k and is_prime(e["n"] * p + 1)
                    and p not in e["exc"]), None)
        out.append(f"  rcases eq_or_ne p {p} with rfl | h{p}")
        if alt:
            out.append(f"  · exact caseI_of_legendre_{alt['n']} hp hodd (by norm_num) h hxy hyz hzx")
        else:
            out.append(f"  · exact caseI hp hodd auxPrime_{p}_{direct[p]} h hxy hyz hzx")
    args = "hp" + (" hodd" if 2 in exc else "") + " hq" + "".join(f" h{p}" for p in odd_exc)
    out.append(f"  exact caseI hp hodd (auxPrime_legendre_{n} {args}) h hxy hyz hzx")
    out.append("")
    return "\n".join(out)


def table(all_data):
    rows = []
    for d in all_data:
        n = d["n"]
        ex = ", ".join(f"`{p}` (`q = {n * p + 1}`)" for p in d["exc"]) or "none"
        rows.append(wrap(f"* `k = {d['k']}`, `q = {n}p + 1`: `N = {factor_str(d['N'])}`; "
                         f"exceptions `p`: {ex}.", ""))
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
@RFLS@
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
              .replace("@RFLS@", wrap("rcases hn with " + " | ".join(["rfl"] * len(ns)), "  ",
                                        cont="    "))
              .replace("@CASES@", "\n".join(
                  f"  · exact caseI_of_legendre_{n} hp hodd hq h hxy hyz hzx" for n in ns)))
    parts.append(footer)
    path = ROOT / "Fermat" / "CaseI" / "Families.lean"
    path.write_text("\n".join(parts), encoding="utf-8")
    print(f"wrote {path}")
    print(tab)


if __name__ == "__main__":
    main()
