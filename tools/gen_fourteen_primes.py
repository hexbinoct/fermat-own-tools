"""Generate the table for "every maximal ideal with at most M residues is principal" on
the numbers with n = (p - 1)/2 components (the real numbers at p), M Hermite's bound; written
for 29 (fourteen components, M = 14,702,908), and used for 31 through
tools/gen_fifteen_primes.py and for 37, with a smaller bound, through
tools/gen_eighteen_primes.py:

    Fermat/<P>/<N>/PrimeCheck.lean     the checks, as plain functions on Nat
    Fermat/<P>/<N>/PrimeTabNN.lean     the table, in parts, each checked by the kernel
    Fermat/<P>/<N>/PrimeCover.lean     the parts put together

All three import nothing from Mathlib. `Principal.lean` (hand-written) proves what the checks
mean.

What has to be shown (experiments/path_x_real.py for M): for every prime q = +-1 (mod p) up
to M a number of norm +-q (68,077 primes at 29), and for the other primes q with a power
q^f = +-1 (mod p) up to M a number of norm +-q^f (42 at 29).

The norm without multiplying n-component numbers (journal entry 43). For a number x:

  * |norm(x)| <= (T(x)/n)^(n/2), the inequality of the means; T is a quadratic form;
  * for a prime m = 1 (mod p) there are n ring homomorphisms to Z/m, and the product of their
    values at x is norm(x) modulo m; each value is a linear form in the components.

So if norm(x) = e*s modulo two auxiliary primes m1, m2 (the same sign e = +-1 for both) and
(T(x)/n)^(n/2) + s < m1*m2, then norm(x) = e*s. The kernel evaluates a linear form as ONE
product of two large numbers (the components spread 40 binary digits apart, the
coefficients packed in reverse; the middle digit of the product is the linear form).

Completeness (that the table holds every prime = +-1 up to M): the kernel walks through all
candidates m = pj + 1, pj + p - 1; a candidate that has a common factor with the product of
the primes up to the square root of M is composite; every other one must be the next entry.

The numbers of prescribed norm come from experiments/path_z_balanced.gp (PARI/GP, a search by
lattice reduction; a minute and a half at 29).

    python3 tools/gen_fourteen_primes.py [--gens FILE]     (FILE: saved output of the search)
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.set_int_max_str_digits(0)          # the product of the small primes is a long number
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real, hermite_bound

SH = 40
B = 1 << SH
OFF = 8                          # a component c is stored as the digit c + 8
CHUNK = 100                      # entries per kernel check
PER_FILE = 48                    # kernel checks per file

CFG29 = dict(P=29, dirs=("TwentyNine", "Fourteen"), word="fourteen", script="gen_fourteen_primes.py")


def is_prime(m):
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def taus(m, r, k):
    out, a, b = [r], 2, r
    for _ in range(k - 1):
        a, b = b, (r * b - a) % m
        out.append(b)
    return out


def aux_prime(R, start):
    """The next prime m = 1 (mod p) after start, a root r, and the n rows
    row_j[k-1] = image of sh^j(t_k), k = 1..n."""
    P, N = R.p, R.n
    m = start + 1
    while not (m % P == 1 and is_prime(m)):
        m += 1
    w = next(pow(a, (m - 1) // P, m) for a in range(2, m) if pow(a, (m - 1) // P, m) != 1)
    r = (w + pow(w, -1, m)) % m
    t = taus(m, r, N + 1)
    assert t[N] == t[N - 1] and (1 + sum(t[:N])) % m == 0
    rows = [[t[R.fold(k * pow(R.g, j, P)) - 1] for k in range(1, N + 1)] for j in range(N)]
    for row in rows:
        assert (sum(row) + 1) % m == 0
    return m, r, rows


def natural(R, x):
    """Components in the order t_1, ..., t_n from components in the order of the basis."""
    N = R.n
    c = [0] * N
    for i in range(N):
        c[R.EXP[i] - 1] = x[i]
    return c


def pack(R, x):
    """The components c_1..c_n as hexadecimal digits c_k + 8."""
    N = R.n
    c = natural(R, x)
    assert all(-OFF <= a < 16 - OFF for a in c)
    return sum((c[k] + OFF) << (4 * k) for k in range(N))


def wrap_list(items, indent=2, width=100):
    lines, cur = [], " " * indent
    for k, it in enumerate(items):
        piece = it + ("," if k + 1 < len(items) else "")
        if len(cur) + len(piece) > width and cur.strip():
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += piece + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def generate(cfg):
    import math
    P = cfg["P"]
    R = Real(P)
    N = R.n
    WORD = cfg["word"]
    OUT = os.path.join(ROOT, "Fermat", *cfg["dirs"])
    NS = "Fermat." + ".".join(cfg["dirs"])
    HALF = str(N // 2) if N % 2 == 0 else f"({N}/2)"
    # the bound: Hermite's, unless another one is given (37: the bound from counting short
    # numbers, experiments/path_ab_count.py)
    M = cfg["M"] if "M" in cfg else hermite_bound(P)[0]
    SQ = math.isqrt(M)
    J0 = SQ // P + 1                                    # the walk starts where m > SQ
    jtop = M // P + 1                                   # j < jtop covers every m <= M
    qmax = P * (jtop - 1) + P - 1
    LB = M.bit_length()                                 # M < 2^LB
    RANGE = LB - 1                                      # 2^f <= M forces f <= RANGE
    if "--gens" in sys.argv:
        text = open(sys.argv[sys.argv.index("--gens") + 1]).read()
    else:
        env = dict(os.environ, PZ_P=str(P), PZ_QMAX=str(qmax))
        text = subprocess.run(["gp", "-q", os.path.join(ROOT, "experiments", "path_z_balanced.gp")],
                              stdin=subprocess.DEVNULL, capture_output=True, text=True, env=env, check=True).stdout
    gens = {}
    for line in text.splitlines():
        w = line.split()
        gens[int(w[0])] = (int(w[1]), int(w[2]), tuple(int(a) for a in w[3:]))
    m1, r1, rows1 = aux_prime(R, qmax)
    m2, r2, rows2 = aux_prime(R, m1)
    lim = 1 << LB
    assert N * 15 * m2 < B
    assert qmax < lim and m1 * m2 > 2 * lim
    tlim = N ** N * (m1 * m2 - lim) ** 2
    ymax = 1 << (4 * N)

    def packrow(row):
        return sum(row[k] << (SH * (N - 1 - k)) for k in range(N))

    def norm_is(s, Y):
        """The same computation as the Lean function `normIs`."""
        if s >= lim:
            return False
        ys = [(Y >> (4 * k)) & 15 for k in range(N)]
        sy, sq = sum(ys), sum(y * y for y in ys)
        Y = sum(y << (SH * k) for k, y in enumerate(ys))          # the digits spread out
        t = (P * sq + N * OFF * OFF) - (2 * sy * sy + 2 * OFF * sy)
        assert t >= 0
        if t ** N >= tlim:
            return False
        ps = []
        for m, rows in ((m1, rows1), (m2, rows2)):
            pr = 1
            for row in rows:
                v = ((Y * packrow(row)) >> (SH * (N - 1))) & (B - 1)
                assert v == sum(a * b for a, b in zip(ys, row))
                pr = pr * ((v + OFF) % m) % m
            ps.append(pr)
        return (ps[0] == s and ps[1] == s) or (ps[0] + s == m1 and ps[1] + s == m2)

    # every entry passes the check, and T agrees with the search
    split, special = [], []
    for q in sorted(gens):
        f, T, x = gens[q]
        assert R.T(x) == T
        Y = pack(R, x)
        assert norm_is(q ** f, Y), q
        (split if f == 1 else special).append((q, f, Y))
    for q, f, Y in special[:6] + split[:50] + split[-50:]:
        assert abs(R.norm(gens[q][2])) == q ** f       # exact, on a sample
    # completeness in Python: the split primes are exactly the primes = +-1 up to qmax
    prim = 1
    for d in range(2, SQ + 1):
        if is_prime(d):
            prim *= d
    keys = [q for q, _, _ in split]
    keyset = set(keys)
    for j in range(jtop):
        for m in (P * j + 1, P * j + P - 1):
            if m > SQ:
                assert (math.gcd(m, prim) == 1) == (m in keyset), m
    small = [(q, Y) for q, f, Y in split if q < P * J0]
    big = [(q, Y) for q, f, Y in split if q >= P * J0]
    smallprimes = [d for d in range(2, math.isqrt(P * J0 + P) + 1) if is_prime(d)]
    for j in range(J0):
        for m in (P * j + 1, P * j + P - 1):
            assert m == 1 or m in keyset or any(d < m and m % d == 0 for d in smallprimes), m
    # the special primes: every power q^i = +-1 (mod 29) up to M is at least q^f
    spec = {q: f for q, f, _ in special}
    for q in range(2, SQ + 1):
        if not is_prime(q) or q % P in (0, 1, P - 1):
            continue
        k, i = q, 1
        while k <= M:
            if k % P in (1, P - 1):
                assert q in spec and q ** spec[q] <= k, (q, i)
            k *= q
            i += 1
    # the parts of the walk
    chunks, a, i = [], J0, 0
    while i < len(big):
        e = min(i + CHUNK, len(big))
        while e < len(big) and big[e][0] // P == big[e - 1][0] // P:
            e += 1
        b = jtop if e == len(big) else big[e - 1][0] // P + 1
        chunks.append((a, b, big[i:e]))
        a, i = b, e
    assert a == jtop

    primlist = wrap_list([str(d) for d in range(2, SQ + 1) if is_prime(d)])
    # a list of more than about 2000 numbers needs a higher limit to be read (37)
    DEEP = "set_option maxRecDepth 100000 in\n" if SQ > 16000 else ""
    hdr = f"Generated by `tools/{cfg['script']}`; change the generator, not this file."
    L = []
    A = L.append
    A(f"""/-!
# The table of small primes for the {WORD}-component numbers: the checks

{hdr} It imports nothing: everything here is a computation with natural numbers, run by the
kernel. `Principal.lean` proves what the computations mean.

A number with {WORD} components `c_1, …, c_{N}` (the coefficients of `t_1, …, t_{N}`, each
between −8 and 7) is stored as the natural number `Y = Σ (c_k + 8)·16^(k−1)`: {WORD}
hexadecimal digits `dig0 Y, …, dig{N - 1} Y`.

* `normIs s Y`: the number stored in `Y` has norm `s` or `−s`. The norm is not computed. The
  check is: `s < 2^{LB}`; the bound `(T/{N})^{HALF}` for the absolute value of the norm, from the
  trace form `T`, satisfies `(T/{N})^{HALF} + 2^{LB} < m₁·m₂`; and the norm is `e·s` modulo `m₁` and
  modulo `m₂`, with the same sign `e`, where `m₁ = {m1}` and `m₂ = {m2}` are primes `≡ 1
  (mod {P})` and the norm modulo `m` is the product of the values of {WORD} homomorphisms
  to the whole numbers modulo `m`. A value is a linear form in the components; it is read off
  as the middle digit (to the base `2^40`) of ONE product `Z * R`, where `Z = spread Y` holds
  the {WORD} digits 40 binary places apart and `R` holds the coefficients of the form in
  reverse order (`mid`).
* `walk k top l`: for every `j` with `top − k ≤ j < top`, each of `m = {P}j + 1` and
  `m = {P}j + {P - 1}` either has a common factor with the product of the primes up to {SQ}
  (`gcdOK`; then it is not prime, since it is larger) or the next entry of the list `l`
  stores a number of norm `±m`; and the list is used up. `Cover a b` says this for
  `a ≤ j < b`.
* `small_ok`: the candidates below `{P}·{J0}`. `spec_ok`: the primes `q ≢ ±1 (mod {P})` below
  {SQ + 1}: either no power of `q` up to {M} is `≡ ±1 (mod {P})`, or the table `specTab` has a
  number whose norm is `±q^a`, and every such power is at least `q^a`.

Kernel arithmetic is written with `Nat.mul`, `Nat.land`, … directly: the same operations
through the usual notation are several times slower on large numbers (measured).
-/

set_option Elab.async false

namespace {NS}

/-- The first auxiliary prime. -/
def auxM1 : Nat := {m1}
/-- The image of `t_1` under the homomorphism number 0 modulo `auxM1`: a root `r` for which
the recurrence `τ_(k+1) = r·τ_k − τ_(k−1)`, `τ_0 = 2`, `τ_1 = r`, closes up (`τ_{N + 1} = τ_{N}` and
`1 + τ_1 + … + τ_{N} = 0`). The homomorphism number `j` is this one after `j` conjugations:
it sends `t_k` to `τ_(k·{R.g}^j)`. -/
def auxR1 : Nat := {r1}
/-- The second auxiliary prime. -/
def auxM2 : Nat := {m2}
/-- The same for `auxM2`. -/
def auxR2 : Nat := {r2}
{DEEP}/-- The primes up to {SQ}. -/
def primList : List Nat := [
{primlist}]
/-- Their product. -/
def primProd : Nat := {prim}

theorem primProd_eq : primList.foldl Nat.mul 1 = primProd := by decide +kernel

theorem primList_le : primList.all (fun d => Nat.ble d {SQ}) = true := by decide +kernel

/-- The lowest digit to the base `2^40`. -/
def lo40 (x : Nat) : Nat := Nat.land x {B - 1}

/-- The middle digit of the product: `Σ y_k·ρ_k` when `Z = Σ y_k·2^(40(k−1))` and
`T = Σ ρ_k·2^(40({N}−k))` with small digits. -/
def mid (Z T : Nat) : Nat := lo40 (Nat.shiftRight (Nat.mul Z T) {SH * (N - 1)})

/-- The value of a homomorphism modulo `m` at the number with the digits of `Z`: the
components are the digits minus 8, and the coefficients add up to `−1` modulo `m`. -/
def val (m Z T : Nat) : Nat := Nat.mod (Nat.add (mid Z T) {OFF}) m
""")
    for k in range(N):
        A(f"/-- The hexadecimal digit number {k}: the component `c_{k + 1}` plus 8. -/")
        A(f"def dig{k} (Y : Nat) : Nat := Nat.land (Nat.shiftRight Y {4 * k}) 15")
    sp = "dig0 Y"
    for k in range(1, N):
        sp = f"Nat.add ({sp}) (Nat.shiftLeft (dig{k} Y) {SH * k})"
    A("")
    A(f"/-- The {WORD} digits, 40 binary places apart. -/")
    A("def spread (Y : Nat) : Nat :=")
    A(f"  {sp}")
    A("")
    for name, m, rows in (("1", "auxM1", rows1), ("2", "auxM2", rows2)):
        for j, row in enumerate(rows):
            A(f"/-- The coefficients of the homomorphism number {j} modulo `{m}`, packed. -/")
            A(f"def row{name}_{j} : Nat := {packrow(row)}")
        e = f"val {m} Z row{name}_0"
        for j in range(1, N):
            e = f"Nat.mod (Nat.mul ({e}) (val {m} Z row{name}_{j})) {m}"
        A("")
        A(f"/-- The norm of the number with the digits of `Z`, modulo `{m}`. -/")
        A(f"def prod{name} (Z : Nat) : Nat :=")
        A(f"  {e}")
        A("")
    ss, sd = "sq (dig0 Y)", "dig0 Y"
    for k in range(1, N):
        ss = f"Nat.add ({ss}) (sq (dig{k} Y))"
        sd = f"Nat.add ({sd}) (dig{k} Y)"
    A(f"""def sq (a : Nat) : Nat := Nat.mul a a

/-- The sum of the squares of the digits. -/
def sumSq (Y : Nat) : Nat :=
  {ss}

/-- The sum of the digits. -/
def sumDig (Y : Nat) : Nat :=
  {sd}

/-- The trace form `{P}·Σc² − 2·(Σc)²` of the stored number, from the digits `y = c + 8`:
`{P}·Σy² − 2·(Σy)² − {2 * OFF}·Σy + {N * OFF * OFF}`. -/
def traceOf (Y : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul {P} (sumSq Y)) {N * OFF * OFF})
    (Nat.add (Nat.mul 2 (sq (sumDig Y))) (Nat.mul {2 * OFF} (sumDig Y)))

/-- `{N}^{N}·(m₁·m₂ − 2^{LB})²`. -/
def traceLim : Nat := {tlim}

/-- **The number stored in `Y` has norm `±s`** (see the head of the file). -/
def normIs (s Y : Nat) : Bool :=
  Nat.blt s {lim} &&
  (Nat.blt (Nat.pow (traceOf Y) {N}) traceLim &&
  ((Nat.beq (prod1 (spread Y)) s && Nat.beq (prod2 (spread Y)) s) ||
    (Nat.beq (Nat.add (prod1 (spread Y)) s) auxM1 && Nat.beq (Nat.add (prod2 (spread Y)) s) auxM2)))

/-- `m` has a common factor with the product of the primes up to {SQ}. -/
def gcdOK (m : Nat) : Bool := Nat.blt 1 (Nat.gcd m primProd)

/-- One candidate `m`: composite by `gcdOK`, or the next entry of the list stores a number of
norm `±m`. -/
def one (m : Nat) (l : List Nat) (cont : List Nat → Bool) : Bool :=
  match gcdOK m with
  | true => cont l
  | false =>
    match l with
    | [] => false
    | Y :: l' => normIs m Y && cont l'

/-- The candidates `{P}j + 1`, `{P}j + {P - 1}` for `top − k ≤ j < top`, against the list. -/
def walk : Nat → Nat → List Nat → Bool
  | 0, _, l =>
    match l with
    | [] => true
    | _ :: _ => false
  | k + 1, top, l =>
    one ({P} * (top - (k + 1)) + 1) l fun l1 =>
      one ({P} * (top - (k + 1)) + {P - 1}) l1 (walk k top)

/-- What the walk establishes for one `j`. -/
def Good (j : Nat) : Prop :=
  ∀ m, (m = {P} * j + 1 ∨ m = {P} * j + {P - 1}) → gcdOK m = true ∨ ∃ Y, normIs m Y = true

/-- The same for a range of `j`. -/
def Cover (a b : Nat) : Prop := ∀ j, a ≤ j → j < b → Good j

theorem Cover.append {{a b c : Nat}} (h1 : Cover a b) (h2 : Cover b c) : Cover a c := by
  intro j ha hc
  by_cases h : j < b
  · exact h1 j ha h
  · exact h2 j (Nat.le_of_not_lt h) hc

theorem one_sound {{m : Nat}} {{l : List Nat}} {{cont : List Nat → Bool}} (h : one m l cont = true) :
    (gcdOK m = true ∨ ∃ Y, normIs m Y = true) ∧ ∃ l', cont l' = true := by
  unfold one at h
  split at h
  · rename_i hg
    exact ⟨Or.inl hg, l, h⟩
  · split at h
    · exact absurd h (by decide)
    · rename_i Y l'
      simp only [Bool.and_eq_true] at h
      exact ⟨Or.inr ⟨Y, h.1⟩, l', h.2⟩

theorem walk_sound : ∀ (k top : Nat) (l : List Nat), walk k top l = true →
    ∀ j, top - k ≤ j → j < top → Good j
  | 0, top, _, _, j, h1, h2 => by omega
  | k + 1, top, l, h, j, h1, h2 => by
    unfold walk at h
    obtain ⟨g1, l1, h⟩ := one_sound h
    obtain ⟨g2, l2, h⟩ := one_sound h
    by_cases hj : top - k ≤ j
    · exact walk_sound k top l2 h j hj h2
    · have e : j = top - (k + 1) := by omega
      intro m hm
      rcases hm with rfl | rfl
      · rw [e]; exact g1
      · rw [e]; exact g2

/-- A checked walk covers its range. -/
theorem cover_of_walk {{k top : Nat}} {{l : List Nat}} (h : walk k top l = true) (a : Nat)
    (ha : a + k = top) : Cover a top := by
  intro j h1 h2
  exact walk_sound k top l h j (by omega) h2

/-! ### The candidates below `{P}·{J0}` -/

/-- An entry of `smallTab` is `q·2^{4 * N} + Y`. -/
def qOf (e : Nat) : Nat := Nat.shiftRight e {4 * N}
def yOf (e : Nat) : Nat := Nat.land e {ymax - 1}

/-- The entries for the primes `≡ ±1 (mod {P})` below {P * J0}. -/
def smallTab : List Nat := [""")
    A(wrap_list([str((q << (4 * N)) + Y) for q, Y in small]) + "]")
    A(f"""
/-- `m` has a prime factor up to {smallprimes[-1]} other than itself. -/
def hasSmallFactor (m : Nat) : Bool :=
  [{', '.join(map(str, smallprimes))}].any fun d => Nat.blt d m && Nat.beq (m % d) 0

/-- `m` is 1, or has a small factor, or is in `smallTab` with a number of norm `±m`. -/
def okSmall (m : Nat) : Bool :=
  Nat.beq m 1 || (hasSmallFactor m || smallTab.any fun e => Nat.beq (qOf e) m && normIs m (yOf e))

theorem small_ok : ∀ j : Fin {J0},
    okSmall ({P} * j.val + 1) = true ∧ okSmall ({P} * j.val + {P - 1}) = true := by
  decide +kernel

/-! ### The primes that are not `±1` modulo {P} -/

/-- `(q, a, Y)`: the number stored in `Y` has norm `±q^a`. -/
def specTab : List (Nat × Nat × Nat) := [""")
    A(wrap_list([f"({q}, {f}, {Y})" for q, f, Y in special]) + "]")
    A(f"""
/-- Every power `q^i`, `1 ≤ i ≤ {RANGE}`, that is at most {M} and `≡ ±1 (mod {P})` is at
least `s`. -/
def powsOK (q s : Nat) : Bool :=
  (List.range {RANGE}).all fun i =>
    !(Nat.ble (q ^ (i + 1)) {M} &&
        (Nat.beq (q ^ (i + 1) % {P}) 1 || Nat.beq (q ^ (i + 1) % {P}) {P - 1})) ||
      Nat.ble s (q ^ (i + 1))

/-- The entry of `specTab` for `q` is right, and it is small enough; or there is no entry
and no power of `q` qualifies. -/
def specEntry (q : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => powsOK q {M + 1}
  | (q', a, Y) :: l => if q' = q then normIs (q ^ a) Y && powsOK q (q ^ a) else specEntry q l

/-- `q` is `±1` modulo {P}, or below 2, or not prime, or covered by `specEntry`. -/
def specOK (q : Nat) : Bool :=
  Nat.beq (q % {P}) 1 ||
    (Nat.beq (q % {P}) {P - 1} || (Nat.blt q 2 || (hasSmallFactor q || specEntry q specTab)))
""")
    step = 500
    for b in range(0, SQ + 1, step):
        cnt = min(step, SQ + 1 - b)
        A(f"theorem spec_ok_{b // step} : ∀ q : Fin {cnt}, specOK (q.val + {b}) = true := by decide +kernel")
    A("")
    A(f"end {NS}")
    os.makedirs(OUT, exist_ok=True)
    for fn in os.listdir(OUT):
        if fn.startswith("PrimeTab") or fn in ("PrimeCheck.lean", "PrimeCover.lean"):
            os.remove(os.path.join(OUT, fn))
    txt = "\n".join(L) + "\n"
    open(os.path.join(OUT, "PrimeCheck.lean"), "w").write(txt)
    # the parts
    nfiles = (len(chunks) + PER_FILE - 1) // PER_FILE
    width = max(2, len(str(nfiles)))
    covers = []
    for fi in range(nfiles):
        part = chunks[fi * PER_FILE:(fi + 1) * PER_FILE]
        name = f"PrimeTab{fi + 1:0{width}d}"
        F = [f"import {NS}.PrimeCheck", "", "/-!",
             f"# The table of small primes for the {WORD}-component numbers, part {fi + 1} of {nfiles}",
             "", hdr,
             f"The candidates `{P}j + 1`, `{P}j + {P - 1}` for `{part[0][0]} ≤ j < {part[-1][1]}`: each list holds,",
             "in order, a stored number of norm `±q` for each prime `q` in its range, and the kernel runs",
             "`walk` on it.",
             "-/", "", "set_option Elab.async false", "", f"namespace {NS}", ""]
        terms = []
        for ci, (a, b, ents) in enumerate(part):
            cid = fi * PER_FILE + ci
            F.append(f"def tab{cid} : List Nat := [")
            F.append(wrap_list([str(Y) for q, Y in ents]) + "]")
            F.append(f"theorem tab{cid}_ok : walk {b - a} {b} tab{cid} = true := by decide +kernel")
            F.append("")
            terms.append(f"(cover_of_walk tab{cid}_ok {a} rfl)")
        F.append(f"/-- Part {fi + 1}: the candidates for `{part[0][0]} ≤ j < {part[-1][1]}`. -/")
        F.append(f"theorem cover{fi + 1:0{width}d} : Cover {part[0][0]} {part[-1][1]} :=")
        expr = terms[-1]
        for t in reversed(terms[:-1]):
            expr = f"Cover.append {t}\n  ({expr})"
        F.append("  " + expr)
        F.append("")
        F.append(f"end {NS}")
        open(os.path.join(OUT, name + ".lean"), "w").write("\n".join(F) + "\n")
        covers.append((f"cover{fi + 1:0{width}d}", part[0][0], part[-1][1]))
    C = [f"import {NS}.PrimeTab{fi + 1:0{width}d}" for fi in range(nfiles)]
    C += ["", "/-!", f"# The table of small primes for the {WORD}-component numbers, put together", "", hdr, "-/", "",
          f"namespace {NS}", "",
          f"/-- Every candidate `{P}j + 1`, `{P}j + {P - 1}` with `{J0} ≤ j < {jtop}` (so every `m ≡ ±1 (mod {P})`",
          f"from {P * J0 + 1} to {qmax}) has a common factor with the product of the primes up to {SQ}, or",
          "is the norm, up to sign, of a number in the table. -/",
          f"theorem cover : Cover {J0} {jtop} :="]
    expr = covers[-1][0]
    for name, _, _ in reversed(covers[:-1]):
        expr = f"Cover.append {name}\n  ({expr})"
    C.append("  " + expr)
    C += ["", f"end {NS}"]
    open(os.path.join(OUT, "PrimeCover.lean"), "w").write("\n".join(C) + "\n")
    print(f"M = {M}, j < {jtop}, candidates up to {qmax}; auxiliary primes {m1}, {m2}")
    print(f"{len(split)} primes = +-1 ({len(small)} below {P * J0}), {len(special)} other primes; "
          f"{len(chunks)} parts in {nfiles} files; largest T {max(g[1] for g in gens.values())}")


if __name__ == "__main__":
    generate(CFG29)
