# Open directions and things to try

This is the working list of the project: what is open, and under each direction the concrete
things still to be tried. `JOURNAL.md` is the record of what was done; this file is what is
left.

**How it is kept.**

- One section per open direction, with its number (the numbers are the ones used in the
  journal). Under it, the concrete candidates: an idea, a test, a proof step.
- A new idea is added here first, under its direction or as a new direction.
- When a candidate has been tried, it is removed from here and the outcome, success or
  failure, goes into the journal entry of that round. When a whole direction closes, its
  section is removed and one line is added to "Closed directions" in `JOURNAL.md`.
- Nothing stays here once it is no longer a candidate.

Order: the directions being worked on come first.

---

## Q20. Beyond 31 by the real descent (active)

State after entry 33: exponents 23, 29, 31 are done by the descent on the real half of the
numbers (`Fermat/Kummer/RealDescent.lean`), which needs unique factorisation only for the
numbers built from `θ = ζ + 1/ζ`. Every exponent up to 36 is proved. Two different walls
follow.

- **37, the first irregular prime.** The unit lemma fails, and the descent uses it once: the
  unit `η` in `ρ₁^p + η·ρ₂^p = …` must be a `p`-th power. Candidates:
  - the descent has freedom the proof does not use: any two of the `(p − 1)/2` factors give a
    relation, with a different `η` each time. Compute at 37 which units `η` can occur and
    whether some choice always gives a `p`-th power;
  - Kummer's later criteria and Vandiver's (classical; not derived here yet): derive from
    scratch what replaces the lemma when exactly one Bernoulli number is divisible by `p`;
  - unique factorisation of the real half at 37 is needed in any case: Minkowski's bound is
    3,476,566 and 13,806 primes need a generator (computed), about 25 times the work of 31.
- **41, regular, but the bound is too large.** Minkowski's bound for the real half is about
  4.9·10⁷, with 146,377 primes needing a generator (computed; 43: 500,071; 47: 6.4 million).
  Candidates:
  - the descent only needs "pairwise coprime numbers whose product is a unit times a `p`-th
    power are each a unit times a `p`-th power", which follows from `p ∤ h⁺` and does not need
    every ideal principal. Run the descent with ideals of the real half, and find a
    certificate for "an ideal whose `p`-th power is principal is principal" that is cheaper
    than the class number;
  - a better bound than Minkowski's (Odlyzko-type bounds are analytic; Hermite's is worse);
  - cheaper certificates (Q25) do not help by themselves: the number of primes is the cost.
- 13, 17, 19 now have second proofs by the real route that check in seconds. Decide whether
  to keep the 1.4 GB of compiled certificates for the full system at 19 (they prove more: the
  full system has unique factorisation), or move them out of the default build.
- 5, 7, 11 by the real route as well (`caseII_of_real` needs `p ≥ 5`): needs unit
  certificates for 5, 7, 11 from `tools/gen_unit_cert.py`. A uniform borrowed proof for every
  exponent from 5 to 31.

## Q29. All units at 23 without enumerating small numbers (next)

State after entry 41: 13, 17 and 19 are done on numbers built from whole numbers. At 23
(eleven components) unique factorisation is cheap (Hermite's bound 32,869, 315 primes; the
generators are not searched yet), the unit lemma and the descent carry over, and the list of
all units is out of reach: the linear certificate gives `T(u)·T(1/u) ≤ 4.9·10⁶`, so
`T ≤ 2,214`, about 3·10¹⁰ numbers (estimated), against 298,418 at 19.

What is known about the loss (entry 41; numerical, not proofs):

- a unit that no unit of a large pool makes smaller has `T ≤ 11.1, 17.9, 20.9` at 13, 17, 19;
  the certificates prove 35, 136, 288;
- the identity proves "every conjugate `a_j` of `u²` is at least `T(u)/K`", and that is
  tight for the cone of unreduced profiles; the loss is in `Σ 1/a_j ≤ n·K/T` and in the
  square root.

Candidates:

- **Use flatness with the norm directly, piece by piece.** `a_j ≥ T/K` for all `j` and
  `Π a_j = 1`. Sharper: lower bounds for sums over subsets, `a_j + a_k ≥ T/K₂` with `K₂`
  much smaller than `K/2` (only one conjugate can be very small), from the same kind of
  identity with a multiplier concentrated on two conjugates; then
  `Σ 1/a_j ≤ K/T + (n−1)·(something like K₂/T)`. Each `K_m` is a linear programme. Expected
  gain: the factor `n` (so `√n` in `T`): from 288 to about 100 at 19. Not enough for 23
  alone, but cheap to try.
- **A potential that sees the product.** The certificate has to use `Π a_j = 1` beyond
  `T(u)·T(1/u)`. Tried and failed: products of "`Ψ = Σ a_j/a_k` does not decrease" with one
  ratio, with and without squares of differences as slack (structural reason in entry 41).
  Not tried: general positive semidefinite slack (a semidefinite programme instead of a
  linear one); multipliers that are products of two ratios (degree three in the ratios);
  the norm inequality `Nm(α + β) ≥ Nm(α) + Nm(β)` for sums of squares (already in
  `Fermat/Kummer/Conjugations.lean` in a weaker form) applied to a decomposition of `u²`.
- **Extreme rays.** The profiles that the pool does not reduce form a polyhedral cone;
  `T/geometric mean` is largest on an extreme ray. Enumerate the rays (eleven dimensions,
  some hundreds of inequalities) and look at what the worst rays are; a certificate may be
  readable from them.
- **Saturation at `p` only (being tried).** The descent uses the units through one lemma: a
  unit that is a whole number modulo `p` is a `p`-th power. That does not need the list of
  all units. With `C` the group generated by `−1` and the `η_k`, it follows from: (1) every
  unit has a positive power in `C` (the first stage gives finitely many classes modulo `C`,
  with any bound, then the pigeonhole principle); (2) an element of `C` that is a `p`-th
  power of a unit is the `p`-th power of an element of `C` (`n − 1` characters into fields
  with `q` elements, `q ≡ 1 (mod p)`, and a matrix that is invertible modulo `p`); (3) the
  logarithm lemma on `C`, which exists; (4) no `p`-th root of 1 other than 1. Computed:
  the characters modulo 47 suffice at 23 (`experiments/path_y_saturation.py`). To do: the
  general statement in Lean; then 23 on eleven components (inequality of the means for
  eleven numbers, 315 primes with generators, the reduction identity, the main file).
- **One reducing unit.** For (1) any bound will do, so the linear programme is not needed:
  a unit `s` with one large conjugate and all others below 1 in absolute value may serve as
  reducing unit and multiplier at once, if `T(s·sh^d s) < T(s)` for all `d ≠ 0`. Not tried.
- **Cheaper search** (if the bound comes down to something like `T ≤ 500` at 23): the
  design of entry 41 scales linearly; its cost is about 3 ms per number.

Smaller items:

- `Nineteen/Nine/Main.lean` and `Seventeen/Eight/Main.lean` take five and three minutes,
  most of it norms of the units `(c_i − c_j)/μ` through the slow norm; use `nmf`.
- The search at 19 takes four minutes; the certificates of kind 1 recompute the `τ_k` for
  every number (61,334 numbers share the nine homomorphisms modulo 37). A table for the
  small primes would cut it by half (estimated).
- 17 with the new kind of search (no norms, no table of words): 74 seconds now; not needed.

Smaller items from entry 40, still open:

- 13 no longer needs the division certificate (entry 40). Decide whether the 129 MB of
  cells stay in the default build (they prove more: division with remainder).
- 7 and 11 the same way (bounds from the formula: 2 at 7 on three components, 9 at 11 on
  five; no prime other than `p` in either case), which would remove the last division arguments from the whole-number proofs, or
  show that they are the shorter route there.
- Does the eight-component system divide with remainder at all? The original question of
  Q27; open, no longer needed. The measurement of `experiments/path_w_six.py` in dimension
  8 would answer it.
- 11 on five components (`R5` and its units exist in `Fermat/Zeta11/`): with Hermite's
  bound, a second proof of 11 from whole numbers by the real descent, about a third the
  size of the first.
- State the truncated-logarithm lemma once for all `p` in an abstract setting (a ring with a
  prime `μ`, `μ^n ~ p`, `n = (p − 1)/2`), so that each exponent supplies only its matrix.
- Generate `Basic.lean`, `Principal.lean`, `Units.lean`, `Kummer.lean` for a given `p` from
  one script each (they are helper-written for 17, by adaptation from 13; the scratch
  scripts the helpers used are not in the repository).
- `Seventeen/Eight/Main.lean` takes nearly three minutes, most of it the 56 norms of
  `(c_i − c_j)/μ` through the slow norm; use `nmf`.

## Q26. Relations of Fermat's shape on the curve itself

State after entry 35: the three seventh-power quantities of one factorisation (`x + y` and
the two cubic pair factors of `x⁷ + y⁷`) satisfy no three-term linear relation
(`Fermat.Seven.no_relation`). A solution gives three factorisations at once (`x⁷ + y⁷`,
`z⁷ − x⁷`, `z⁷ − y⁷`), hence nine such quantities in Case I, and relations among their
products need only hold on solutions. Candidates:

- formulate it: three-term relations between products of the nine quantities, as functions
  on the Fermat curve of degree 7. Finitely many up to scaling (classical: the unit equation
  in a function field). List them by computation (PARI/GP, linear algebra on the curve) and
  see whether any has seventh powers in all three places;
- the same for the real factors, where relations do exist: which of them are the descent of
  entry 33 and which are new;
- the descent on conjugate triples: following norms from the three-component numbers down
  to whole numbers, the next equation is Fermat's equation for three conjugate numbers, which
  `sum_eq_zero_of_roots` already excludes at 7. Is there a proof of 7 that goes
  whole-number solution → conjugate triple → symmetric functions, and does it explain why
  the quartic `U² = m⁴ + 294m²k² − 343k⁴` of entry 4 appears?
- prove the "no relation" statement for every `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 8)` in Lean
  (two evaluations; needs the two factors defined for general `p`), and settle
  `p ≡ 5 (mod 8)`, `p ≥ 13` (computed for 13, 29, 37: no relation of lowest degree).

## Q25. Cheaper certificates for principal primes

Each prime costs four or five `ring` identities (1.2 s and 2.5 MB at 19; about 5 s at 31).
Replace by kernel arithmetic on coefficient lists, as entry 25 did for Case I. Matters for
any exponent past 31 and for the compiled size of 19, 29 and 31 (over a gigabyte each).

## Q24. The unit lemma for every regular prime at once

Prove that the determinant of the cumulant matrix of entry 32 is a product of Bernoulli
numbers times a nonzero factor, so that the lemma follows from "`p` divides no
`B₂, …, B_(p−3)`".

## Q22. What the reduction identities are

The unit identities (multiplier 21 at 7, 64000 at 11 on five components, 81859076 at 13,
106581102786840 at 17)
were found by search or linear programming. Entry 38 proves the general shape once
(`red_generic`: any `s`, any `v`); is there a structural reason for the weights, or a choice
of reducing units that works for every prime? The inequality of the means with multiplier
24 at 11 (entry 30) now has a structural proof for 6 and 3 conjugates (sums of squares);
redo 5 that way.

## Q21. The second proof of 11 at the reporting standard of 3 to 10

Run the descent directly on the ten-component numbers, or restate the general one without
finite sets of roots and without ideals. With the real descent there is a third option: redo
11 on five components (Q27, smaller items). The same question now applies to 7 and 13 by the
real descent: the audit reports ideals and modules (427 constants) under them, all from
`Fermat/Kummer/RealDescent.lean`.

## Q18. Remove the last reported dependency from 3, 5 and 7

Ideals of ℤ enter through two Mathlib lemmas; replacements were found in entry 27.

## Q11. Case I beyond 1,000,000 in Lean

Computed to 10⁹. The new certificate format should reach 10⁷ cheaply.

## Q5. An auxiliary prime for every exponent

A proof for all exponents is a question about the least prime in a progression; nothing
elementary is known. Candidates: none at present.

## Q9, Q7. Sources

- Q9: does an integers-only Lean proof of exponent 7 exist elsewhere?
- Q7: Weil's wording on Fermat's claim, from the primary text.

## Q6. Further equations within reach of the same tools

Done so far: `x⁴ − y⁴ = z²`, `x⁴ + 4y⁴ = z²`, `x³ + y³ = 2z³`, `x⁵ + y⁵ = 2^k z⁵`.
Candidates: `x⁷ + y⁷ = 2z⁷` or `7z⁷` by the symmetric-function route; equations of the shape
`x^p + y^p = z^(2p)`, which is where the real descent lands after one step.
