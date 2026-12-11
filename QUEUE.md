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

## Q30. Unique factorisation at 29 from whole numbers (next)

State after entry 42: 23 is done on numbers built from whole numbers, and the units are no
longer the obstacle at any regular prime (saturation at `p`, `Fermat/Kummer/Saturation.lean`;
characters and a reducing unit computed for 29 and 31 as well). The obstacle is the bound in
"every ideal contains a number of small norm": Hermite's inequality gives 14,702,908 at 29
(68,077 primes `≡ ±1 (mod 29)` below it, each needing a generator) and 150,706,188 at 31
(565,639 primes); computed. At 23 it was 32,869 and 318 values.

Candidates:

- **A better constant than Hermite's, still from whole numbers.** Hermite's proof gives
  `γ_n ≤ (4/3)^((n−1)/2)`. Mordell's inequality `γ_n^(n−2) ≤ γ_(n−1)^(n−1)` (through the dual
  lattice, which for integer matrices is the adjugate) turns an exact constant in a small
  dimension into a bound in every dimension: from Gauss's `γ₃³ = 2` it gives
  `γ_n ≤ 2^((n−1)/6)`, and the bound at 29 falls to about 1.1 million with about 5,700 primes
  (estimated); from `γ₅⁵ = 8` (Korkine and Zolotarev) about 390,000 and 2,200; from `γ₈ = 2`
  (Blichfeldt; a hard proof) about 250,000 and 1,400. All classical, recalled; to derive:
  Mordell's inequality and `γ₃` in whole numbers, in the style of `Fermat/Lattice/Hermite.lean`.
  At 23 the same would leave about 70 values instead of 318.
- **The norm from a congruence and an inequality (being tried).** For a number `π` and a
  homomorphism `φ` to the whole numbers modulo `q` with `φ(π) = 0`, `q` divides `Nm π`. The
  inequality of the means gives `|Nm π| ≤ (T(π)/n)^(n/2)`. And `|Nm π| = q·j` with
  `1 < j < 28` is impossible: a prime dividing `j` puts `π` in a maximal ideal whose number
  of residues divides `q·j` and is 29 or `≡ ±1 (mod 29)`. So `T(π)^n < (28q)²·n^n` and one
  congruence prove `|Nm π| = q` without any product of 14-component numbers. More room:
  `j` must be a product of the numbers 29, 59, 173, 233, …; 29 is excluded by the sum of
  the components, a prime `ℓ ≡ ±1` by `Π_j φ_ℓ(σ^j π) ≠ 0`. To measure: for how many of the
  68,077 primes there is a generator that balanced (the shortest vectors of the ideal
  `(q, t₁ − r)` in the trace form, by lattice reduction).
- **A cheaper certificate per prime, second kind.** Now: the norm of the generator (ten products at 23,
  thirteen at 29). Enough: `π·π' = q` and `π·ρ = t₁ − r` (two products) with `r` a root
  modulo `q`, plus bookkeeping modulo `q` (the ideal `(q, t₁ − r)` is maximal or everything;
  a maximal ideal with `q^f ≡ ±1` residues contains `t₁ − r` for some whole number `r`,
  because `t₁^q ≡ t₁`; the possible `r` are the roots of one polynomial modulo `q`). With
  that, 68,077 primes are within reach of the kernel (under an hour, estimated), if the
  generators can be found: components are no longer between −2 and 2; PARI/GP can produce
  them (a search, not a proof).
- **Not every ideal principal.** The descent needs only that pairwise coprime numbers whose
  product is a unit times a `p`-th power are each a unit times a `p`-th power, which
  follows from "an ideal whose `p`-th power is principal is principal" (see Q20). A
  whole-number proof of that for the real numbers at 29 without a bound on norms?
- The same question at 31 (bound ten times larger) and 37 (irregular: the logarithm lemma
  fails, saturation still holds; computed).

Smaller items:

- 17 and 19 by the route of entry 42 (no unit search: minus four minutes and 300,000
  certificates at 19). They prove more as they are (the list of all units); a second proof
  next to the first, as at 13.
- 13, 11, 7 by the same route, and the main files of 17 and 19 by the generator of 23
  (inverses instead of norms, factorisation one factor at a time): three and five minutes
  down to seconds.
- State the truncated-logarithm lemma once for all `p` in an abstract setting (a ring with a
  prime `μ`, `μ^n ~ p`, `n = (p − 1)/2`), so that each exponent supplies only its matrix.
- One generator per file for a given `p` (`Basic`, `Principal`, `Units`, `Kummer`, `Main`
  are now generated for 23 by `tools/gen_eleven_*.py`, written by adaptation; `Principal`
  is hand-written).
- Is the group generated by the `η_k` all the units at 23? Classical: yes. Not proved here,
  not needed. The first stage gives `T(u)·T(1/u) ≤ 2.1·10⁹` only.
- 13 no longer needs the division certificate (entry 40). Decide whether the 129 MB of
  cells stay in the default build (they prove more: division with remainder).
- 7 and 11 by Hermite's bound (2 at 7 on three components, 9 at 11 on five; no prime other
  than `p` in either case), which would remove the last division arguments from the
  whole-number proofs, or show that they are the shorter route there.
- Does the eight-component system divide with remainder at all? Open, no longer needed.
- 11 on five components (`R5` and its units exist in `Fermat/Zeta11/`): a second proof of
  11 from whole numbers by the real descent, about a third the size of the first.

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
of reducing units that works for every prime? Partly answered in entry 42: when any bound
will do, one unit with one large conjugate is reducing unit and multiplier at once, with
weight 1 (found at every prime from 7 to 23). Open: the same with a small bound. The inequality of the means with multiplier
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
