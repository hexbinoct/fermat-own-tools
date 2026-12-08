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

## Q23. Exponent 13 on numbers built from whole numbers (active)

State after entry 33: the real descent halves the size of the task. Everything can be done on
the six-component numbers `ℤ[θ]`, `θ = ζ + 1/ζ` a 13th root's real part. Nothing is proved
yet. Do the three-component case at 7 first (Q4, first item). Four inputs:

1. **Arithmetic of the six-component numbers** from whole numbers: generate as
   `tools/gen_zeta11_basic.py` does for ten components (multiplication table, conjugations,
   norm, trace form `p·Σa² − 2(Σa)²`).
2. **Unique factorisation.** Division with remainder by the trace form fails at 13 here too
   (the point with coordinates `(2i − 1)/12` is at squared distance 455/72 = 6.32 from the
   lattice, above the limit 6; `experiments/path_t_trace_euclid.gp`). Plan: Hermite's
   inequality plus the Dedekind–Hasse criterion. Other candidates: a weighted form in place
   of the trace form (the test point is one orbit; does a small change of the form bring
   it under the limit?), or division with remainder for the norm directly on a finite list
   of cells.
   - Hermite (1850, elementary): a positive definite form in `n` variables with whole
     coefficients and determinant `D` takes a nonzero value `a` with
     `a^n ≤ (4/3)^(n(n−1)/2)·D`. To be proved in Lean for all `n` by induction on `n`
     (matrix form: scaled Schur complement `a·D − C·B`, a shear, a swap).
   - Consequence: in an ideal `(α, β)` of index `N(β)/N'` there is `w ≠ 0` with
     `N(w) ≤ C·N(β)/N'`, `C² = (4/3)^(n(n−1)/2)·p^(n−1)/n^n`; `C = 24.4` at 13.
   - So if `β` has least norm in an ideal and `α` is not a multiple of `β`, then the ideal
     `{r : rα ∈ (β)}` has index at most 24. Every maximal ideal of index at most 24 is `(μ)`
     (index 13): no other exists, because `θ^m − θ` and `q` generate everything for
     `m = q^k ≤ 24`, `q ≠ 13` (twelve explicit combinations to check). No generator of any
     other prime is needed.
   - Needs the inequality of the means in whole numbers, `6⁶·N(x)² ≤ (Tr x²)⁶`, as a sum of
     squares (Hurwitz's proof gives the shape; at 11 the analogue was found by linear
     programming).
   - Same route at 11 has `C = 9.1` and at 7 `C = 2.07`; do 7 first as a test.
3. **The lemma on units** for real units, from whole numbers: needs the unit group up to
   13th powers. At 11 entry 30 used a box search and an identity found by linear
   programming (see Q22). Open at 13.
4. **The inequality** `N(x + y)^p ≤ N(2)^(p−1)·N(x^p + y^p)` from whole numbers.
   `2^(p−1)(x^p + y^p) = s·(s^(p−1) + Σ C(p, 2k) s^(p−1−2k) δ^(2k))` with `s = x + y`,
   `δ = x − y`; so it is enough that `N(a² + b²·t) ≥ N(a)²` for sums of squares, which needs
   a whole-number notion of "totally positive". Try: `N(u + v) ≥ N(u)` when `u, v` are sums
   of squares, via the trace form of products.

Also to try: five components at 11 instead of ten (a shorter second proof; the trace-form
test point is at 4.45 and the worst of 2,000 random points at 4.53, against a limit of 5, so
division with remainder probably works there: prove the covering bound), and whether
Hermite's bound alone settles 17 (`C = 277`, 8 primes) and 19 (`C = 1174`, 21 primes).

Dropped: Hermite and Dedekind–Hasse on the twelve-component numbers (`C = 5951`, about 67
generators) is superseded by the six-component plan.

## Q4. The two-factor descent at exponent 7 (active)

State after entry 33: at 7 the cofactor of `x + y` is a cubic form in `((x + y)², xy)`, with
three real factors; the pair form `a² + 7b²` holds a third of that. The descent that closes
is the one on the real factors (`Fermat/Kummer/RealDescent.lean`). Not proved: that no
rearrangement of pairs closes. Remaining candidates:

- Carry the real descent through at 7 on three-component numbers built from whole numbers
  (triples on `t_k = ζ^k + ζ^(−k)`; conjugation is the cyclic shift). That is the template of
  `RECONSTRUCTION.md` closed at 7 with triples instead of pairs, and the test bed for Q23.
  In progress. Computed (`experiments/path_u_three.py`), each to be proved in Lean:
  - division with remainder: 64 cells of side 1/4, one lattice point per cell, trace form at
    most 45/16 < 3 at every corner;
  - all units are `±t₁^a t₂^b`: the identity
    `T(u)T(y) + Σ_j [T(u s_j) − T(u)]·T(s_j y) = 21·T(uy)` (`s_j` the three shifts of
    `(0, 1, 1)`) gives `T(u)·T(1/u) ≤ 63` for a unit the `s_j` cannot make smaller, and the 14
    triples with `T ≤ 7` are known units;
  - the unit lemma: `t₁^r t₂^s` is a whole number modulo 7 only for `r = s = 0` (49 cases);
  - the inequality of sizes from sums of squares (general, `Fermat/Kummer/Conjugations.lean`).
- The same at 5 on the pairs of `Fermat/Five/` (`a + bφ`): check that the real descent there
  is the proof already in the repository, step for step, or a shorter one.
- A precise negative statement for pairs at 7: the two coordinates `Y, Z` of the pair are
  cubic in `x, y`; show that no equation of Fermat's shape in two-variable forms follows
  from "`(Y, Z)` is a seventh power pair" (formulate first what "follows" should mean).
- The descent on conjugate triples: following norms from the three-component numbers down
  to whole numbers, the next equation is Fermat's equation for three conjugate numbers, which
  `sum_eq_zero_of_roots` already excludes at 7. Is there a proof of 7 that goes
  whole-number solution → conjugate triple → symmetric functions, and does it explain why the
  quartic `U² = m⁴ + 294m²k² − 343k⁴` appears?
- At 11 the same step gives five conjugate numbers with three linear relations among their
  11th powers. Is any quotient of that system a curve small enough to study
  (compare entry 6: nothing of dimension below 5 in the symmetric quotient)?

## Q25. Cheaper certificates for principal primes

Each prime costs four or five `ring` identities (1.2 s and 2.5 MB at 19; about 5 s at 31).
Replace by kernel arithmetic on coefficient lists, as entry 25 did for Case I. Matters for
any exponent past 31 and for the compiled size of 19, 29 and 31 (over a gigabyte each).

## Q24. The unit lemma for every regular prime at once

Prove that the determinant of the cumulant matrix of entry 32 is a product of Bernoulli
numbers times a nonzero factor, so that the lemma follows from "`p` divides no
`B₂, …, B_(p−3)`".

## Q22. What the two identities of entry 30 are

The inequality of the means with multiplier 24 and the unit identity with 64000 were found by
linear programming. Structural derivation? Counterpart at 13 (now: on six components, see
Q23.3)?

## Q21. The second proof of 11 at the reporting standard of 3 to 10

Run the descent directly on the ten-component numbers, or restate the general one without
finite sets of roots and without ideals. With the real descent there is a third option: redo
11 on five components (Q23).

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
