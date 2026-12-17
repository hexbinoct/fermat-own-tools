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

## Q33. Past 40: unique factorisation at 41 and beyond (active)

State after entry 45: every exponent from 3 to 40 is proved on numbers built from whole
numbers. 37, the first irregular prime, is done: the descent chooses among its relations
(`Fermat/Kummer/RealDescentPair.lean`), an auxiliary prime shows that a usable pair exists
(`Fermat/Kummer/AuxPrime.lean`), and unique factorisation comes from a table up to
412,059,375 and a count of short numbers above it (`Fermat/Lattice/Pigeonhole.lean`). The
proofs through Mathlib's number fields stop at 36.

**41 is regular**; the descent, the units and the lemma on units are those of 31 with
twenty components. What is missing is unique factorisation. The bounds at 41 (computed):
Hermite 151,470,012,057,424; counting 9,401,356,917 (about twenty million primes `≡ ±1`,
eighteen times the table of 37: some thirteen hours of processor time and 40 GB compiled,
estimated); Minkowski 4.9·10⁷ (146,377 primes). At 43: Minkowski 500,071 primes; 47: 6.4
million (computed, entry 33).

Candidates for the bound at 41 (none tried):

- **A better set for the pigeonhole.** The count uses the ball `T ≤ r` and the inequality
  of the means for `T`. The pigeonhole works for any finite set `X` of numbers: what is
  needed is a bound for `|Nm(x − y)|` over `X`, and the size of `X`. Minkowski's body is
  the set where the sum of the absolute values of the conjugates is small; it is a factor
  of about 120 better than the count at 37 and 190 at 41 (ratio of the two bounds). Is there
  a set, defined in whole numbers, between the two: for instance by `T` and the sum of the
  fourth powers of the conjugates together (both are forms with whole coefficients)? Count
  it by the same device (digits of a product).
- **Many points in one class, not two** (new, entry 46 in work). The pigeonhole of entry 45
  finds two short numbers in one residue class and bounds their difference by `4r`. With
  weights instead: if `Σ over x with T(x) < ρ of (ρ − T(x)) > ρ·N`, some class modulo an
  ideal of index `N` has points `x₁, …, x_m` with `Σ(ρ − T(xᵢ)) > ρ`, and
  `Σ_(i<j) T(xᵢ − xⱼ) = m·ΣT(xᵢ) − T(Σxᵢ) ≤ m·ΣT(xᵢ) < m(m − 1)ρ`, so some difference has
  `T < 2ρ`. Half the radius of entry 45, at the price of a weighted count (the weighted
  count is the sum of the plain counts). In the volume approximation the bound for the
  norm improves by `(4/2)^(n/2)·(2/(n + 2))`: about 50 at 37 and 90 at 41. This is
  Blichfeldt's argument for sphere packings (recalled), which needs no volumes when the
  range of `N` is bounded. Done (entry 46, interim): the exact bounds at 29 to 47; the
  Lean statement and the kernel count for even and odd `n` (`Fermat/Lattice/Blichfeldt.lean`);
  tables, arithmetic and units for 41 and 43. Still to do: `Principal.lean` for both, then
  compile `Main.lean` and `Frontier.lean` (drafts), audit, add to `Fermat.lean`, both builds;
  regenerate `Fermat/ThirtyOne/Fifteen/Core.lean` (one comment line) at that full build.
- **The factor 4.** `T(x − y) ≤ 4r` is attained only for `y = −x`. A set that is not
  symmetric, or a bound for the norm of a difference that uses both `T(x − y)` and
  `T(x + y)`, could gain up to `2^(n/2)` in principle; find out what is true.
- **Minkowski's bound through Mathlib**, for unique factorisation only: an isomorphism from
  the twenty-component numbers to the ring of integers of the real subfield (the
  homomorphism `phiHom` of `Units.lean` with values there; injective because the norm is
  not zero; surjective from the integral basis), then Mathlib's theorem gives a number of
  small norm in every ideal, and `isPrincipal_of_small` with a table of 146,377 primes does
  the rest. That would be a proof of 41 with one borrowed theorem. The index and the norm
  need no translation (`cardQuot` is preserved by an isomorphism).
- **Not every ideal principal**: the descent needs only that an ideal whose `p`-th power is
  principal is principal.

What the weighted count would do for the tables that exist (computed,
`experiments/path_ac_blichfeldt.py`): 56,155 at 29 (table: 14,702,908), 175,275 at 31
(150,706,188), 7,049,450 at 37 (412,059,375). Redoing the three unique-factorisation files
with it would take the tables of 29, 31 and 37 from 68,077, 565,639 and 1,219,163 primes to a
few hundred, about seven hundred and about twenty-five thousand: the default build would
lose about an hour of processor time and 3.5 GB, and the file for 37 its 9 GB of memory.
To decide after 41 and 43: redo them (the plain count of entry 45 then stays as a theorem
that nothing uses), or keep them as they were made.

At 47 the weighted count gives 5,254,634,083 (computed): about ten million primes. A better
weight does not help much: with this inequality the linear weight is tight at every number
of points (worked out on paper: the constraints are `h((m − 1)/m) ≤ 1/m`, which lie on a
line). Past 46 something else is needed.

About the irregular primes:

- Does an auxiliary prime always exist? At 37, 59, 67, 101 one was found at the first or
  second try (computed, `experiments/path_aa_irregular.py`). 157 is the first prime (recalled) with
  two exceptional units (a kernel of dimension two): the argument of `AuxPrime.lean` is
  written for one.
- Compare `AuxPrime.lean` with Vandiver's published argument (the condition
  `q < p² − p` of his criterion plays no role here; why?). Needs a source (Q9, Q7).
- The two remarks of entry 45 that are on paper only: the pair `(1, 6)` in the first step
  of the descent at 37; the classes of the exceptional unit coming out equal for 149 and
  223.
- 59 and 67: the descent would go through (computed), unique factorisation is far out of
  reach of any of the bounds above.

About what exists:

- The tables of 29 and 31 with the counting bound (1,043,645 and 4,365,103 in place of
  14,702,908 and 150,706,188; computed): the default build would lose about a quarter of
  an hour of processor time and a gigabyte. Needs the counting step for odd `n` at 31
  (`Pigeonhole.lean` treats `n` even: the split `x = y + k·(1, …, 1)` with
  `−n/2 < Σy ≤ n/2`).
- `ThirtySeven/Eighteen/Principal.lean` needs 9 GB to compile because it imports the 254
  table files. Find out whether a small file between the table and its user avoids that.
- 5, 7, 11 by the real route as well (`caseII_of_real` needs `p ≥ 5`): needs unit
  certificates for 5, 7, 11 from `tools/gen_unit_cert.py`. A uniform borrowed proof for
  every exponent from 5 to 31.
- Decide whether to keep the 1.4 GB of compiled certificates for the full system at 19
  (they prove more: the full system has unique factorisation), or move them out.

Other things this state raises:

- The three large sets of certificates of the proofs through number fields (19, 29, 31:
  6 GB compiled) no longer carry an exponent of their own. Keep them as independent proofs
  in `FermatHeavy`, or retire them?
- The route is mechanical now: one script that, given a regular prime `p` with a bound
  small enough, writes all the files (the per-prime generators are copies of one another:
  `gen_eleven_*`, `gen_fourteen_*`, `gen_fifteen_*`, `gen_eighteen_*`).
- 5, 7, 11, 13, 17, 19 by the same route (saturation instead of lists of units, tables
  instead of division): a uniform proof for every exponent from 5 to 37, and a measure of
  how much shorter each becomes.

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
