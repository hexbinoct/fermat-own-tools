# Research journal

A running record of this project: what was tried, what came out, what the evidence is, and what
is next. Failures are recorded as carefully as successes. The project has no end date; when one
direction closes, the next comes from the queue below, and new ideas are added to the queue.

**How entries work.** One entry per round of work. Each says what was attempted, the result,
where the evidence lives (Lean file, script), and what it changes. Every round is committed.

**The question.** How far toward Fermat's Last Theorem can one get with tools available to
Fermat, and what does that say about his claim to have had a proof? Method: derive each route
from scratch, as if nobody had said it was impossible, and report honestly where it stops.

## Where things stand

- Exponent 7 has a second proof from whole numbers (entry 35): the descent of entry 33 on
  triples of integers with an explicit multiplication (`Fermat/Seven/Triple/`), audited free
  of real numbers, number fields and polynomials. It is the two-factor template closed at
  7 with triples in place of pairs. And the pair version cannot close in Fermat's shape:
  its three seventh-power quantities satisfy no linear relation in any degree
  (`Fermat.Seven.no_relation`); such a relation exists exactly at 3 and 5 among the primes
  up to 43 (computed; proved on paper for `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 8)`).
- Proved and machine-checked: every exponent from 3 to 10, with the project's own proofs for
  3, 4, 5 and 7, and checked to stay inside the whole numbers (`tools/Audit.lean`: no real
  numbers, no rationals, no rings of algebraic numbers under `fermatLastTheoremFor_le_ten`);
  Case I (no variable divisible by the exponent) for every prime exponent below 1,000,000.
- Germain's larger plan is closed as a theorem: for every odd exponent `p` no prime above
  about `p⁴` is restrictive. Complete lists, as Lean theorems, for 3, 5, 7, 11, 13, 17, 19, 23.
- Computed: every odd prime below 10⁹ has an auxiliary prime, so Case I holds there (Lean
  covers the first 1,000,000).
- Neighbouring equations settled in Lean: `x⁴ − y⁴ = z²` (Fermat's own theorem),
  `x⁴ + 4y⁴ = z²`, `x³ + y³ = 2z³`, `x⁵ + y⁵ = 4z⁵`, `x⁵ + y⁵ = 2z⁵`.
- Proved and machine-checked, but **not** with Fermat's tools: exponent 11, hence every
  exponent from 3 to 12. Two proofs. The first (entry 28) uses Mathlib's number fields:
  unique factorisation from Minkowski's bound, the lemma on units from Dirichlet's unit
  theorem. The second (entry 30) builds the numbers with ten components from whole numbers
  and proves both facts there: division with remainder, and the list of all units. The audit
  finds nothing foreign under the second proof (`fermatLastTheoremEleven'`); it reports
  polynomials, ideals and remainders as bookkeeping in the general descent.
- The descent both proofs run on is proved for every odd prime at once
  (`Fermat.Kummer.Setting.no_solution`).
- Proved and machine-checked through Mathlib's number fields (entry 32; real numbers and
  number fields are under these proofs): exponents 13, 17 and 19, hence every exponent from 3
  to 22. Unique factorisation comes from Minkowski's bound with an explicit generator for one
  prime factor of each small prime (5 primes at 13, 103 at 17, 558 at 19); the unit lemma from
  Dirichlet's unit theorem and a matrix of cumulants. Both are generated per exponent and
  rest on general theorems proved once (`Fermat/Kummer/PrincipalPrime.lean`,
  `ClassNumber.lean`, `UnitLemma.lean`, `CumulantsAll.lean`).
- That route ends at 19: from 23 on unique factorisation fails for the full system
  (classical, recalled).
- Proved and machine-checked through Mathlib's number fields (entry 33): exponents 23, 29
  and 31, hence every exponent from 3 to 36. The descent runs on the real half of the numbers
  (those built from `ζ + 1/ζ`), which has unique factorisation for these three exponents
  although the full system does not at 23 and beyond (`Fermat/Kummer/RealDescent.lean`,
  `RealCyclotomic.lean`, `RealClassNumber.lean`, `RealPrincipalPrime.lean`). 12 primes need a
  generator at 23, 208 at 29, 543 at 31. Classical in substance.
- This route ends at 31: 37 is irregular and the lemma on units fails there.
- Exponent 13 is proved on numbers built from whole numbers (entries 37, 38): sextuples of
  integers with an explicit multiplication, division with remainder from a kernel-checked
  certificate in which units weight the trace form, all units by a reduction identity, the
  unit lemma by a truncated logarithm, then the descent of entry 33
  (`Fermat/Thirteen/Six/`). The audit finds nothing foreign under it.
- Exponent 17 is proved on numbers built from whole numbers (entry 40): eight integers with
  an explicit multiplication (`Fermat/Seventeen/Eight/`). Unique factorisation no longer
  comes from division with remainder but from Hermite's inequality on short vectors
  (`Fermat/Lattice/Hermite.lean`, `Principal.lean`: a descent on whole numbers in place of
  Minkowski's bound), which leaves eight primes to look at; all units by a reduction
  identity and a kernel search over 9,078 numbers; the unit lemma by a truncated logarithm.
  The audit finds nothing foreign under it.
- Exponent 19 is proved on numbers built from whole numbers (entry 41): nine integers with
  an explicit multiplication (`Fermat/Nineteen/Nine/`), by the same route as 17. The list of
  all units needed a kernel search over 298,418 numbers, each with a cheap certificate
  (most of them: a prime `q` and a root modulo `q`). The audit finds nothing foreign.
- Exponent 23 is proved on numbers built from whole numbers (entry 42): eleven integers with
  an explicit multiplication (`Fermat/TwentyThree/Eleven/`). Unique factorisation as at 17
  and 19 (Hermite's bound 32,869, a kernel-checked table of 318 prime powers). The lemma on
  units no longer rests on a list of all units: it follows from torsion modulo the known
  units, saturation at 23 (ten characters modulo 47), and the truncated logarithm
  (`Fermat/Kummer/Saturation.lean`). The audit finds nothing foreign. Hence every exponent
  from 3 to 28.
- Exponent 29 is proved on numbers built from whole numbers (entry 43): fourteen integers
  with an explicit multiplication (`Fermat/TwentyNine/Fourteen/`), by the route of 23.
  Hermite's bound leaves 68,077 primes and 42 prime powers; for each a number of that norm
  is in a table, and the kernel certifies the norm from its residues modulo two auxiliary
  primes and a bound from the trace form, without multiplying fourteen-component numbers
  (two minutes of processor time for all). The audit finds nothing foreign. Hence every
  exponent from 3 to 30.
- Exponent 31 is proved on numbers built from whole numbers (entry 44): fifteen integers
  with an explicit multiplication (`Fermat/ThirtyOne/Fifteen/`), by the route of 29 with a
  table of 565,639 primes. Hence every exponent from 3 to 36: as far as the proofs through
  Mathlib's number fields.
- Exponent 37, the first irregular prime, is proved on numbers built from whole numbers
  (entry 45): eighteen integers with an explicit multiplication
  (`Fermat/ThirtySeven/Eighteen/`). The lemma on units is false there; the descent chooses
  among its eighteen relations instead (`Fermat/Kummer/RealDescentPair.lean`), and the
  auxiliary prime 149 shows that a usable pair always exists (`Fermat/Kummer/AuxPrime.lean`).
  Unique factorisation: a table of 1,219,163 primes up to 412,059,375, and between that and
  Hermite's bound a count of short numbers with the pigeonhole principle
  (`Fermat/Lattice/Pigeonhole.lean`). The audit finds nothing foreign. Hence every exponent
  from 3 to 40. There is no proof of 37 through Mathlib's number fields here.
- Exponents 41 and 43 are proved on numbers built from whole numbers (entry 46): twenty and
  twenty-one integers with an explicit multiplication (`Fermat/FortyOne/Twenty/`,
  `Fermat/FortyThree/TwentyOne/`). Both are regular primes; the descent and the lemma on
  units are those of 29 and 31. Unique factorisation: tables up to 92,226,135 (266,871
  primes) and 348,111,258 (891,131 primes), and between them and Hermite's bound a weighted
  count of short numbers (`Fermat/Lattice/Blichfeldt.lean`: many points in one residue
  class instead of two, which halves the radius). The audit finds nothing foreign. Hence
  every exponent from 3 to 46.
- Exact remaining gap, as a Lean theorem: Case II for primes from 47 to 1,000,000, and
  everything from 1,000,000 up (`fermatLastTheorem_of_gap_47_1000000_whole`, resting only on
  proofs built from whole numbers). For the proofs through Mathlib's number fields the gap
  still starts at 37 (`fermatLastTheorem_of_gap_37_1000000`).
- First open exponent: **47** (with numbers built from whole numbers; the proofs through
  Mathlib's number fields stop at 36). With
  Fermat's tools alone it is still **11**: the numbers with ten components are not his, and
  the proof about them is far from a hand computation.

## Queue of open directions

The open directions, and under each the concrete things still to be tried, are kept in
[`QUEUE.md`](QUEUE.md) since entry 33. New ideas go there first; what has been tried is
removed from there and recorded here, in the entry of its round.

### Closed directions

| # | Direction | Closed in |
|---|---|---|
| Q1 | Case I in Lean past 100 with a certificate that checks only the relevant residues | entry 12 (100,000) |
| Q2 | Sophie Germain's larger plan, as Lean-checked divisibility of `xyz` | entry 13 |
| Q3 | Exponent 11 through numbers with ten whole-number components | entries 28, 30 |
| Q4 | The two-factor descent at 7: close it or prove why it cannot | entries 33, 35: closes with triples in place of pairs (`Fermat/Seven/Triple/`); the pair quantities admit no relation of Fermat's shape (`Fermat.Seven.no_relation`) |
| Q8 | Plain-language write-up of the exponent 7 proof | entry 15 (`EXPONENT7.md`) |
| Q10 | Each exponent has only finitely many restrictive primes | entry 17 |
| Q12 | A sharper bound on restrictive primes; complete lists to 23 | entry 21 |
| Q13 | Audit of "whole numbers only" at the level of what the kernel checked | entry 20 |
| Q14 | Exponent 5 with plain pairs of integers | entry 24 |
| Q15 | Right triangles classified inside the integers | entry 24 |
| Q16 | `x⁵ + y⁵ = 2z⁵` with `5 ∤ z`, through numbers with four components | entry 26 |
| Q17 | The `5 ∣ z` half of `x⁵ + y⁵ = 2^k z⁵` on plain pairs | entry 27 |
| Q19 | Exponents 13, 17, 19 by the borrowed route | entry 32 |
| Q23 | Exponent 13 on numbers built from whole numbers | entries 34, 36, 37, 38 (`Fermat/Thirteen/Six/`) |
| Q27 | Exponent 17 on numbers built from whole numbers | entry 40 (`Fermat/Seventeen/Eight/`, `Fermat/Lattice/`); unique factorisation by Hermite's inequality instead of division |
| Q28 | Exponent 19 on numbers built from whole numbers | entry 41 (`Fermat/Nineteen/Nine/`); the unit search with one certificate per number |
| Q29 | All units at 23 without enumerating small numbers | entry 42: not needed. The lemma on units follows from saturation at `p` (`Fermat/Kummer/Saturation.lean`); exponent 23 on numbers built from whole numbers (`Fermat/TwentyThree/Eleven/`) |
| Q30 | Unique factorisation at 29 from whole numbers | entry 43: the 68,077 primes below Hermite's bound, with norms certified from residues modulo two auxiliary primes (`normIs_sound`); exponent 29 on numbers built from whole numbers (`Fermat/TwentyNine/Fourteen/`) |
| Q31 | Exponent 31 from whole numbers | entry 44 (`Fermat/ThirtyOne/Fifteen/`): the route of 29 with 565,639 primes; the whole-number proofs now reach 36, as far as the borrowed ones |
| Q20 | Beyond 31 by the real descent | entry 45, for 37: the descent with a choice among its relations and the auxiliary prime 149 (`Fermat/Kummer/RealDescentPair.lean`, `AuxPrime.lean`); what is left (41 and beyond, the small exponents by the real route) is under Q33 |
| Q32 | Past 36: a bound that a table can follow | entry 45: counting short numbers between the table and Hermite's bound (`Fermat/Lattice/Pigeonhole.lean`), 412,059,375 at 37; exponent 37 on numbers built from whole numbers (`Fermat/ThirtySeven/Eighteen/`). At 41 the same bound is 9.4·10⁹: Q33 |

Open at the time of the last entry: Q5, Q6, Q7, Q9, Q11, Q18, Q21, Q22, Q24, Q25, Q26,
Q33 (see `QUEUE.md`).

## Log

Entries 1–10 were written on 2026-11-28 from the session record. The dates of the individual
rounds were not recorded at the time.

### 1. Setup, and Case I by one auxiliary prime

Lean 4 with Mathlib, run in a container. Proved Sophie Germain's theorem in general
auxiliary-prime form (`Fermat/Germain.lean`), then found and checked an auxiliary prime for
every odd prime below 100 (`Fermat/CaseIBelow100.lean`). A Python search found one for all
9,591 odd primes below 100,000; the hardest is 88,807 (`experiments/path_a_germain_big.py`).
Also proved that Case I forces `p² ∣ x + y + z` (`Fermat/FermatQuotient.lean`).

Attempt to check exponent 751 inside Lean timed out; the Lean range stayed at 100.

### 2. Three barriers

Recorded as theorems in `Fermat/Barriers.lean`: the integers have no derivative (so the easy
proof for polynomials cannot be transferred); `(1, ω, ω²)` solves the equation wherever a cube
root of unity exists; the equation has solutions in nonzero residues modulo every prime
`q ≡ 1 (mod 3)`. Consequence: no argument using congruences alone can work.

### 3. Exponent 5, complete

Derived from scratch: the cofactor of `x + y` in `x⁵ + y⁵` is a value of `a² + ab − b²`; pairs
compose; Euclid's algorithm works on them; a pair whose value is a fifth power is a fifth power
up to a unit; a second application of the same lemma closes the descent
(`Fermat/Five/Golden.lean`, `Fermat/Five/Descent.lean`). In outline this is the 1825 proof.

### 4. Exponent 7, complete, integers only

The two-factor route does not close at 7. A different idea does: in the symmetric functions of
`x, y, z` the equation is quadratic in `xyz`, so its discriminant is a square, which gives a
point on `U² = m⁴ + 294m²k² − 343k⁴`. A two-step descent between that curve and a companion
shows it has none (`Fermat/Seven/`). With 3 and 4 from Mathlib this gives every exponent from 3
to 10 (`Fermat/Frontier.lean`). In outline this is the 19th-century proof.

### 5. Why the symmetric idea stops

The degree of the equation in `xyz` is 1, 2, 3, 4 for exponents 5, 7, 11, 13
(`experiments/path_f_symmetric.py`). Only at 7 is it a quadratic.

### 6. Looking for any small piece at 11

Counted points on the symmetric quotient of the exponent 11 curve over finite fields. Its zeta
polynomial over F₅ is `3125T¹⁰ + 75T⁵ + 1`, irreducible: one five-dimensional block, nothing
smaller to descend on. Among all primes only 7 has a one-dimensional block; 13 has a
two-dimensional one (`experiments/path_g_quotient_zeta.gp`).

### 7. Numbers with p − 1 components

Tested the lemmas this route needs. Unique factorisation holds up to 19 and fails at 23. The
lemma on units holds from 11 to 31 and fails at 37, 59, 67, 101, 103, 131, 149, 157
(`experiments/path_h_unit_lemma.py`).

### 8. Closing a caveat at 37

The failure at 37 assumed the offending unit was not secretly a 37th power. Checked directly:
the unit is congruent to a whole number modulo 37, and is not a 37th power modulo the witness
primes 149, 223, 593. Same at 59 and 67 (`experiments/path_h_certify.py`).

### 9. The gamble on 13's two-dimensional block

Built the block as the quotient of `w¹³ = a(1 − a)³` by its order-3 symmetry and matched it
against `y² = x⁶ − 8x⁴ − 8x³ + 8x² + 12x − 8` by point counts. Dead for descent on two counts:
no rational half-step, and the block has a rational point of infinite order
(`experiments/path_i_block13*.gp`).

### 10. Reconstruction: what Fermat could have believed

Wrote the descent as a five-step template and scored it exponent by exponent
(`RECONSTRUCTION.md`). Corrected an earlier claim of mine: the lemma at step 4 does not fail
for the forms that `x^p + y^p` produces (no prime below 100,000 divides the relevant class
number). The template stops at step 5, closing the descent, and that failure is visible, not
silent. Counterexamples to the lemma for other forms are Lean-checked
(`Fermat/Reconstruction.lean`). The list of primes where the unit lemma fails equals the
classical list of irregular primes below 160, obtained by a different criterion.

Conclusion recorded there: the evidence fits "a method he briefly believed was general" better
than "a lost correct proof" or "a wrong proof he believed all his life".

### 11. 2026-11-28: repository made public; journal started

The project is now under git and published. From here on every round is logged here and
committed. Next: Q1.

### 12. 2026-11-28: Case I in Lean for every exponent below 100,000 (Q1, done)

The old certificate checked a condition for every residue modulo `q = 2kp + 1`, which is why
exponent 751 timed out. Only the `2k` residues `h` with `h^(2k) = 1` matter, and they are the
powers of one residue `g` of exact order `2k`. New lemma `auxPrime_of_root`
(`Fermat/CaseI/Certificate.lean`): give `g`, check its order, then make `2k` checks, all in
plain natural-number arithmetic. The only new mathematical input is that a polynomial of
degree `n` has at most `n` roots modulo a prime.

Result: 9,591 certificates, one per odd prime below 100,000, generated by
`tools/gen_case1.py` and re-checked by the Lean kernel in 100 files
(`Fermat/CaseI/Range_*.lean`). The hardest exponent, 88,807 (`k = 113`,
`q = 20,070,383`), checks in seconds.

New theorems (`Fermat/CaseI/Below100000.lean`): `caseI_nat_lt_100000`, and the gap statement
`fermatLastTheorem_of_gap_100000`: the full theorem follows from Case II for primes from 11 to
100,000 and the full statement beyond.

What this does not do: it says nothing about Case II, and it does not show that an auxiliary
prime exists for every exponent (Q5). It closes the distance between "computed in Python" and
"proved".

One snag on the way: gluing 1,000 case distinctions in a single step timed out; blocks of 100
glued by comparisons work.

### 13. 2026-11-28: Sophie Germain's larger plan (Q2, done; plan itself dead)

Germain's own strategy was bolder than the theorem named after her. Call a prime `q`
restrictive for `p` if the equation modulo `q` forces `q ∣ xyz`. A restrictive prime divides
`xyz` for every solution, in both cases. Infinitely many of them for one exponent would prove
the theorem for that exponent outright.

Computed every restrictive prime up to 200,000 (`experiments/path_j_germain_plan.py`):

| Exponent | Restrictive primes | Product |
|---|---|---|
| 3 | 7, 13 | 91 |
| 5 | 11, 41, 71, 101 | 3,234,121 |
| 7 | 29, 71, 113, 491 | 114,239,497 |
| 11 | 23, 89, 947, 1409 | 2,731,359,181 |
| 13 | 53, 131, 443, 521 | 1,602,465,229 |
| 17 | 137, 239, 443, 1667, 4013 | about 9.7 × 10¹³ |
| 19 | 191, 419, 647, 761, 1217, 1901, 2129 | about 1.9 × 10²⁰ |
| 23 | twelve primes, the largest 6947 | about 2.5 × 10³⁸ |

The lists stop early: nothing between the last entry and 200,000. So the plan cannot finish.
This is the congruence barrier of entry 2 seen from the other side: for all large `q` the
equation has solutions in nonzero residues. That the lists are finite for every exponent is a
known theorem (early 20th century, with an explicit bound that 200,000 exceeds for these
exponents); it is not re-proved here.

What survives is a divisibility statement, Lean-checked for 11, 13, 17, 19, 23
(`Fermat/GermainPlan/`): every solution for exponent 11 has `xyz` divisible by
2,731,359,181, with no assumption about cases. Together with Case I, a counterexample for 11
in coprime numbers has `xyz` divisible by `11 · 23 · 89 · 947 · 1409`.

New queue item Q10 from this: prove from scratch that the lists are finite.

### 14. 2026-11-28: small checks (Q7 half done, Q9 inconclusive)

- Q7: the cube case is in Fermat's 1659 summary to Carcavi: "Il n'y a aucun cube divisible en
  deux cubes" (*Œuvres de Fermat* II, pp. 431–436, found through a search of the scanned
  volume and a study by C. Goldstein). `RECONSTRUCTION.md` updated. Weil's exact wording is
  still unconfirmed; it needs the book.
- Q9: two web searches found no integers-only Lean proof of exponent 7. That is not
  conclusive. Known neighbours: the `flt-regular` project (regular primes, which covers 5 and 7
  by 19th-century methods) and a reported Lean proof of the full theorem by the modern route.
- Integrity note: a search result mentioned a bug in Lean's checking that affected stable
  versions up to 4.33.1. This project builds with 4.36.0. The report itself was not examined.

### 15. 2026-11-28: the exponent 7 proof in plain words (Q8, done)

`EXPONENT7.md`: the whole proof for a reader with school algebra, each step tagged with the
name of the Lean statement that checks it. Part 1 is the reduction (the equation is a
quadratic in `xyz`, so a discriminant is a square, which gives one equation of degree four);
Part 2 is the descent between two such equations. Written from the Lean files, not from
memory of the classical proof. The attribution of the classical route (Genocchi, after Lamé)
is recalled, not checked.

### 16. 2026-11-28: Fermat's own theorem, `x⁴ − y⁴ = z²` (Q6, first equation)

The one theorem for which Fermat's proof survives: the area of a right triangle with
whole-number sides is never a square. `Fermat/Other/FourMinus.lean`, a self-contained descent
that does not use Mathlib's fourth-power file.

- `not_fourMinus`: `x⁴ − y⁴ = z²` has no solution with `y, z ≠ 0`.
- `not_fourPlusFour`: `x⁴ + 4y⁴ = z²` has none with `x, y ≠ 0`. It falls out of the same
  descent: the even case of the first equation passes through the second.
- `fermat_right_triangle`: `a² + b² = c²` in positive integers implies `ab ≠ 2d²`. Also for
  rational sides (`rat_area_ne_sq`), so 1 is not the area of a rational right triangle.
- `fermatLastTheoremFor_four`: exponent 4, a second proof independent of Mathlib's.

The descent: from `x² = m² + n²`, if `y` is odd then `y² = m² − n²` and `m⁴ − n⁴ = (xy)²`;
if `y` is even then `y² = 2mn`, so `x² = b⁴ + 4a⁴`, a second right triangle, and from it
`r⁴ − s⁴ = b²`. Classical. A search of Mathlib found the statement absent there. That the
source is Observation 45 on Diophantus is recalled, not checked against the text.

### 17. 2026-11-28: Germain's lists are finite, by counting alone (Q10, done)

`Fermat/GermainPlan/Finite.lean`. For an odd exponent `p`, no prime above `schurBound p` is
restrictive, where `schurBound 0 = 1`, `schurBound (n+1) = (n+1)·schurBound n + 1`, and
`schurBound p < 3·p!` (`finite_restrictive`, `lt_three_mul_factorial_of_restrictive`). So
Germain's larger plan cannot finish for any odd exponent, and this is now a theorem of the
project instead of a recalled fact.

The argument is Schur's (1916, classical) and uses nothing but the pigeonhole principle:
colour `1, …, N` with `n` colours; if `N ≥ schurBound n` some `a`, `b`, `a + b` share a
colour (`schur`). Colour a nonzero residue `g^k` modulo `q` by `k mod p`; a one-coloured
`a + b = c` is a solution of `u^p + v^p = w^p` in nonzero residues.

Complete lists (`Fermat/GermainPlan/Complete.lean`, generated by
`tools/gen_restrictive_complete.py`, with general lemmas in
`Fermat/GermainPlan/Certificate.lean`):

| Exponent | All restrictive primes | Status |
|---|---|---|
| 3 | 2, 7, 13 | Lean (`restrictive_three_iff`) |
| 5 | 2, 11, 41, 71, 101 | Lean (`restrictive_five_iff`) |
| 7 | 2, 29, 71, 113, 491 | Lean (`restrictive_seven_iff`) |
| 11 | 2, 23, 89, 947, 1409 | Lean bound 108,505,112 plus computation over 622,214 primes |
| 13 | 2, 53, 131, 443, 521 | Lean bound 16,926,797,486 plus computation over 62,682,222 primes |

The computations (`experiments/path_k_complete11.py`, 65 s; `experiments/path_k_complete13.c`,
about 5 minutes) find, for each prime `q ≡ 1 (mod 2p)` up to the bound, two consecutive
`p`-th power residues. They are computed facts, not Lean theorems: the Lean table method would
need millions of lines.

**Correction to entry 13.** The prime 2 is restrictive for every exponent, by parity
(`restrictive_two`), and was missing from the lists there: the search started at `2p + 1`.
Every product in that table, and in `Fermat/GermainPlan/Lists.lean`, can be doubled. Also,
entry 13 leaned on a recalled bound (Dickson's `(p−1)²(p−2)² + 6p − 2`); for 3 to 13 that is
no longer needed.

Where it stops: `schurBound 17` is about `9.7 × 10¹⁴`, out of reach of this computation. A
sharper bound proved from scratch (Dickson's, by counting solutions) would be needed; that is
new queue item Q12. Even exponents are not covered (the last step needs `−1` to be a `p`-th
power).

### 18. 2026-11-28: exponent 3 without leaving the whole numbers; `x³ + y³ = 2z³` (Q6)

Mathlib proves exponent 3 through numbers of the form `a + bω`. Here it is done with pairs of
integers and the form `a² + 3b²`, which Fermat studied (that he did is recalled, not checked).

- `Fermat/Three/Form.lean`, `cube_form`: if `a`, `b` have no common factor and `a² + 3b²` is
  a cube, then `a = s³ − 9st²`, `b = 3s²t − 3t³` for some `s`, `t`. This is the lemma Euler
  used in 1770 with a gap. The gap is closed by `prime_eq_form`: every odd prime dividing
  such a value is itself of the form `c² + 3d²` (descent on the cofactor), and then the cube
  is unwound one prime at a time (`div_form`). The hypothesis that the cube is odd turned out
  to be unnecessary.
- `Fermat/Three/Descent.lean`, `fermatLastTheoremThree'`: exponent 3 by Euler's descent.
- `Fermat/Other/CubeTwo.lean`, `cube_add_cube_eq_two_cube_iff`: `x³ + y³ = 2z³` only for
  `x = y = z` or `x = −y, z = 0`. So three different positive cubes are never in arithmetic
  progression (`nat_cubes_arith_prog`).

All classical. `Fermat/Frontier.lean` and `Fermat/Scoreboard.lean` now use the project's own
proofs for 3 and 4, so the statement "every exponent from 3 to 10" no longer borrows a proof
from Mathlib.

A finding on the way: with a broad import, a proof about integers can end up referring, at
the level of what the kernel checks, to the real numbers (through an instance that a tactic
picked). The three new files use narrow imports and are free of it. Whether the older files
are is new queue item Q13.

### 19. 2026-11-28: Case I for whole families of exponents (Q5, the structural half)

Until now each exponent had its own certificate. `Fermat/CaseI/Families.lean` (generated by
`tools/gen_families.py`) proves statements for all exponents at once: for each
`k ≤ 22` not divisible by 3, if `p` is an odd prime and `2kp + 1` is prime, Case I holds for
`p` (`caseI_of_family`; for `k ≤ 8`, Legendre's list, `caseI_of_legendre`). Classical:
Legendre 1823 for `k ≤ 8`, Wendt 1894 for the criterion.

How: with `q = 2kp + 1`, the `p`-th powers modulo `q` are the residues `h` with
`h^(2k) = 1`. Two of them are consecutive only if `q` divides a fixed number `N_k`. That
is shown without any theory of resultants, by an explicit identity
`A(X)(X^(2k) − 1) + B(X)((X+1)^(2k) − 1) = N_k` with integer polynomials, checked by Lean
by expansion (`wendt_n`). The second condition fails only if `q` divides `(2k)^(2k) − 1`.
So for each `k` only finitely many `q` can fail, and they are listed and checked.

| k | q | N_k | exponents p where `q` fails |
|---|---|---|---|
| 1 | 2p+1 | 3 | none |
| 2 | 4p+1 | 3·5 | none |
| 4 | 8p+1 | 3·5·17 | 2 |
| 5 | 10p+1 | 3·11·31 | 3 |
| 7 | 14p+1 | 2³·3·29·43·127 | 2, 3 |
| 8 | 16p+1 | 3·5·7·17·257 | none |
| 10 | 20p+1 | 3·5³·11·31·41·61 | 2, 3 |
| 11 | 22p+1 | 3·23·67·89·199·683 | 3, 31 |
| 13 | 26p+1 | 3·53·79·131·521·2731·8191 | 2, 3, 5 |
| 14 | 28p+1 | 2⁵·3·5·13·29·43·113·127·197 | 7 |
| 16 | 32p+1 | 3·5·7·17·47·97·193·257·353·449·65537 | 3, 11 |
| 17 | 34p+1 | ten primes up to 131071 | 3, 7, 13, 3313 |
| 19 | 38p+1 | twelve primes up to 524287 | 5, 11, 17 |
| 20 | 40p+1 | twelve primes up to 61681 | 7 |
| 22 | 44p+1 | fifteen primes up to 4357 | 2, 23, 53 |

Each failure is proved to be a real one (`not_auxPrime_3_31` and the like), so the lists are
exact. The Case I conclusion still holds for the exceptional exponents, through another
family or, for 3313, a direct certificate.

Why multiples of 3 are absent: if `3 ∣ k` a cube root of unity `ω` has
`ω^(2k) = (ω + 1)^(2k) = 1`, so `q = 2kp + 1` never works. This is the barrier of entry 2
again.

Where it stops: `k = 23` needs the factorisation of `46⁴⁶ − 1`, which the generator's own
factoring routine cannot do; PARI could. More to the point, no finite set of families covers
every exponent, and nothing here says that some `k` works for each `p`. That half of Q5
stays open.

### 20. 2026-11-28: what "whole numbers only" means once the kernel has checked it (Q13, done)

`tools/Audit.lean` walks everything a theorem's proof depends on, down to the axioms, and
sorts it by the Mathlib area it is defined in. Run with
`lake env lean --run tools/Audit.lean --table`. "Foreign" means: real or complex numbers,
analysis, topology, number fields, cyclotomic or quadratic rings. Remainders modulo `q`,
polynomials and rational numbers are reported separately.

First result: before any change, exponent 7, exponent 4 and `x⁴ − y⁴ = z²` formally depended
on the real numbers (831 constants). Not through any mathematical step: with all of Mathlib
imported, Lean found "a product of integers is zero only if a factor is" through the absolute
value on ℤ, which takes real values. Narrow imports (`Fermat/Seven/`,
`Fermat/Other/FourMinus.lean`) or switching that one route off (`Fermat/Scoreboard.lean`,
`Fermat/Five/`) removes it. Also removed: a detour through the rationals in the last line of
the exponent 7 proof (Mathlib's bridge between the statement for integers and for natural
numbers goes through ℚ).

After the changes:

| Theorem | Foreign | Also reported |
|---|---|---|
| Exponent 3 (`fermatLastTheoremThree'`), `x³ + y³ = 2z³` | none | none beyond ideals of ℤ (through "Bézout" in Mathlib) |
| Exponent 7 | none | remainders modulo 7 |
| Exponent 4, `x⁴ − y⁴ = z²` | none | rationals: Mathlib's classification of right triangles parametrises the circle over ℚ |
| Exponent 5 | quadratic-ring structures (136 constants) | rationals (bridge lemma) |
| Case I chain, Germain's lists, finiteness | none | remainders, polynomials (roots of `Xⁿ − 1`), group theory |
| Exponents 3 to 10; the gap theorem | only through exponent 5 | as above |

For contrast, Mathlib's own proof of exponent 3 reaches number fields, cyclotomic rings,
analysis and measure theory (thousands of constants); this project's reaches none.

What this changes: "integers only" for exponents 3 and 7 is now a checked property, not a
description. For exponent 5 it is not yet true in this sense: the proof treats pairs
`(a, b)` as elements of a ring structure from Mathlib. That is bookkeeping and can be
replaced by explicit formulas on pairs (new item Q14). For exponent 4 the rationals enter
through a borrowed lemma (new item Q15).

### 21. 2026-11-28: a bound of order `p⁴` by counting points on lines; complete lists to 23 (Q12, done)

Schur's bound grows like `p!` and was useless from 17 on. A different count gives
`q ≤ p⁴ − 3p³ + 4p² − 2p + 4` for every restrictive prime `q` of an odd exponent `p`
(`Fermat/GermainPlan/Lines.lean`, `le_pow_four_of_restrictive`).

The argument, in the plane of pairs of residues modulo `q`: let `H` be the nonzero `p`-th
powers, `m` of them, and `P` the `m²` points with both coordinates in `H`. For any set of
points, counting pairs (two points lie on one line) gives the exact average and an upper
bound for the spread of "number of points of `P` on a line" over all lines. If `q` is
restrictive, each of the `m²` lines `ax + by = 1` with `a, b` in `H` carries no point of `P`
at all, far from the average `m²/q`. Too many empty lines contradict the bound on the spread
unless `m⁴ ≲ q³`, that is `q ≲ p⁴`. Only finite sums of whole numbers; no roots of unity
beyond `H` itself, no real numbers.

Classical in substance: bounds of this order are Dickson's and Hurwitz's (1909), by counting
solutions; the count over lines is standard in finite geometry. Re-derived here. Dickson's
sharper constant is still recalled, not proved.

| p | Schur bound | new bound | largest restrictive prime |
|---|---|---|---|
| 7 | 13,700 | 1,558 | 491 |
| 11 | 108,505,112 | 11,114 | 1,409 |
| 13 | 16,926,797,486 | 22,624 | 521 |
| 17 | about 9.7 × 10¹⁴ | 69,908 | 4,013 |
| 19 | | 111,154 | 2,129 |
| 23 | | 245,414 | 6,947 |

With the bound this small, the tables fit in Lean. `Fermat/GermainPlan/Complete.lean` now
has `restrictive_eleven_iff`, `restrictive_thirteen_iff`, `restrictive_seventeen_iff`,
`restrictive_nineteen_iff`, `restrictive_twentythree_iff`: the lists of entry 13, with 2
added, are complete, as theorems. For 11 the restrictive primes are exactly
2, 23, 89, 947, 1409. The computations of entry 17 for 11 and 13 are no longer needed as
evidence; they agree.

What this settles: Germain's plan yields, for exponent 11, exactly the statement
"`2 · 23 · 89 · 947 · 1409` divides `xyz`", and provably nothing more.

### 22. 2026-11-28: auxiliary primes for every exponent below 10⁹ (Q11, Q5; computed)

Everything in this entry is computed, not proved. Scripts: `experiments/path_l_aux_million.py`,
`experiments/path_l_stats.py`, `experiments/path_l_wendt.gp`; compact results in
`experiments/path_l_results.txt`.

**Every odd prime below 10⁹ (50,847,533 of them) has an auxiliary prime**, so Case I holds
for all of them, given the computation. The search was run twice, and its output below
100,000 equals the 9,591 Lean certificates.

| range of p | mean k | median | largest k | at p |
|---|---|---|---|---|
| below 10³ | 5.8 | 4 | 35 | 751 |
| 10³ to 10⁴ | 8.7 | 7 | 76 | 9,533 |
| 10⁴ to 10⁵ | 11.3 | 8 | 113 | 88,807 |
| 10⁵ to 10⁶ | 13.6 | 10 | 158 | 437,077 |
| 10⁶ to 10⁷ | 16.0 | 11 | 229 | 8,669,777 |
| 10⁷ to 10⁸ | 18.4 | 13 | 352 | 54,698,003 |
| 10⁸ to 10⁹ | 20.8 | 14 | 401 | 986,733,829 |

Samples of a million consecutive primes near 10¹⁰, 10¹², 10¹⁵, 10¹⁸ also found one every
time (largest k: 340, 409, 527, 593).

What the numbers say:

- The two conditions on `q` almost never matter. For every odd prime below 10⁹ except
  3313, the smallest auxiliary prime is simply the first prime `q = 2kp + 1` with `3 ∤ k`.
  So the question "does an auxiliary prime always exist" is in practice the question "how
  soon does the progression `2kp + 1` contain a prime".
- Only `k ≡ 2p (mod 3)` can work: `3 ∣ k` is the cube-root-of-unity barrier, and `k ≡ p`
  makes `q` divisible by 3.
- The mean of the smallest `k` is about `ln p + 1`; the largest up to `x` grows like
  `0.9 (ln x)²`. A model with independent trials, corrected for small prime divisors, fits
  the tail counts and predicts the record values (161 predicted up to 10⁶ against 158 seen;
  385 up to 10⁹ against 401).
- Nothing suggests an exponent without an auxiliary prime. For a fixed `p` the number of
  usable `q` grows like `p / ln p` while the first is expected near `k ≈ ln p`.
- No proof is in sight, and this is where the route stops for a stated reason: it needs a
  prime in the progression `1 mod 2p` below about `p²`, for every `p`. Recalled: the known
  unconditional bounds for the least prime in a progression are far weaker, and the results
  of the 1980s in this direction give infinitely many `p`, not all.

Families (Wendt's criterion) for `k ≤ 50`, by PARI: all exceptional exponents are listed in
the results file; the largest is 2,938,213 (`k = 26`). `k ≤ 8` covers 49% of the primes below
10⁶ and `k ≤ 50` covers 97.7%, but the share falls slowly with the size of `p` (70% near
10¹⁸): no fixed set of families covers everything.

Lean certificates to a million: the modular checks would cost about 13 times the present
ones, which is fine. The obstacle is the primality proof of `q`, done now by trial division
inside `norm_num`: about 26 GB of compiled output by extrapolation, and Mathlib warns of
stack overflow for numbers of this size. Since `q − 1 = 2kp` with `p` prime and larger than
`√q`, one witness `a` with `a^(q−1) ≡ 1` and `gcd(a^(2k) − 1, q) = 1` proves `q` prime
(recalled: Pocklington). That would make the extension cheap; it is the open part of Q11.

### 23. 2026-11-28: `x⁵ + y⁵ = 2z⁵`: half closes, half does not (Q6, third equation)

`Fermat/Other/FiveTwo.lean`. Expected truth (classical, recalled): only `x = y = z` and
`x = −y, z = 0`. A search over coprime odd `|y| ≤ x ≤ 3000` finds nothing else
(`experiments/path_m_fivetwo_brute.py`).

Proved:

- If `5 ∣ z`, then `z = 0`, and this holds for `x⁵ + y⁵ = 2^k z⁵` with any `k` at once
  (`z_eq_zero_of_five_dvd`). The exponent 5 descent of entry 3 goes through unchanged: the
  form `a² + ab − b²` is odd on coprime pairs, so the powers of 2 never reach it.
- `x⁵ + y⁵ = 4z⁵` and `x⁵ + y⁵ = 16z⁵` have only `z = 0` (`five_add_five_eq_four_five`,
  `five_add_five_eq_sixteen_five`): remainders modulo 25 force `5 ∣ z`.
- For the factor 2, a solution with `z ≠ 0` has `5 ∤ z`, and then `5 ∣ x − y`
  (`five_not_dvd_of_five_add_five_eq_two_five`, `five_dvd_sub_of_not_dvd`).

Not proved: the case `5 ∤ z` of `x⁵ + y⁵ = 2z⁵`. It is stated as the proposition
`FirstCase`, and the full answer is proved conditional on it
(`five_add_five_eq_two_five_iff_of_firstCase`).

Where it stops, exactly. No congruence can help, because `(1, 1, 1)` is a solution in this
case. With `x = u + v`, `y = u − v`: `u (u⁴ + 10u²v² + 5v⁴) = z⁵`, the factors have no common
factor, `u = e⁵`, and the other factor is a value of the form on the pair
`(u² + 3v², 4v²)`. The fifth-power lemma applies, so the first layer works
(`firstCase_structure`). In Fermat's equation the second entry of that pair was `5r²` with
`r` the number already known to be a fifth power, and that is what made a second layer
possible. Here the second entry is `4v²` with `v` free. What comes out is a square
condition, `a⁴ + 3a³b + 4a²b² + 2ab³ + b⁴ = w²` with `b = 20s²`, and the fifth power `e⁵`
sits in a different, irreducible expression of degree 5. The square condition alone is a
curve with infinitely many rational points (rank 1, by PARI:
`experiments/path_m_fivetwo_curve.gp`), so there is nothing to descend on. The step does not
return a solution of the same equation or of any companion `x⁵ + y⁵ = 2^a 5^b z⁵`.

A route that should close it, on paper only and not machine-checked: numbers with four
whole-number components (fifth roots of unity), where the equation reproduces itself one
level up and a power of `√5` in `X − Y` drops by 3 at each double step. It needs unique
factorisation and the units of that number system. This is the method of Q3 at its smallest
size. Queue item Q16. The local identities it uses are checked by exact computation in
`experiments/path_m_fivetwo_zeta.gp`; the descent is not.

What this says about the range of the method: with pairs of integers, the two-layer descent
at 5 depends on the second entry of the pair being tied to the number that is already a
fifth power. That happens when 5 divides the right variable and not otherwise. It is the
same division into cases as in Fermat's equation, where the first case is done by Germain's
congruence argument instead; here no congruence argument can exist.

### 24. 2026-11-28: exponents 3 to 10 inside the whole numbers, as a checked property (Q14, Q15, done)

Two repairs after the audit of entry 20.

- **Exponent 4** (`Fermat/Other/Triangles.lean`, `right_triangle_classification`): right
  triangles without common factor have sides `m² − n²`, `2mn`, `m² + n²`, proved in the
  integers by the classical argument (`(z − x)(z + x) = y²`, the halves are coprime, so each
  is a square). `Fermat/Other/FourMinus.lean` uses it instead of Mathlib's classification.
  The audit now reports nothing at all under `not_fourMinus` and
  `fermatLastTheoremFor_four`: no rationals, no remainders.
- **Exponent 5** (`Fermat/Five/PlainForm.lean`, `Fermat/Five/PlainDescent.lean`,
  `fermatLastTheoremFive'`): a second proof in which a pair is two integers and nothing
  else. Composition, the fifth power of a pair and multiplication by the unit `(0, 1)` are
  explicit formulas. The key lemma (`Plain.key_lemma`: coprime `A`, `B` with `5 ∣ B` and
  `A² + AB − B²` a fifth power are the two entries of the fifth power of a pair) is proved
  as for cubes in entry 18: every prime dividing a value of the form is a value of the form
  (descent on the cofactor), then the fifth power is unwound one prime at a time. The units
  are infinitely many here, unlike for `a² + 3b²`; they are handled by carrying "a fifth
  power of a pair times one of five fixed units" through the induction. Case I for 5 is done
  by remainders modulo 25 instead of the auxiliary prime 11. The first proof
  (`Fermat/Five/Golden.lean`, `Descent.lean`) stays in the repository; `x⁵ + y⁵ = 2z⁵`
  (entry 23) still builds on it.

`Fermat/Frontier.lean` now uses the plain proofs throughout. Audit of
`fermatLastTheoremFor_le_ten` (every exponent from 3 to 10): foreign areas none; rationals
none; what is reported is remainders modulo 7 (one finite check in the exponent 7 proof) and
ideals of ℤ, which sit behind Mathlib's lemma "coprime factors of a `k`-th power are `k`-th
powers".

So the statement at the head of this project can now be made precisely: the theorem for
every exponent from 3 to 10 is proved, and the checked proof refers to no number that is not
a whole number. All four proofs are classical in outline (Euler; Fermat; Dirichlet and
Legendre; the 19th-century quartic for 7).

The gap theorem (`fermatLastTheorem_of_gap_100000`) is also free of foreign areas; it still
passes through the rationals in one bridge lemma of Mathlib and uses polynomials and group
theory in the Case I certificates (roots of `Xⁿ − 1` modulo `q`).

### 25. 2026-11-28: Case I in Lean for every prime exponent below 1,000,000 (Q11)

The certificates of entry 12 spent nearly all their time proving that `q = 2kp + 1` is
prime, by trial division. Entry 22 pointed at a way out, and it works
(`Fermat/CaseI/Pocklington.lean`): since `q − 1 = 2k·p` with `p` prime and `2k < p + 2`,
one number `a` with `a^(q−1) ≡ 1` and `gcd(a^(2k) − 1, q) = 1` proves `q` prime
(`prime_of_pocklington`; Pocklington 1914, classical, re-derived here through orders of
residues). The same `a`, a primitive root modulo `q`, also supplies the residue of order
`2k` that the old checks need. So one triple `(p, k, a)` per exponent is the whole
certificate (`auxPrime_of_auxCheck`).

No primality proof of `p` is needed either: the theorem is "for every prime `p` in the
block", and the numbers in a block that are not on the list are shown composite by a failed
Fermat test `b^(n−1) ≢ 1` for a small base `b`. Two blocks contain Carmichael numbers
(252601 = 41·61·101 is one) and need bases up to 41.

Result: 68,906 new certificates in 90 generated files (`Fermat/CaseIMillion/`, generator
`tools/gen_case1_v2.py 100000 1000000`), and

- `caseI_nat_lt_1000000`: Case I for every prime exponent below 1,000,000;
- `fermatLastTheorem_of_gap_1000000`: the full theorem follows from Case II for primes from
  11 to 1,000,000 and the full statement beyond.

Cost: the whole extension builds in under five minutes on four cores and takes 24 MB
compiled. The old format would have needed about six CPU-hours and 30 GB. The hardest
exponent, 437,077 (`k = 158`), checks in 41 milliseconds.

The old range below 100,000 is untouched. Regenerating it in the new format would cut its
build from about 20 minutes to 2 and its compiled size from 1.2 GB to 3 MB, measured on a
scratch copy. It is not done because it replaces 100 generated files and removes the
per-exponent theorem names; noted under Q11 for a decision.

What this does not change: the range is a matter of patience now, not of method. Ten
million would cost about ten times as much. Nothing here bears on Case II, or on whether an
auxiliary prime exists for every exponent.

### 26. 2026-11-28: numbers with four components; `x⁵ + y⁵ = 2z⁵` completely (Q16, done)

Entry 23 stopped at the case `5 ∤ z` and sketched a way through numbers
`a₀ + a₁ζ + a₂ζ² + a₃ζ³` with `ζ⁵ = 1`. That is now carried out, from nothing, in
`Fermat/Zeta5/` (seven files, about 2,400 lines). All of it is classical (Kummer's methods
of the 1840s; the statement itself is recalled as due to Dénes, 1952). It is the first time
this project leaves pairs of integers, and it is the method Q3 needs for exponent 11 at its
smallest size.

- **The number system** (`Basic.lean`): quadruples of integers with an explicit product; the
  rules of arithmetic are proved component by component. The norm is an explicit quartic
  form, multiplicative, non-negative (`16·Nm` is a sum of squares with coefficients 1, 5, 5,
  5), and zero only at zero.
- **Division with remainder** (`Euclid.lean`, `div_rem`): for `β ≠ 0` every `α` is
  `κβ + ρ` with `Nm ρ < Nm β`. Rounding each component to the nearest integer does not
  work (the norm at `(−½, ½, ½, −½)` is 25/16). What works: `4·Nm ≤ T²` for a positive
  quadratic form `T`, and two candidate remainders per component, of which one has small
  `T`. Proved margin: `Nm ρ ≤ (625/1024)·Nm β`.
- **Consequences** (`Factor.lean`): common divisors as combinations; coprime factors of a
  fifth power are fifth powers up to units; `λ = 1 − ζ` is prime with `λ⁴ = 5·unit`; a
  difference of fifth powers divisible by `λ` is divisible by `λ⁶`.
- **Units** (`Units.lean`): every unit is `±ζ^k` times a power of `η = −ζ² − ζ³` or of
  `η − 1` (`unit_eq`); a number with `ω·ω̄ = 1` is `±ζ^k`, by a count on a sum of ten
  squares; and the lemma the descent turns on: a unit congruent to a whole number modulo
  `λ³` is the fifth power of a unit (`unit_eq_pow_five`).
- **The descent** (`Congruence.lean`, `Descent.lean`): on solutions `X⁵ + Y⁵ = 2Z⁵` in
  "real" numbers of the system (those fixed by `ζ ↦ ζ⁻¹`), prime to each other, `λ ∤ Z`.
  Every such solution with `X ≠ Y` has `λ⁶ ∣ X − Y`, and yields another whose `X' − Y'` is
  divisible by six fewer powers of `λ`. So `X = Y` (`eq_of_real`, `first_case`).

Result (`Fermat/Zeta5/FiveTwo.lean`): `x⁵ + y⁵ = 2z⁵` in integers only for `x = y = z` or
`x = −y, z = 0` (`five_add_five_eq_two_five_iff`). Three fifth powers of positive integers
are never in arithmetic progression unless equal.

Where the paper sketch of entry 23 was wrong or incomplete, as found while formalising:

- The descent cannot run on integers. It runs on the real numbers of the system, and a unit
  has to be scaled away at each step; over ℤ that unit is invisible.
- The sketch placed the factor 2 by a count modulo 25. That does not work when `X − Y` is
  divisible by exactly `λ⁶`. The repair uses the lemma on units to give three factors the
  same unit, and rules out the wrong placement by the congruence `λ ∣ X − Y`.
- For integer solutions, `λ⁶ ∣ X − Y` says `25 ∣ x − y`. No congruence gives this: modulo
  5⁴ there are solutions with `y = x + 5` for every `x` prime to 5. It comes from the units.

Audit: `first_case` and everything under `Fermat/Zeta5/` up to it refers to nothing but
integers (the four-component numbers are built here, not taken from Mathlib). The combined
statement still inherits the ring structures of the first exponent 5 proof through the
`5 ∣ z` half (queue item Q17).

What this changes for Q3. The skeleton carries over to ten components: arithmetic by
components, division through the trace form, roots of unity through a sum of squares, the
unit lemma through linear conditions modulo `p`. Two things do not carry over and are the
real questions at 11. Division: the trace-form bound leaves a margin of 10/11 instead of
5/8 and needs the true nearest point. Units: with four components the real units are the
powers of one number, and that was shown by a descent on pairs; with ten components there
are four independent ones, and showing that the known units are all of them is the step
for which no elementary argument is in view. The queue entry for Q3 now lists the stages.

### 27. 2026-11-28: `x⁵ + y⁵ = 2z⁵` with nothing but integers underneath (Q17, done)

`Fermat/Other/FiveTwoPlain.lean` redoes the `5 ∣ z` half of entry 23 on the plain pairs of
entry 24, and `Fermat/Zeta5/FiveTwoPlain.lean` joins it to the other half
(`Fermat.Other.Plain.five_add_five_eq_two_five_iff`, and the statements for the factors 4
and 16). The audit reports nothing foreign and nothing in the "reported" class either: no
remainders-as-a-type, no rationals, no ideals.

Two small replacements made the last reported items disappear, and they apply elsewhere:
"coprime factors of a fifth power are fifth powers" taken from the version of Mathlib's
lemma that goes through greatest common divisors instead of ideals, and "a prime not
dividing `n` is coprime to it" written as an explicit combination. The same would clear the
remaining "ideals of ℤ" entry under exponent 5, and probably 3 and 7 (queue item Q18).


### 28. 2026-12-06: exponent 11, complete, by the full-splitting descent with two borrowed lemmas (Q3, in part)

**Result.** `Fermat.Eleven.fermatLastTheoremEleven : FermatLastTheoremFor 11`, standard axioms
only. With it `fermatLastTheoremFor_le_twelve` (every exponent from 3 to 12,
`Fermat/Eleven/Frontier.lean`) and the new gap statement
`fermatLastTheorem_of_gap_13_1000000` (`Fermat/Gap.lean`). This is **not** a proof with Fermat's tools; it
is Kummer's proof (1847–1850) in the special case of unique factorisation, with two inputs
taken from 19th-century theory through Mathlib. Case I for 11 was already here (auxiliary
prime 23), so only Case II was needed.

**Three parts.**

1. *The descent* (`Fermat/Kummer/Descent.lean`, `CaseII.lean`). Written for any odd prime `p`
   and any number system `R`, with the hypotheses collected in `Fermat.Kummer.Setting`:
   unique factorisation; a primitive `p`-th root `ζ` with `λ = ζ − 1` prime and `λ^(p−1)`
   equal to `p` up to a unit; every element a whole number modulo `λ`; `λ` divides a whole
   number only if `p` does; and the unit lemma. Conclusion (`Setting.no_solution`):
   `x^p + y^p = ε·(λ^m·z)^p` has no solution with `x, y` coprime, `λ ∤ z`, `m ≥ 1`. Each step
   lowers `m` by one and shows `m ≥ 2`. `Setting.caseII` turns this into Case II for whole
   numbers. This part is elementary once the number system is granted: divisibility, a
   product of coprime factors being a `p`-th power, and one linear relation between three of
   the factors.
2. *Unique factorisation at 11* (`Fermat/Eleven/PID.lean`). Minkowski's bound for the field is
   58.96, so only primes up to 58 matter. All but 11 and 23 have prime factors of norm above
   58 (their order modulo 11 is at least 2 and large enough). Above 11 the prime is `(ζ − 1)`.
   Above 23, the kernel of `ζ ↦ 4 (mod 23)` is generated by `1 + ζ + ζ³` (norm 23); the two
   cofactor identities were found with PARI/GP (`experiments/path_q_eleven.gp`) and are
   re-checked by Lean.
3. *The unit lemma at 11* (`Fermat/Eleven/Units.lean`): a unit congruent to a whole number
   modulo 11 is an 11th power. For `x = Σ aᵢζⁱ` the moments `m_k(x) = Σ aᵢiᵏ (mod 11)` are
   well defined for `k ≤ 9` and obey the Leibniz rule for products. Hence the cumulants
   `κ₁, κ₂, κ₄, κ₆, κ₈` of the normalised moments are additive on units, and vanish on a unit
   congruent to a whole number. On `ζ, 1+ζ, 1+ζ+ζ², 1+ζ+ζ²+ζ³, 1+ζ+ζ²+ζ³+ζ⁴` they give a
   matrix of determinant 5 modulo 11 (`experiments/path_q_cumulants.py`). By Dirichlet's unit
   theorem the units are generated by a root of unity and four more, so modulo 11th powers
   there are at most `11⁵` of them; a map from them onto `(ℤ/11)⁵` loses nothing. These
   additive quantities are Kummer's logarithmic derivatives. The determinant is nonzero
   because 11 divides none of the Bernoulli numbers `B₂, B₄, B₆, B₈` (classical; here only the
   number 5 is checked).

**What is and is not from scratch.** The descent and the unit computation were derived and
written here. Taken from Mathlib and not re-proved: Minkowski's bound and the reduction of
"every ideal is principal" to small primes; how a prime splits in a cyclotomic field;
Dirichlet's unit theorem; basic facts about `ζ − 1`. The descent uses Dirichlet's theorem only
through the unit lemma, and the unit lemma uses it only for the upper bound `11⁵` (stage (c)
of Q3).

**What it changes.** The claim in `RECONSTRUCTION.md` that the full-splitting version closes
wherever its two lemmas hold is now a Lean theorem, for every odd prime at once. Carrying it
through for 11 shows where the weight is: the descent is short, and both lemmas need
19th-century theorems that are invisible in the statement of the descent. The first open
exponent moves to 13; with Fermat's tools alone it stays at 11.

**Snags.**

- The session had no Docker daemon. Lean was installed natively (`elan`, then
  `lake exe cache get`, `lake build`); PARI/GP from the system packages. Noted in `CLAUDE.md`.
- Mathlib has two structures of "algebra over the rationals" on a cyclotomic field, and the
  standard instance for `CyclotomicField 11 ℚ` is stated with the other one. They are equal;
  `Fermat/Eleven/Main.lean` converts between them explicitly.
- `ring` does not expand `(a·b − b)^p` for a variable `p`; factor before raising to the power.
- The three parts were written in parallel and joined at the end; the only clash was two
  definitions of `ζ` with the same name, solved by a separate namespace for the unit lemma.

**How this round sits beside entries 15 to 27.** It was done on a branch started from the
state of entry 14, without sight of entries 15 to 27, and merged afterwards (entry 29). So it
does not follow the standard those entries set: nothing here is built from scratch or kept
inside the whole numbers, and `Fermat/Kummer/` and `Fermat/Eleven/` import all of Mathlib.
`Fermat/Frontier.lean` and the audited statements for 3 to 10 are untouched; exponent 11 is
added in separate files. In the stages of Q3 this round supplies (d) and (e) and borrows (b)
and (c).

The audit of entry 20, run on `fermatLastTheoremEleven` after the merge, puts a number on the
borrowing: 75,369 constants under the proof, among them real numbers (2,219), analysis
(5,252), measure theory (5,091), topology (6,508), number fields (1,876) and field theory
(1,650). Minkowski's bound and Dirichlet's theorem are proved in Mathlib by geometry of
numbers, which is where the analysis comes from. For comparison, `fermatLastTheoremFor_le_ten`
is unchanged by the merge: nothing foreign, 410 constants of ideals and modules, 75 of
remainders.

New queue items from this round: Q19 and Q20.

### 29. 2026-12-07: two lines of work merged; state of the unfinished ten-component work

Two branches had grown apart from the state of entry 14: one with entries 15 to 27, one with
the exponent 11 round (now entry 28). They are merged here. Changes made in merging:

- Entry and queue numbers: the exponent 11 round was first logged as entry 15 with queue items
  Q12 to Q15. It is now entry 28. Its items on Euclid's algorithm and on the unit bound were
  already stages (b) and (c) of Q3 and are folded in there; the other two are Q19 and Q20.
- `Fermat/Frontier.lean` is the whole-numbers version unchanged. The statements that include
  exponent 11 moved to `Fermat/Eleven/Frontier.lean`; `Fermat/Gap.lean` now starts from the
  range below 1,000,000.
- The scripts of entry 28 are `experiments/path_q_*` (the letter K was taken).

The other branch ended with two snapshot commits (2026-11-29) that have no journal entry:
`Fermat/Zeta11/Basic.lean` (generated by `tools/gen_zeta11_basic.py`; ten-component numbers
with explicit arithmetic, not imported by `Fermat.lean`), `Fermat/Tools/Coprime.lean`,
`notes/UNITS11.md` and `experiments/path_p_*`. They are kept as they were. `Fermat/Zeta11/Basic.lean` does not check as it
stands: the first error is at line 747, where a `simp` reaches the recursion limit; the
check was stopped after ten minutes and the rest of the file was not examined.
The note claims, on paper, that every real unit of the ten-component numbers is a product of
the four known ones, by a size-reduction argument with a finite list of cases; if that is
machine-checked it removes Dirichlet's unit theorem from entry 28. That is the natural next
step under Q3, stage (c).

Checked after merging: full `lake build` passes (18,724 jobs), standard axioms only for the
new statements, and the audit tables for the whole-numbers results are as in entry 24.

Snag: after the cloud session was restored overnight, `lake` hung without output. Setting
`UV_USE_IO_URING=0` fixed it (noted in `CLAUDE.md`).

### 30. 2026-12-07: exponent 11 on ten-component numbers built from whole numbers (Q3, done)

**Result.** `Fermat.Zeta11.fermatLastTheoremEleven' : FermatLastTheoremFor 11`, a second proof
in which the two inputs of entry 28 are no longer borrowed. `fermatLastTheoremFor_le_twelve`
and the gap statements now rest on this proof. Full `lake build` passes (18,754 jobs),
standard axioms only.

Audit (`tools/Audit.lean`, default list extended):

| Theorem | Foreign | Reported |
|---|---|---|
| `Z11.div_rem` (division with remainder) | none | none |
| `R5.real_unit_eq`, `Z11.unit_form` (all units) | none | none |
| `Z11.kummer` (the unit lemma) | none | remainders modulo 11 as a field |
| `fermatLastTheoremEleven'`, `fermatLastTheoremFor_le_twelve` | none | polynomials 603, ideals and modules 935, group theory 626, remainders 140, roots of unity 87, rationals 306 (bridge lemma) |
| first proof, `fermatLastTheoremEleven` (entry 28) | reals, analysis, measure theory, topology, number fields: 75,369 constants in all | |

The second proof has 20,652 constants under it. What is reported comes from the general
descent, which speaks of the finite set of roots of `xⁿ = 1` and of ideals (Q21).

**The chain** (`Fermat/Zeta11/`, about 3,700 lines; all classical in outline).

1. *The numbers* (`Basic`, `Conj`, `Norm`, `Amgm`, `Lambda`; generated by
   `tools/gen_zeta11_basic.py`). This is the unfinished file of entry 29, repaired. It held
   more than entry 29 said: besides arithmetic, the nine conjugations, the norm as the product
   of the ten conjugates (never written as a formula), "norm zero only at zero" by halving,
   `λ` prime, and the inequality `10⁵·Nm x ≤ (Tr x)⁵` with its case of equality. Five faults
   kept it from checking, none mathematical: lemmas about numerals stated in a form the
   simplifier does not use (`OfNat.ofNat n` where `ofNat(n)` is needed); the names of
   composed conjugations in the wrong order; a positivity tactic that unfolded products
   instead of matching them; two small ones. Cut into five files it builds in about 70
   seconds; as one file a check took seven minutes.
2. *Division with remainder* (`Covering.lean`, `Euclid.lean`): for `β ≠ 0` every `α` is
   `κβ + ρ` with `Nm ρ < Nm β`. With `n = Nm β` and `δ = α·adj β` choose `κ` with least trace
   form of `δ − nκ`. Then no shift by `n` on a set of the eleven coordinates lowers the trace
   form, and sorting the coordinates and summing by parts twice gives trace form `≤ 10n²`
   (the covering radius of the lattice A₁₀*, classical). With the inequality of item 1,
   `Nm (δ − nκ) ≤ n¹⁰`, and strictly less unless the bound `10n²` is reached. It is reached,
   exactly when the coordinates are `n/11` times a rearrangement of `0, …, 10`; there
   equality of norms would force `θ·conj θ = 121` for a number `θ` whose components are
   differences of distinct numbers among `0, …, 10`, hence `λ¹⁰ ∣ θ`, hence 11 divides those
   differences. So the margin is zero and the extreme case is settled by `λ`. From division:
   every ideal has one generator. Recalled: Lenstra proved in 1975 that Euclid's algorithm
   works for the norm at 11, by these two ingredients; the arrangement without real numbers
   was made here.
3. *Units* (`RealUnits.lean`, `RootsOfUnity.lean`, `Real.lean`, `Units.lean`): every unit is
   `±ζ^k·η₂^a·η₃^b·η₄^c·η₅^d`. The real part is the argument of `notes/UNITS11.md`, now
   checked: one identity between values of the form `T` on quintuples (leading constant
   64000), twenty units to reduce by, and a box of `5⁵` quintuples with `T ≤ 22`, of which 72
   are units and are on the list. `ω·conj ω = 1` only for `±ζ^k` is a count on a sum of
   squares equal to 10. This replaces Dirichlet's unit theorem for this one ring.
4. *The lemma on units* (`Kummer.lean`, with `Fermat/Kummer/Cumulants.lean`): the moments
   and cumulants of entry 28, now on explicit components, where the Leibniz rule modulo 11
   is nine polynomial identities with the multiple of 11 written out. On `ζ, η₂, …, η₅` the
   cumulants give a matrix of determinant 5 modulo 11. With item 3 a unit congruent to a
   whole number modulo 11 has all five exponents divisible by 11.
5. *The descent*: `Fermat.Kummer.Setting` of entry 28, unchanged in substance, applied to
   these numbers (`Eleven.lean`). One change: the factorisation of `xⁿ + yⁿ` into the factors
   `x + μy` is now proved in `Descent.lean` by counting roots, because Mathlib's lemma sits
   in a file on cyclotomic polynomials and goes through fractions.

**Scripts.** `experiments/path_p_lean_units.py` (data for item 3), `path_r_moments.py` (item
4), the generator for item 1. The script that found the multipliers of the inequality of the
means was not kept by the earlier session; the generator re-checks the result. The first
Lean file for item 3 (`UnitsPlan.lean`) was lost before it was committed and was rewritten.

**What this changes.**

- Entry 28 and `RECONSTRUCTION.md` said the two lemmas "need 19th-century theorems". That
  was true of the first proof and is not true of the mathematics: both can be had with whole
  numbers. Corrected in `RECONSTRUCTION.md`.
- It does not bring exponent 11 within Fermat's reach. The kind of number is not his; the
  division step works at 11 with no margin and by this argument not at 13; the two central
  identities were found by machine search. What the round shows is narrower and firmer:
  the obstacle at 11 is not that some non-elementary theorem is needed, but that the
  elementary proof is far too long and too particular to be found without knowing where it
  leads.
- Entry 26 named two things that would not carry over from four components to ten: division
  (needs the true nearest point) and units (four independent ones). Both carried over, each
  with a new idea: the nearest point through its inequalities against all `2¹¹` shifts, and
  the units through one identity that bounds every reduced unit.

**How the round was run.** The pieces were written in parallel by separate workers from
written briefs (the nearest-point bound; the real units; roots of unity; the unit lemma) or
by hand (the repair of item 1; division; the bridge and the assembly), each checked alone and
then built together. Nothing mathematical in the briefs or in `notes/UNITS11.md` turned out
wrong.

**Snags.**

- After a restored session the first read of Mathlib's compiled files is slow (minutes); the
  second is not.
- Reordering a product of units of `Z11` by a general tactic timed out, because the
  unifier unfolded the explicit product; generalising the factors to letters first fixes it.

New queue items: Q21, Q22.

### 31. 2026-12-07: the range below 100,000 in the new certificate format (Q11, in part)

Entry 25 left a decision open: regenerate the old Case I range in the format that proves the
auxiliary prime prime by one witness (Pocklington) and settles a thousand consecutive numbers
by one kernel evaluation. The owner said yes.

- `tools/gen_case1_v2.py 0 100000 --dir Fermat/CaseI --prefix Fermat.CaseI` replaces the 100
  files `Fermat/CaseI/Range_*.lean` by 10, and `Below100000.lean` by a generated one with the
  same theorems under the same names: `exists_auxPrime_of_lt_100000`, `caseI_lt_100000`,
  `caseI_nat_lt_100000`, `fermatLastTheorem_of_gap_100000`. Nothing downstream changed.
- Gone: the 9,591 theorems `Fermat.CaseI.aux_<p>`, one per exponent. Nothing in the
  repository referred to any of them (checked by search). Two are kept by name in
  `Fermat/CaseI/Hardest.lean`, in the new format: `aux_88807` (`k = 113`, the hardest below
  100,000) and `aux_437077` (`k = 158`, the hardest below 1,000,000).
- Measured here: the compiled files of `Fermat/CaseI/` went from 1.2 GB to 39 MB, the sources
  from 2.9 MB to 320 KB. One file of ten thousand numbers checks in 13 seconds alone. Full
  build passes (18,576 jobs); the audit rows for `caseI_nat_lt_100000` and
  `fermatLastTheorem_of_gap_100000` are as before.
- `tools/gen_case1.py` (first format) is kept for the record of entry 12, with a note that
  its output is no longer in the repository.

Also in this round: `tools/setup_native.sh`, one command that installs Lean without Docker,
fetches Mathlib's compiled files and builds. The question behind it was whether the built
tools could be kept in the repository. They cannot sensibly: the Lean toolchain and Mathlib's
compiled files are several gigabytes and are already distributed prebuilt (that is what the
script downloads). What was slow was this project's own build, and the old range was most of
it.

### 32. 2026-12-07: exponents 13, 17 and 19, by the borrowed route; this route ends there (Q19, done)

**Result.** `Fermat.Thirteen.fermatLastTheorem`, `Fermat.Seventeen.fermatLastTheorem`,
`Fermat.Nineteen.fermatLastTheorem`, and with them `fermatLastTheoremFor_le_twentyTwo` (every
exponent from 3 to 22) and `fermatLastTheorem_of_gap_23_1000000`
(`Fermat/Nineteen/Frontier.lean`). Full `lake build` passes (18,676 jobs), standard axioms
only. **None of this is with Fermat's tools, and none of it is built from whole numbers**: it
is Kummer's proof for the three exponents after 11 whose numbers have unique factorisation,
on Mathlib's rings of integers, with Minkowski's bound and Dirichlet's unit theorem taken
from Mathlib. The audit says so in numbers: about 76,000 to 79,000 constants under each
proof, among them real numbers (2,219), analysis (5,252), measure theory (5,091), topology
(6,508), number fields (1,876), the same as under the first proof of 11 (entry 28).
Classical throughout.

The descent was already general (entry 28). This round made the two inputs general as well,
so that each exponent is a certificate produced by a script and checked by Lean.

**1. The unit lemma for any prime, reduced to one matrix** (`Fermat/Kummer/CumulantsAll.lean`,
`UnitLemma.lean`).

- Entry 28 wrote the cumulants `κ₁, κ₂, κ₄, κ₆, κ₈` as explicit polynomials and proved
  additivity by expansion. 13 needs `κ₁₀`, 19 needs `κ₁₆`, and the formulas grow fast. Now
  additivity is proved once for all orders, without formulas: sequences are multiplied by the
  rule of Leibniz, `(a ⋆ b) n = Σ C(n, j)·a j·b (n − j)`; the product is commutative and
  associative; shifting by one place is a derivative for it; the cumulants `k` of `μ` are
  defined by `μ (n + 1) = (k ⋆ μ) n`; then `k(a) + k(b)` satisfies the defining relation of
  `a ⋆ b`, and the relation has one solution (`cum_conv`). No generating functions, no
  division. The audit finds nothing foreign and nothing reported under `cum_conv`.
- `UnitLemma.kummer_lemma`: for `p = 2r + 1`, if the `r × r` matrix of the cumulants of orders
  `1, 2, 4, …, p − 3` on the units `ζ, 1 + ζ, …, 1 + ζ + … + ζ^(r−1)` is invertible modulo
  `p`, then a unit congruent to a whole number modulo `p` is a `p`-th power. The theorem takes
  a table of cumulants and the inverse matrix, and checks both: the table against the defining
  relation (so no cumulant is ever computed inside Lean), the inverse by multiplication.
- `tools/gen_unit_cert.py` writes the certificate. Checked: 13 (5 s), 17 (6 s), 19 (7 s), 23
  (10 s). A trial at 97 ran out of memory, so this way of checking stops somewhere between.
- The script finds the matrix singular at 37, 59, 67, 101, 103, 131, 149, 157 and at no other
  odd prime below 200. Those are the irregular primes, as the classical theory says (the
  determinant is, up to a nonzero factor, a product of Bernoulli numbers). Computed, not
  proved: Q24.

**2. Unique factorisation from certificates** (`Fermat/Kummer/PrincipalPrime.lean`,
`ClassNumber.lean`).

- `exists_isPrincipal_mem_primesOver`: for a prime `q`, a monic `g` that divides the `p`-th
  cyclotomic polynomial modulo `q` and is irreducible modulo `q`, and a polynomial `A` with
  `A·B ≡ q`, `A·G ≡ g` modulo the cyclotomic polynomial and `A = q·s + g·t`, the kernel of
  "reduce modulo `q` and `g`" is a prime above `q` generated by `A(ζ)`. All hypotheses are
  identities between polynomials with whole-number coefficients. (Written by a separate
  worker from a brief; nothing in the brief turned out wrong.)
- Irreducibility needs no search: every irreducible factor of the cyclotomic polynomial
  modulo `q` has degree equal to the order of `q` modulo `p` (Mathlib), so a factor of that
  degree is irreducible (`irreducible_map_of_orderOf`). This is what made the prime 2 at
  exponent 17 possible, where `g` has degree 8.
- `pid_of_certificates`: Minkowski's bound below `M + 1`, a principal prime factor for each
  prime on a list, and every other prime up to `M` with prime factors of norm above `M`,
  together give that every ideal is principal. `other_primes` reduces the third to two finite
  checks.
- `experiments/path_s_principal.gp` finds the generators with PARI/GP;
  `tools/gen_pid.py` re-checks the identities exactly, then writes the Lean files.

| Exponent | Minkowski's bound | Primes needing a generator | Of residue degree above 1 | Largest coefficient in a generator | Build |
|---|---|---|---|---|---|
| 13 | 306.4 | 5 | 3 (degree 3) | 2 | seconds |
| 17 | 13,254.0 | 103 | 2 (degree 8); 67, 101 (degree 2) | 8 | 1.5 min |
| 19 | 105,933.3 | 558 | 7, 11 (degree 3); 37, 113, 151, 227 (degree 2) | 15 | 5 min |

**This route ends at 19.** The numbers built from a `p`-th root of unity have unique
factorisation only for `p ≤ 19` (recalled: Uchida 1971; Masley and Montgomery 1976). At 23
the class number is 3. So the next exponent needs the descent with ideals (Q20), and its
input "an ideal whose 23rd power is principal is principal" would by this method take 28,283
primes below 9,324,406 (computed), against 558 here.

**What it changes for the question.** Nothing about Fermat: these are 19th-century proofs
with 20th-century bookkeeping. What the round adds is a measurement. After 11 the cost of
Kummer's route, even with every theorem borrowed, is set by the size of Minkowski's bound:
5 generators at 13, 103 at 17, 558 at 19, and about 28,000 at 23 if nothing better is found.
And the split noted in entry 30 is now sharper: the first open exponent is 23 with borrowed
theorems, 13 with numbers built from whole numbers (Q23), 11 with Fermat's tools.

**Not done.** Nothing was attempted on 13 from scratch; that is Q23. The unit lemma for 23
(`Fermat/TwentyThree/Units.lean`) is checked and waits for Q20.

**Snags.**

- The compiled files for 19 take 1.4 GB (17: 190 MB), because each of the four identities per
  prime is proved by the `ring` tactic and its proof term is stored. Entry 31 had just
  removed 1.2 GB of this kind. The sources are small (1.2 MB). Q25.
- Polynomials written out with `X ^ n` cost seconds each to elaborate (the types of the
  numerals, quadratic in the number of terms); as coefficient lists (`ofCoeffs`) they do not.
- `decide` could not find a decision procedure for a long statement with nested bounded
  quantifiers until the inner part was given a name and its own instance (`SmallGood`).
  It has none for `Nat.Prime` at all here, so the checks ask for a divisor instead.
- The table of divisors for 19 has 5,576 entries. Checked as "for all `j` below 5,577" the
  kernel ran out of memory; as a recursion along the list (`checkFrom`) it takes 20 seconds.
- A `calc` step restating the Minkowski inequality timed out inside the main proof; as a
  separate lemma applied by name it is instant.
- Two processes running Lean at once were killed for lack of memory during tests; the build
  itself, four at a time, was not.

New queue items: Q23, Q24, Q25. Q20 is restated with the count for 23.

### 33. 2026-12-08: the two-factor template at 7 is a three-factor one; a descent on the real half; exponents 23, 29, 31 (Q4, Q20; Q23 re-planned)

**Result.** `Fermat.TwentyThree.fermatLastTheorem`, `Fermat.TwentyNine.fermatLastTheorem`,
`Fermat.ThirtyOne.fermatLastTheorem`, and with them `fermatLastTheoremFor_le_thirtySix` (every
exponent from 3 to 36) and `fermatLastTheorem_of_gap_37_1000000`
(`Fermat/ThirtyOne/Frontier.lean`). Full `lake build` passes (18,802 jobs), standard axioms
only. **None of this is with Fermat's
tools, and none of it is built from whole numbers**: real numbers and number fields are under
these proofs exactly as under 13, 17 and 19. Classical in substance (see part 3).

Entry 32 said the borrowed route ends at 19 and that 23 would need a descent with ideals and
about 28,000 certified primes. Both statements were about the full system with `p − 1`
components. This round started from Q4, the question why the two-factor descent closes at 5
and not at 7, and the answer to that question gave a descent that never uses the full system.
It needs 12 certified primes at 23.

The work was asked for as "Q23 and Q4, and think outside the box". Q4 led here. Q23 itself
(13 from whole numbers) got a new plan of half the size and no Lean yet; see the end.

**1. What the two-factor template is at 7 (Q4)** (`Fermat/Seven/Conjugates.lean`).

The template of `RECONSTRUCTION.md` writes the cofactor of `x + y` in `x^p + y^p` as a value of
a form in two variables and applies "a `p`-th power value comes from a `p`-th power pair".
At 5 the form is `A² − 5AB + 5B²` at `A = (x + y)²`, `B = xy` (`cofactor_five`): quadratic
expressions in `x, y`, and a form of degree 2. At 7 the template used `Y² + 7Z²` at cubic
`Y, Z`. The same cofactor is also

    A³ − 7A²B + 14AB² − 7B³,    A = (x + y)², B = xy       (`cofactor_seven`)

a form of degree **3** at the same quadratic expressions. In general the cofactor is a form of
degree `(p − 1)/2` in `((x + y)², xy)`: the product of `A − c·B` over the `(p − 1)/2` numbers
`c = 2 − ζ^j − ζ^(−j)`. At 5 that is two factors and they live in the pairs `a + b·φ`; that
is why the descent of `Fermat/Five/` closes. At 7 it is three factors and they live in
numbers with three components (built from `ζ + 1/ζ`). The pair form `a² + 7b²` belongs to a
different, smaller symmetry (`√−7`) and sees a third of the splitting:

- with `u = (x + y)/2`, `v = (x − y)/2` the pair is `Y = 2u(u² + 7v²)`, `Z = 2v(u² − v²)`: the
  form reappears inside its own first coordinate (`cofactor_seven_pair`);
- the coordinates of a seventh power of a pair split further over the whole numbers, into
  cubic forms: `Re (c + d√−7)⁷ = c·(c³ − 7c²d − 49cd² − 49d³)(c³ + 7c²d − 49cd² + 49d³)`
  (`pair_seventh_re`, `pair_seventh_im`). Those cubic forms are norms from the
  three-component numbers. The template stopped at step 5 because it was holding the wrong
  half of the structure.

So the honest completion of the template at 7 is: split the cofactor into three conjugate
factors `A − c_j·B`; each is a unit times a seventh power; any three numbers `A − c_j B`
satisfy one linear relation (`three_factor_relation`), which is Fermat's equation again, now
for three-component numbers. That is a descent, and part 3 carries it out for every prime.

Not proved: that no rearrangement of the pair form closes at 7. What is shown is where the
missing two thirds are. Q4 stays open for that and for the two items below.

**2. Exponent 7 for conjugate numbers** (same file). The proof of entry 4 only ever used
`s = x + y + z`, `p = xy + yz + zx`, `q = xyz`. Restated in those (`powerSum7`,
`key_identity_sym`, `eq_zero_of_powerSum7`): if the seventh powers of the three roots of
`t³ − st² + pt − q` (whole `s, p, q`) add up to zero then `s = 0` and `p = 0` or `q = 0`.
Hence `sum_eq_zero_of_roots` (three numbers of any kind with whole symmetric functions) and
`conj_pair`: `(a + b√d)⁷ + (a − b√d)⁷ + c⁷ = 0` only if `c = −2a` and `a = 0`, or one of the
pair is zero, or `3a² + db² = 0` (the three numbers are `c, cω, cω²`). Classical in greater
generality (recalled, not checked against the papers: Gross and Rohrlich 1978 for points of
low degree on the Fermat curves of degree up to 11; Tzermias 1998 for degree 7). What is new
here is only that the whole-number proof of this project covers it unchanged. It is the
kind of statement the descent of part 3 lands on at 7 if one follows norms down to the whole
numbers; that connection is not worked out (kept in `QUEUE.md`, Q4).

**3. The descent on the real half** (`Fermat/Kummer/RealDescent.lean`, 430 lines, written
this round; standard axioms; no number fields in the file).

Setting (`RealSetting`): a domain `R` with unique factorisation, a prime `μ` with `μ^n ~ p`
(`p = 2n + 1`, `n ≥ 2`), numbers `c_1, …, c_n` with `c_j ~ μ` and `c_i − c_j ~ μ`, the
factorisation `x^p + y^p = (x + y)·Π((x + y)² − c_j·xy)`, residues modulo `μ` are whole
numbers, the lemma on units, and a size `N` that is multiplicative with
`N(x + y)^p ≤ N(2)^(p−1)·N(x^p + y^p)`. Then (`no_solution`) there are no coprime `x, y`,
unit `ε`, `m ≥ 1` and `z` prime to `μ` with `x^p + y^p = ε·(μ^m·z)^p`.

Step: `s = x + y`, `N_j = s² − c_j·xy`. Each `N_j` is divisible by `μ` exactly once and they
are pairwise coprime after that, so `s = μ^(mp−n)·e₀·σ^p` and `N_j = μ·e_j·ρ_j^p`. The relation
`c₂N₁ − c₁N₂ = (c₂ − c₁)s²` becomes `ρ₁^p + η·ρ₂^p = ε'·(μ^(2m−1)·σ²)^p`; modulo `p` the unit
`η` is a whole number, so it is a `p`-th power, and `(ρ₁, κρ₂, σ²)` is a new solution.
The exponent of `μ` goes **up** (`m ↦ 2m − 1`), unlike in entry 28; what goes down is the
size of `z`: `N(σ)² < N(z)`, from the one inequality above. The inequality holds because
all the conjugates are real: for real `a, b` and odd `p`, `|a + b|^p ≤ 2^(p−1)·|a^p + b^p|`.
For the full system it is false, and that is why entry 28 had to count powers of `λ`
instead.

Classical: this is Kummer's second case run in the real subfield, as in the textbooks
(recalled, not checked against the text: Washington, *Introduction to Cyclotomic Fields*,
chapter 9, where the hypothesis is that `p` does not divide the class number of the real
subfield, plus a condition on units; here the stronger hypothesis "unique factorisation" is
used and no ideal appears). It was derived here from the Q4 analysis, not looked up; the
shape of the measure (`N(z)` instead of the exponent) is what the derivation gave.

`caseII` of the same file: Case II for `p` follows (put the variable divisible by `p` on the
right; `p ~ μ^n`).

**4. The real numbers of Mathlib satisfy the list** (`Fermat/Kummer/RealCyclotomic.lean`,
548 lines; written by a separate worker from a brief, checked here: builds, standard axioms).
`R = 𝓞 K⁺`, the integers of `NumberField.maximalRealSubfield K`; `μ = (1 − ζ)(1 − 1/ζ)`,
`c_j = 2 − ζ^j − ζ^(−j)`, `N` = absolute norm. Points where the worker's proof differs from the
brief, all for the better: `μ` is prime by an elementary argument (a real number divisible
by `1 − ζ` is divisible by its square), not by counting a quotient; divisibility between real
numbers is the same in `𝓞 K` and `𝓞 K⁺` without a nonzero hypothesis; a unit of `𝓞 K` that
is a `p`-th power up to conjugation gives a real `p`-th root explicitly (`ζ^(i(n+1))·v`).
Result: `caseII_of_real`: for `p ≥ 5`, Case II holds if `𝓞 K⁺` is a principal ideal ring and
the lemma on units holds for `𝓞 K`. Nothing is asked of the ideals of `𝓞 K`.

**5. Unique factorisation of the real numbers, from certificates.**

- `Fermat/Kummer/RealClassNumber.lean` (305 lines; second worker, checked here):
  `pid_real_of_certificates`, the analogue of entry 32's theorem. Minkowski's bound for the
  real subfield is `n!/n^n·√|d|` with no factor `(4/π)`; `|d| ≤ p^(n−1)` from the tower
  formula for discriminants and `|d_K| = p^(p−2)` (a square times `|d|²` divides it). The real
  subfield is Galois because the cyclotomic field is abelian. A prime `q` of order `o`
  modulo `p` has residue degree `o` in the real numbers if `o` is odd and `o/2` if it is even
  (`realOrd`), from the tower of residue degrees; `other_primes_real` reduces "every other
  prime has factors of norm above the bound" to two tables (for `q ≡ 1` and `q ≡ −1`) and a
  check on the small primes.
- `Fermat/Kummer/RealPrincipalPrime.lean` (written here). Mathlib has no power basis for
  `𝓞 K⁺`, so the certificate goes through `𝓞 K = ℤ[ζ]`. A real number is given by its
  coordinates on `ζ^k + ζ^(p−k)` (`symPoly`; real by construction). The prime `𝔓 = (q, g(ζ))`
  of `𝓞 K` is known from a factor `g` of the cyclotomic polynomial modulo `q`
  (`span_pair_mem_primesOver`), and the real numbers in it form a prime of `𝓞 K⁺` above `q`.
  - Type 1, `q` of even order (`exists_isPrincipal_mem_primesOver_real`): `𝔓` is its own
    conjugate and the real `A(ζ)` generates `𝔓` itself, by the four identities of entry 32.
  - Type 2, `q ≡ 1` (`…_real_split`): `𝔓 = (q, ζ − r)` and its conjugate `(q, 1/ζ − r)` are
    different and **need not be principal; at 23 they are not** (47 is the classical
    example). But a real number in `𝔓` is in both, hence in the product, and the product is
    `(A)` as soon as `A` divides `q` and `(ζ − r)(ζ^(p−1) − r)`. Five identities.
  - Type 3, other odd orders (`Fermat/Kummer/RealPrincipalPrimeConj.lean`,
    `…_real_conj`): the same with the reversed polynomial of `g` for the conjugate prime.
    Needed at 31 for the primes 2 (order 5) and 5 (order 3).
- `experiments/path_t_principal.gp` finds the generators (PARI/GP, shortened by units),
  `tools/gen_pid_real.py` re-checks every identity exactly and writes the Lean files.
  `experiments/path_t_real.gp` tabulates the cost.

| Exponent | Minkowski, full system | primes (entry 32 method) | Minkowski, real half | primes needing a generator | largest coordinate |
|---|---|---|---|---|---|
| 13 | 306.4 | 5 | 9.40 | 0 | |
| 17 | 13,254.0 | 103 | 48.68 | 1 (the prime 2, norm 16) | 1 |
| 19 | 105,933.3 | 558 | 122.07 | 2 (37, 113) | 1 |
| 23 | 9,324,406 | 28,283 (ideals) | 900.48 | 12 | 2 |
| 29 | | | 25,130.6 | 208 (among them 2 itself, which stays prime: norm 2¹⁴) | 6 |
| 31 | | | 82,160.4 | 543 | 12 |

The class number of the real half is 1 for every prime up to 31 (computed by PARI/GP and
certified by it; for 23, 29, 31 now also a Lean theorem, `Real.pid` in each directory).

**6. The three exponents.** Each is: the unit certificate of entry 32
(`tools/gen_unit_cert.py`; 23 was already there, 29 and 31 check in about 20 s each),
`Real.pid`, and `caseII_of_real`; Case I was known. Generated:
`Fermat/TwentyThree/`, `Fermat/TwentyNine/`, `Fermat/ThirtyOne/` (`RealPrimes*.lean`,
`RealPID.lean`, `RealMain.lean`, `Units.lean`).

| Exponent | primes | checking time (4 cores) | sources | compiled |
|---|---|---|---|---|
| 23 | 12 | 20 s | 32 kB | 37 MB |
| 29 | 208 | 4.5 min | 0.8 MB | 1.2 GB |
| 31 | 543 | 13 min | 2.4 MB | 3.5 GB |

**7. 13, 17 and 19 a second time** (`Fermat/Thirteen/RealMain.lean` and the two neighbours,
`fermatLastTheorem'` in each; generated with `--suffix "'"`). By the real route 13 needs no
generator at all, 17 one (the prime 2), 19 two (37 and 113). All three check in 25 seconds
together, against 5 minutes and 1.4 GB for 19 alone in entry 32. The proofs of entry 32 are
kept: they prove more (the full systems have unique factorisation).

**Where this route stops: 37.** 37 is irregular; the matrix of entry 32 is singular there and
the lemma on units is false (entry 8 exhibits the failing unit). The descent of part 3 uses
that lemma once, to absorb `η`. The classical ways past it (Kummer's later criteria,
Vandiver's) are not started; `QUEUE.md`, Q20. The next regular prime, 41, is a different
kind of obstacle: Minkowski's bound for its real half is about 4.9·10⁷, and 146,377 primes
would need a generator (computed; at 37 itself 13,806).

**What it changes for the question.** About Fermat, one thing. The reconstruction said the
two-factor version "closes only for 3 and 5" and the full-splitting version "breaks at 37".
There is now a version in between: split the cofactor into `(p − 1)/2` real factors instead
of two or `p − 1`. Its descent closes wherever its two lemmas hold, it needs unique
factorisation in a system of half the size (true further: at 23, 29, 31 where the full
system fails), and it breaks at 37 on the units, like the full one. For 5 it *is* the
classical proof (two real factors, pairs `a + bφ`). So Dirichlet's and Legendre's proof of 5
is the first case of this descent, not an isolated coincidence, and the reason the template
"needed a new idea at 7" is that at 7 the real half has three components, which no form in
two variables can carry. None of it is within Fermat's toolkit from 7 on.
For the map of the project: first open exponent 37 with borrowed theorems; still 13 with
numbers built from whole numbers; still 11 with Fermat's tools.

**Q23, re-planned, nothing proved.** The real descent halves the task at 13: six components
(`ℤ[θ]`, `θ = ζ + 1/ζ`) instead of twelve, and Minkowski's bound 9.4 says no prime needs a
generator. From whole numbers one still needs unique factorisation, the unit lemma, and the
inequality of part 3.

- Negative, computed (`experiments/path_t_trace_euclid.gp`): division with remainder by the
  trace form fails on six components too. The form is `p·Σa² − 2(Σa)²` on the basis
  `ζ^k + ζ^(−k)`; the argument needs every point within squared distance `n` of the lattice;
  the point `((2i − 1)/2n)` is at 5/8 for 5 (limit 2), 59/36 for 7 (limit 3), 89/20 = 4.45
  for 11 (limit 5), and 455/72 = 6.32 for 13 (limit 6). So at 13 this argument fails, by one
  explicit point. (It does not show that no division with remainder exists.) At 11 the
  worst of 2,000 random points was 4.53: five components probably divide with remainder by
  the trace form, which would give a shorter second proof of 11. Not proved.
- Plan, in `QUEUE.md`: Hermite's inequality (1850, elementary, to be proved for all
  dimensions) plus the Dedekind–Hasse criterion gives a constant 24.4 at 13 on six
  components, and the only prime ideal of index below it is `(μ)`; twelve explicit
  combinations would show that. The earlier idea of doing this on twelve components
  (constant 5951, about 67 generators) is dropped.

**Not done.** No Lean for 13 from whole numbers. The descent of part 3 is not yet run on a
number system built from whole numbers (first test: three components at 7, where division
with remainder is easy; that would be the template of part 1 closed at 7). The audit of
entry 20 was not run on the new proofs; they use Mathlib's number fields and Minkowski's
bound by construction.

**Snags.**

- Two workers were used, one after the other, each the only process running Lean. Both
  briefs gave the mathematics and the target signatures; both files came back complete. One
  brief had a wrong hypothesis (table lengths that could include a prime above the bound);
  it was corrected by message while the worker ran.
- The notation `(…).toInteger` cannot be used in a `local notation`; the function form
  `IsPrimitiveRoot.toInteger (…)` can.
- `simp only […, aeval_C, …]` turned `C ↑q` into a cast before `aeval_C` could fire; `rw` in
  a fixed order does not.
- In the generated files `X ^ (23 - (0 + 1))` has to be evaluated by the simprocs
  `Nat.reduceAdd`, `Nat.reduceSub` before `ring` sees it; `ring` does not subtract natural
  numbers in exponents.
- `Ideal.inertiaDeg` is in transition in Mathlib (an older form is deprecated); the worker
  avoided the deprecated bound on residue degrees by the identity "number of primes × `e` ×
  `f` = degree" for the Galois extension `K / K⁺`.
- The compiled certificates are large again: 1.2 GB for 29 and 3.5 GB for 31, because each
  identity is proved by `ring` and its proof term stored (Q25). The polynomials at 31 have
  degree 30 and each prime takes about 5 seconds.
- At 29 the prime 2 stays prime in the real numbers (norm 2¹⁴ is below the bound). The
  certificate treats it like any other: `g` is the whole cyclotomic polynomial and the
  generator found is a unit multiple of 2.
- Mathlib had everything else: `maximalRealSubfield`, complex conjugation on a CM field, the
  discriminant in a tower, abelian extensions.

Queue: moved to `QUEUE.md` (the user asked for a document dedicated to what is still to be
tried). Q20 is restated: 23, 29, 31 done; open are 37 (units) and 41 (bound).

### 34. 2026-12-08: the inequality of sizes from sums of squares; exponent 7 on triples prepared (Q23, Q4; in progress)

A checkpoint, not a finished round. Full `lake build` passes (18,804 jobs).

**Proved** (`Fermat/Kummer/Conjugations.lean`, written by a worker from a brief, built here;
standard axioms; no real numbers in the file). The real descent of entry 33 needs
`N(x + y)^p ≤ N(2)^(p−1)·N(x^p + y^p)`, and entry 33 got it from the real embeddings of a
number field. It now has an elementary proof valid in any commutative ring with
"conjugations" (ring homomorphisms `σ_i`, a whole-number norm that is the product of the
conjugates, and a trace form that is nonnegative on squares): `natAbs_N_add_pow_le`.
The argument: `2^(p−1)(x^p + y^p) = (x + y)·((x + y)^(p−1) + r)` with `r` a sum of squares
(`exists_isSumSq_two_pow_mul`, by induction, no binomial sums, no cancelling of 2); for sums
of squares `a, b` the difference `N(a + b) − N(a)` is a whole number that is a sum of squares
in the ring (`exists_isSumSq_prod_add`); and a whole number that is a sum of squares in the
ring is nonnegative because its trace is (`intCast_nonneg_of_isSumSq`). This settles item 4
of Q23 for every exponent at once, as far as the abstract statement goes; each number system
still has to supply its conjugations and its trace form. The statement is classical.

**Computed, not yet in Lean** (`experiments/path_u_three.py`, exact arithmetic): for the
three-component numbers at 7 (triples on `ζ^k + ζ^(−k)`, conjugation = cyclic shift),

- division with remainder works on 64 cells of side 1/4 (trace form at most 45/16 < 3 at
  every corner; with side 1/2 or 1/3 it fails);
- `T(u)T(y) + Σ_j [T(u s_j) − T(u)]·T(s_j y) = 21·T(uy)` for the three shifts `s_j` of
  `(0, 1, 1)` (checked on 2,000 random pairs), so a unit that the `s_j` cannot make smaller
  has `T(u)·T(1/u) ≤ 63`, and the 14 triples with `T ≤ 7` are `±1, ±t_i, ±(t_i + t_j)`, all
  known units;
- `t₁^r t₂^s` is a whole number modulo 7 only for `r = s = 0`; `t_i⁷ ≡ 2` modulo 7.

Next: the Lean files for these (`QUEUE.md`, Q4, first item).

### 35. 2026-12-08: exponent 7 by the descent on triples of whole numbers; the pair quantities admit no relation at 7 (Q4, done in a stated sense)

**Result.** Two theorems, both with standard axioms; full `lake build` passes (18,814 jobs).

- `Fermat.Seven.Triple.caseII_seven_triples` and `fermatLastTheoremSeven_triples`
  (`Fermat/Seven/Triple/`): Case II and Fermat's Last Theorem for 7 by the real descent of
  entry 33, run on triples of whole numbers with an explicit rule of multiplication. This is
  the template of `RECONSTRUCTION.md` closed at 7, with triples where the template had pairs.
  The audit finds nothing foreign under `caseII_seven_triples`: no real numbers, no number
  fields, no polynomials (11,096 constants; reported: ideals and modules 427, as bookkeeping
  in the general descent; `ZMod` 9; cardinals/Zorn 78). The full theorem adds what Case I
  brings (rationals in the bridge lemma, as before).
- `Fermat.Seven.no_relation` (`Fermat/Seven/NoRelation.lean`): the three quantities that the
  two-factor template turns into seventh powers satisfy no relation of Fermat's shape.

Together these answer Q4 as it was posed ("close it, or prove exactly why it cannot
close"), in the sense stated below. Neither is with Fermat's tools in the first part; the
second part is elementary.

**1. The three-component numbers** (`Basic.lean`, 467 lines; a worker from a brief; built and
audited here). A number is `(a, b, c) = a·t₁ + b·t₂ + c·t₃`, `t_k = ζ^k + ζ^(−k)` for a 7th
root of unity that is never mentioned: only the table `t₁² = (−2, −1, −2)`, `t₁t₂ = (1, 0, 1)`
and so on. One is `(−1, −1, −1)`. The conjugation is the cyclic shift `(a, b, c) ↦ (c, a, b)`.
`T` = sum of the squares of the three conjugates `= a² + b² + c² + 2((a−b)² + (b−c)² + (c−a)²)`;
`Nm` = product of the conjugates, an explicit cubic form.

- No zero divisors, without irrationality: if `Nm x` is even then `a, b, c` are all even
  (eight cases), and descent.
- The inequality of the means `27·Nm² ≤ T³` is one identity:
  `2(T(x)³ − 27 Nm(x)²) = T(x)·T(x² − x'²) + 6·T(x·(x'² − x''²))`, primes for conjugates.

**2. Division with remainder** (`Euclid.lean`, 292 lines; same worker). To divide `g` by a
whole number `m`: reduce the components modulo `m`, look up which of 64 cells of side 1/4 the
remainders fall in, and subtract the lattice point listed for that cell. At the eight corners
of each cell the form `T` is at most `45/16 < 3` (512 values, checked by `decide`), and `T` is
convex, so the bound holds in the cell. With the inequality of the means the norm of the
remainder is below `m³`. Cells of side 1/2 or 1/3 do not work (`experiments/path_u_three.py`).
Classical: this ring is known to have division with remainder (recalled, no source checked).

**3. All units, and the lemma on units** (`Units.lean`, 376 lines; second worker).

- `T(u)T(y) + Σ_j [T(u·s_j) − T(u)]·T(s_j·y) = 21·T(uy)` for the three shifts `s_j` of
  `(0, 1, 1)` (`reduction_identity`, by expansion). If none of the `s_j` makes a unit `u`
  smaller, put `y = 1/u`: `T(u)·T(1/u) ≤ 63`, so `u` or `1/u` has `T ≤ 7`, and the 14 triples
  with `T ≤ 7` are `±1, ±t_k, ±s_j`. Hence every unit is `±t₁^a t₂^b` (`unit_eq`). The
  multiplier 21 was found by computation; the method is that of entry 30, where the
  five-component analogue needed 64000 and twenty reducing units.
- A unit congruent to a whole number modulo 7 is a seventh power (`kummer`): seventh powers
  are whole numbers modulo 7 (`t_k⁷ ≡ 2`), and among the 49 products `t₁^r t₂^s`,
  `0 ≤ r, s < 7`, only `r = s = 0` is a whole number modulo 7 (`pow_table`).

**4. The descent** (`Main.lean`, 198 lines). `μ = 2 − t₁ = (−3, −2, −2)` has norm 7 and
`μ³ = 7·(−5, −2, −3)`; `c_j = 2 − t_j`; the three factors of the cofactor are
`(x + y)² − c_j·xy`. The inequality between sizes comes from entry 34 (`conj3`: the shift
and the trace form are all it asks for). Everything else in `RealSetting` is an explicit
computation with named units.

What the proof of 7 is, then, in the terms of the template: write
`x⁷ + y⁷ = (x + y)·N₁N₂N₃` with `N_j = (x + y)² − c_j·xy` in triples; each `N_j` is `μ` times
a unit times a seventh power; `c₂N₁ − c₁N₂ = (c₂ − c₁)(x + y)²` is Fermat's equation again
with `(x + y)²` in the place of `z`; the unit in it is a seventh power by part 3; the norm of
the third term has gone down.

**5. No relation among the pair quantities** (`NoRelation.lean`, written here).

The two-factor template gives three seventh powers: `x + y` and the conjugate cubic
factors `P`, `P̄` over the pairs `a + b√−7` (`4(x⁷ + y⁷) = (x + y)·2P·2P̄`, `four_mul_eq`).
Every product of powers of these is again a seventh power, and nothing else is. A descent of
Fermat's shape is a linear relation `c₁M₁ + c₂M₂ + c₃M₃ = 0` between three such products of
equal degree. At 3 and at 5 one exists, and it is the descent (three forms in a
two-dimensional space). `no_relation`: at 7 none exists, for any exponents and any nonzero
constants, over any field of characteristic zero with a square root of −7.

Proof, elementary. The three quantities have no common factors, so after cancelling, each
occurs in at most one term; with equal degrees and three different terms, exactly one term
contains `x + y`. At `(x, y) = (0, 1)` and `(1, 1)` the two cubic factors take the same value
(there `Z = 0`), while `x + y` is 1 and 2. Subtracting the two evaluations leaves
`c·2^m·(2^i − 1) = 0` for the term with `x + y`. A first plan used the abc theorem for
polynomials (it is in Mathlib); the evaluation made it unnecessary.

For other primes (`experiments/path_v_trinomial.gp`):

- **[paper]** the same proof works whenever `P = P̄` at `(1, 0)` and at `(1, 1)`. At `(1, 0)`
  both are 1. At `(1, 1)`: for `p ≡ 3 (mod 4)`, `p ≥ 7`, conjugation swaps them and the sum
  of the quadratic residues is divisible by `p`, so they are equal with product 1, i.e. `±1`;
  for `p ≡ 1 (mod 8)`, 2 is a residue and both are 1. So no relation for those primes.
- **[computed]** values agree with that for every prime up to 43. For `p ≡ 5 (mod 8)` the
  values at `(1, 1)` differ (a unit and its conjugate); a relation exists at 5, and for 13,
  29, 37 the rank of `[(x + y)^n, P, P̄]` is 3, so none of the lowest degree; higher degrees
  are excluded there by the abc theorem (not formalised).
- So a relation exists exactly for 3 and 5 among the primes up to 43.
- **[paper]** bringing in `z` adds nothing: `z⁷` is a product of the three, and a relation
  whose terms carry different powers of `z` modulo 7 splits under `z ↦ ζz` into two-term
  relations.

**What this says about Fermat.** The scorecard of `RECONSTRUCTION.md` said: steps 1–4 hold for
every exponent, step 5 works at 3 and 5 and then no way to close was found, "an absence of a
method, not a proof that none exists". For the step as the template states it there is now
a proof at 7: the quantities it produces are not linearly related in any degree. And the
same analysis says what is missing: the relation exists among three *real* factors, and those
need three components. So the method he could have had (forms in two variables) stops
between 5 and 7 for a structural reason, and the continuation is not a longer computation of
the same kind but a different kind of number.

**What is not excluded.**

- A descent that is not a three-term relation between seventh powers. The proof of entry 4 is
  one (through the symmetry among `x, y, z` and a quartic), and it does not extend past 7.
- Relations that use the other two factorisations at once (`y⁷ − z⁷`, `z⁷ − x⁷` and their pair
  factors), which hold only on solutions, not identically. The classical relation of that
  kind, `a⁷ − b⁷ − c⁷ = 2(x + y − z)` in Case I, is not of Fermat's shape. Whether any is, is
  a question about the Fermat curve itself. New item Q26.

**Q4 is closed** in this sense and moves to the closed list. Its leftover candidates go to
Q26 (relations on the curve) and Q23.

**Snags.**

- `omega` timed out on a counting step when the context held many disjunctions; moved into
  two small lemmas with only the needed hypotheses (`comb_zero`, `comb_one`), it is instant.
- There is no Mathlib lemma "anything is coprime to a unit" under an obvious name; three
  lines.
- The workers again needed nothing corrected in the mathematics of the briefs. Lean-level
  only: `ac_rfl` in a unit group timed out; `set` let `rw` see through an abbreviation;
  `push_neg` is deprecated.

**What it changes.** Exponent 7 now has two proofs from whole numbers: by symmetric
functions (entry 4; 7,919 constants in the audit) and by the descent on triples (11,096).
The second is the one that generalises: the same four inputs (arithmetic, division or
another route to unique factorisation, units, the trace form) are what Q23 needs at 13 on
six components, where the first of them is known to fail in this form.

### 36. 2026-12-08: exponent 13 on six components: every input now has a computed certificate (Q23; nothing in Lean yet)

A checkpoint of computations. No theorem in this entry.

After entry 35 the plan for 13 from whole numbers is the plan that worked at 7, on
sextuples: the numbers built on `t_k = ζ^k + ζ^(−k)`, `k = 1..6`, with the conjugation
`ζ ↦ ζ²` as a six-cycle on the components and `T = 13·Σa² − 2(Σa)²`. Four inputs; where each
stands:

**1. Division with remainder: units rescue it** (`experiments/path_w_six.py`,
`path_w_cells.c`). Entry 33 found a point at trace distance 455/72 > 6 from the lattice, so
"subtract the nearest lattice point" fails. But the norm does not change under
multiplication by a unit, and `T` does. Multiplied by the unit `t₃` the same point is at
distance 71/144. In general a point `t` is settled by a unit `u` and a lattice point `q` with
`T(u·t − q) < 6`.

- Over random points and a hill climb the worst case of `min_u dist(u·t)` is about 3.15,
  against the limit 6 (floating point; 61 units).
- A complete certificate: cut the cube of remainders into cells, halving where needed; a
  cell is settled by one `u` and one `q` that give `T < 6` at its 64 corners (`T` is convex).
  With the identity alone 4.1 million cells of side 1/16 remain unsettled. With the 61 units
  that are words of length at most 2 in the five classical units: **all settled**, 412,462
  cells. With 231 units: 252,694 cells, nearly the uniform grid of side 1/8 (262,144).
  Grids of side 1/3, 1/5, 1/6, 1/7 as a start are no better.
- The conjugation and `t ↦ −t` act on the cells; a certificate for one cell in each orbit
  would be about 25,000 cells. Each costs 64 evaluations of a form in six variables.

Classical: that this field has division with remainder for the norm is, I believe, known
(recalled, not checked). The device of weighting by units is classical in spirit (Lenstra,
McKenna on cyclotomic fields; recalled). What is computed here is a certificate small enough
to be checked.

**2. The inequality of the means for six conjugates**, on paper: from the cases 2 and 3
(`(S₁ + S₂)⁶ − 6⁶·Π = [(S₁+S₂)⁶ − 2⁶S₁³S₂³] + 2⁶[S₁³(S₂³ − 27Π_B) + 27Π_B(S₁³ − 27Π_A)]`), every
bracket a product of sums of squares; then `Conjugations.intCast_nonneg_of_isSumSq`.

**3. All units** (`experiments/path_w_units.py`, `path_w_units_lp.py`). The method of entry 30.

- Failure first: with reducing units and multipliers taken among words of length at most 3
  (multipliers with `T ≤ 400`), the linear programme is infeasible. No single pair works
  either (at 7 one pair did).
- With multipliers from a box of exponents (`|e| ≤ 2`, `T ≤ 3000`): feasible, bound
  `T(u)·T(1/u) ≤ 1276.9`, so `T ≤ 35` for `u` or `1/u`; five reducing units and one
  multiplier with `T = 2689`. A larger pool gives 1225.9, the same 35. Floating point: the
  integer identity has still to be written down and checked exactly.
- There are 342 nonzero sextuples with `T ≤ 35`.

**4. The unit lemma**, design only: the even moments `Σ a_k·2k^j (mod 13)` of a sextuple obey
the rule of Leibniz, so the cumulants of entry 32 (`CumulantsAll.lean`, whole numbers only)
apply on components; one 5 × 5 matrix modulo 13.

**5. The inequality of sizes**: done for every exponent (entry 34).

What this changes: Q23 no longer has an open mathematical question in it that I can see; it
has about as much Lean in front of it as exponent 11 took, with division the heaviest part.
If it goes through, the first open exponent with numbers built from whole numbers moves
from 13 to 17.

### 37. 2026-12-08: the six-component numbers at 13 divide with remainder (Q23, first half)

**Result.** `Fermat.Thirteen.Six.div_rem`, and with it `EuclideanDomain R6` and
`IsPrincipalIdealRing R6` (`Fermat/Thirteen/Six/Euclid.lean`): the numbers with six
whole-number components built on `ζ^k + ζ^(−k)`, `ζ` a 13th root of unity, have division
with remainder for the norm, hence unique factorisation. Standard axioms; full `lake build`
passes. No real numbers, no number fields, no polynomials in these files. The statement is,
I believe, classical (recalled, not checked against a source); the proof is by a certificate
found by computation and checked by the kernel.

This is the input of Q23 that was not available by the method of 7 and 11: "subtract the
nearest lattice point in the trace form" fails at 13 (entry 33: a point at distance
455/72 > 6).

**1. The number system** (`Core.lean`, `Basic.lean`, 756 lines; a worker from a brief; built
here). Sextuples with the product `t_i·t_j = t_(i+j) + t_(i−j)`, basis ordered
`t₁, t₂, t₄, t₅, t₃, t₆` so that the conjugation `ζ ↦ ζ²` is the cyclic shift. The table is
checked inside Lean against the rule (`tk_mul`, 169 products).

- The norm is defined without writing out a sextic form: the product of the six conjugates
  is fixed by the shift, so its six components are equal (`prodConj_eq_Nm`).
- No zero divisors by parity, as at 7: 2 stays prime (63 residues checked), and descent.
- The inequality of the means `6⁶·Nm² ≤ T⁶` from sums of squares (`Fermat/Kummer/AmGm.lean`:
  the cases 2 and 3 give 6; then "a whole number that is a sum of squares in the ring is
  nonnegative", entry 34).
- A trap, recorded in the file: Lean must never be asked to see by unfolding that two
  differently written products of six such numbers are equal; it does not finish.

**2. The certificate** (`experiments/path_w_cells.c`, `tools/gen_six_division.py`,
`CellCheck.lean`, `CellUnits.lean`, `Cells1.lean … Cells16.lean`, `CellsAll.lean`).

- A point `t` of the cube of remainders is settled by a unit `u` and a whole point `q` with
  `T(u·t − q) < 6`: the norm of `u·t − q` is then below 1, and `u` has norm ±1.
- Cells of side 1/8. A cell with centre `c` is accepted by one inequality:
  `T(W) + 2·Σ_k |B(W, u·e_k)| + K_u < 6·16²`, `W = 16·(u·c − q)`, `B` the bilinear form of `T`,
  `K_u` the largest value of `T` on `±u·e_0 ± … ± u·e_5`. A cell that fails is cut into its 64
  halves, and each half is accepted in the same way (side 1/16).
- 64 units are used (words of length at most 3 in the five classical units).
- Symmetry: the conjugation and `t ↦ −t` carry every cell to one with largest index first
  and sum of indices at most 24. That leaves 40,935 cells accepted directly, 467 cut in
  halves, 70,823 inequalities in all (without the symmetry: 259,482 + 2,662 cut,
  429,850 inequalities).
- With the 64 corner values instead of the one inequality fewer cells need cutting (300
  instead of 2,662) but each costs 64 evaluations.

**3. Soundness** (`Euclid.lean`, 734 lines; second worker; compiled on the first check).
Convexity of `T` along a segment (`T_convex`) carried through six coordinates
(`T_lin_box`); the expansion `T(mW + Σρ_k u·e_k)` with `|ρ_k| ≤ m`; reading the nested table
(`chk_spec`, one lemma for the four levels); the normal position (`small_of_normal`), the
rotation and the flip; then division as at 7.

**Cost.** The kernel evaluates integer arithmetic at about 30 µs per operation here, 9 ms per
cell. All certificate files: about 3 minutes on four cores.

**Snags.**

- Memory. A first build of the certificate files died: each process held 4 to 8 GB, because
  the files imported all of Mathlib through `Basic.lean`, and because one block of several
  thousand cells was one kernel computation. Now the type and its product live in
  `Core.lean`, which imports nothing, the checker imports only that, each block is cut into
  pieces of a few hundred cells with one theorem each (joined by `simp only` with those
  theorems, no second evaluation), and `Elab.async` is off in those files. 1.3 GB per file.
- A bug in the first dump packed the unit number into 7 bits before renumbering; the Lean
  check rejected 14 of the first 4,096 cells, which is how it was found.
- `/usr/bin/time` is not installed here; peak memory was read from `ps` in a loop.

**Not done yet for 13:** all units (the exact certificate is computed:
`experiments/path_w_units_cert.py`, bound 35, 234 small units), the unit lemma (planned by a
truncated logarithm, `experiments/path_w_log.py`: the matrix is invertible modulo 13), and
the assembly.

### 38. 2026-12-08: exponent 13 from numbers built from whole numbers (Q23, done)

**Result.** `Fermat.Thirteen.Six.caseII_thirteen_six` and `fermatLastTheoremThirteen_six`
(`Fermat/Thirteen/Six/Main.lean`), and with them `fermatLastTheoremFor_le_sixteen` and
`fermatLastTheorem_of_gap_17_1000000` (`Fermat/Thirteen/Six/Frontier.lean`): with proofs
built from whole numbers, every exponent from 3 to 16 is done and the gap starts at 17.
Standard axioms; full `lake build` passes (18,868 jobs).

The audit finds **nothing foreign** under `caseII_thirteen_six` (12,818 constants): no real
numbers, no analysis, no number fields, no polynomials. Reported: ideals and modules 427 (the
bookkeeping of the general descent), `ZMod` 14, cardinals/Zorn 78. Under the full theorem
for exponents 3 to 16 the reported items are those of the earlier whole-number proofs.

**Not Fermat's tools.** The numbers are sextuples of integers with a multiplication table;
the proof is Kummer's for the regular prime 13, run in the real subfield (entry 33), with
every borrowed theorem replaced by a computation on sextuples. Classical in substance
throughout.

The four inputs of the descent (`RealSetting 13 6`), as they ended up:

**1. Unique factorisation**: division with remainder, entry 37.

**2. All units** (`Units.lean`, 831 lines; a worker from a brief; built and audited here).
Every unit is `±η₂^a η₃^b η₄^c η₅^d η₆^e`, `η_a = (ζ^a − ζ^(−a))/(ζ − ζ^(−1))` (`unit_eq`).

- The reduction identity (`reduction_identity`), with the exact weights of
  `experiments/path_w_units_cert.py`:
  `383958·T(u)T(y) + Σ_i k_i Σ_j [T(u·s_ij) − T(u)]·T(v_j·y) + Σ_d A_d·T(u·y^(d)) = 81859076·T(uy)`,
  `k = (326, 367, 27, 36, 367)`, thirty reducing units `s_ij` (five units and their
  conjugates) and the six conjugates `v_j` of one multiplier with `T = 2689`. So a unit that
  the thirty cannot make smaller has `T(u)·T(1/u) ≤ 1279 < 36²`.
- Proved not by expanding in twelve variables (that works but takes five minutes and
  6.6 GB) but from the trace identity once, for arbitrary `s` and `v` (`red_generic`), and
  three numerical checks per reducing unit.
- `T(x) ≤ 35` forces `|x_i| ≤ 2` (`13·x_i² ≤ 3·T(x)`); in that box of 15,625 sextuples 342
  have `T ≤ 35`: 234 units, each `±` a word of length at most 6 in the `η` (a table,
  checked by multiplying out), and 108 with norm 13, 25, 27, 53, 64 or 79 in absolute value.
- At 7 one reducing unit and multiplier 21 were enough; at 11 (entry 30) twenty reducing
  units and 64000.

**3. The lemma on units** (`Kummer.lean`, 380 lines; same worker): a unit congruent to a
whole number modulo 13 is a 13th power (`kummer`). By a truncated logarithm instead of the
cumulants of entry 32 or a table of `13⁵` products:

- `Λ(x) = 60x − 30x² + 20x³ − 15x⁴ + 12x⁵` (60 times the series of `log(1 + x)` up to degree
  5). `Λ(x + y + xy) − Λ(x) − Λ(y)` has 15 terms, all of total degree at least 6 (`Λ_add`).
  For `x, y` divisible by `μ = 2 − t₁` each term is divisible by `μ⁶ = 13·unit`. So
  `w ↦ Λ(w − 1)` turns products of numbers `≡ 1 (mod μ)` into sums modulo 13.
- The values at `η_a^12`, `a = 2..6`, are five sextuples modulo 13 whose first five columns
  form an invertible matrix modulo 13 (inverse given, `rem_eq_zero`). That is "13 is a
  regular prime" in the form this proof needs.
- For a unit `u ≡ k`: `u^12 ≡ 1 (mod 13)`, so its logarithm vanishes modulo 13; writing
  `u = ±z^13·Π η_a^(r_a)` with `0 ≤ r_a < 13`, the logarithm is `Σ r_a V_a`; hence all
  `r_a = 0`.
- Classical argument (the 13-adic logarithm), cut at degree 5 so that only whole numbers
  appear. It should work for any regular prime with the series cut at `(p − 3)/2`.

**4. The inequality of sizes**: entry 34, from the six conjugations and the trace form.

**5. The assembly** (`Main.lean`, written here). `μ = 2 − t₁` of norm 13, `c_j = 2 − t_j`,
the units `c_j/μ` and `(c_i − c_j)/μ` in two tables checked by the kernel, and
`x¹³ + y¹³ = (x + y)(A⁶ − 13A⁵B + 65A⁴B² − 156A³B³ + 182A²B⁴ − 91AB⁵ + 13B⁶)`, `A = (x + y)²`,
`B = xy`, from the six symmetric functions of the `c_j` (`factor_generic`).

**Size.** Hand-written or worker-written Lean for 13: 3,172 lines in eight files, plus the
generated certificate (1.1 MB of source in 18 files); 129 MB compiled in all. About 3 minutes for
the certificate and 2 minutes for the rest on four cores.

**What it changes.**

- The first open exponent with numbers built from whole numbers moves from 13 to **17**.
  With borrowed theorems it is 37; with Fermat's tools 11.
- Entry 30 ended with "division with remainder by this method does not reach 13". It does,
  once units are allowed to weight the trace form. Whether the same device reaches 17
  (eight components) is the next question: there the prime 2 has norm 16, so the limit
  on the norm is no longer "below 1 means zero" alone; and at 23 the real numbers still have
  unique factorisation, but whether they divide with remainder is not known to me.
- Three tools came out of it that do not depend on 13: the inequality of sizes from sums of
  squares (any exponent), the unit lemma by a truncated logarithm (any regular prime, by
  the look of it), and division by unit-weighted cells with a kernel-checked certificate.

**Snags.**

- The audit caught real numbers under the first version: `NoZeroDivisors ℤ` had been found
  through the norm on `ℤ` again (entry 20), in one line of `div_rem_sq`. The files on
  sextuples now remove that instance at the top. Without the audit this would have gone
  unnoticed: the statement and the proof text mention nothing real.
- Unification traps with products of sextuples, several kinds (listed in the files): Lean
  unfolds the multiplication rule when two products are written differently, and does not
  come back. `exact` of a general lemma at sextuple arguments fell into it in `factor`; the
  way out was `linear_combination` with the general lemma as a hypothesis.
- `omega` uses every hypothesis in the context; leftover equations made a trivial goal time
  out.
- Kernel memory is released only when a declaration ends; about 0.5 MB per multiplication
  of sextuples.

### 39. 2026-12-09: a public log (`docs/`)

No mathematics. At the owner's request the project now has a small site for GitHub Pages
under `docs/` (plain Jekyll, built by GitHub from the branch, no workflow file): an index
with the three frontiers, a page on how to read the notes, and one entry per run of work.
The first entry covers entries 33 to 38. The rules for writing an entry are in `CLAUDE.md`.
Checked by building it locally with Jekyll 3.10 and looking at the pages in a browser.
Switching Pages on is a repository setting that this session cannot change.

### 40. 2026-12-10: exponent 17 from numbers built from whole numbers; unique factorisation from Hermite's inequality (Q27, done)

**Result.** `Fermat.Seventeen.Eight.caseII_seventeen_eight` and
`fermatLastTheoremSeventeen_eight` (`Fermat/Seventeen/Eight/Main.lean`), and with them
`fermatLastTheoremFor_le_eighteen` and `fermatLastTheorem_of_gap_19_1000000`
(`Fermat/Seventeen/Eight/Frontier.lean`): with proofs built from whole numbers, every
exponent from 3 to 18 is done and the gap starts at 19. Standard axioms; the default
`lake build` passes (18,756 jobs).

The audit finds **nothing foreign** under `caseII_seventeen_eight` and under
`fermatLastTheoremFor_le_eighteen` (28,981 constants). Reported under the first: ideals and
modules 2,542, cardinals 887, group theory (indices of subgroups) 385, `ZMod` 144, the
structure `Field` 117, rationals 21 (only as fields of that structure), roots of unity 18,
finite fields 4 (`FiniteField.card`, `pow_card`, `cast_card_eq_zero`: the residue field of a
maximal ideal). More bookkeeping than under 13 (ideals and modules 427 there): the proof
of unique factorisation now talks about ideals and their indices.

**Not Fermat's tools**, as before: eight integers with a multiplication table, Kummer's proof
for the regular prime 17 in the real subfield. Classical in substance throughout.

**What was planned and what was done instead.** The queue had "does the unit-weighted trace
form still divide with remainder at 17?", with a certificate of about 1.4 million cells in
dimension 8 (3.5 hours of kernel time, estimated). That was not tried. The same queue item
ended with "what is missing is a whole-number substitute for Minkowski's bound (Hermite's
inequality gives 277: eight primes)". That is the route taken, and it turned out short.

**1. Hermite's inequality** (`Fermat/Lattice/Hermite.lean`, 359 lines; a helper from a
written brief; built and audited here). For a symmetric integer matrix `A` of size `n`
whose form is positive on nonzero integer vectors there is `v ≠ 0` with

    (vᵀAv)^n · 3^(n(n−1)/2) ≤ 4^(n(n−1)/2) · det A        (`Fermat.Lattice.hermite`).

Classical (Hermite, 1850; the date recalled). The proof is a descent on whole numbers: take a vector of least
value `a`, complete the square (`a·Q(c, w) = (ac + r·w)² + Q'(w)` with `Q'` a form in one
variable fewer and `a·det Q' = a^(n−1)·det Q`), apply the statement to `Q'`, lift its short
vector with `|ac + r·w| ≤ a/2`, and use that the lift is not shorter than `a`:
`3a² ≤ 4Q'(w)`. The one delicate point, completing the shortest vector to a basis, is
avoided by taking the least value over the first columns of matrices of determinant 1 (the
orbit of `e₀`): such a vector comes with its basis. No real numbers, no volumes. The audit
reports matrices, determinants and index bookkeeping, nothing foreign.

**2. From short vectors to "every ideal is principal"** (`Fermat/Lattice/Principal.lean`,
442 lines; same helper). For a domain `R` with a basis of `n` elements over ℤ, a positive
symmetric form `B` with Gram determinant `D`, and a function `Nm` with
`|Nm x| = |det(multiplication by x)|` and `Nm(x)²·n^n ≤ B(x, x)^n`:

- every nonzero ideal `I` contains `a ≠ 0` with `B(a, a)^n ≤ (4/3)^(n(n−1)/2)·D·[R : I]²`
  (`exists_short_mem`: Hermite on the Gram matrix of a basis of `I`);
- if the maximal ideals with at most `M` residues are principal, an ideal `I` that contains
  `γ ≠ 0` with `[R : (γ)] ≤ M·[R : I]` is principal (`isPrincipal_of_small`). No theory of
  ideals is used (no inverses, no unique factorisation of ideals, no Dedekind domains):
  induction on `[R : (γ)]`; if `I ≠ (γ)`, choose `δ ∈ I` outside `(γ)` for which
  `C = {r : rδ ∈ (γ)}` has the fewest residues; `C` is then prime, hence maximal, with at
  most `[I : (γ)] ≤ M` residues, so `C = (π)`; then `γ = πγ'`, `δ = rγ'`, `1 = xπ + yr`, so
  `γ' ∈ I` and `[R : (γ')]` is smaller;
- together (`isPrincipalIdealRing_of_short'`): `R` is a principal ideal ring as soon as the
  maximal ideals with at most `M` residues are principal, for any `M` with
  `k²·n^n ≤ (4/3)^(n(n−1)/2)·D ⟹ k ≤ M`.

The usual finiteness argument for the class number, with Hermite's constant in place of
Minkowski's. Classical; what was worked out here is the form that stays inside whole
numbers. The audit reports ideals, modules, indices, cardinals; nothing foreign.

**3. The eight-component numbers** (`Core.lean` generated by `tools/gen_real_core.py`;
`Basic.lean`, 949 lines, a second helper, modelled on the six-component file). Basis
`t₁, t₃, t₈, t₇, t₄, t₅, t₂, t₆` (each index three times the previous one), conjugation = shift,
`T(x) = 17Σx² − 2(Σx)²`, norm = product of the eight conjugates. Two things are new:

- *No zero divisors.* At 7 and 13 this came from "an even norm forces even components"; at
  17 the prime 2 does not stay prime (its factors have norm 16). Replaced by a descent along
  the prime above 17: with `s(x) = Σx_i` one has `s(xy) = 2s(x)s(y) − 17Σx_iy_i`, so
  `Nm x = 0` forces `17 ∣ s(x)`, i.e. `μ ∣ x` (`μ = 2 − t₁`); eight times gives `17 ∣ x`, and
  `T` drops. This works for every `p` in the same way.
- *The inequality of the means for eight*: `(Σa)⁸ − 8⁸Πa` is a sum of squares when the `a_i`
  are (`Fermat/Kummer/AmGmEight.lean`, by halving three times; no factor 2 needed).

**4. Unique factorisation at 17** (`Principal.lean`, 610 lines; a third helper). The Gram
determinant of the trace form is `17⁷`, so the bound is `M = 277` (`278²·8⁸·3²⁸ > 4²⁸·17⁷`).
Minkowski's bound here is about 48.7 (computed outside Lean, not used), under which only the
prime 2 matters; Hermite's worse constant costs seven more primes. The maximal ideals with
at most 277 residues:

- `2·t_a^m = Σ_j C(m, j)·t_((m−2j)a)` (`two_mul_tk_pow`; the binomial theorem for
  `(ζ^a + ζ^(−a))^m` without `ζ`), so modulo a prime `q`: `t_a^q ≡ t_(qa)`. In a residue field
  with `k` elements every element is its own `k`-th power, hence `t₁ − t_k ∈ P`.
- `t₁ − t_c` divides 17 unless `c ≡ ±1 (mod 17)` (a table of fifteen cofactors). So either
  17 is in `P`, or `k ≡ ±1 (mod 17)`.
- The prime powers `k ≤ 277` with `k ≡ ±1 (mod 17)` are 16, 67, 101, 103, 137, 169, 239, 256,
  271. For each there is a number of norm `±k` (for 256: of norm 16), found in the box of
  components `−1..1` (`experiments/path_x_primes.py`): eight numbers, for the primes 2, 13,
  67, 101, 103, 137, 239, 271.
- `k ∈ P`, so the norm of that number is in `P`; the norm is the product of the eight
  conjugates and `P` is prime, so a conjugate is in `P`; its multiples have `k` residues
  (the index of `(x)` is `|Nm x|`: the determinant of the multiplication by `x`, raised to
  the eighth power, is `Nm(x)⁸`, because the eight conjugates have conjugate
  multiplications); an ideal inside another with as many residues is equal to it.

Eight norms and one table of cofactors, checked by the kernel in a few seconds. No division
with remainder, no cells.

**5. All units** (`Units.lean`, 1,381 lines; a fourth helper; the kernel part is generated
by `tools/gen_eight_units.py` from `experiments/path_x_units_cert.py`). Every unit is
`±η₂^(a₂)⋯η₈^(a₈)` (`unit_eq`). Same method as at 13, larger:

- reduction identity with seven reducing units (and their conjugates: 56) and one
  multiplier `v = (24, 197, 704, 657, 322, 452, 93, 569)`, `T(v) = 9,103,168`; weights
  `(429, 2973, 91, 203, 11530, 969, 5049)`, `c₀ = 45493237651`, `M = 106581102786840`. A unit
  that the 56 cannot make smaller has `T(u)·T(1/u) ≤ 18742 < 137²`. Found by linear
  programme (`experiments/path_x_units_lp.py`): infeasible with reducing units of `T ≤ 200`;
  feasible from `T ≤ 1000`, with the optimum 18,731 not improving on larger pools.
- the numbers with `T ≤ 136`: 70,066 nonzero ones, 5,906 units (computed). A box
  (`|x_i| ≤ 4`) would have 43 million points. Instead: up to sign and conjugation the first
  component is the largest (9,078 numbers, 923 units), and the kernel runs a search over
  the remaining components that closes a branch as soon as the trace form of every
  completion exceeds 136 (`UnitCheck.lean`; with `k` components fixed, sum `s`, sum of
  squares `q`: `T ≥ 17((2k+1)q − 2s²)/(2k+1)`). 32,468 nodes, 20,230 leaves, 9,078 norms
  (three multiplications each, through the tower of subfields); 923 units checked against
  their words. **74 seconds** for the whole search on four cores, 108 KB of generated source.

**6. The lemma on units** (`Kummer.lean`, 410 lines; a fifth helper): truncated logarithm
`Λ(x) = 420x − 210x² + 140x³ − 105x⁴ + 84x⁵ − 70x⁶ + 60x⁷`; `Λ(x + y + xy) − Λ(x) − Λ(y)` has
28 terms, all of degree at least 8; the seven vectors `Λ(η_a^16 − 1)` modulo 17 have an
invertible 7 × 7 minor (`experiments/path_x_log.py`). As expected for a regular prime.

**7. The assembly** (`Main.lean`, generated by `tools/gen_real_main.py`):
`x¹⁷ + y¹⁷ = (x + y)(A⁸ − 17A⁷B + 119A⁶B² − 442A⁵B³ + 935A⁴B⁴ − 1122A³B⁵ + 714A²B⁶ − 204AB⁷ + 17B⁸)`,
`A = (x + y)²`, `B = xy`.

**Size.** For 17: 4,071 lines written by helpers or generated by rule, 1,739 lines of
generated tables, 801 lines for Hermite and the general theorem; 224 MB compiled; about
five minutes to check on four cores, of which `Main.lean` takes nearly three (the 56
norms of the units `(c_i − c_j)/μ`). For comparison, 13 by division: 129 MB and 70,823 cell
inequalities for unique factorisation alone.

**How the work was done.** Five helpers for 17 (and a sixth for 13), one at a time, each from
a written brief with the mathematics and all data computed beforehand; 17, 22, 14, 15 and 5
minutes. The files were
built and audited here afterwards. Their deviations from the briefs were improvements in
every case (for instance: in step 4 the prime `q` is never determined, only `k`).

**What it changes.**

- The first open exponent with numbers built from whole numbers moves from 17 to **19**.
  With borrowed theorems it is 37; with Fermat's tools 11.
- Unique factorisation is no longer the expensive input. Entry 30 (11) and entry 37 (13)
  proved it by division with remainder, each time at the limit of the method. Hermite's
  inequality gives it from a bound and a handful of norms: at 5, 7, 11 and 13 the bounds
  are 1, 2, 9 and 24 and no prime other than `p` has to be looked at (by the formula); at 17
  it is 277 and eight primes; at 19 it is 1174 and 21 primes, all with a generator in the
  box `−1..1` (computed, `experiments/path_x_real.py 19`); at 23 it is 32,869 and 315
  primes (by the formula; generators not searched).
- **13 a second time, without the certificate** (`Fermat/Thirteen/Six/Principal.lean`, 530
  lines, a sixth helper, three minutes; `MainHermite.lean`): `caseII_thirteen_six_hermite`.
  The 70,823 cell inequalities of entry 37 are not under it. But the audit shows what the
  shorter proof costs: under the proof by division it reports ideals and modules 427,
  cardinals 78, `ZMod` 14; under the proof by Hermite's inequality ideals and modules 2,536,
  cardinals 887, group theory 345, `ZMod` 144, the structure `Field` 117, finite fields 3.
  Nothing foreign either way, but the second proof talks about ideals, indices and residue
  fields throughout, and the first hardly at all. So the proof by division stays under the
  main statement for 13 (`caseII_thirteen_six`), and the two are kept side by side
  (the shared part moved to `Setting.lean`, with "every ideal is principal" as a
  hypothesis). At 17 only the second kind exists.
- The expensive input is now the list of all units. At 19 the idealised linear programme
  gives `T(u)·T(1/u) ≤ 83,427`, so `T ≤ 288`: about three million numbers by volume
  (estimated, not enumerated), some thirty times the search at 17. At 23 the same method
  is out of reach by a wide margin (estimated). So the next obstacle is "all units", not
  "unique factorisation".
- Whether the eight-component numbers divide with remainder (the original question of Q27)
  is open and no longer needed.
- Hermite's bound is worse than Minkowski's and grows faster, so it does nothing for the
  borrowed route at 41 (Q20).

**Snags.**

- In this Mathlib `Ideal.absNorm` exists only for Dedekind domains and `Algebra.norm` sits
  in a file the audit rates as number fields. The general theorem uses the number of
  residues (`Submodule.cardQuot`) and the determinant of the multiplication map instead.
- A foreign instance path again, caught by the audit: `Nontrivial F` for a residue field was
  found through regular local rings and Dedekind domains. Pinned by hand
  (`DivisionRing.toNontrivial`).
- Recursion depth: definitions that are products of many eight-component numbers need
  `maxRecDepth 8000` to be unfolded at all; the last theorem needed it too, and one field
  (`factor := factor`) ran into the unification trap of entry 38 and is proved by rewriting.
- The generated `Core.lean` did not parse at first (a `let` followed by a line starting
  with `-`); the helper worked on a corrected scratch copy and reported it.

### 41. 2026-12-10: exponent 19 from numbers built from whole numbers; what limits the list of units (Q28, done)

**Result.** `Fermat.Nineteen.Nine.caseII_nineteen_nine` and `fermatLastTheoremNineteen_nine`
(`Fermat/Nineteen/Nine/Main.lean`), and with them `fermatLastTheoremFor_le_twentyTwo_whole`
and `fermatLastTheorem_of_gap_23_1000000_whole` (`Fermat/Nineteen/Nine/Frontier.lean`): with
proofs built from whole numbers, every exponent from 3 to 22 is done and the gap starts at
23. Standard axioms; the default `lake build` passes (18,806 jobs).

The audit finds **nothing foreign** under `caseII_nineteen_nine` (23,610 constants) and under
`fermatLastTheoremFor_le_twentyTwo_whole` (31,285). Reported under the first: ideals and
modules 2,536, cardinals 887, indices of subgroups 385, `ZMod` 148, the structure `Field` 117,
rationals 21, roots of unity 18, finite fields 4. The same profile as 17 (entry 40), with a
little more `ZMod`: the certificates of the unit search are homomorphisms to the whole
numbers modulo `q`.

**Not Fermat's tools**: nine integers with a multiplication table; Kummer's proof for the
regular prime 19 in the real subfield; classical in substance.

Everything but the list of units is entry 40 with other numbers, written by helpers from
briefs by adapting the files for 17:

- *the numbers* (`Core.lean` generated, `Basic.lean` 1,022 lines): basis
  `t₁, t₂, t₄, t₈, t₃, t₆, t₇, t₅, t₉` (doubling), norm through the cubic subfield
  (`y = x·σ³x·σ⁶x`, then `y·σy·σ²y`). The degree is odd, so `Nm(−x) = −Nm(x)`. The inequality
  of the means for nine from three threes (`Fermat/Kummer/AmGmNine.lean`);
- *unique factorisation* (`Principal.lean`, 700 lines): Gram determinant `19⁸`, bound 1174
  (Minkowski's would be about 122; computed, not used). A maximal ideal with at most 1174
  residues has 19 of them or one of 21 values: 343, 512 and 19 primes `≡ ±1 (mod 19)`. For
  each a number of that norm: `2` itself for 512 (2 stays prime), `(0,0,−1,0,0,−1,0,0,−1)`
  for 343, and 19 numbers with components in `−1..1`
  (`experiments/path_x_primes.py 19`);
- *the lemma on units* (`Kummer.lean`, 436 lines): logarithm cut at degree 8,
  `Λ(x) = 840x − 420x² + 280x³ − 210x⁴ + 168x⁵ − 140x⁶ + 120x⁷ − 105x⁸`, 36 terms of degree at
  least 9, an invertible 8 × 8 matrix modulo 19;
- *the assembly* (`Main.lean`, generated by `tools/gen_real_main.py 19`): the cofactor of
  `x + y` in `x¹⁹ + y¹⁹` is
  `A⁹ − 19A⁸B + 152A⁷B² − 665A⁶B³ + 1729A⁵B⁴ − 2717A⁴B⁵ + 2508A³B⁶ − 1254A²B⁷ + 285AB⁸ − 19B⁹`.

**The list of all units** was the open point of entry 40 ("about three million numbers,
some thirty times the search at 17").

*First stage, as before.* Reduction identity with eight reducing units and one multiplier
(`T(v) = 85,817,684`), `c₀ = 171490262673`, `M = 1591183426028687`
(`experiments/path_x_units19.py`): a unit that the 72 conjugates cannot make smaller has
`T(u)·T(1/u) ≤ 83,507 < 289²`, so `T ≤ 288` for it or for its inverse.

*The search.* Up to sign and conjugation (first component the largest) there are **298,418**
numbers with `T ≤ 288` (counted exactly), 33 times the 9,078 of 17; only 4,538 of them are
units. At 17 the kernel computed the norm of every one of them, about 25 ms each; here that
would be two hours. Measured first (`decide +kernel`, this machine):

- an operation on integers costs the kernel roughly 25 µs, on natural numbers 5 to 10 µs,
  whatever the size; a norm of an eight-component number 25 ms with integers and 7 ms with
  natural numbers modulo a prime;
- a recursion on a large natural number as fuel is quadratic (20,000 steps: a second;
  400,000: not finished in ten minutes);
- reading a list of numbers costs about 0.35 ms per number.

So the cost is the number of operations, and the search was rebuilt to use few
(`UnitCheck.lean`, generated with the certificates by `tools/gen_nine_units.py`):

- the components are carried as `y_i = x_i + x0 ≥ 0`, so everything is in natural numbers;
- the kernel does not compute norms. Each number that is reached comes with a certificate, a
  single natural number, of one of six kinds:
  0. 19 divides the sum of the components (a multiple of the prime above 19): 17,304;
  1. a pair `(q, r)`: the number is in the kernel of a ring homomorphism to the whole numbers
     modulo `q`. The images `τ_k` of the `t_k` follow from `r = τ_1` by
     `τ_(k+1) = r·τ_k − τ_(k−1)`; the kernel checks `τ_10 = τ_9` (the recurrence closes up),
     `1 + τ_1 + … + τ_9 = 0` (one goes to one) and one linear form: about a hundred
     operations. 274,497 numbers, with `q` up to 4,330,747;
  2. a unit of a fixed list of 134 makes it smaller (`T(x·s) < T(x)`): 4,537;
  3. a whole number `m ≥ 2` divides every component: 933;
  4. its norm is not `±1`, computed: 1,146 (norms 343, 1331, … : primes of degree three,
     for which there is no homomorphism to the whole numbers modulo `q`);
  5. it is `(1, …, 1) = −1`: one.
- there is **no table of words** for the small units any more: a small unit is made smaller
  by one of the 134 (the conjugates of the `η_k` and of their inverses, and the inverses of
  eight units that these do not reduce), and that ends at `−1`. So the induction on `T`
  runs through the small units as well.

The kernel accepts the 298,418 certificates in 3 min 52 s on four cores (12 minutes of
computation); 4.1 MB of generated source in 14 files.

*What had to be proved about it* (`Units.lean`, 2,089 lines): that the search visits every
canonical number with `T ≤ 288`; and that a certificate of kind 1 really shows a non-unit.
For any commutative ring and any `r`, the sequence `τ_0 = 2`, `τ_1 = r`,
`τ_(n+2) = r·τ_(n+1) − τ_n` satisfies `τ_(d+b)·τ_b = τ_(d+2b) + τ_d` (`tauSeq_mul`); if
`τ_10 = τ_9` it folds (`τ_(9+j) = τ_(10−j)`, `tauSeq_fold`); together with
`1 + τ_1 + … + τ_9 = 0` the map `x ↦ Σ x_i·τ_(e_i)` is multiplicative and sends one to one
(`phi_mul`, `phi_one`), and a unit cannot go to zero. `q` need not be prime for this, and
the proof does not use that it is. Classical (it is reduction modulo a prime of degree
one, with `τ_k` the Chebyshev values); the form with a recurrence and three checks is what
makes it cheap for the kernel.

**Size.** For 19: 5,775 lines written by helpers or generated by rule, 4.1 MB of generated
certificates, 885 MB compiled; about nine minutes to check on four cores, of which the
certificates take four and `Main.lean` five (the 72 norms of the units `(c_i − c_j)/μ`
through the slow norm, and the factorisation in eleven variables).

**Why this method stops here, and where the loss is.** Looked at before building the search,
because a factor of thirty per prime cannot go on.

- *At 23* the same linear programme (reducing units with exponents `−1..1`, `T` up to 10⁶;
  infeasible with `T ≤ 5000`) gives `T(u)·T(1/u) ≤ 4.9·10⁶`, so `T ≤ 2,214`: by volume about
  3·10¹⁰ numbers up to sign and conjugation (estimated). Out of reach by a factor of 10⁵.
  Unique factorisation at 23 would be cheap (bound 32,869, 315 primes).
- *The bound is very loose.* Numerically (local search over real profiles, a pool of several
  thousand units; not a proof): a unit that no unit of the pool makes smaller has
  `T ≤ 11.1` at 13, `≤ 17.9` at 17, `≤ 20.9` at 19 (the least possible value is 6, 8, 9).
  The certificates prove 35, 136, 288. For the product `T(u)·T(1/u)` on such units the
  numerical maximum is 234 at 13 and 2,407 at 17; the certificates give 1,277 and 18,742.
- *Where the loss is.* The identity proves exactly this: every conjugate `a_j` of `u²` is at
  least `T(u)/K` (`K = M/c₀`). By duality of the linear programme `K` is the true maximum
  of `T/a_j` over the cone of profiles that the pool does not reduce, so that step loses
  nothing. The loss is in the next two steps: `T(1/u) = Σ 1/a_j ≤ n·K/T(u)` (a factor
  about `n`, since only one conjugate can be that small), and then
  `min(T(u), T(1/u)) ≤ √(nK)`, although the unit itself has `T ≤ 21`.
- *A certificate of higher degree, first attempt (failed).* For the symmetric potential
  `Ψ(u) = T(u)·T(1/u) = Σ a_j/a_k`: products of "`Ψ` does not decrease under `s`" with one
  ratio `a_l/a_m`, to bound `Ψ` itself. Infeasible at 13 for a structural reason: the terms
  `a_j a_l/(a_k a_m)` with four different indices come in reciprocal pairs, and
  `s_j²/s_k² + s_k²/s_j² ≥ 2` keeps the sum of their coefficients nonnegative. With squares
  of differences of ratios added as slack: still infeasible on the pools tried (134 units);
  squares move weight between such terms but do not remove it
  (scratch scripts, not kept: the result is negative and the reason is the one above).

**How the work was done.** Four helpers, one at a time, from written briefs: arithmetic
(14 minutes, interrupted once by a usage limit and resumed), unique factorisation (5), units
(19), unit lemma (4). The search, its certificates and the generators were written here.

**What it changes.**

- First open exponent with numbers built from whole numbers: **23** (was 19). With borrowed
  theorems 37; with Fermat's tools 11.
- The obstacle is now one statement: "these are all the units", at 23. Unique
  factorisation, the unit lemma and the descent carry over. What is needed is a certificate
  that uses that the product of the conjugates is 1 more strongly than through
  `T(u)·T(1/u)`; the numbers above say that a good one would leave a few hundred numbers to
  check at 23 instead of 10¹⁰.

**Snags.**

- The generated `Main.lean` for nine factors: a proof term too deep for the kernel at the
  default recursion limit (the factorisation in eleven variables; `maxRecDepth 100000`);
  `linear_combination` of a hypothesis that is the goal verbatim too slow (it normalises
  both sides: replaced by a rewrite); `exact` of the same hypothesis ran into the
  unification trap, because the product came from a lemma about commutative monoids and
  the multiplication signs are different instances.
- A name declared twice (`Nm_two`, in the helper's file and in the generated one).
- `Nm(−x) = −Nm(x)` in odd degree: the helper went through every use of the sign in the
  model; two lemmas changed.


### 42. 2026-12-11: exponent 23 from numbers built from whole numbers; the lemma on units without the list of units (Q29, done)

**Result.** `Fermat.TwentyThree.Eleven.caseII_twentyThree_eleven` and
`fermatLastTheoremTwentyThree_eleven` (`Fermat/TwentyThree/Eleven/Main.lean`), and with them
`fermatLastTheoremFor_le_twentyEight_whole` and `fermatLastTheorem_of_gap_29_1000000_whole`
(`Fermat/TwentyThree/Eleven/Frontier.lean`): with proofs built from whole numbers, every
exponent from 3 to 28 is done and the gap starts at 29. Standard axioms; the default
`lake build` passes (18,826 jobs).

The audit finds **nothing foreign** under `caseII_twentyThree_eleven` (22,224 constants),
under `kummer` (12,365), under the instance "every ideal is principal" (20,504) and under
`fermatLastTheoremFor_le_twentyEight_whole` (32,209). Reported under the first: ideals and
modules 2,536, cardinals 887, subgroups 394, `ZMod` 147, the structure `Field` 117,
rationals 21, roots of unity 18, finite fields 6. The same profile as 17 and 19.

**Not Fermat's tools**: eleven integers with a multiplication table; Kummer's proof for the
regular prime 23 in the real subfield; classical in substance.

**What the obstacle was, and why it was not one.** Entry 41 ended with one open statement:
"these are all the units", at 23, where the search of entries 40 and 41 would have about
3·10¹⁰ numbers. `QUEUE.md` listed five ways to sharpen the certificate. None was needed,
because the statement itself is not needed. The descent (`RealSetting`, entry 33) uses the
units once, through the lemma "a unit that is a whole number modulo `p` is a `p`-th power".
Let `C` be the group generated by `−1` and the known units `η₂, …, η_n`. The lemma follows
from four facts (`Fermat/Kummer/Saturation.lean`, `kummer_of_saturated`, for any commutative
ring and any subgroup `C` of its units):

1. every unit has a positive power in `C`;
2. an element of `C` that is a `p`-th power of a unit is the `p`-th power of an element of
   `C`;
3. an element of `C` that is a whole number modulo `p` is a `p`-th power (the truncated
   logarithm of entries 38, 40, 41, unchanged);
4. 1 is the only `p`-th root of 1.

Proof: for a unit `u ≡ k (mod p)` take `m > 0` with `u^m ∈ C`, write `m = p^a·m'` with
`p ∤ m'`; then `w = u^(m')` is a whole number modulo `p` and `w^(p^a) ∈ C`; by (2) and (4),
`a` times, `w ∈ C`; by (3) `w = v^p`; and `u = u^(x·m' + y·p) = (v^x·u^y)^p`.

None of the four needs a list of the units, and none of them enumerates small numbers:

- *(1), torsion.* The first stage of entries 38, 40, 41 gives: every class of units modulo
  `C` contains a unit with `T(u)·T(1/u) ≤ B`, hence with `T(u) ≤ B/11`; there are finitely
  many numbers with bounded `T`; so two powers of `u` lie in the same class
  (`exists_pow_mem_of_finite`, the pigeonhole principle). **Any bound `B` will do**, and
  that removes the linear programme as well: one unit `s` of `C` with
  `T(s·σ^d s) < T(s)` for `d = 1, …, n − 1` is reducing unit and multiplier at once,

      Σ_j [T(u·σ^j s) − T(u)]·T(σ^j s·y) = Σ_d D(d)·T(u·σ^d y),  D(d) = T(s·σ^d s) − T(s),

  and `D(d) < 0` for `d ≠ 0` gives `c₀·T(u)·T(1/u) ≤ 11·(D(0) + c₀)` for a unit that no
  conjugate of `s` makes smaller. At 23: `s = η₂²η₃²η₅⁻¹η₆⁻³η₇⁻¹η₈η₉η₁₁⁻¹`, `T(s) = 17,866,375`,
  `B = 2,106,288,206`. Such a unit (one large conjugate, the others below 1) exists at every
  prime tried, 7 to 23 (computed; at 7 it gives the multiplier 21 of entry 35 again). This
  answers part of Q22: when any bound will do, the identity needs no search for weights.
- *(2), saturation at `p`.* For a prime `q ≡ 1 (mod p)` and a ring homomorphism `φ` to the
  whole numbers modulo `q`, a `p`-th power of a unit is sent to a `p`-th power, so
  `φ(x)^((q−1)/p) = 1`. With `φ(η_k)^((q−1)/p) = z^(A_k)` for a fixed `z` of order `p`, a
  product `±Π η_k^(e_k)` that is a `p`-th power has `Σ A_k e_k ≡ 0 (mod p)`. With `n − 1`
  such maps whose matrix `A` is invertible modulo `p`, every `e_k` is divisible by `p`
  (`dvd_exponents_of_characters`, `saturated_of_characters`). At 23: `q = 47`, ten of its
  eleven homomorphisms, `z = 4`; the matrix and its inverse modulo 23 are checked by the
  kernel. Computed for every prime from 5 to 47: one or two primes `q` always suffice,
  **also at 37** (there it is fact (3) that fails, as it must).
- *(4).* If `x^p = 1` then `x ≡ 1 (mod μ)`, and `1 + x + … + x^(p−1) = p·(1 + μ·z)` by the
  binomial theorem (`μ^n` is `p` times a unit), which is not zero; so `x = 1`
  (`eq_one_of_pow_prime_eq_one`).

Not proved, and not needed: that `C` is the whole group of units at 23 (it is; classical,
recalled: the real class number is 1).

**Is any of it new?** No. That Kummer's lemma needs only that `p` does not divide the index
of the known units is classical, and testing whether a group of units is `p`-saturated by
characters modulo auxiliary primes is a standard method of computational number theory
(recalled, not looked up). What changed is the project's own plan: entries 38, 40 and 41
proved more than the descent uses, and entry 41 mistook that surplus for the obstacle.

**The rest of 23**, by the route of entries 40 and 41, from briefs by adaptation:

- *the numbers* (`Core.lean` and `Basic.lean`, generated; 1,205 lines): basis
  `t₁, t₅, t₂, t₁₀, t₄, t₃, t₈, t₆, t₇, t₁₁, t₉` (multiplication by 5). Eleven is prime: no
  tower for the norm. The inequality of the means for eleven numbers by Cauchy's step
  backwards from sixteen (`Fermat/Kummer/AmGmEleven.lean`): apply the sixteen-term
  statement to `11a₁, …, 11a₁₁, S, S, S, S, S` with `S` their sum; it gives
  `16¹⁶·S⁵·(S¹¹ − 11¹¹·Πa)` as a sum of squares;
- *unique factorisation* (`Principal.lean`, 668 lines; `PrimeTab.lean`, generated): Gram
  determinant `23¹⁰`, Hermite's bound 32,869 (Minkowski's would be about 900; computed, not
  used). A maximal ideal with at most 32,869 residues has 23 of them or one of 318 values:
  314 primes `≡ ±1 (mod 23)`, and `2¹¹`, `47²`, `137²`, `139²`. For each a number of that
  norm with components between −2 and 2 (found by search, 0.3 seconds; checked by the
  kernel, 6 seconds per 40). The 21-way case split of 19 became a table with a soundness
  lemma;
- *the main file* (`Main.lean`, generated by `tools/gen_eleven_main.py`): the 121 quotients
  `c_j/μ`, `(c_i − c_j)/μ` are shown to be units by their inverses (one product each)
  instead of their norms, and the factorisation of `x²³ + y²³` is proved by multiplying the
  eleven factors one at a time with explicit coefficients, instead of through eleven
  symmetric functions of eleven letters. It compiles in 16 seconds; the files for 17 and 19
  take three and five minutes.

Compile times: table of primes 114 s, arithmetic 45 s, units 29 s, unit lemma 36 s, main
16 s. All of 23 costs less than the unit search of 19 alone.

**How the work was done.** Four helpers, one at a time, from written briefs: the general
lemmas (12 minutes), arithmetic (17), unique factorisation (7), units and unit lemma (26).
The idea, the experiments (`experiments/path_y_saturation.py`), the table of primes and the
main file were done here.

**What it changes.**

- First open exponent with numbers built from whole numbers: **29** (was 23). With borrowed
  theorems 37; with Fermat's tools 11.
- The units are no longer the obstacle, at any regular prime: the characters and the
  reducing unit are cheap and were found at once for 29 and 31 too (computed).
- The obstacle is now unique factorisation: Hermite's bound grows like `(4/3)^(n²/4)`. At
  29 it is 14,702,908, with 68,077 primes `≡ ±1 (mod 29)` below it; at 31, 150,706,188 and
  565,639 primes (computed). Minkowski's bound there is about 25,131 and 82,160 (computed
  from the formula), but its proof uses volumes. See Q30 in `QUEUE.md`.
- 17 and 19 could drop their unit searches by the same route (they prove more as they are:
  the full list of units).

**Snags.**

- The first version of the main file proved each step of the factorisation by a general
  lemma applied with `exact`; from the fourth step on it timed out, the unification trap of
  entry 41 again (the same product written through different instances). Replaced by
  `linear_combination`, which normalises both sides.
- `decide` reached its recursion limit on the triangular 11 × 11 matrices of the Gram
  determinant (`decide +kernel` instead); associativity of the multiplication had to be
  split into eleven lemmas, one per component.
- The stop hook asked for commits while helpers were still writing; two unfinished drafts
  were committed as work in progress (marked so) and replaced by the compiling versions.

### 43. 2026-12-11: exponent 29 from numbers built from whole numbers; norms certified without multiplying (Q30, done for 29)

**Result.** `Fermat.TwentyNine.Fourteen.caseII_twentyNine_fourteen` and
`fermatLastTheoremTwentyNine_fourteen` (`Fermat/TwentyNine/Fourteen/Main.lean`), and with them
`fermatLastTheoremFor_le_thirty_whole` and `fermatLastTheorem_of_gap_31_1000000_whole`
(`Fermat/TwentyNine/Fourteen/Frontier.lean`): with proofs built from whole numbers, every
exponent from 3 to 30 is done and the gap starts at 31. Standard axioms; both build targets
pass (`lake build Fermat FermatHeavy`: 19,033 jobs; the default target: 18,876).

The audit finds **nothing foreign** under `caseII_twentyNine_fourteen` (24,775 constants),
under the instance "every ideal is principal" (22,958), under `normIs_sound` (7,502), under
`kummer` (12,529) and under `fermatLastTheoremFor_le_thirty_whole` (35,552). Reported under
the first: ideals and modules 2,543, cardinals 887, subgroups 394, `ZMod` 149, the structure
`Field` 117, rationals 21, roots of unity 18, finite fields 6. The profile of 17, 19 and 23.

**Not Fermat's tools**: fourteen integers with a multiplication table; Kummer's proof for
the regular prime 29 in the real subfield; classical in substance.

**The obstacle** (entry 42): Hermite's bound at 29 is 14,702,908, so unique factorisation
needs a number of norm `±q` for each of the 68,077 primes `q ≡ ±1 (mod 29)` below it (and
for 42 other primes a number of norm `±q^f`). At 23 the kernel computed each norm: ten
products of eleven-component numbers, 0.15 s. At 29 that would be about 0.2 s for each of
68,119 numbers, nearly four hours (estimated).

**First idea, measured and found insufficient.** A homomorphism to the whole numbers modulo
`q` that sends `π` to 0 shows that `q` divides `Nm π`; the inequality of the means bounds
`|Nm π| ≤ (T(π)/14)^7`; and `Nm π = ±q·j` with `1 < j < 28` is impossible, since a residue
field of these numbers has 29 elements or a number `≡ ±1 (mod 29)` of them. So a congruence
and one inequality would prove `|Nm π| = q`, if every prime had a generator with
`(T/14)^7 < 28q`. Measured on every fiftieth prime (`experiments/path_z_balanced.gp`, the
shortest vectors of the ideal lattice): only 4% have one; for the best generator
`(T/14)^7` is typically 60 to 300 times `q`, at worst 1291 times (over all the primes).

**What works: the norm from its residues.** For a prime `m ≡ 1 (mod 29)` there are fourteen
ring homomorphisms to the whole numbers modulo `m` (one for each root; they are one
homomorphism composed with the fourteen conjugations), and the product of their values at
`x` is `Nm x` modulo `m`. Each value is a linear form in the components. So with two
auxiliary primes `m₁ = 14703523`, `m₂ = 14703581`:

    Nm x ≡ e·s (mod m₁) and (mod m₂), the same sign e,  and  (T(x)/14)^7 + s < m₁·m₂
    ⟹  Nm x = e·s

(`normIs`, `normIs_sound`). No fourteen-component numbers are multiplied; the prime `q`
itself plays no part, so the same check serves the prime powers. This is the usual modular
computation of a norm together with a size bound: classical, nothing new. It needs a number
with small `T`: for each prime the shortest generator, found by lattice reduction in
PARI/GP (`qflllgram`, `qfminim` on the ideal `{x : x(t) = 0 in F_q[X]/(h)}`; a search, a
minute and a half for all of them). All 68,119 have components between −5 and 5 and
`T ≤ 389`.

**Completeness without a certificate per number.** The table must hold every prime
`≡ ±1 (mod 29)` up to the bound. The kernel walks through the million candidates
`29j + 1`, `29j + 28`: one that has a common factor with the product of the primes up to
3834 (one `gcd`; `3835² >` the bound) is composite, every other one must be the next entry
(`walk`, `cover`). The 42 primes with `f ≥ 2` (2 and 3 stay prime; 5 and 7 have `f = 7`;
38 primes `≡ ±12` have `f = 2`) and the absence of any other are one finite check over
`q < 3835` (`spec_ok`).

**What the kernel taught** (measured on prototypes; the notes are in `CLAUDE.md` now). The
first prototype, written with lists and recursion as at 19, took 24 ms per prime, which
would have been 27 minutes. The final one takes about 1 ms: all 68,119 certificates and the
walk in 2 minutes of processor time (44 seconds on four cores).

- A linear form `Σ y_k·ρ_k` is ONE multiplication of two large numbers: the components
  packed 40 binary digits apart, the coefficients packed in reverse; the form is the middle
  digit of the product (`mid`, `mid_eq`).
- A formula nested `d` deep costs like `d²`: 100 nested applications of a two-operation
  function took 112 µs each, 20 nested ones 15 µs each. A lazily accumulated argument is
  the same thing. Recursion costs about 50 µs a step.
- One `decide` over a long list is superlinear in its length (1,200 entries in one theorem:
  15.9 s; in four theorems: 6.2 s; in twelve: 3.9 s). The table is cut into 681 theorems of
  100 entries.
- Arithmetic written with `/`, `%` on large constants was about 6 times slower than the
  same with `Nat.div`, `Nat.mod` written directly, and 13 times slower than shifts and
  masks.
- A sub-computation that occurs twice is done once: the kernel does share.

**The rest of 29**, by adaptation of 23 (entry 42), from briefs:

- *the numbers* (`Core.lean`, `Basic.lean`, generated; 1,443 lines): basis
  `t₁, t₂, t₄, t₈, t₁₃, t₃, t₆, t₁₂, t₅, t₁₀, t₉, t₁₁, t₇, t₁₄` (doubling), the norm through
  the subfield of degree 7. The inequality of the means for fourteen numbers again by
  Cauchy's step backwards from sixteen (`Fermat/Kummer/AmGmFourteen.lean`);
- *unique factorisation* (`Principal.lean`, 1,547 lines): Gram determinant `29¹³`, the
  bound, the residue fields as before; new: `normIs_sound` (the middle-digit lemma for
  lists of any length; the 28 homomorphisms and their packed coefficients checked by the
  kernel) and the case analysis on the prime `q` under the ideal, which replaces "a product
  of two coprime numbers is not a prime power";
- *the units* (`Units.lean`, `Kummer.lean`, generated): one reducing unit
  (`T(s) = 5,898,606,696,143`; the bound `T(u)·T(1/u) ≤ 2.0·10¹⁵` is never used as a
  number); thirteen characters, twelve modulo 59 and one modulo 233 (the fourteen modulo 59
  have rank 12 modulo 29; those modulo 233 alone would do; computed); the logarithm cut at
  degree 13;
- *the main file* by the generator of 23 (32 seconds).

Compile times: arithmetic 122 s, table 44 s (four cores), unique factorisation 21 s, units
87 s, unit lemma 57 s, main 32 s.

**How the work was done.** Three helpers, one at a time, from written briefs: arithmetic
(22 minutes), unique factorisation with `normIs_sound` (22), units and unit lemma (29). The
idea, the measurements, the kernel prototypes, the generator of the table with its
Mathlib-free soundness of the walk, and the main file were done here.

**What it changes.**

- First open exponent with numbers built from whole numbers: **31** (was 29). With borrowed
  theorems 37; with Fermat's tools 11.
- The number of primes below Hermite's bound is no longer what stops the route: a prime
  costs a millisecond. At 31 the bound is 150,706,188 with 565,639 primes: about ten
  minutes of kernel time and 15 MB of table (estimated). See Q31 in `QUEUE.md`.
- If 31 is done this way, the proofs from whole numbers reach 36, as far as the borrowed
  route; 37 stops both, for the same reason (the lemma on units fails there).

**Snags.**

- The search script printed nothing after it was generalised: for a prime that stays prime
  the ideal lattice has no basis vectors besides multiples of `q`, and the script stopped
  there without a message on the standard output. Such primes are now treated directly.
- An auxiliary prime `≡ −1 (mod 29)` has no homomorphisms to the whole numbers modulo it
  (no element of order 29); the two auxiliary primes are `≡ 1`.
- The helpers for unique factorisation and for the units both defined the recurrence
  `tauSeq` and the homomorphism `phi` under the same names; the second made them private.
- `rw [spread]` and `simp only [spread]` ran into the recursion limit (a shift by 520
  places is unfolded); `unfold spread` works.
- A statement with more than a hundred exponents timed out in elaboration, in the units
  file and again in the main file: the default rule for the type of an exponent is retried
  for every pending exponent. A local notation that fixes the type of exponents removes it.
- `norm_num` refused `2^392 < 29^406` (exponents above its threshold of 256);
  `exponentiation.threshold` raised for that theorem.

### 44. 2026-12-11: exponent 31 from numbers built from whole numbers; the two routes now end at the same place (Q31, done)

**Result.** `Fermat.ThirtyOne.Fifteen.caseII_thirtyOne_fifteen` and
`fermatLastTheoremThirtyOne_fifteen` (`Fermat/ThirtyOne/Fifteen/Main.lean`), and with them
`fermatLastTheoremFor_le_thirtySix_whole` and `fermatLastTheorem_of_gap_37_1000000_whole`
(`Fermat/ThirtyOne/Fifteen/Frontier.lean`): with proofs built from whole numbers, every
exponent from 3 to 36 is done and the gap starts at 37. Standard axioms; both build targets
pass (`lake build Fermat FermatHeavy`: 19,289 jobs; the default target: 19,132).

The audit finds **nothing foreign** under `caseII_thirtyOne_fifteen` (39,843 constants),
under the instance "every ideal is principal" (38,034), under `normIs_sound` (7,501), under
`kummer` (12,520) and under `fermatLastTheoremFor_le_thirtySix_whole` (53,851). The reported
areas are those of 29, to the number.

**Not Fermat's tools**: fifteen integers with a multiplication table; Kummer's proof for the
regular prime 31 in the real subfield; classical in substance.

**Nothing new was needed.** This is entry 43 with other numbers, which is the point: after
entries 42 and 43 the route is mechanical for a regular prime of this size.

- *the numbers* (`Core.lean`, `Basic.lean`, generated; 1,519 lines): basis
  `t₁, t₃, t₉, t₄, t₁₂, t₅, t₁₅, t₁₄, t₁₁, t₂, t₆, t₁₃, t₈, t₇, t₁₀` (multiplication by 3), odd
  degree, the norm through the subfield of degree 5; the inequality of the means for
  fifteen numbers from sixteen (`Fermat/Kummer/AmGmFifteen.lean`);
- *unique factorisation* (`Principal.lean`, 1,626 lines, written by
  `tools/gen_fifteen_principal.py` from the hand-written file for 29): Hermite's bound
  150,706,188; a table of 565,639 primes `≡ ±1 (mod 31)` and 19 prime powers (`2⁵`, `23⁵`,
  `29⁵`, `3¹⁵` and fifteen cubes). The search for the numbers of prescribed norm took about
  25 minutes; all have components between −6 and 6 and `T ≤ 525`. Auxiliary primes
  150707059 and 150707617. The kernel checks the table (118 files) in 12 minutes of
  processor time, 3 minutes on four cores;
- *the units* (`Units.lean`, `Kummer.lean`, generated): one reducing unit
  (`T(s) = 427,579,112,529,230,113`), fourteen characters modulo 311, the logarithm cut at
  degree 14;
- *the main file* by the generator of 23 and 29 (25 seconds, right at the first compile).

Changes to the tools on the way: the table generator of 29 takes any prime
(`tools/gen_fourteen_primes.py`, 31 through `tools/gen_fifteen_primes.py`); the lists of the
walk hold only the stored numbers, not the primes, which the walk knows (a third less
text; the tables of 29 were regenerated and rebuilt in that form).

Sizes: 13 MB of generated source for 31 (2 MB for 29), 1.1 GB compiled. It is in the
default build target, with the other proofs from whole numbers.

Compile times: arithmetic 124 s, table 3 min 7 s (four cores), unique factorisation 16 s,
units 90 s, unit lemma 51 s, main 25 s.

**How the work was done.** Three helpers, one at a time, from briefs that say "the model is
the file for 29": arithmetic (34 minutes), unique factorisation (8), units and unit lemma
(13). The generators, the search and the main file here.

**What it changes.**

- First open exponent with numbers built from whole numbers: **37** (was 31), the same as
  with borrowed theorems. Every exponent the project has proved, it has now proved on
  tuples of integers. With Fermat's tools the first open exponent is still 11.
- The proofs through Mathlib's number fields (entries 28, 32, 33) no longer carry any
  exponent that the whole-number proofs do not. They remain as independent proofs, and
  they prove different statements on the way (class numbers of Mathlib's fields).
- Both routes stop at 37 for the same reason, and beyond it for two:
  - 37 is irregular: the logarithm lemma is false there (computed, entry 42), and the
    descent needs a replacement for the lemma on units (Q20);
  - Hermite's bound outruns any table: 3.9·10¹¹ at 37 (about 8·10⁸ primes), 1.5·10¹⁴ at 41
    (computed from the formula). Minkowski's bound is 3.5·10⁶ and 4.9·10⁷ there, but its
    proof uses volumes. See Q32 in `QUEUE.md`.

**Snags.** Few.

- The product of the primes up to 12,276 has more digits than Python converts to text by
  default; the limit is lifted in the generator.
- `T_eq_zero_iff` and the ring instance ran out of heartbeats with fifteen components as
  they were written for fourteen; the helper took three lemmas out of the instance and
  proved `Σxᵢ² ≤ T x` once.
- `word_split` (rearranging a product of fourteen powers) timed out with `simp`; it is now
  proved one factor at a time.

### 45. 2026-12-12: exponent 37, the first irregular prime, from numbers built from whole numbers (Q20 and Q32, done for 37)

(An interim version of this entry, written when the branch was merged in the middle of the
round, listed what was proved and what was not at that point. This is the entry of the
finished round.)

**Result.** `Fermat.ThirtySeven.Eighteen.caseII_thirtySeven_eighteen` and
`fermatLastTheoremThirtySeven_eighteen`, and with them `Fermat.fermatLastTheoremFor_le_forty_whole`
and `fermatLastTheorem_of_gap_41_1000000_whole` (`Fermat/ThirtySeven/Eighteen/Frontier.lean`):
with proofs built from whole numbers, every exponent from 3 to 40 is done and the gap starts
at 41. Standard axioms; both build targets pass (`lake build Fermat FermatHeavy`: 19,827
jobs; the default target: 19,670).

The audit finds **nothing foreign** under `caseII_thirtySeven_eighteen` (60,565 constants),
`fermatLastTheoremThirtySeven_eighteen` (61,515), `fermatLastTheoremFor_le_forty_whole`
(92,367), `fermatLastTheorem_of_gap_41_1000000_whole` (94,765), the instance "every ideal is
principal" (58,151), `kummer_mod` (12,631), `pair` (13,973), `pair_of_two_views` (10,509),
`isPrincipal_maximal_of_levels` (16,009) and `exists_short_finset` (7,388).

**Not Fermat's tools**: eighteen integers with a multiplication table, an auxiliary prime
used in a way that needs the structure of the units, a table of 1.2 million numbers.

37 had two obstacles (entry 44). Both are gone, by two arguments that are separate.

**1. The descent without the lemma on units.**

*What is true at 37* (`Units.lean`, `Kummer.lean`, generated). The group `C` of the known
units is still saturated at 37 (seventeen characters modulo 149) and every unit still has a
power in it; these are the parts of entry 42 that do not see irregularity. What fails is the
logarithm: the seventeen vectors of `η₂, …, η₁₈` have rank 16 modulo 37, with one relation
`r⁰ = (34, 1, 26, 10, 16, 10, 9, 7, 12, 9, 34, 26, 12, 33, 33, 7, 1)`. So with
`Eu = η₂³⁴·η₃·η₄²⁶ ⋯ η₁₈`: **a unit that is a whole number modulo 37 is `Eu^a·v³⁷`**
(`kummer_mod`; the general step is `Fermat/Kummer/SaturationIrregular.lean`,
`kummer_of_saturated_mod`). `Eu ≡ −4` modulo 37 (`Eu_sub_dvd`), so the lemma on units, if it
held, would make `Eu` a 37th power; that it is not one is not proved as such (it is not
needed), but modulo 149 it is not a 37th power residue, which is proved and is stronger.

*What the descent needs* (`Fermat/Kummer/RealDescentPair.lean`). A step has, with `s = x + y`
and `P = xy`, the `n = 18` relations `s² − cⱼP = cⱼ·ηⱼ·ρⱼ³⁷`, and it combines two of them into a
new solution if the quotient of their units is a 37th power. Entry 33 took the first two and
applied the lemma on units. But any two will do, and all quotients `ηᵢ/ηⱼ` are whole numbers
modulo 37 (each `ηⱼρⱼ³⁷` is `−P` modulo `μ^(37(2m−1))`). `RealPairSetting` asks for "some pair";
the old setting implies it (`RealSetting.toPair`), so the new file is a generalisation.

*Why some pair exists* (`Fermat/Kummer/AuxPrime.lean`, `pair_of_two_views`; for 37
`Pair.lean`, generated by `tools/gen_eighteen_pair.py`). Write `ηⱼ = η₁·Eu^(aⱼ)·vⱼ³⁷`. If two
exponents agree modulo 37, that pair works. Suppose all eighteen are different. Take a ring
homomorphism `φ` to the whole numbers modulo `149 = 4·37 + 1` and raise to the 4th power:
37th powers disappear, and the relation `j` reads

    ((A − g(j)·π)/g(j))⁴ = H·ε^(aⱼ)  or  0,     A = φ(s)², π = φ(P), g(j) = φ(cⱼ), ε = φ(Eu)⁴.

`ε` has order 37, so the right sides that are not 0 are all different. The left sides depend
on `τ = A/π` only, up to a common factor. For 147 of the 150 values of `τ` (including
`π = 0`) two of the eighteen left sides are equal and not 0: contradiction. The three others
are `τ = 18, 29, 120`. For those a second homomorphism `φ'` modulo 149 is used: it sees the
same exponents `aⱼ`, and `φ'(Eu)⁴ = ε⁷`, so for two indices `j, l` the left sides satisfy
`U(j)⁷·U'(l) = U'(j)·U(l)⁷`. For each of the nine pairs of exceptional `τ`, `τ'` the indices
`j = 0, l = 1` violate this. All of it is finite and checked by the kernel.

*The numbers behind it.* Eighteen relations in 37 classes do not collide by counting alone
(the pigeonhole principle would need 38); they collide because the classes are those of
eighteen values of one rational function. With larger `n` it is easier: at 59 the prime 827
and at 67 the prime 269 leave no exceptional `τ` at all, at 101 the prime 607
(`experiments/path_aa_irregular.py`; computed, not in Lean).

*Two remarks, on paper only.* (a) In the first step of the descent, where `x` and `y` are
whole numbers, the relations are conjugate and the pair `(1, 6)` always works, because the
exceptional unit belongs to the 32nd power of the character and `32` and `36` have the
common factor 4. Later steps have no such symmetry; the argument above does not use it.
(b) The classes of `Eu` under the eighteen homomorphisms came out as the same list for 149
and for 223. Not explained here.

**2. A bound that a table can follow** (`Fermat/Lattice/Pigeonhole.lean`; for 37
`Principal.lean`, generated by `tools/gen_eighteen_principal.py`).

Hermite's bound at 37 is 389,112,747,916. The argument that replaces most of it:

- *pigeonhole.* If more than `N` numbers have `T ≤ r` and `I` has index `N`, two of them are
  congruent modulo `I`; their difference `d` is in `I`, not 0, with `T(d) ≤ 4r` (from
  `T(x + y) + T(x − y) = 2T(x) + 2T(y)`), so `|Nm d| ≤ (4r/18)⁹`;
- *two stages.* Hermite's theorem (entry 40) needs the maximal ideals of index at most
  Hermite's bound to be principal. Those of index at most `M = 412,059,375` are in the
  table. For the others `isPrincipal_of_small` (entry 40) applies once `|Nm d| ≤ M·N`. So
  the pigeonhole is used only for `M < N ≤ 389,112,747,916`: forty radii from 368 to 785
  suffice (`levels`, `Chain`), and no volume or limit occurs anywhere;
- *the count.* With `x = y + k·(1, …, 1)` and `−9 < Σy ≤ 9`: `T(x) = T(y) + 2k·Σy + 18k²`
  (because `37 − 2·18 = 1`), and `y` lies in a small ball. The number of `y` with
  `Σy² = a`, `Σy = s` is a digit of `θ¹⁸`, where `θ = Σ_(v=−5..5) 2^(64·(181·v² + v + 5))`
  (`theta_pow`, `theta_pow_digit`: the product of sums is the sum over the box, and no
  carry occurs because the box has fewer than `2⁶⁴` points). `θ` has 290,000 binary digits,
  `θ¹⁸` 5.2 million; the kernel computes it and reads the digits in 0.2 seconds per radius
  (`countLB`). At radius 785 there are 438,095,112,881 numbers.

The bound 412,059,375 is the least for which the chain closes
(`experiments/path_ab_count.py`). It lies between Minkowski's (3,476,566; needs volumes)
and Hermite's. This is Minkowski's argument for a ball, with the lattice points counted
instead of the volume measured. The volume of the ball would give about 3.4·10⁸
(estimated); the exact count gives a bound of the same size.

*The table*: 1,219,163 primes `≡ ±1 (mod 37)` and 152 prime powers (`2¹⁸`, `3⁹`, `7⁹`, `23⁶`,
14 cubes, 134 squares), by the method of entry 43. The search (PARI/GP) took 48 minutes;
all numbers have components between −5 and 5 and `T ≤ 532`. Auxiliary primes 412059751 and
412060343. 254 files, 31 MB; the kernel checks them in 43 minutes of processor time
(11½ minutes on four cores), 2.1 GB compiled.

**Classical or new.** Kummer's proof does not cover 37; the classical treatments of
irregular primes are Kummer's later criteria and Vandiver's, the latter with an auxiliary
prime in which the exceptional units are not `p`-th power residues (recalled, not checked
against a source). The form used here
(the real descent, a choice among its relations, classes of the values of one function,
two homomorphisms) was derived in this project, and has not been compared with the
published proofs: it may be a rediscovery of part of Vandiver's argument or a variant.
The theorem itself, Fermat's Last Theorem for the exponent 37, goes back to Kummer's work
on the irregular primes below 100 (1857; recalled). The
counting argument is classical in substance. That 37 has a machine-checked proof on tuples
of integers, without real numbers or number fields, was to my knowledge of this project's
record not there before; I make no claim about the literature of formal proofs.

**How the work was done.** The mathematics of both parts by computation first
(`path_aa_irregular.py`, `path_ab_count.py`), then the general Lean files
(`RealDescentPair`, `AuxPrime`, `SaturationIrregular` here; `Pigeonhole` by a helper from a
brief, 13 minutes). Four helpers, one at a time: arithmetic of the eighteen-component
numbers (81 minutes; eighteen components are at the edge of what the usual proofs take),
units (71 minutes), the counting theorem (13), unique factorisation (17). The generators
of the tables for 149 and of the main file, and the table of primes, here.

Compile times: arithmetic 123 s, units 265 s, unit lemma 156 s, tables for 149 43 s, main
68 s, unique factorisation 37 s (it needs 8.8 GB of memory, because it loads the table),
counting theorem 6 s, table 43 minutes of processor time.

**What it changes.**

- First open exponent with numbers built from whole numbers: **41** (was 37). The proofs
  through Mathlib's number fields still stop at 36; nothing was done for 37 on that route.
  With Fermat's tools the first open exponent is still 11.
- Irregularity is not what stops the route: the repair is a finite check per prime, and it
  succeeds at 59, 67 and 101 as well (computed). It is not a lemma for all exponents: each
  irregular prime needs its auxiliary prime, and whether one always exists is not known to
  this project.
- What stops it is again unique factorisation. 41 is regular, so the descent is that of
  31; the bound from counting is 9,401,356,917 there (computed), about twenty million
  primes, eighteen times the table of 37. Minkowski's bound is 4.9·10⁷ (146,377 primes).
  See Q33 in `QUEUE.md`.
- The counting bound at 29 and 31 is fourteen and thirty-five times smaller than Hermite's
  (1,043,645 and 4,365,103; computed). The tables there were not redone.

**Snags.**

- The first build of the arithmetic file was killed for lack of memory: `ring` on the
  associativity of eighteen components, one component after the other, kept 7.5 GB. The
  helper proves one component and gets the others from the shift.
- `ac_rfl` failed on a product in the group of units; replaced by an explicit lemma for a
  commutative monoid.
- **The audit found number fields under the theorem about residues modulo 149**: 43
  constants of Mathlib's theory of Dedekind domains, and 529 about polynomials. The cause
  was not in the proof but in instance search: a fact about a field (`0 ≠ 1`, cancellation)
  was found through "a principal ideal domain that is a local ring is a regular local
  ring". The instance is switched off in that file and the lemma on the order of an
  element is proved by hand; the closure went from 21,875 constants to 10,509. Instance
  search has done this before (entry 38: real numbers through
  `NormMulClass.toNoZeroDivisors`; `CLAUDE.md` records a second time). The new instance is
  in `CLAUDE.md` now.
- The list of the 2,298 primes below 20,299 needed a higher recursion limit to be read.
- A helper's intermediate files were committed while it worked (the session's hook asks
  for every change to be committed); an early snapshot of the arithmetic file did not
  compile. The final versions are the ones in the build.
- The branch was merged to `main` in the middle of the round, at the owner's request, with
  an interim entry in place of this one.


### 46. 2026-12-17: exponents 41 and 43 from numbers built from whole numbers; many points in one class instead of two (Q33, done for 41 and 43)

**Result.** Fermat's Last Theorem for the exponents 41 and 43 is proved on numbers built
from whole numbers: twenty and twenty-one integers with an explicit multiplication
(`Fermat/FortyOne/Twenty/`, `Fermat/FortyThree/TwentyOne/`). Hence every exponent from 3
to 46 (`fermatLastTheoremFor_le_fortySix_whole`), and the gap for such proofs starts at 47
(`fermatLastTheorem_of_gap_47_1000000_whole`). Both are regular primes: the descent, the
units and the lemma on units are those of 29 and 31. What was missing at the end of entry
45 was unique factorisation, and what gave it is a sharper count of short numbers.

**The idea.** Entry 45 found, by the pigeonhole principle, two short numbers in one residue
class of an ideal, and bounded their difference by `T(x − y) ≤ 4r`. With weights, and many
points instead of two: let `W(ρ) = Σ over x with T(x) < ρ of (ρ − T(x))`. If `W(ρ) > ρ·N`,
some residue class modulo an ideal of index `N` contains `x₁, …, x_m` with
`Σ(ρ − T(xᵢ)) > ρ`, and from the identity

    Σ_(i,j) T(xᵢ − xⱼ) = 2m·ΣT(xᵢ) − 2·T(Σxᵢ) ≤ 2m·ΣT(xᵢ)

some difference has `T(d) < 2ρ`: half the radius of entry 45 for the same kind of count.
Classical in substance: it is Blichfeldt's averaging argument for sphere packings
(recalled), used here with exact counts in a bounded range of indices instead of volumes.
The literature was not searched for this use of it.

**The bound it gives (computed, `experiments/path_ac_blichfeldt.py`).** Least reach of a
table of primes such that a chain of radii covers everything up to Hermite's bound:

| exponent | Hermite | plain count | weighted count | Minkowski (recalled formula, for comparison) |
|---|---|---|---|---|
| 29 | 14,702,908 | 973,118 | 56,155 | 25,131 |
| 31 | 150,706,188 | 4,206,848 | 175,275 | 82,160 |
| 37 | 389,112,747,916 | 387,907,254 | 7,049,450 | 3,476,567 |
| 41 | 151,470,012,057,424 | 9,097,548,899 | **92,226,135** | 48,637,511 |
| 43 | 3,714,918,624,545,411 | | **348,111,258** | 188,983,235 |
| 47 | | | 5,254,634,083 | 3,060,769,587 |

(The plain count here is chained a little more sharply than in entry 45, which gave
1,043,645, 4,365,103 and 9,401,356,917 with `experiments/path_ab_count.py`; the table of 37
was built to 412,059,375.) The weighted count stays within a factor two of Minkowski's
bound, with whole numbers only. The tables for 41 and 43 are smaller than the one that
exists for 37.

**No better weight exists for this inequality** (on paper, not in Lean): for a weight
`h(T/ρ)` the argument needs `h((m − 1)/m) ≤ 1/m` for every number `m` of points in a class,
and these values lie on the line `1 − t`. So 47 is not a matter of a better weight.

**In Lean.**

- `Fermat/Lattice/Blichfeldt.lean` (hand-written by a helper from a brief): the averaging
  argument (`exists_class_of_weight`, `sum_sum_sub_self`, `exists_pair_of_weight`); the
  criterion `isPrincipal_maximal_of_wlevels` (a chain of levels `(ρ, L)`: "the weights at
  the radius `ρ` add up to more than `ρ·N` for every `N < L`", between the reach of a
  table and a larger bound); and the weighted count as a kernel computation (`weightLB`,
  `exists_weighted_finset_of_levels`), for even and odd `n`: the numbers of short vectors
  are digits of one power of one large number, as in entry 45, and the weight is their sum
  with multiplicities.
- `Fermat/FortyOne/Twenty/`: `Core.lean`, `Basic.lean` (ring, norm, inequality of the means
  from `Fermat/Kummer/AmGmTwenty.lean`), `Units.lean` (torsion by one reducing unit,
  saturation by nineteen characters modulo 83), `Kummer.lean` (`kummer`, the lemma on
  units), the table `PrimeCheck.lean`, `PrimeTab01 … PrimeTab56.lean`, `PrimeCover.lean`
  (the 266,871 primes `≡ ±1 (mod 41)` up to 92,226,135, one more just above it, and 69
  prime powers), `Principal.lean` (469 levels from `(392, 98390716)` to
  `(1637, 154576461032624)`; the instance), `Main.lean` (`caseII_fortyOne_twenty`,
  `fermatLastTheoremFortyOne_twenty`), `Frontier.lean`
  (`fermatLastTheoremFor_le_fortyTwo_whole`, `fermatLastTheorem_of_gap_43_1000000_whole`).
- `Fermat/FortyThree/TwentyOne/`: the same files with twenty-one components. Saturation
  needs two auxiliary primes (nineteen characters modulo 173 and one modulo 431: the
  twenty-one homomorphisms modulo 173 have a table of rank 19 only), as at 29. Table: 891,131
  primes and 13 prime powers up to 348,111,258 (`PrimeTab001 … PrimeTab186.lean`); 545 levels
  from `(445, 360758574)` to `(2075, 3781459068516245)`. `caseII_fortyThree_twentyOne`,
  `fermatLastTheoremFortyThree_twentyOne`, `fermatLastTheoremFor_le_fortySix_whole`,
  `fermatLastTheorem_of_gap_47_1000000_whole`.
- Generators: `tools/gen_real_basic.py` (37, 41, 43; reproduces the file of 37 byte for
  byte), `gen_real_units.py`, `gen_real_kummer.py`, `gen_real_principal.py` (41, 43),
  `gen_twenty_{primes,main}.py`, `gen_twentyone_{primes,main}.py`; the core files by
  `gen_real_core.py`.

**Checks.** `lake build Fermat FermatHeavy` passes with both frontier files in the default
target (20,351 jobs; no `sorry`; `#print axioms` shows the three standard axioms). The audit (`tools/Audit.lean`) finds nothing
foreign under `caseII_fortyOne_twenty` (31,521 constants),
`fermatLastTheoremFortyOne_twenty` (32,929), `fermatLastTheoremFor_le_fortyTwo_whole`
(102,206), `fermatLastTheorem_of_gap_43_1000000_whole` (104,602),
`caseII_fortyThree_twentyOne` (50,498), `fermatLastTheoremFortyThree_twentyOne` (51,904),
`fermatLastTheoremFor_le_fortySix_whole` (130,744),
`fermatLastTheorem_of_gap_47_1000000_whole` (133,136), under the two instances
`IsPrincipalIdealRing R20` (29,638) and `R21` (48,551), under `kummer` of both (12,698 and
12,771), and under `isPrincipal_maximal_of_wlevels` (16,303), `exists_weighted_finset`
(7,429), `exists_pair_of_weight` (5,655). The kernel's values of `weightLB` at every level
equal the exact weights computed in Python (asserted by the generator; the first and last
of each chain were also compared by hand).

Compile times (measured): tables 10 minutes of processor time (41) and 36 (43); arithmetic
167 s and 198 s; units 388 s and 486 s; lemma on units 211 s and 255 s; unique
factorisation 76 s and 114 s, of which the weighted levels are about 46 s and 75 s of
kernel time, with 8.5 GB and 9.4 GB of memory at the peak; main files 103 s and 118 s.
Compiled: 1.1 GB and 2.2 GB.

**What it changes.**

- First open exponent with numbers built from whole numbers: **47** (was 41). The proofs
  through Mathlib's number fields still stop at 36. With Fermat's tools the first open
  exponent is still 11.
- The route from whole numbers is now ten exponents past the borrowed one, and the bound
  it uses for unique factorisation is within a factor two of Minkowski's.
- What stops it at 47 is the size of the table and nothing else that is known: 47 is
  regular; the weighted count asks for a table up to 5,254,634,083, about 10.7 million
  primes (nine times the table of 37); Minkowski's own bound would ask for about six
  million. See Q33 in `QUEUE.md`.
- The tables of 29, 31 and 37 were made for weaker bounds; with the weighted count they
  would shrink to a few hundred, about seven hundred and about twenty-five thousand primes
  (computed bounds 56,155, 175,275 and 7,049,450). Not redone; on the queue as a decision.

**Snags.**

- `gp` reads a script while it runs: editing `experiments/path_z_balanced.gp` during two
  searches gave each a junk last line; the data lines were intact and the lists were
  cleaned and recounted.
- The core file for 21 components did not compile (recursion depth while compiling the
  long product of the norm); fixed in `tools/gen_real_core.py`. The same change corrected
  an ordinal in a comment of `Fermat/ThirtyOne/Fifteen/Core.lean` ("31th"); that file was
  regenerated for the final build, which rebuilt the files for 31 that import it.
- Checking the core generator against all its outputs, I ran it for 13 as well and it
  overwrote `Fermat/Thirteen/Six/Core.lean`, which is not one of its outputs in that form;
  restored from git before anything was built.
- At 43 the proof of one identity by a single `ring` was found but refused by the kernel
  ("deep recursion": a sum nested 9,261 deep); the helper proves it in two steps
  (`T_shift_key` and its conjugates).
- A helper stopped at a usage limit after its four files had compiled but before its
  audit and report; the files were checked against their generators (byte for byte) and
  the audit was done by the next helper.
- The table of 41 has one entry more than there are primes below its bound (the last
  candidate of the walk, 92,226,137); the interim version of this entry and of the public
  log said "266,872 primes" for what are 266,871 primes up to the bound and one above.
- The branch was merged to `main` in the middle of the round, at the owner's request, with
  an interim entry in place of this one and an interim entry in the public log.
