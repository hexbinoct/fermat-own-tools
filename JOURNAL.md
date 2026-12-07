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
- This route ends at 19: from 23 on unique factorisation fails (classical, recalled).
- Exact remaining gap, as a Lean theorem: Case II for primes from 23 to 1,000,000, and
  everything from 1,000,000 up (`fermatLastTheorem_of_gap_23_1000000`). Resting only on
  proofs built from whole numbers, the gap starts at 13
  (`fermatLastTheorem_of_gap_13_1000000`).
- First open exponent: **23**. With numbers built from whole numbers it is **13**. With
  Fermat's tools alone it is still **11**: the numbers with ten components are not his, and
  the proof about them is far from a hand computation.

## Queue of open directions

Status: `open`, `active`, `parked` (with reason), `done`.

| # | Direction | Status |
|---|---|---|
| Q1 | Push the Lean-verified Case I range past 100, using a certificate that checks only the `2k` relevant residues instead of all of them | done (entry 12): now 100,000 |
| Q2 | Sophie Germain's larger plan: every auxiliary prime with the first property divides `xyz`, in both cases. For each exponent, find all such primes and turn them into a Lean-checked lower bound on any counterexample | done (entry 13) |
| Q3 | Exponent 11 through numbers with ten whole-number components, derived from scratch and formalised step by step: (a) number system and norm; (b) division with remainder; (c) all units; (d) the lemma that a unit congruent to a whole number modulo 11 is an 11th power; (e) the descent for Case II | done (entries 28, 30): every stage in `Fermat/Zeta11/`, with the general descent of `Fermat/Kummer/` |
| Q4 | The two-factor descent at exponent 7: either find a way to close it or prove a precise statement of why it cannot | open |
| Q5 | Does an auxiliary prime exist for every exponent? Families of exponents: done (entry 19). Statistics to 10⁹: done (entry 22). A proof for all exponents: open, and it is a question about the least prime in a progression, beyond anything elementary known | open |
| Q6 | Other equations within reach of the same tools, to map the true range of the method. Done: `x⁴ − y⁴ = z²`, `x⁴ + 4y⁴ = z²` (entry 16), `x³ + y³ = 2z³` (entry 18); `x⁴ + y⁴ = z²` is Mathlib's. `x⁵ + y⁵ = 4z⁵`, `= 16z⁵` (entry 23), `x⁵ + y⁵ = 2z⁵` (entries 23 and 26) | done for these; open for further equations |
| Q7 | Confirm from primary texts: the content of Fermat's 1659 summary to Carcavi (done, entry 14), and Weil's wording (open) | open |
| Q8 | Plain-language write-up of the exponent 7 proof | done (entry 15): `EXPONENT7.md` |
| Q9 | Check whether an integers-only Lean proof of exponent 7 already exists elsewhere | open |
| Q10 | Prove from scratch that each exponent has only finitely many restrictive primes (so Germain's larger plan cannot finish), or find what an elementary proof would need | done (entry 17) |
| Q11 | Case I beyond 100,000. Computed to 10⁹ (entry 22). Lean to 1,000,000: done (entry 25). The range below 100,000 regenerated in the new certificate format: done (entry 31). Open: how far the new format goes (10⁷ looks cheap) | open |
| Q12 | A sharper bound on restrictive primes proved from scratch, so that the lists for 17, 19, 23 can be made complete | done (entry 21) |
| Q13 | Audit "whole numbers only" at the level of what the kernel checked: which headline theorems formally depend on real numbers or other foreign objects, and remove what is only an artefact | done (entry 20) |
| Q16 | `x⁵ + y⁵ = 2z⁵` with `5 ∤ z`, through numbers with four components | done (entry 26) |
| Q17 | Port the `5 ∣ z` half of `x⁵ + y⁵ = 2^k z⁵` to the plain pairs of `Fermat/Five/PlainForm.lean`, so that the whole statement is free of ring structures | done (entry 27) |
| Q18 | Remove the last reported dependency (ideals of ℤ, through two Mathlib lemmas) from the proofs for 3, 5 and 7, by the replacements found in entry 27 | open |
| Q14 | Exponent 5 with plain pairs of integers: remove the quadratic-ring structures that `Fermat/Five/` uses as bookkeeping | done (entry 24) |
| Q15 | Classify right triangles (`m² − n²`, `2mn`, `m² + n²`) inside the integers, so that the exponent 4 proof no longer passes through Mathlib's parametrisation of the circle over the rationals | done (entry 24) |
| Q19 | Exponents 13, 17, 19 by the borrowed route: Minkowski's bound with generated certificates of principal primes, unit lemma by cumulants and Dirichlet's theorem | done (entry 32) |
| Q20 | Exponent 23, now the first open one. Unique factorisation fails there (class number 3) but the theorem is classical (23 is regular). Needed: (a) the descent of entry 28 with ideals in place of numbers, so that the hypothesis becomes "an ideal whose 23rd power is principal is principal"; (b) that hypothesis for 23. The unit lemma for 23 is already checked (`Fermat/TwentyThree/Units.lean`, entry 32). For (b) by the method of entry 32: Minkowski's bound is 9,324,406, with 28,283 primes to treat (28,262 of them congruent to 1 modulo 23), each needing a generator for the cube of a prime factor; at the present cost per prime that is hours of checking and tens of gigabytes of compiled files, so it needs the cheaper check of Q25 first | open |
| Q21 | Bring the second proof of exponent 11 to the reporting standard of exponents 3 to 10. The audit reports polynomials, roots-of-unity lemmas, ideals and remainders modulo 11 under it; all of that comes from the general descent (`Fermat/Kummer/Descent.lean`) and from `ZMod 11` in the unit lemma. Either run the descent directly on `Z11` with greatest common divisors from `div_rem`, or restate the general one without finite sets of roots and without ideals | open |
| Q23 | Exponent 13 on numbers built from whole numbers, as entry 30 did for 11. The division argument does not carry over as it stands: the trace-form bound `(p² − 1)/12` equals `p − 1` exactly at 11 and exceeds it from 13 on; it would need a weighted form or another idea (recalled, not checked against a source: McKenna showed in the 1980s that division with remainder for the norm does work at 13). Alternative: skip division and prove unique factorisation as in entry 32, with a bound proved from scratch in place of Minkowski's; the pigeonhole bound is about 4.8 million times the norm, against 306. The unit reduction and the unit lemma look as if they generalise | open |
| Q24 | The unit lemma for every regular prime at once. Entry 32 checks one matrix per exponent. Classically its determinant is a product of Bernoulli numbers times a Vandermonde-like factor; the generator finds it singular exactly at 37, 59, 67, 101, 103, 131, 149, 157 among the odd primes below 200, as it should be. Prove the determinant formula, so that the lemma follows from "`p` divides no `B₂, …, B_{p−3}`" | open |
| Q25 | Cheaper certificates for principal primes. Entry 32 checks four polynomial identities per prime with the `ring` tactic: about 1.2 seconds and 2.5 MB of compiled proof per prime at 19. Replace by arithmetic on coefficient lists evaluated by the kernel, as entry 25 did for Case I | open |
| Q22 | What the two identities of entry 30 are. The inequality of the means with multiplier 24 and the unit identity with 64000 were both found by linear programming. Is there a structural derivation, and does the unit identity have a counterpart at 13? | open |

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
