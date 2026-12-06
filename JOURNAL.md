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

- Proved and machine-checked with Fermat's tools: every exponent from 3 to 10; Case I (no
  variable divisible by the exponent) for every prime exponent below 100,000.
- Proved and machine-checked, but **not** with Fermat's tools: exponent 11 (entry 15), hence
  every exponent from 3 to 12. It needs numbers with ten components, unique factorisation
  for them (via Minkowski's bound) and a lemma on units (via Dirichlet's unit theorem).
- Exact remaining gap, as a Lean theorem: Case II for primes from 13 to 100,000, and
  everything from 100,000 up (`fermatLastTheorem_of_gap_13_100000`).
- First open exponent: **13**. With Fermat's tools alone the first open exponent is still 11.

## Queue of open directions

Status: `open`, `active`, `parked` (with reason), `done`.

| # | Direction | Status |
|---|---|---|
| Q1 | Push the Lean-verified Case I range past 100, using a certificate that checks only the `2k` relevant residues instead of all of them | done (entry 12): now 100,000 |
| Q2 | Sophie Germain's larger plan: every auxiliary prime with the first property divides `xyz`, in both cases. For each exponent, find all such primes and turn them into a Lean-checked lower bound on any counterexample | done (entry 13) |
| Q3 | Exponent 11 through numbers with ten whole-number components, derived from scratch and formalised step by step (number system, norm, factorisation, units, descent) | done (entry 15): exponent 11 proved; two inputs taken from 19th-century theory |
| Q4 | The two-factor descent at exponent 7: either find a way to close it or prove a precise statement of why it cannot | open |
| Q5 | Does an auxiliary prime exist for every exponent? Statistics on the smallest one up to 100,000 exist; look for structure, or a proof for families of exponents | open |
| Q6 | Other equations within reach of the same tools (for instance `x⁴ + y⁴ = z²`, `x³ + y³ = 2z³`, `x⁵ + y⁵ = 2z⁵`), to map the true range of the method | open |
| Q7 | Confirm from primary texts: the content of Fermat's 1659 summary to Carcavi (done, entry 14), and Weil's wording (open) | open |
| Q8 | Plain-language write-up of the exponent 7 proof | open |
| Q9 | Check whether an integers-only Lean proof of exponent 7 already exists elsewhere | open |
| Q10 | Prove from scratch that each exponent has only finitely many restrictive primes (so Germain's larger plan cannot finish), or find what an elementary proof would need | open |
| Q11 | Case I beyond 100,000: how far does the smallest auxiliary prime stay small, and can the certificates be made to scale to a million | open |
| Q12 | Exponents 13, 17, 19 by the route of entry 15. The descent is already general. Needed for each: unique factorisation (Minkowski's bound is about 306 for 13, about 13,000 for 17, about 106,000 for 19, so generated certificates of principal primes) and the unit lemma (cumulants up to order `p − 3`; better done once for all `p` from a generating function than by explicit polynomials) | open |
| Q13 | Make unique factorisation at 11 elementary: Euclid's algorithm for the numbers with ten components (recalled, not checked here: shown to work in 1975), in place of Minkowski's bound. Is there a division step a 17th-century worker could have carried out? | open |
| Q14 | The unit lemma at 11 uses Dirichlet's theorem only for an upper bound: "at most `11⁵` units modulo 11th powers". Find the most elementary proof of that bound, or show what it must contain | open |
| Q15 | At 23 unique factorisation fails but the theorem is still classical (23 is regular). Extend the descent of entry 15 from numbers to ideals, so that the hypothesis becomes "11th powers of ideals" in place of unique factorisation | open |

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

### 15. 2026-12-06: exponent 11, complete, by the full-splitting descent (Q3, done)

**Result.** `Fermat.Eleven.fermatLastTheoremEleven : FermatLastTheoremFor 11`, standard axioms
only. With it `fermatLastTheoremFor_le_twelve` (every exponent from 3 to 12) and the new gap
statement `fermatLastTheorem_of_gap_13_100000`. This is **not** a proof with Fermat's tools; it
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
   cofactor identities were found with PARI/GP (`experiments/path_k_eleven.gp`) and are
   re-checked by Lean.
3. *The unit lemma at 11* (`Fermat/Eleven/Units.lean`): a unit congruent to a whole number
   modulo 11 is an 11th power. For `x = Σ aᵢζⁱ` the moments `m_k(x) = Σ aᵢiᵏ (mod 11)` are
   well defined for `k ≤ 9` and obey the Leibniz rule for products. Hence the cumulants
   `κ₁, κ₂, κ₄, κ₆, κ₈` of the normalised moments are additive on units, and vanish on a unit
   congruent to a whole number. On `ζ, 1+ζ, 1+ζ+ζ², 1+ζ+ζ²+ζ³, 1+ζ+ζ²+ζ³+ζ⁴` they give a
   matrix of determinant 5 modulo 11 (`experiments/path_k_cumulants.py`). By Dirichlet's unit
   theorem the units are generated by a root of unity and four more, so modulo 11th powers
   there are at most `11⁵` of them; a map from them onto `(ℤ/11)⁵` loses nothing. These
   additive quantities are Kummer's logarithmic derivatives. The determinant is nonzero
   because 11 divides none of the Bernoulli numbers `B₂, B₄, B₆, B₈` (classical; here only the
   number 5 is checked).

**What is and is not from scratch.** The descent and the unit computation were derived and
written here. Taken from Mathlib and not re-proved: Minkowski's bound and the reduction of
"every ideal is principal" to small primes; how a prime splits in a cyclotomic field;
Dirichlet's unit theorem; basic facts about `ζ − 1`. The descent uses Dirichlet's theorem only
through the unit lemma, and the unit lemma uses it only for the upper bound `11⁵` (Q14).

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

New queue items from this round: Q12 to Q15.
