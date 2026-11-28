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

- Proved and machine-checked: every exponent from 3 to 10; Case I (no variable divisible by
  the exponent) for every prime exponent below 100.
- Exact remaining gap, as a Lean theorem: Case II for primes from 11 to 97, and everything
  from 100 up (`fermatLastTheorem_of_gap_from_eleven`).
- First open exponent: **11**.

## Queue of open directions

Status: `open`, `active`, `parked` (with reason), `done`.

| # | Direction | Status |
|---|---|---|
| Q1 | Push the Lean-verified Case I range past 100, using a certificate that checks only the `2k` relevant residues instead of all of them | active |
| Q2 | Sophie Germain's larger plan: every auxiliary prime with the first property divides `xyz`, in both cases. For each exponent, find all such primes and turn them into a Lean-checked lower bound on any counterexample | open |
| Q3 | Exponent 11 through numbers with ten whole-number components, derived from scratch and formalised step by step (number system, norm, factorisation, units, descent) | open |
| Q4 | The two-factor descent at exponent 7: either find a way to close it or prove a precise statement of why it cannot | open |
| Q5 | Does an auxiliary prime exist for every exponent? Statistics on the smallest one up to 100,000 exist; look for structure, or a proof for families of exponents | open |
| Q6 | Other equations within reach of the same tools (for instance `x⁴ + y⁴ = z²`, `x³ + y³ = 2z³`, `x⁵ + y⁵ = 2z⁵`), to map the true range of the method | open |
| Q7 | Confirm from primary texts: the content of Fermat's 1659 summary to Carcavi, and Weil's wording | open |
| Q8 | Plain-language write-up of the exponent 7 proof | open |
| Q9 | Check whether an integers-only Lean proof of exponent 7 already exists elsewhere | open |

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
