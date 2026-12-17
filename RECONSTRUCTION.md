# What could Fermat have believed?

The search for a proof with 17th-century tools stopped at exponent 10 (see `README.md`). This
note asks the other question: given what those tools actually do, exponent by exponent, what is
the most likely story behind "I have a truly marvelous proof"?

Three possibilities:

- **A.** He had a correct general proof, now lost.
- **B.** He had a detailed general proof that was wrong, and never knew.
- **C.** He had a method that worked on small exponents, believed for a while that it was
  general, and later saw that it was not.

Short answer: the mathematics points to C. A is not excluded, but nothing found here supports it.
B needs a failure that gives no warning, and inside Fermat's own toolkit the failure is loud.

Each claim below is tagged: **[Lean]** machine-checked in this repository, **[computed]** by a
script in `experiments/`, **[classical]** a known theorem recalled and not re-proved here,
**[history]** from the historical record (sources at the end).

## 1. The template

Fermat's one surviving proof (no right triangle with whole sides has square area, which settles
fourth powers) and the cube case both follow one pattern. Written for a prime exponent `p`:

1. **Factor.** `x^p + y^p = (x + y) · Q(x, y)`.
2. **Split.** The two factors share at most the factor `p`. Their product is a p-th power, so
   each factor is a p-th power, up to a power of `p`.
3. **Recognise a form.** `Q` is a value of a two-variable quadratic form:
   `4Q = Y² ± p·Z²`, where `Y` and `Z` are built from `x` and `y`.
4. **The lemma.** If a value `a² + N·b²` with `a, b` coprime is a p-th power, then the pair
   `(a, b)` is itself the p-th power of a pair, where pairs multiply by the rule that makes
   values multiply. So `Y` and `Z` are explicit polynomials in a smaller pair `(u, v)`.
5. **Close.** Feed that back into "`x + y` is a p-th power" and obtain a smaller solution of
   the same kind of equation. Repeat forever, which is impossible for positive whole numbers.

## 2. Scorecard

| Exponent | Steps 1–2 | Step 3: degree of `Y, Z` in `x, y` | Step 4: the lemma | Step 5: closes? |
|---|---|---|---|---|
| 3 | holds | `a² + 3b²`, degree 1 | holds | **yes** |
| 5 | holds | `a² − 5b²`, degree 2 | holds, but only up to an infinite family of units; needs an extra divisibility condition | **yes**, after a second layer of the same argument |
| 7 | holds | `a² + 7b²`, degree 3 | holds | **no** |
| 11 | holds | `a² + 11b²`, degree 5 | holds | **no** |
| 13 | holds | `a² − 13b²`, degree 6 | holds up to units | **no** |
| 23 | holds | `a² + 23b²`, degree 11 | holds for 23rd powers, although pairs no longer factor uniquely | **no** |
| every `p < 100,000` | holds | degree `(p−1)/2` | holds | |

Evidence:

- Steps 1–2 for **every** odd prime: **[Lean]** `Fermat.isCoprime_add_cof`, `Fermat.barlow`
  (`Fermat/Germain.lean`).
- Step 3: **[Lean]** for 3, 5, 7 (`form3`, `form5`, `form7` in `Fermat/Barriers.lean`);
  **[computed]** for every prime up to 31 (`experiments/reconstruction_forms.gp`). For 3, 5, 7
  the forms can be found by hand. The general rule was published by Gauss in 1801.
- Step 4: **[Lean]** for 5 (`Fermat.Five.key_lemma'`); for 3 it is the classical cube lemma.
  The lemma for the form attached to `p` holds whenever `p` does not divide that form's class
  number **[classical]**; no prime below 100,000 divides it **[computed]**.
- Step 5: **[Lean]** for 5 (`Fermat/Five/Descent.lean`); Mathlib has exponent 3 by a
  closely related route (the same form, handled as numbers `a + bω`). For 7 and beyond: no way to close was found (section 4). That is an
  absence of a method, not a proof that none exists. Since entries 33 and 35 there is more.
  **[Lean]** At 7 the three quantities that steps 1–4 turn into seventh powers (`x + y` and
  the two conjugate factors) satisfy no linear relation, in any degree
  (`Fermat.Seven.no_relation`); a descent of Fermat's shape is such a relation, and at 3 and
  5 it exists. **[Lean]** The descent does close when the cofactor is split into its
  `(p − 1)/2` real factors rather than two, and at 7 this is carried out on triples of whole
  numbers (`Fermat/Seven/Triple/`). So for step 5 as stated, 7 is now a proof that it does
  not close, together with the description of what closes instead.

So the first four steps survive for every exponent tested. The fifth works twice and then stops.

## 3. The lemma looks like a general principle, and is not

Step 4 is the step a reader accepts without noticing. It is true for `a² + b²`, `a² + 2b²`,
`a² + 3b²`, and it reads like a fact about forms. Tested on other forms
(`experiments/reconstruction_naive_lemma.py`) **[computed]**:

Read exactly as stated, the cube lemma fails for 21 of the 40 forms `a² + N·b²` with `N ≤ 40`.
Most of those failures are bookkeeping (even values, or pairs of half-integers). Read with every
repair a careful worker would add (squarefree `N`, value odd and prime to `N`, half-integer
pairs allowed), these remain:

| Exponent | Form | Smallest failure |
|---|---|---|
| 3 | `a² + 23b²` | `2² + 23·1² = 27 = 3³` |
| 3 | `a² + 26b²` | `1² + 26·1² = 27 = 3³` |
| 3 | `a² + 29b²` | `3² + 29·2² = 125 = 5³` |
| 3 | `a² + 31b²` | `1² + 31·2² = 125 = 5³` |
| 3 | `a² + 38b²` | `1² + 38·3² = 343 = 7³` |
| 5 | `a² + 47b²` | `14² + 47·1² = 243 = 3⁵` |
| 5 | `a² + 74b²` | `13² + 74·1² = 243 = 3⁵` |
| 5 | `a² + 79b²` | `53² + 79·2² = 3125 = 5⁵` |
| 5 | `a² + 86b²` | `157² + 86·20² = 59049 = 9⁵` |

In each line the pair on the left is coprime, the value is a perfect power, and the pair is not
that power of any pair. Three of them are **[Lean]** (`Fermat/Reconstruction.lean`:
`cube_lemma_fails_26`, `cube_lemma_fails_23`, `fifth_lemma_fails_47`). These are exactly the
forms whose class number is divisible by the exponent **[classical]**; nothing visible in the
form itself distinguishes `a² + 22b²` (lemma true) from `a² + 23b²` (lemma false).

Fermat met this kind of misbehaviour himself. `21 = 1² + 5·2²` is a value of `a² + 5b²`, but
its prime factors 3 and 7 are not **[Lean]** `five_anomaly`. He noticed that primes ending in 3
or 7 behave this way for the form `a² + 5b²`, and stated what he observed as a conjecture,
without a proof **[history]**.

**The surprise.** For the specific form that `x^p + y^p` produces, the lemma does *not* fail.
Pairs stop factoring uniquely at `p = 23, 31, 47, 59, 71, 79, 83, …` **[computed]**, but the
defect never has order `p`, so p-th powers are unaffected. Fermat could not have known that. He
would have assumed the lemma, and he would have been right to.

## 4. Where the template actually stops: step 5

- **Exponent 3.** `Y` and `Z` are linear in `x, y`. Knowing `(Y, Z)` as a cube of `(u, v)`
  gives `x` and `y` back as cubic expressions in `u, v`, and "`x + y` is a cube" becomes a
  product of three coprime terms being a cube. Each is a cube, and they satisfy the original
  equation with smaller numbers.
- **Exponent 5.** `Y` and `Z` are quadratic. They are linear in the two quantities `(x + y)²`
  and `xy`, and the second coordinate turns out to be a square of the quantity that has to be a
  fifth power. That coincidence lets the lemma be applied a second time, and the descent closes.
  The first complete proof dates from 1825.
- **Exponent 7.** `Y = (x + y)(2x² − 3xy + 2y²)` and `Z = xy(x − y)` are cubic. The lemma still
  returns them as explicit degree-7 polynomials in `(u, v)`, but getting `x` and `y` back means
  solving a cubic, and no equation of the original shape reappears. Exponent 7 was proved here
  by a different idea (the symmetry among `x, y, z`), which does not extend (`README.md`,
  routes F, G, I).
  The reason is now visible (`JOURNAL.md`, entry 33; `Fermat/Seven/Conjugates.lean`). The
  quantities that worked at 5 were `(x + y)²` and `xy`, and in them the cofactor of `x + y`
  is a form of degree `(p − 1)/2`: quadratic at 5, **cubic at 7**
  (`A³ − 7A²B + 14AB² − 7B³`). A form of degree 2 splits into two factors and pairs of
  integers carry them. A form of degree 3 splits into three, and they need numbers with three
  components. The pair form `a² + 7b²` exists at 7 as well, but it comes from a different
  symmetry and holds a third of the splitting; the coordinates of a seventh power of a pair
  still factor into cubic forms, which is the other two thirds showing through.
- **Exponent 11 and beyond.** Degree 5 and up. Same obstruction, and none of the other routes
  tried in this project gets through either.

This failure is not hidden. Anyone who tries to carry the template out for 5 sees that the
algebra does not close the way it does for 3. It took a new idea to rescue 5, and that idea is
specific to 5.

## 5. The version that fails silently

There is a second way to run the template: split `x^p + y^p` completely, into `p` linear
factors, using the p-th roots of unity (numbers with `p − 1` whole-number components). Then:

- Step 5 closes for every exponent where the lemmas hold **[Lean]**
  (`Fermat.Kummer.Setting.no_solution`, for any odd prime and any number system with unique
  factorisation and the lemma on units).
- Unique factorisation holds for `p ≤ 19` and fails at 23 **[computed]**; at 11 it is
  **[Lean]** (`Fermat.Eleven.pid`, and by division with remainder `Fermat.Zeta11.Z11.div_rem`).
- The lemma on units fails at 37, 59, 67, 101, 103, 131, 149, 157 **[computed]**, with the
  failing unit exhibited and certified at 37, 59, 67 (`experiments/path_h_certify.py`). That
  list equals the classical list of irregular primes below 160, obtained by a completely
  different criterion (`reconstruction_forms.gp`, part c) **[computed]**. At 11 the lemma is
  **[Lean]** (`Fermat.Eleven.Units.kummer_lemma`, `Fermat.Zeta11.Z11.kummer`); at 13, 17, 19
  and 23 it is **[Lean]** through Mathlib's number fields (`Fermat/Thirteen/Units.lean` and
  its siblings, instances of `Fermat.Kummer.UnitLemma.kummer_lemma`).

For 11 the whole version has been carried through, twice: **[Lean]**
`fermatLastTheoremEleven` and `fermatLastTheoremEleven'`. Doing so shows what it costs beyond
the new kind of number. The descent itself is short and uses nothing but divisibility. The two
lemmas are where the weight is, and neither is visible in the statement of the descent: to
someone running the template they look like routine facts about whole numbers.

The first proof took both lemmas from 19th-century theorems (Minkowski's bound, Dirichlet's
unit theorem). The second proves both with whole numbers only, on ten-component numbers
written as ten integers (`Fermat/Zeta11/`): division with remainder for unique factorisation,
and an explicit list of all units for the lemma on units. So nothing beyond whole numbers is
needed in principle. But the second proof is about 3,700 lines; its division step works with
no margin at all at 11 and by the same argument fails at 13; and it rests on two polynomial
identities with coefficients such as 3,605 and 64,000 that were found by linear programming.
None of that is a computation a 17th-century worker could have carried out or guessed.

For 13, 17 and 19 the whole version has been carried through with both lemmas borrowed:
**[Lean]** `Fermat.Thirteen.fermatLastTheorem`, `Fermat.Seventeen.fermatLastTheorem`,
`Fermat.Nineteen.fermatLastTheorem`, on Mathlib's number fields. Unique factorisation there
is not one argument but a list: Minkowski's bound (306, 13,254 and 105,933) and an explicit
generator for a prime factor of each of 5, 103 and 558 primes, found by machine. And 19 is
the last exponent where this version applies at all: from 23 on the numbers do not factor
uniquely **[recalled]**, and Kummer's own way around that (ideal numbers, regular primes) is a
further theory, not a longer computation.

Here the failure gives no warning at all: the argument reads the same at 37 as at 31. This is
the trap Lamé fell into in 1847 **[history]**. But it needs a kind of number that appears
nowhere in Fermat's writing, and first appears in this role in the 19th century.

## 6. The trade-off

| | Lemmas hold for every exponent? | Descent closes? | Within Fermat's toolkit? |
|---|---|---|---|
| Two-factor version (pairs) | Yes, as far as tested | Only for 3 and 5; at 7 provably not in Fermat's shape (entry 35) | Yes |
| Real-half version (`(p − 1)/2` components; entry 33) | No: the lemma on units breaks at 37 | Yes, where the lemmas hold; from whole numbers at 7 (triples), 13 (sextuples), 17 (octuples), 19 (nine components), 23 (eleven components), 29 (fourteen components) and 31 (fifteen components), through number fields for 13 to 31. At 37 it closes all the same (eighteen components, entry 45): the descent can choose among its relations, and an auxiliary prime, 149, shows that a usable pair always exists. That repair is checked prime by prime; it is not a lemma for every exponent. At 41 and 43, regular primes, on twenty and twenty-one components (entry 46): what limits the route there and beyond is the size of the table of primes for unique factorisation | Only at 5, where it is the two-factor version |
| Full-splitting version (`p − 1` components) | No: breaks at 37, and unique factorisation already at 23 | Yes, where the lemmas hold | No |

The real-half version is what the two-factor version becomes when the cofactor is split as
far as it splits over real quantities. It shows that the proof of 5 was the first case of a
general descent and not a coincidence, and that the step from 5 to 7 is the step from pairs
to triples, which is the step out of Fermat's toolkit.

No version found has all three. That is the precise sense in which the method "almost" works,
and why a general proof by it would have to contain something not found here.

## 7. What this says about Fermat

What the record shows **[history]**:

- The note was written in the margin of his own copy of Diophantus, probably in the late
  1630s. It became public only in 1670, five years after his death, when his son printed the
  annotations. The copy itself is lost.
- In the nearly thirty years of correspondence that followed, he never mentioned the general
  claim again. He posed the cube and fourth-power cases to others as challenges, repeatedly.
- In 1659 he wrote out for Carcavi a summary of what he had achieved by descent. The cube case
  is in it ("Il n'y a aucun cube divisible en deux cubes", *Œuvres de Fermat* II, pp. 431–436).
  The general theorem is not.
- He was capable of trusting a pattern too far. He believed that every number `2^(2^n) + 1` is
  prime, said so for years, and in the same 1659 summary implied that descent proves it. The
  fifth such number is divisible by 641.
- He was also capable of noticing where forms misbehave, as with `a² + 5b²` above.
- Gabriel Lamé announced a complete proof to the Paris Academy on 1 March 1847. It assumed
  unique factorisation where it fails. Euler's published proof of the cube case had a gap in
  the same place, in the lemma of step 4.

Against that record, the three possibilities:

- **A, a correct lost proof.** Nothing in this project points to one. Every route was pushed
  until it broke, and each break has a structural cause, not a shortage of effort. That is
  evidence, not a proof of absence.
- **B, a detailed wrong proof he believed all his life.** For this, the proof must fail without
  showing it. In his own toolkit the failure is at step 5, where it is impossible to miss once
  the algebra for 5 is attempted. The silent failure exists only in the full-splitting version,
  which he gives no sign of having. And a man who believed he held the proof would have had no
  reason to drop the claim.
- **C, a method believed general for a time.** Steps 1 and 2 really do hold for every exponent;
  step 4 really is true for the forms that arise. After fourth powers (and perhaps cubes), the
  natural expectation is that the rest is the same computation at greater length. A private
  note written at that moment, followed by an attempt on the next cases that did not close,
  followed by silence about the general claim and continued confidence about cubes and fourth
  powers, matches every item above.

C does not make him a liar, and it does not make him a man who lived with a mistake. It makes
the margin note a first reaction that he had no occasion to cross out, since nobody but him was
meant to read it. André Weil, who wrote a detailed historical study of Fermat's number theory,
came to the same view: that Fermat must briefly have convinced himself he had the
principle of a general proof (reported second-hand; exact wording not checked here).

What cannot be claimed: that this is what happened. The reconstruction shows that C needs no
unusual assumption and that B needs one. It does not show what was in his mind.

## Evidence index

| Item | Where |
|---|---|
| Steps 1–2 for every odd prime | `Fermat/Germain.lean` |
| Forms for 3, 5, 7 | `Fermat/Barriers.lean` |
| Lemma and full descent for 5 | `Fermat/Five/` |
| Counterexamples to the lemma; Fermat's `a² + 5b²` anomaly | `Fermat/Reconstruction.lean` |
| Forms up to 31; class numbers below 100,000; irregular primes | `experiments/reconstruction_forms.gp` |
| Search for failures of the lemma | `experiments/reconstruction_naive_lemma.py` |
| Full-splitting version: tests of the lemmas | `experiments/path_h_unit_lemma.py`, `path_h_certify.py` |
| Full-splitting version: the descent, and exponent 11 complete | `Fermat/Kummer/`, `Fermat/Eleven/` (first proof), `Fermat/Zeta11/` (whole numbers only) |
| The cofactor as a form of degree `(p − 1)/2`; what the pair form at 7 hides | `Fermat/Seven/Conjugates.lean` |
| No relation of Fermat's shape among the two-factor quantities at 7; other primes | `Fermat/Seven/NoRelation.lean`, `experiments/path_v_trinomial.gp` |
| Exponent 7 by the descent on triples of whole numbers | `Fermat/Seven/Triple/`, `experiments/path_u_three.py` |
| Exponent 13 by the descent on sextuples of whole numbers | `Fermat/Thirteen/Six/`, `experiments/path_w_*` |
| Exponent 17 by the descent on octuples of whole numbers; unique factorisation from Hermite's inequality | `Fermat/Seventeen/Eight/`, `Fermat/Lattice/`, `experiments/path_x_*` |
| Exponent 19 the same way on nine components; the units from a kernel search with one certificate per number | `Fermat/Nineteen/Nine/`, `tools/gen_nine_units.py`, `experiments/path_x_units19.py` |
| Exponent 23 on eleven components; the lemma on units without a list of all units (saturation at 23) | `Fermat/TwentyThree/Eleven/`, `Fermat/Kummer/Saturation.lean`, `experiments/path_y_saturation.py` |
| Exponent 29 on fourteen components; 68,077 primes with norms certified from residues | `Fermat/TwentyNine/Fourteen/`, `tools/gen_fourteen_primes.py`, `experiments/path_z_balanced.gp` |
| Exponent 31 on fifteen components, the same way with 565,639 primes | `Fermat/ThirtyOne/Fifteen/`, `tools/gen_fifteen_*.py` |
| Exponent 37, the first irregular prime, on eighteen components: a choice among the relations of the descent, an auxiliary prime, and a count of short numbers | `Fermat/ThirtySeven/Eighteen/`, `Fermat/Kummer/RealDescentPair.lean`, `AuxPrime.lean`, `Fermat/Lattice/Pigeonhole.lean` |
| Exponents 41 and 43 on twenty and twenty-one components; unique factorisation from a weighted count of short numbers | `Fermat/FortyOne/Twenty/`, `Fermat/FortyThree/TwentyOne/`, `Fermat/Lattice/Blichfeldt.lean`, `experiments/path_ac_blichfeldt.py` |
| Real-half version: the descent, and exponents 23, 29, 31 | `Fermat/Kummer/RealDescent.lean`, `RealCyclotomic.lean`, `Fermat/TwentyThree/`, `Fermat/TwentyNine/`, `Fermat/ThirtyOne/` |

Historical sources consulted:

- Fermat's 1659 summary to Carcavi and his claims about `2^(2^n) + 1`:
  <https://mathpages.com/home/kmath195/kmath195.htm>, <https://arxiv.org/pdf/0902.3623>
- His conjecture on `a² + 5b²`: <https://arxiv.org/pdf/math/0606547>
- Lamé, Liouville and Kummer in 1847: <https://mathpages.com/home/kmath447.htm>,
  <https://mathshistory.st-andrews.ac.uk/HistTopics/Fermat's_last_theorem/>
- Weil's view, as reported: <https://philarchive.org/archive/ANAAEP>
