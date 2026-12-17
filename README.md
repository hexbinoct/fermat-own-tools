# Fermat's Last Theorem with Fermat's own tools

An attempt to get as far as possible toward `x^n + y^n = z^n` having no solutions (n ≥ 3)
using only techniques available in the 17th century: factorisation, coprimality, the little
theorem, infinite descent, composition of forms, symmetric functions. Everything claimed as
proved is checked by Lean 4 + Mathlib (`lake build`, no `sorry`, standard axioms only).
"Integers only" is itself checked: `tools/Audit.lean` lists what each proof depends on, and the
proof of every exponent from 3 to 10 reaches no real numbers, no rational numbers, no number
fields and no rings of algebraic numbers; the same holds, apart from the rationals in one
bridge lemma, for Case I and Germain's lists (`JOURNAL.md`, entries 20 and 24).

**Status with Fermat's tools: proved for every exponent from 3 to 10** (and every multiple of
3, 4, 5, 7), with the project's own proofs for 3, 4, 5 and 7.
Case I is proved for every prime exponent below 1,000,000, and for every exponent `p` such that
`2kp + 1` is prime for some `k ≤ 22` not divisible by 3.
No proof of the full theorem was found.

**Why the two-factor proof of 5 does not extend to 7, and what does.** The classical proofs
of 3 and 5 split `x^p + y^p` into `x + y` and two conjugate factors, and descend through a
linear relation between the three. At 7 the three quantities that this produces satisfy no
linear relation, in any degree: that is a theorem here (`Fermat.Seven.no_relation`). A
relation does exist between the three *real* factors `(x + y)² − c·xy`, which need numbers
with three components. With those, built from whole numbers as triples with an explicit
multiplication, the descent closes: exponent 7 has a second proof (`Fermat/Seven/Triple/`),
audited free of real numbers, number fields and polynomials. Triples are not among Fermat's
tools; pairs were.

**Exponent 11 is also proved and machine-checked, but not with Fermat's tools.** It goes
through numbers with ten whole-number components (built from an 11th root of unity), a kind of
number that first appears in the 19th century, and needs two facts about them: unique
factorisation, and a lemma on units. There are two proofs here. The first takes both facts
from Mathlib's theory of number fields (Minkowski's bound, Dirichlet's unit theorem). The
second builds the ten-component numbers from nothing as ten integers with an explicit
product, and proves both facts with whole numbers only: division with remainder, and an
explicit list of all units. The audit finds no real numbers and no number fields under the
second proof. With it every exponent from 3 to 12 is done.

**Exponent 13 is proved from numbers built from whole numbers as well** (`Fermat/Thirteen/Six/`):
sextuples of integers with an explicit multiplication, on which the descent on the real
half is run. Division with remainder, which the method of 11 could not reach at 13, comes
from a certificate of 70,823 inequalities that the Lean kernel evaluates: the trace form is
weighted by units. All units are found by a reduction identity, and the lemma on units by a
logarithm cut at degree 5. The audit finds no real numbers, no number fields and no
polynomials under it. With it every exponent from 3 to 16 is done by proofs built from
whole numbers.

**Exponent 17 is proved from numbers built from whole numbers too** (`Fermat/Seventeen/Eight/`):
eight integers with an explicit multiplication. Here unique factorisation does not come from
division with remainder. It comes from Hermite's inequality (1850), which finds a short
vector in every lattice by a descent on whole numbers and takes the place of Minkowski's
bound (`Fermat/Lattice/`): every ideal is principal as soon as the maximal ideals with at
most 277 residues are, and for those eight explicit numbers suffice (for the primes 2, 13,
67, 101, 103, 137, 239, 271). All units are found by a reduction identity and a search over
9,078 numbers that the kernel runs in about a minute; the lemma on units by a logarithm cut
at degree 7. The audit finds no real numbers and no number fields under it; it reports the
bookkeeping of ideals and their indices. With it every exponent from 3 to 18 is done by
proofs built from whole numbers. The same route gives a second proof of unique
factorisation at 13 that needs no certificate at all.

**Exponent 19 is proved from numbers built from whole numbers as well** (`Fermat/Nineteen/Nine/`):
nine integers with an explicit multiplication, by the same route (Hermite's bound 1174, 21
numbers of prescribed norm). The list of all units needed a search over 298,418 numbers.
The kernel does not compute their norms: each number comes with a small certificate, for
most of them a prime `q` and a root modulo `q` that define a homomorphism under which the
number goes to zero, and the kernel checks the 298,418 certificates in about four minutes.
With it every exponent from 3 to 22 is done by proofs built from whole numbers. At 23 this
method stops: the same search would have tens of billions of numbers (estimated).

**Exponent 23 is proved from numbers built from whole numbers too**
(`Fermat/TwentyThree/Eleven/`): eleven integers with an explicit multiplication. The list of
all units turned out not to be needed. The descent uses the units through one lemma (a unit
that is a whole number modulo 23 is a 23rd power), and that follows from three smaller
facts about the group of known units (`Fermat/Kummer/Saturation.lean`): every unit has a
power in it (one identity and the pigeonhole principle), a known unit that is a 23rd power
is the 23rd power of a known unit (ten homomorphisms to the whole numbers modulo 47 and a
matrix that is invertible modulo 23), and the logarithm lemma as before. Unique
factorisation comes from Hermite's inequality again (bound 32,869; a table of 318 numbers of
prescribed norm, checked by the kernel). The audit finds no real numbers and no number
fields under it. With it every exponent from 3 to 28 is done by proofs built from whole
numbers. The idea is classical; it was the project's own plan that had asked for more than
the proof uses.

**Exponent 29 is proved from numbers built from whole numbers as well**
(`Fermat/TwentyNine/Fourteen/`): fourteen integers with an explicit multiplication, by the
same route. Here Hermite's bound is 14,702,908, which leaves 68,077 primes (and 42 prime
powers), each needing a number of that norm. The numbers come from a search by lattice
reduction. Their norms are not computed by multiplying: the kernel checks each norm
through its residues modulo two auxiliary primes (products of fourteen linear forms) and a
bound from the trace form, about a millisecond per prime, two minutes for the whole table.
With it every exponent from 3 to 30 is done by proofs built from whole numbers. This too is
classical (the modular computation of a norm); what it changed is the cost.

**Exponent 31 is proved from numbers built from whole numbers too**
(`Fermat/ThirtyOne/Fifteen/`): fifteen integers with an explicit multiplication, by the route
of 29 with other numbers. Hermite's bound is 150,706,188 and the table has 565,639 primes;
the kernel checks it in twelve minutes of processor time. With it **every exponent from 3
to 36 is done by proofs built from whole numbers**: every exponent this project has proved
at all up to that point. The proofs through Mathlib's number fields described further down
remain as independent proofs; they stop at 36.

**Exponent 37, the first irregular prime, is proved from numbers built from whole numbers**
(`Fermat/ThirtySeven/Eighteen/`): eighteen integers with an explicit multiplication. Two
things had to change against 23, 29 and 31.

- *The lemma on units is false at 37.* A unit that is a whole number modulo 37 is a power of
  one exceptional unit times a 37th power, and no more. But a step of the descent has
  eighteen relations to choose from and needs only two of them whose units differ by a 37th
  power (`Fermat/Kummer/RealDescentPair.lean`). Modulo the auxiliary prime 149, in which the
  exceptional unit is not a 37th power residue, such a pair exists in all but 3 of 150
  cases, and a second homomorphism modulo 149 excludes those 3
  (`Fermat/Kummer/AuxPrime.lean`, `Fermat/ThirtySeven/Eighteen/Pair.lean`). The idea of an
  auxiliary prime here is Vandiver's (recalled); the argument was derived in this project
  and has not been compared with the literature.
- *Hermite's bound is 389,112,747,916 at 37*, out of reach of a table. Counting the numbers
  with small trace form exactly, and the pigeonhole principle, give a number of small norm
  in every ideal whose index lies between 412,059,375 and Hermite's bound
  (`Fermat/Lattice/Pigeonhole.lean`); so the table has to reach 412,059,375 only: 1,219,163
  primes and 152 prime powers, 43 minutes of processor time for the kernel. This is
  Minkowski's argument for a ball with a count in place of the volume; classical in
  substance.

With it every exponent from 3 to 40 is done by proofs built from whole numbers.

**Exponents 41 and 43 are proved from numbers built from whole numbers as well**
(`Fermat/FortyOne/Twenty/`, `Fermat/FortyThree/TwentyOne/`): twenty and twenty-one integers
with an explicit multiplication. Both are regular primes, so the descent and the lemma on
units are those of 29 and 31. What was missing was unique factorisation: Hermite's bound
is 1.5·10¹⁴ at 41 and 3.7·10¹⁵ at 43, and the count of 37 would still ask for a table up to
nine billion at 41. The count of 37 finds *two* short numbers in one residue class of an
ideal, and their difference can be four times as large as they are. A count with weights
finds a class in which *many* short numbers lie close to zero on average, and then some
difference is at most twice as large (`Fermat/Lattice/Blichfeldt.lean`). That brings the
tables down to 92,226,135 (266,871 primes) and 348,111,258 (891,131 primes): ten and
thirty-six minutes of processor time for the kernel, less than the table of 37. This is
Blichfeldt's averaging argument for sphere packings (recalled), with exact counts in place
of volumes; classical in substance. It comes within a factor two of Minkowski's bound.

With it **every exponent from 3 to 46 is done by proofs built from whole numbers**. The
audit finds nothing foreign under any of it.

**Exponents 13, 17 and 19 are proved and machine-checked as well, with borrowed theorems
only.** They go the same way as the first proof of 11, on Mathlib's number fields: unique
factorisation from Minkowski's bound and an explicit generator for one prime factor of each
small prime (5 primes at 13, 103 at 17, 558 at 19), the lemma on units from Dirichlet's unit
theorem and one matrix per exponent. Real numbers and number fields are under these proofs.
With them every exponent from 3 to 22 is done. This route ends at 19, because from 23 on the
numbers built from a root of unity no longer factor uniquely.

**Exponents 23, 29 and 31 are proved and machine-checked too, again with borrowed theorems.**
They use a descent that stays inside the real half of those numbers (the ones built from
`ζ + 1/ζ`, with `(p − 1)/2` components). The real half does factor uniquely at 23, 29 and 31,
and that is all the descent needs. The cost drops accordingly: 12 primes need a generator at
23, 208 at 29, 543 at 31. The descent came out of asking why the two-factor proof of 5 does
not extend to 7: the proof of 5 is this descent with two real factors, and at 7 there are
three. It is classical in substance (Kummer's proof in the real subfield). With it every
exponent from 3 to 36 is done. This route ends at 31: 37 is the first irregular prime and the
lemma on units fails there.

**The first open exponent is 47.** It is a regular prime, so the descent is that of 43; what
is missing is unique factorisation for its twenty-three-component numbers, and the obstacle
is size: the weighted count asks for a table up to 5,254,634,083 there (computed), about
10.7 million primes, nine times the table of 37, and no other weight does better with this
argument (worked out on paper). Minkowski's own bound would ask for about six million. The
proofs through Mathlib's number fields stop at 36. With Fermat's tools alone the first open
exponent is still 11.

What the results suggest about Fermat's own claim is in [`RECONSTRUCTION.md`](RECONSTRUCTION.md).
The work is ongoing; every round, including the failures, is logged in [`JOURNAL.md`](JOURNAL.md),
and what is still to be tried is listed in [`QUEUE.md`](QUEUE.md). A less formal log of each
run, written for readers who will not open the Lean files, is published from [`docs/`](docs/)
at <https://hexbinoct.github.io/fermat-own-tools/>.

This project was carried out with an AI assistant (Claude). The Lean proofs are checked by the
Lean kernel and do not depend on trusting how they were written; the experiments and the
historical discussion should be read with ordinary care.

## What is machine-checked

| Statement | Where |
|---|---|
| **Exponent 3**, complete, integers only (the form `a² + 3b²`) | `Fermat/Three/Descent.lean` `fermatLastTheoremThree'` |
| **Exponent 4**, by Fermat's own theorem: `x⁴ − y⁴ = z²` has no solutions, the area of a right triangle is never a square | `Fermat/Other/FourMinus.lean` `not_fourMinus`, `fermat_right_triangle`, `fermatLastTheoremFor_four` |
| **Exponent 5**, complete, integers only (pairs of integers and the form `a² + ab − b²`) | `Fermat/Five/PlainDescent.lean` `fermatLastTheoremFive'` (first version, with a ring structure for the pairs: `Fermat/Five/Descent.lean`) |
| **Exponent 7**, complete, integers only | `Fermat/Seven/Quartic.lean` `fermatLastTheoremSeven` |
| **Exponent 7 a second time**, by the descent on triples of whole numbers (three-component numbers built from scratch; no real numbers, no number fields, no polynomials) | `Fermat/Seven/Triple/Main.lean` `caseII_seven_triples`, `fermatLastTheoremSeven_triples` |
| Triples of integers with the multiplication of `ζ^k + ζ^(−k)` (7th roots of unity): division with remainder; all units `±t₁^a t₂^b`; a unit congruent to a whole number modulo 7 is a seventh power | `Fermat/Seven/Triple/Euclid.lean` `div_rem`, `Fermat/Seven/Triple/Units.lean` `unit_eq`, `kummer` |
| **At 7 the two-factor quantities** `x + y`, `P`, `P̄` **satisfy no relation** `c₁M₁ + c₂M₂ + c₃M₃ = 0` between three different products of their powers of equal degree | `Fermat/Seven/NoRelation.lean` `no_relation` |
| The inequality `N(x + y)^p ≤ N(2)^(p−1)·N(x^p + y^p)` for odd `p` in any commutative ring with conjugations and a nonnegative trace form (sums of squares; no real numbers) | `Fermat/Kummer/Conjugations.lean` `Conjugations.natAbs_N_add_pow_le` |
| Every exponent 3 ≤ n ≤ 10, integers only | `Fermat/Frontier.lean` `fermatLastTheoremFor_le_ten` |
| **Exponent 11**, complete, by Kummer's route on ten-component numbers built from whole numbers (not Fermat's tools; no real numbers, no number fields) | `Fermat/Zeta11/Eleven.lean` `fermatLastTheoremEleven'` |
| Exponent 11, first proof, through Mathlib's number fields | `Fermat/Eleven/Main.lean` `fermatLastTheoremEleven` |
| Every exponent 3 ≤ n ≤ 12 | `Fermat/Eleven/Frontier.lean` `fermatLastTheoremFor_le_twelve` |
| Numbers with ten whole-number components (11th roots of unity), built from scratch: **division with remainder**, hence unique factorisation | `Fermat/Zeta11/Euclid.lean` `Z11.div_rem` |
| **All units** of the ten-component numbers: `±ζ^k·η₂^a·η₃^b·η₄^c·η₅^d` with four explicit units `η` | `Fermat/Zeta11/Units.lean` `Z11.unit_form` (real units: `Fermat/Zeta11/RealUnits.lean` `R5.real_unit_eq`) |
| The unit lemma at 11 on those numbers: a unit congruent to a whole number modulo 11 is an 11th power | `Fermat/Zeta11/Units.lean` `Z11.kummer` |
| **Exponent 13**, complete, by the descent on sextuples of whole numbers (six-component numbers built from scratch; no real numbers, no number fields, no polynomials) | `Fermat/Thirteen/Six/Main.lean` `caseII_thirteen_six`, `fermatLastTheoremThirteen_six` |
| Every exponent 3 ≤ n ≤ 16 by proofs built from whole numbers; the gap for such proofs: Case II for primes 17 ≤ p < 1,000,000, everything for p ≥ 1,000,000 | `Fermat/Thirteen/Six/Frontier.lean` `fermatLastTheoremFor_le_sixteen`, `fermatLastTheorem_of_gap_17_1000000` |
| Sextuples of integers with the multiplication of `ζ^k + ζ^(−k)` (13th roots of unity): **division with remainder** (from a kernel-checked certificate in which units weight the trace form), hence unique factorisation | `Fermat/Thirteen/Six/Euclid.lean` `div_rem`; certificate `CellUnits.lean`, `Cells1.lean` … `Cells16.lean`; check `CellCheck.lean` |
| **All units** of the sextuples: `±η₂^a η₃^b η₄^c η₅^d η₆^e`; a unit congruent to a whole number modulo 13 is a 13th power (truncated logarithm) | `Fermat/Thirteen/Six/Units.lean` `unit_eq`, `Fermat/Thirteen/Six/Kummer.lean` `kummer` |
| The inequality of the means for three and for six sums of squares, in any commutative ring | `Fermat/Kummer/AmGm.lean` `isSumSq_amgm_three`, `isSumSq_amgm_six` |
| **Exponent 17**, complete, by the descent on octuples of whole numbers (eight-component numbers built from scratch; no real numbers, no number fields, no polynomials) | `Fermat/Seventeen/Eight/Main.lean` `caseII_seventeen_eight`, `fermatLastTheoremSeventeen_eight` |
| Every exponent 3 ≤ n ≤ 18 by proofs built from whole numbers; the gap for such proofs: Case II for primes 19 ≤ p < 1,000,000, everything for p ≥ 1,000,000 | `Fermat/Seventeen/Eight/Frontier.lean` `fermatLastTheoremFor_le_eighteen`, `fermatLastTheorem_of_gap_19_1000000` |
| **Exponent 19**, complete, by the descent on nine integers with an explicit multiplication (no real numbers, no number fields, no polynomials) | `Fermat/Nineteen/Nine/Main.lean` `caseII_nineteen_nine`, `fermatLastTheoremNineteen_nine` |
| Every exponent 3 ≤ n ≤ 46 by proofs built from whole numbers; the gap for such proofs: Case II for primes 47 ≤ p < 1,000,000, everything for p ≥ 1,000,000 | `Fermat/FortyThree/TwentyOne/Frontier.lean` `fermatLastTheoremFor_le_fortySix_whole`, `fermatLastTheorem_of_gap_47_1000000_whole` (up to 42: `Fermat/FortyOne/Twenty/Frontier.lean`; up to 40: `Fermat/ThirtySeven/Eighteen/Frontier.lean` `fermatLastTheoremFor_le_forty_whole`, `fermatLastTheorem_of_gap_41_1000000_whole`; up to 36: `Fermat/ThirtyOne/Fifteen/Frontier.lean`; up to 30: `Fermat/TwentyNine/Fourteen/Frontier.lean`; up to 28: `Fermat/TwentyThree/Eleven/Frontier.lean`; up to 22: `Fermat/Nineteen/Nine/Frontier.lean`) |
| The nine-component numbers (19th roots of unity): **every ideal is principal** (bound 1174, 21 numbers); **all units** are `±η₂^(a₂)⋯η₉^(a₉)` (kernel search over 298,418 numbers with a certificate each); the unit lemma | `Fermat/Nineteen/Nine/Principal.lean`, `Units.lean` `unit_eq` (search: `UnitCheck.lean`, `UnitTab*.lean`), `Kummer.lean` `kummer` |
| A recurrence `τ_(n+2) = r·τ_(n+1) − τ_n` that closes up after nine steps gives a ring homomorphism from the nine-component numbers to any commutative ring (used modulo `q` to certify non-units) | `Fermat/Nineteen/Nine/Units.lean` `tauSeq_mul`, `phi_mul`, `not_isUnit_of_homOK` |
| **Exponent 23**, complete, by the descent on eleven integers with an explicit multiplication (no real numbers, no number fields, no polynomials) | `Fermat/TwentyThree/Eleven/Main.lean` `caseII_twentyThree_eleven`, `fermatLastTheoremTwentyThree_eleven` |
| The lemma on units from saturation, in any commutative ring: if every unit has a power in a subgroup `C`, a `p`-th power in `C` is a `p`-th power of an element of `C`, the lemma holds on `C`, and 1 is the only `p`-th root of 1, then a unit that is a whole number modulo `p` is a `p`-th power. With the two tools for the hypotheses: finitely many classes give torsion; characters modulo auxiliary primes give saturation | `Fermat/Kummer/Saturation.lean` `kummer_of_saturated`, `exists_pow_mem_of_finite`, `saturated_of_characters`, `eq_one_of_pow_prime_eq_one` |
| The eleven-component numbers (23rd roots of unity): **every ideal is principal** (bound 32,869, a table of 318 numbers of prescribed norm); every unit has a power among the known units; a known unit that is a 23rd power is the 23rd power of a known unit (ten characters modulo 47); the unit lemma. Not proved, not needed: that the known units are all units | `Fermat/TwentyThree/Eleven/Principal.lean` (table: `PrimeTab.lean`), `Units.lean` `htors`, `hsat`, `hroot`, `Kummer.lean` `hlog`, `kummer` |
| The inequality of the means for eleven sums of squares, by Cauchy's step backwards from sixteen | `Fermat/Kummer/AmGmEleven.lean` `isSumSq_amgm_sixteen`, `isSumSq_amgm_eleven` |
| **Exponent 29**, complete, by the descent on fourteen integers with an explicit multiplication (no real numbers, no number fields, no polynomials) | `Fermat/TwentyNine/Fourteen/Main.lean` `caseII_twentyNine_fourteen`, `fermatLastTheoremTwentyNine_fourteen` |
| The fourteen-component numbers (29th roots of unity): **every ideal is principal** (bound 14,702,908; 68,077 primes and 42 prime powers); the lemma on units by saturation (thirteen characters modulo 59 and 233) | `Fermat/TwentyNine/Fourteen/Principal.lean`, `Units.lean`, `Kummer.lean` `kummer` |
| The norm of a fourteen-component number from its residues modulo two auxiliary primes and a bound from the trace form, as a check on natural numbers that the kernel runs in a millisecond; and the walk that shows the table holds every prime `≡ ±1 (mod 29)` up to the bound | `Fermat/TwentyNine/Fourteen/PrimeCheck.lean` `normIs`, `walk`, `cover_of_walk`; `PrimeTab01 … PrimeTab15.lean`; `PrimeCover.lean` `cover`; soundness: `Principal.lean` `normIs_sound` |
| **Exponent 31**, complete, by the descent on fifteen integers with an explicit multiplication (no real numbers, no number fields, no polynomials) | `Fermat/ThirtyOne/Fifteen/Main.lean` `caseII_thirtyOne_fifteen`, `fermatLastTheoremThirtyOne_fifteen` |
| The fifteen-component numbers (31st roots of unity): **every ideal is principal** (bound 150,706,188; 565,639 primes and 19 prime powers, norms certified from residues); the lemma on units by saturation (fourteen characters modulo 311) | `Fermat/ThirtyOne/Fifteen/Principal.lean` (`normIs_sound`; table: `PrimeCheck.lean`, `PrimeTab001 … PrimeTab118.lean`, `PrimeCover.lean`), `Units.lean`, `Kummer.lean` `kummer` |
| **Exponent 37** (the first irregular prime), complete, by the descent on eighteen integers with an explicit multiplication (no real numbers, no number fields, no polynomials) | `Fermat/ThirtySeven/Eighteen/Frontier.lean` `caseII_thirtySeven_eighteen`, `fermatLastTheoremThirtySeven_eighteen`; with unique factorisation as a hypothesis: `Main.lean` `fermatLastTheoremThirtySeven_of_principal` |
| The descent on the real numbers with a choice among its `(p − 1)/2` relations in place of the lemma on units (the lemma on units implies the new hypothesis) | `Fermat/Kummer/RealDescentPair.lean` `RealPairSetting`, `RealPairSetting.caseII`, `RealSetting.toPair` |
| A unit that is a whole number modulo `p` is a power of one unit `E` times a `p`-th power, from saturation and a logarithm with a kernel of dimension one; and then an auxiliary prime in which `E` is not a `p`-th power residue, with two homomorphisms and three finite tables, picks two relations of the descent whose units differ by a `p`-th power | `Fermat/Kummer/SaturationIrregular.lean` `kummer_of_saturated_mod`; `Fermat/Kummer/AuxPrime.lean` `pair_of_two_views` |
| The eighteen-component numbers (37th roots of unity): every unit has a power among the known units, saturation at 37 (seventeen characters modulo 149), and a unit that is a whole number modulo 37 is `Eu^a·v³⁷` for the explicit unit `Eu`; the pair, with the auxiliary prime 149 | `Fermat/ThirtySeven/Eighteen/Units.lean` `htors`, `hsat`, `hroot`, `Kummer.lean` `hlog_mod`, `kummer_mod`, `Pair.lean` `pair` |
| The eighteen-component numbers: **every ideal is principal** (the table reaches 412,059,375: 1,219,163 primes and 152 prime powers; between that and Hermite's bound 389,112,747,916 a count of short numbers) | `Fermat/ThirtySeven/Eighteen/Principal.lean` `isPrincipal_of_cardQuot_le`, `isPrincipal_of_cardQuot_le_hermite`, the instance (table: `PrimeCheck.lean`, `PrimeTab001 … PrimeTab254.lean`, `PrimeCover.lean`) |
| Pigeonhole in an ideal: if more numbers have trace form at most `r` than the ideal has residues, it contains a nonzero number of trace form at most `4r`; with a chain of radii, the maximal ideals between the reach of a table and a larger bound are principal. The exact number of integer vectors with given sum of squares and sum, as digits of a power of one large number | `Fermat/Lattice/Pigeonhole.lean` `exists_sub_mem_of_cardQuot_lt`, `isPrincipal_maximal_of_levels`, `theta_pow_digit`, `exists_short_finset` |
| **Exponents 41 and 43**, complete, by the descent on twenty and on twenty-one integers with an explicit multiplication (no real numbers, no number fields, no polynomials) | `Fermat/FortyOne/Twenty/Main.lean` `caseII_fortyOne_twenty`, `fermatLastTheoremFortyOne_twenty`; `Fermat/FortyThree/TwentyOne/Main.lean` `caseII_fortyThree_twentyOne`, `fermatLastTheoremFortyThree_twentyOne` |
| The twenty-component numbers (41st roots of unity): **every ideal is principal** (the table reaches 92,226,135: 266,871 primes, one more just above, and 69 prime powers; between that and Hermite's bound 151,470,012,057,424 a weighted count of short numbers, 469 radii); the lemma on units by saturation (nineteen characters modulo 83) | `Fermat/FortyOne/Twenty/Principal.lean` `isPrincipal_of_cardQuot_le`, `isPrincipal_of_cardQuot_le_hermite`, the instance (table: `PrimeCheck.lean`, `PrimeTab01 … PrimeTab56.lean`, `PrimeCover.lean`), `Units.lean` `htors`, `hsat`, `hroot`, `Kummer.lean` `kummer` |
| The twenty-one-component numbers (43rd roots of unity): **every ideal is principal** (the table reaches 348,111,258: 891,131 primes and 13 prime powers; between that and Hermite's bound 3,714,918,624,545,411 a weighted count, 545 radii); the lemma on units by saturation (nineteen characters modulo 173 and one modulo 431) | `Fermat/FortyThree/TwentyOne/Principal.lean` (same names; table: `PrimeCheck.lean`, `PrimeTab001 … PrimeTab186.lean`, `PrimeCover.lean`), `Units.lean`, `Kummer.lean` `kummer` |
| Many points in one class: if the weights `ρ − T(x)` of the numbers with trace form below `ρ` add up to more than `ρ` times the number of residues of an ideal, the ideal contains a nonzero number of trace form below `2ρ`; with a chain of radii, the maximal ideals between the reach of a table and a larger bound are principal. The weight computed by the kernel as digits of one power (even and odd number of components). Classical (Blichfeldt's averaging argument) | `Fermat/Lattice/Blichfeldt.lean` `exists_pair_of_weight`, `isPrincipal_of_weighted_short`, `isPrincipal_maximal_of_wlevels`, `weightLB`, `exists_weighted_finset_of_levels` |
| **Hermite's inequality**: a positive symmetric integer matrix of size `n` takes a positive value `m` with `m^n ≤ (4/3)^(n(n−1)/2)·det` (whole numbers only; classical, 1850) | `Fermat/Lattice/Hermite.lean` `hermite` |
| A ring with `n` components over the whole numbers is a principal ideal ring as soon as its maximal ideals with at most `M` residues are principal, `M` from Hermite's inequality (no Minkowski bound, no Dedekind domains) | `Fermat/Lattice/Principal.lean` `isPrincipalIdealRing_of_short'` |
| Octuples of integers with the multiplication of `ζ^k + ζ^(−k)` (17th roots of unity): **every ideal is principal** (bound 277, eight primes) | `Fermat/Seventeen/Eight/Principal.lean` |
| **All units** of the octuples: `±η₂^(a₂)⋯η₈^(a₈)`; a unit congruent to a whole number modulo 17 is a 17th power | `Fermat/Seventeen/Eight/Units.lean` `unit_eq` (kernel search: `UnitCheck.lean`, `UnitTab*.lean`), `Fermat/Seventeen/Eight/Kummer.lean` `kummer` |
| Exponent 13 on sextuples a second time, with unique factorisation from Hermite's inequality (bound 24, no certificate) | `Fermat/Thirteen/Six/Principal.lean`, `Fermat/Thirteen/Six/MainHermite.lean` `caseII_thirteen_six_hermite` |
| The inequality of the means for two, four and eight sums of squares | `Fermat/Kummer/AmGmEight.lean` `isSumSq_amgm_eight` |
| **Exponents 13, 17, 19**, complete, by Kummer's route through Mathlib's number fields (not Fermat's tools; real numbers and number fields underneath) | `Fermat/Thirteen/Main.lean`, `Fermat/Seventeen/Main.lean`, `Fermat/Nineteen/Main.lean`: `fermatLastTheorem` in each |
| Every exponent 3 ≤ n ≤ 22 | `Fermat/Nineteen/Frontier.lean` `fermatLastTheoremFor_le_twentyTwo` |
| Exact remaining gap: Case II for primes 23 ≤ p < 1,000,000, everything for p ≥ 1,000,000 | `Fermat/Nineteen/Frontier.lean` `fermatLastTheorem_of_gap_23_1000000` (resting only on proofs built from whole numbers, from 13 on: `Fermat/Gap.lean` `fermatLastTheorem_of_gap_13_1000000`; without exponent 11, from 11 on: `Fermat/CaseIMillion/Below1000000.lean` `fermatLastTheorem_of_gap_1000000`) |
| **Exponents 23, 29, 31**, complete, by the descent on the real numbers built from `ζ + 1/ζ` (not Fermat's tools; real numbers and number fields underneath) | `Fermat/TwentyThree/RealMain.lean`, `Fermat/TwentyNine/RealMain.lean`, `Fermat/ThirtyOne/RealMain.lean`: `fermatLastTheorem` in each |
| Exponents 13, 17, 19 a second time, by the same descent (0, 1 and 2 primes need a generator instead of 5, 103 and 558) | `Fermat/Thirteen/RealMain.lean`, `Fermat/Seventeen/RealMain.lean`, `Fermat/Nineteen/RealMain.lean`: `fermatLastTheorem'` in each |
| Every exponent 3 ≤ n ≤ 36 | `Fermat/ThirtyOne/Frontier.lean` `fermatLastTheoremFor_le_thirtySix` |
| Exact remaining gap, with everything proved here: Case II for primes 37 ≤ p < 1,000,000, everything for p ≥ 1,000,000 | `Fermat/ThirtyOne/Frontier.lean` `fermatLastTheorem_of_gap_37_1000000` |
| The descent on the real half, for any prime `p ≥ 5`, in any number system satisfying a short list (unique factorisation, the unit lemma, one inequality between sizes) | `Fermat/Kummer/RealDescent.lean` `RealSetting.no_solution`, `RealSetting.caseII` |
| Case II for a prime `p ≥ 5`, given unique factorisation for the real numbers built from `ζ + 1/ζ` and the unit lemma | `Fermat/Kummer/RealCyclotomic.lean` `caseII_of_real` |
| Unique factorisation for the real numbers built from a 23rd, 29th, 31st root of unity (the full systems do not have it) | `Fermat/TwentyThree/RealPID.lean`, `Fermat/TwentyNine/RealPID.lean`, `Fermat/ThirtyOne/RealPID.lean`: `Real.pid` in each |
| Every ideal of the real numbers is principal, given Minkowski's bound, generators for the listed primes, and finite checks on the others | `Fermat/Kummer/RealClassNumber.lean` `pid_real_of_certificates`, `other_primes_real` |
| A principal prime of the real numbers above `q` from polynomial identities, also when the primes above `q` in the full system are not principal | `Fermat/Kummer/RealPrincipalPrime.lean` `exists_isPrincipal_mem_primesOver_real`, `…_real_split`; `RealPrincipalPrimeConj.lean` `…_real_conj` |
| Exponent 7 for conjugate numbers: `(a + b√d)⁷ + (a − b√d)⁷ + c⁷ = 0` only trivially or for cube roots of unity; the same for three numbers with whole symmetric functions | `Fermat/Seven/Conjugates.lean` `conj_pair`, `sum_eq_zero_of_roots` |
| The cofactor of `x + y` in `x⁷ + y⁷` is a cubic form at `((x + y)², xy)`; at 5 it is quadratic | `Fermat/Seven/Conjugates.lean` `cofactor_seven`, `cofactor_five` |
| Unique factorisation for the numbers built from a 13th, 17th, 19th root of unity (Mathlib's rings of integers) | `Fermat/Thirteen/PID.lean`, `Fermat/Seventeen/PID.lean`, `Fermat/Nineteen/PID.lean`: `pid` in each |
| A principal prime above `q` from four polynomial identities; irreducibility modulo `q` from the order of `q` modulo `p` | `Fermat/Kummer/PrincipalPrime.lean` `exists_isPrincipal_mem_primesOver`, `irreducible_map_of_orderOf` |
| Every ideal is principal, given Minkowski's bound, generators for the listed primes, and two finite checks on the others | `Fermat/Kummer/ClassNumber.lean` `pid_of_certificates`, `other_primes` |
| The lemma on units for any prime `p`, given the inverse of one matrix of side `(p − 1)/2` modulo `p`; instances for 13, 17, 19, 23, 29, 31 | `Fermat/Kummer/UnitLemma.lean` `kummer_lemma`; `Fermat/Thirteen/Units.lean` … `Fermat/ThirtyOne/Units.lean` |
| Cumulants of every order are additive (rule of Leibniz for moments), without generating functions; whole numbers only | `Fermat/Kummer/CumulantsAll.lean` `cum_conv` |
| The full-splitting descent for any odd prime `p`, in any number system with unique factorisation and the unit lemma | `Fermat/Kummer/Descent.lean` `Setting.no_solution` |
| Case II for a prime `p`, given unique factorisation and the unit lemma for the numbers built from a `p`-th root of unity | `Fermat/Kummer/CaseII.lean` `caseII_of_cyclotomic` |
| First versions of the two facts, for Mathlib's ring of integers: unique factorisation from Minkowski's bound; the unit lemma from Dirichlet's unit theorem | `Fermat/Eleven/PID.lean` `pid`, `Fermat/Eleven/Units.lean` `kummer_lemma` |
| Sophie Germain's theorem, general auxiliary-prime form | `Fermat/Germain.lean` `caseI` |
| Case I for every prime exponent p < 1,000,000 (78,497 exponents, one auxiliary prime each) | `Fermat/CaseIMillion/Below1000000.lean` `caseI_nat_lt_1000000` (below 100,000: `Fermat/CaseI/Below100000.lean`; the two hardest exponents by name: `Fermat/CaseI/Hardest.lean` `aux_88807`, `aux_437077`) |
| Case I for every odd prime `p` with `2kp + 1` prime, for each `k ≤ 22` not divisible by 3 (Legendre's theorem and beyond) | `Fermat/CaseI/Families.lean` `caseI_of_legendre`, `caseI_of_family` |
| Any solution for exponent 11 has `xyz` divisible by `23·89·947·1409`; similar for 13, 17, 19, 23 | `Fermat/GermainPlan/Lists.lean` `dvd_11` … `dvd_23` |
| Germain's larger plan cannot finish: for every odd exponent `p`, no prime above `3·p!` is restrictive (Schur's pigeonhole argument) | `Fermat/GermainPlan/Finite.lean` `finite_restrictive` |
| A restrictive prime for an odd exponent `p` is at most `p⁴ − 3p³ + 4p² − 2p + 4` (counting points on lines modulo `q`) | `Fermat/GermainPlan/Lines.lean` `le_pow_four_of_restrictive` |
| The complete list of restrictive primes for each of 3, 5, 7, 11, 13, 17, 19, 23; for 11 it is `2, 23, 89, 947, 1409` | `Fermat/GermainPlan/Finite.lean` `restrictive_three_iff`, `Fermat/GermainPlan/Complete.lean` `restrictive_five_iff` … `restrictive_twentythree_iff` |
| `x³ + y³ = 2z³` only for `x = y = z` or `x = −y`, `z = 0`; `x⁴ + 4y⁴ = z²` has no solutions | `Fermat/Other/CubeTwo.lean`, `Fermat/Other/FourMinus.lean` |
| `x⁵ + y⁵ = 2z⁵` only for `x = y = z` or `x = −y`, `z = 0`; `x⁵ + y⁵ = 4z⁵` and `= 16z⁵` only with `z = 0` | `Fermat/Zeta5/FiveTwoPlain.lean` `five_add_five_eq_two_five_iff`, `Fermat/Other/FiveTwoPlain.lean` (first versions: `Fermat/Zeta5/FiveTwo.lean`, `Fermat/Other/FiveTwo.lean`) |
| Numbers with four whole-number components (fifth roots of unity), built from scratch: division with remainder, all units, and the lemma that a unit congruent to a whole number is a fifth power | `Fermat/Zeta5/` `Z5.div_rem`, `Z5.unit_eq`, `Z5.unit_eq_pow_five` |
| Case I forces `p² ∣ x+y+z` and `x^p ≡ x (mod p²)` | `Fermat/FermatQuotient.lean` `caseI_sq_dvd` |
| The descent lemma is not a general principle: false for cubes with `a² + 23b²`, `a² + 26b²`, for fifth powers with `a² + 47b²` | `Fermat/Reconstruction.lean` |
| Barriers: no derivation on ℤ; `(1, ω, ω²)` is a solution over any ring with a cube root of unity; unit solutions mod every prime `q ≡ 1 (mod 3)` | `Fermat/Barriers.lean` |

Exponents 3 and 4 are also in Mathlib; the proofs used here are the project's own. "Case I" = `p` divides none of `x, y, z`; "Case II" = exactly one.

## How 5 and 7 go

**Exponent 5** (`Fermat/Five/`). With `x + y = 5r`, the cofactor of `x + y` in `x⁵ + y⁵` is
`5·N(A, B)` where `N(a, b) = a² + ab − b²` and `(A, B) = (10r² − xy, 5r²)`. The second
coordinate is a square of the quantity `r` that must be (almost) a fifth power. Pairs `(a, b)`
compose like numbers `a + bη`, `η² = η + 1`; Euclid's algorithm works on them, so a pair whose
norm is a fifth power is a fifth power `(a, b)⁵`, whose second coordinate is `5·b·M(a, b)`.
Hence `M(a, b)` is a fifth power, and `M(a, b) = N(a² + ab + b², b²)` has a square second
coordinate again. The descent runs on "`5⁴·b·M(a, b)` is a fifth power", with `|b|` decreasing.

**Exponent 7** (`Fermat/Seven/`). Use the symmetry. In `s = x+y+z`, `p = xy+yz+zx`, `q = xyz`
the equation is quadratic in `q`, so its discriminant is a square:
`7U² = 7m⁴ + 42m²s⁴ − s⁸ + 64·s·(x⁷+y⁷+z⁷)` with `m = x²+y²+z²`. A solution therefore gives a
point on `U² = m⁴ + 294m²k² − 343k⁴` with `k ≠ 0`. Two "difference of squares = constant ×
fourth power" factorisations turn such a point into one of `N² = M⁴ − 147M²e² + 5488e⁴` and
back, with `|mk|` strictly decreasing.

The same trick gives nothing new beyond 7: the degree in `q` is 1 for n = 5, 2 for n = 7,
3 for n = 11, 4 for n = 13 (`experiments/path_f_symmetric.py`).

## How 11 goes, and what it borrows

Case I for 11 is Sophie Germain's (auxiliary prime 23). Case II (`Fermat/Kummer/`,
`Fermat/Eleven/`) uses numbers `a₀ + a₁ζ + … + a₉ζ⁹` with `ζ¹¹ = 1`. There
`x¹¹ + y¹¹` splits into eleven factors `x + ζᵏy`. Put `λ = ζ − 1` (a prime, and `λ¹⁰` is 11 up to a unit). After `x` and `y` are
multiplied by suitable powers of `ζ`, each factor is divisible by `λ` exactly once, except
`x + y`, which takes all the rest. The quotients are pairwise coprime, so each is a unit times an 11th power. The three
factors for `k = 0, 1, −1` satisfy a linear relation, which gives a new equation
`x'¹¹ + η·y'¹¹ = ε·(λ^(m−1)·z')¹¹` with units `η, ε`. Modulo 11 every 11th power is a whole
number, so `η` is one too, and the unit lemma makes `η` an 11th power. The exponent `m` of `λ`
has dropped by one, and it can never be 1.

The descent is written for any odd prime and any number system satisfying a short list of
hypotheses (`Fermat.Kummer.Setting`). Two of them are not routine. Each is proved twice.

- **Unique factorisation.**
  - First proof (`Fermat/Eleven/PID.lean`): from Minkowski's bound in Mathlib. Only primes up
    to 58 matter, and only 23 needs work; `1 + ζ + ζ³` has norm 23.
  - Second proof (`Fermat/Zeta11/Euclid.lean`): division with remainder, with whole numbers
    only. Take the multiple of the divisor nearest to the dividend in the trace form (a sum
    of squares of differences of components). Then the remainder's trace form is at most 10
    in the right units (`Covering.lean`: sort eleven integers, sum by parts twice), and the
    norm is at most the fifth power of a tenth of the trace form (`Amgm.lean`: the
    inequality between the geometric and arithmetic means of five numbers, as an identity).
    The bound is reached, and exactly there a separate argument with `λ` is needed. The
    margin could not be thinner.
- **The unit lemma.** For `x = Σ aᵢζⁱ` the moments `Σ aᵢiᵏ (mod 11)` obey the Leibniz rule, so
  five combinations of them (cumulants) are additive on units. On five explicit units they
  form a matrix of determinant 5 modulo 11. What remains is to know that those five generate
  all units.
  - First proof (`Fermat/Eleven/Units.lean`): Dirichlet's unit theorem in Mathlib.
  - Second proof (`Fermat/Zeta11/RealUnits.lean`, `RootsOfUnity.lean`): every unit is a power
    of `ζ` times a real unit (a count on a sum of squares), and every real unit is reached
    from 1 by multiplying with the four known ones: one identity between integer polynomials
    shows that a unit which twenty fixed multiplications cannot make smaller, or its inverse,
    lies in a box of 3,125 quintuples, and those are checked one by one.

In outline all of this is Kummer's proof (1847–1850), and division with remainder for these
numbers is classical too (1975, recalled). It is route H below, carried through. What the
second proof adds is that nothing in it is borrowed: the dependency audit
(`tools/Audit.lean`) reports no real numbers, no analysis and no number fields under
`fermatLastTheoremEleven'`, against 75,369 definitions and lemmas including measure theory
under the first proof. It still reports polynomials, ideals and remainders as bookkeeping in
the general descent, which the proofs for 3 to 10 do not need.

## Routes tried and where each stops

| | Route | Outcome |
|---|---|---|
| A | Congruences alone | Dead: `1 + (−1) + 0 = 0` is a real solution, and unit solutions exist mod every `q ≡ 1 (3)`. |
| B | Factor `x^p + y^p`, coprime factors are p-th powers, one auxiliary prime | Case I: Lean for every p < 1,000,000 (the hardest is 437,077, which needs `q = 2·158·p + 1`). Computed: an auxiliary prime exists for every odd prime below 10⁹ (`experiments/path_l_aux_million.py`). Whether one always exists is open; it comes down to how soon the progression `2kp + 1` contains a prime. Cannot touch Case II. |
| J | Sophie Germain's larger plan: primes `q` such that the equation mod `q` forces `q ∣ xyz`; each divides `xyz` in both cases, and infinitely many would finish the proof | Dead, and now as a theorem: none exists above about `p⁴` (Lean, by counting points on lines; a first proof by Schur's pigeonhole argument gave `3·p!`). For 11 they are exactly 2, 23, 89, 947, 1409, as a Lean theorem. What survives is a Lean-checked divisibility: any solution for 11 has `xyz` divisible by 2,731,359,181 (and by 2). |
| C | Descent by composition of binary forms | Works for 3 (here, with `a² + 3b²`) and, with a second layer, for 5 (here). For p ≥ 7 the two forms have degree (p−1)/2 in `x, y` and the lemma no longer returns `x, y`. Now precise at 7: the three quantities the route turns into seventh powers satisfy no linear relation in any degree (Lean, `Fermat.Seven.no_relation`); such a relation exists exactly at 3 and 5 among the primes up to 43 (computed, `experiments/path_v_trinomial.gp`; on paper for `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 8)`). |
| D | Descent on the Frey curve `Y² = X(X − a^p)(X + b^p)` | Descent speaks about points on the curve, not whether the curve can exist. No elementary counterpart found. |
| E | Integer analogue of the derivative proof for polynomials | Dead: ℤ has no nonzero derivation. |
| F | Symmetric functions, discriminant must be a square | Complete proof for 7. Degree in `q` grows as n/3, so no collapse from 11 on. |
| G | Look for any hidden low-dimensional piece at 11 | None. The symmetric quotient for 11 has zeta polynomial `3125T¹⁰ + 75T⁵ + 1` over F₅, irreducible: one 5-dimensional block. Among all primes only 7 has a 1-dimensional block; 13 has a 2-dimensional one (`experiments/path_g_quotient_zeta.gp`). |
| I | Exponent 13's two-dimensional block (quotient of `w¹³ = a(1−a)³` by the order-3 symmetry; model `y² = x⁶ − 8x⁴ − 8x³ + 8x² + 12x − 8`, matched against direct point counts) | Dead for descent, two independent reasons. No rational half-step: Frobenius acts irreducibly on the 2-torsion, so no difference-of-squares factorisation exists. And the block is not finite: it has a rational point of infinite order (no torsion, `L(1) = 0`, `L'(1) ≈ 1.13`), and the curve has at least three rational points while Fermat's equation contributes one (`experiments/path_i_block13*.gp`). |
| H | Use the remaining symmetry (p-th roots of unity): numbers with p−1 integer components | Carried out for p = 5 (four components, `Fermat/Zeta5/`), where it settles `x⁵ + y⁵ = 2z⁵`, which pairs of integers could not. For larger p it needs unique factorisation (true for p ≤ 19, class number 3 at p = 23) and a lemma on units, tested by linear algebra mod p: holds at 11…31, **fails at 37, 59, 67, 101, 103, 131, 149, 157** (`experiments/path_h_unit_lemma.py`). At 37, 59, 67 the failing unit is exhibited, multiplied out mod p, and shown not to be a p-th power of anything by witness primes (`experiments/path_h_certify.py`). Not uniform. Carried out in full for 11 (route Q). |
| Q | Route H completed for 11: the full-splitting descent, formalised for any odd prime; unique factorisation and the unit lemma proved for 11 | **Exponent 11 proved in Lean, twice.** First with unique factorisation from Minkowski's bound and the unit lemma from Dirichlet's unit theorem, both taken from Mathlib (`Fermat/Eleven/`, `experiments/path_q_eleven.gp`, `path_q_cumulants.py`). Then with ten-component numbers built from scratch, like `Fermat/Zeta5/` for four: division with remainder and the full list of units, whole numbers only (`Fermat/Zeta11/`, `notes/UNITS11.md`, `experiments/path_p_*`, `path_r_moments.py`). Not Fermat's tools either way: the number system is the 19th century's, and the two key identities were found by linear programming. Division with remainder by this method does not reach 13 (the bound that is exactly enough at 11 is too large there). |
| S | Route Q for 13, 17, 19 with both facts taken from Mathlib's theory and made into certificates: generators of prime ideals found by PARI/GP, one matrix of cumulants per exponent | **Exponents 13, 17, 19 proved in Lean** (`Fermat/Thirteen/`, `Fermat/Seventeen/`, `Fermat/Nineteen/`, `experiments/path_s_principal.gp`). The cost is set by Minkowski's bound: 306, 13,254 and 105,933, hence 5, 103 and 558 primes needing a generator. The route stops here: at 23 unique factorisation fails (class number 3; classical), and the same method applied to ideals would need about 28,000 primes below 9.3 million. The matrix of cumulants is singular exactly at the irregular primes 37, 59, 67, 101, … (computed). |

| T | The descent on the real half: split the cofactor of `x + y` into its `(p − 1)/2` real factors `(x + y)² − c·xy`, `c = 2 − ζ^j − ζ^(−j)`, instead of two (route C) or `p − 1` (route H). Found by asking why route C closes at 5 and not at 7 | **Exponents 23, 29, 31 proved in Lean** (`Fermat/Kummer/RealDescent.lean`, `Fermat/TwentyThree/`, `Fermat/TwentyNine/`, `Fermat/ThirtyOne/`, `experiments/path_t_*.gp`). Needs unique factorisation only for the real half, which holds at 23, 29, 31 (and at every prime up to 31), with 12, 208 and 543 primes needing a generator. Route C at 5 is its first case. Classical in substance. Stops at 37, where the unit lemma fails; 41 would need a bound better than Minkowski's (4.9·10⁷). Run on numbers built from whole numbers at 7 (triples, `Fermat/Seven/Triple/`, `experiments/path_u_three.py`): a second proof of exponent 7. And at 13 (sextuples, `Fermat/Thirteen/Six/`, `experiments/path_w_*`): **exponent 13 from whole numbers**. There the nearest lattice point in the trace form is not near enough (a point at distance 455/72 > 6); multiplying by a unit first brings every point within the limit, and a certificate of 70,823 cell inequalities, evaluated by the kernel, proves it. |
| U | Unique factorisation without division: Hermite's inequality on short vectors in place of Minkowski's bound, then the maximal ideals with few residues one by one (their sizes are `±1` modulo `p`, by the Frobenius map on the basis numbers) | **Exponent 17 from whole numbers** (`Fermat/Lattice/`, `Fermat/Seventeen/Eight/`, `experiments/path_x_*.py`): bound 277, eight primes, each with a generator in the box of components `−1..1`. At 13 the bound is 24 and no prime is left: a second proof there without the certificate. The units are now the expensive part: 9,078 numbers searched by the kernel at 17; at 19, 298,418. **Exponent 19 from whole numbers** (`Fermat/Nineteen/Nine/`, `tools/gen_nine_units.py`): bound 1174 and 21 numbers for unique factorisation; for the units the kernel no longer computes norms but checks one certificate per number (a prime `q` and a root: a homomorphism modulo `q` that sends the number to zero), four minutes in all. At 23 the search would have about 3·10¹⁰ numbers (estimated): the method stops, although numerically the truly unreduced units are tiny (`T ≤ 21` at 19 against the proved 288); a sharper certificate is the open problem. |
| V | The lemma on units without the list of all units: torsion modulo the known units (one reducing unit and the pigeonhole principle), saturation at `p` (characters modulo a prime `q ≡ 1 (mod p)`), the logarithm lemma on the known units | **Exponent 23 from whole numbers** (`Fermat/Kummer/Saturation.lean`, `Fermat/TwentyThree/Eleven/`, `experiments/path_y_saturation.py`). Classical idea; it replaced the search that stopped route U at 23 (3·10¹⁰ numbers, estimated). Characters modulo 47 at 23; one or two auxiliary primes suffice at every prime from 5 to 47 (computed), also at 37, where it is the logarithm lemma that fails. |
| W | Unique factorisation with many primes: a short generator for each prime by lattice reduction, and its norm certified from residues modulo two auxiliary primes and the inequality of the means, without multiplying numbers | **Exponent 29 from whole numbers** (`Fermat/TwentyNine/Fourteen/`, `tools/gen_fourteen_primes.py`, `experiments/path_z_balanced.gp`): 68,077 primes below Hermite's bound, about a millisecond of kernel time each (two minutes in all, against nearly four hours estimated for computed norms). A first version (a congruence modulo `q` and the inequality alone) works for 4% of the primes only (measured). Classical. **Exponent 31 from whole numbers** the same way (`Fermat/ThirtyOne/Fifteen/`): 565,639 primes, twelve minutes of processor time. With it the proofs from whole numbers reach 36, as far as routes S and T. Beyond: Hermite's bound is 3.9·10¹¹ at 37 and 1.5·10¹⁴ at 41 (computed from the formula), too large for a table, and 37 is irregular (routes X and Y). |
| X | The descent at an irregular prime: the lemma on units is false, but a step has `(p − 1)/2` relations and needs only two whose units differ by a `p`-th power. The units that are whole numbers modulo `p` are powers of one unit `E` times `p`-th powers; modulo an auxiliary prime in which `E` is not a `p`-th power residue the relations fall into classes, and two homomorphisms force two of them into the same class | **The descent at 37** (`Fermat/Kummer/RealDescentPair.lean`, `AuxPrime.lean`, `SaturationIrregular.lean`, `Fermat/ThirtySeven/Eighteen/Pair.lean`, `experiments/path_aa_irregular.py`), with the auxiliary prime 149: one homomorphism leaves 3 of 150 cases open, a second closes them. The same computation succeeds at 59, 67 and 101, mostly with one homomorphism (computed; not in Lean, and unique factorisation is out of reach there). The auxiliary prime is Vandiver's idea (recalled); the argument was derived here and not compared with the literature. |
| Y | A bound for unique factorisation between Hermite's and Minkowski's, in whole numbers: count the numbers with small trace form exactly and use the pigeonhole principle; needed only for ideals of index between the reach of the table and Hermite's bound, so only finitely many radii occur | **Unique factorisation at 37, and with route X exponent 37 from whole numbers** (`Fermat/Lattice/Pigeonhole.lean`, `Fermat/ThirtySeven/Eighteen/Principal.lean`, `experiments/path_ab_count.py`): the table reaches 412,059,375 instead of 389,112,747,916; forty radii; the count is read off as digits of the eighteenth power of one number of 290,000 binary digits. The same bound would be 4,365,103 at 31 and 1,043,645 at 29 (computed; the tables there were made for Hermite's bound). At 41 it is 9,401,356,917 (computed): about twenty million primes, too many (route Z). Classical in substance (Minkowski's argument for a ball). |
| Z | Many points in one residue class instead of two: weigh each short number by `ρ − T(x)`; a class of weight more than `ρ` has two points whose difference has trace form below `2ρ` (the sum of `T(xᵢ − xⱼ)` over a class is at most twice the number of points times the sum of the `T(xᵢ)`), where the pigeonhole of route Y gives `4r` | **Unique factorisation at 41 and 43, and exponents 41 and 43 from whole numbers** (`Fermat/Lattice/Blichfeldt.lean`, `Fermat/FortyOne/Twenty/`, `Fermat/FortyThree/TwentyOne/`, `experiments/path_ac_blichfeldt.py`): tables up to 92,226,135 and 348,111,258, within a factor two of Minkowski's bound (48,637,511 and 188,983,235, recalled formula). The same count would need 56,155 at 29, 175,275 at 31 and 7,049,450 at 37 (computed; the tables there were not redone). At 47: 5,254,634,083, about 10.7 million primes, too many; and with this inequality no other weight does better (on paper). Blichfeldt's averaging argument (recalled); the literature was not searched for its use with exact counts. |

A plain-language account of the exponent 7 proof is in [`EXPONENT7.md`](EXPONENT7.md).

## Running

Lean runs in a container (sources bind-mounted, Mathlib in a named volume):

```
python tools/dk.py up                    # build image, start container
python tools/dk.py sh "lake update"      # first time only: fetch Mathlib + cache (~7 GB)
python tools/dk.py build                 # check everything except the three large certificate sets
python tools/dk.py build Fermat FermatHeavy   # check everything (about two hours, 15 GB)
python tools/dk.py lean Fermat/Seven/Quartic.lean
```

Without Docker, on Linux: `bash tools/setup_native.sh` installs
[elan](https://github.com/leanprover/elan) if needed, fetches Mathlib's compiled files and
runs the default build; `bash tools/setup_native.sh all` runs everything.

The default target leaves out the certificates for exponent 19 on the full system and for 29
and 31, and the two theorems that rest on them ("every exponent up to 22" and "up to 36");
`FermatHeavy.lean` lists them. Everything else, including exponent 19 by its second proof and
all proofs built from whole numbers, is in the default target.

`Fermat/Zeta11/{Basic,Conj,Norm,Amgm,Lambda}.lean` are generated by
`tools/gen_zeta11_basic.py`. `Fermat/Thirteen/Six/{CellUnits,Cells1 … Cells16,CellsAll}.lean`
are generated by `tools/gen_six_division.py`, which compiles and runs
`experiments/path_w_cells.c` (needs a C compiler); they take about three minutes to check.
`Fermat/Seventeen/Eight/{Core,UnitTab1 … UnitTabAll,Main}.lean` are generated by
`tools/gen_real_core.py`, `tools/gen_eight_units.py` and `tools/gen_real_main.py`;
`Fermat/Nineteen/Nine/{Core,UnitCheck,UnitReds,UnitTab1 … UnitTabAll,Main}.lean` by
`tools/gen_real_core.py 19`, `tools/gen_nine_units.py` (a minute and a half to generate, four
minutes to check) and `tools/gen_real_main.py 19`;
`Fermat/TwentyThree/Eleven/{Core,Basic,PrimeTab,Units,Kummer,Main}.lean` by
`tools/gen_real_core.py 23` and `tools/gen_eleven_{basic,primes,units,kummer,main}.py`
(four minutes to check, half of it the table of primes);
`Fermat/TwentyNine/Fourteen/{Core,Basic,PrimeCheck,PrimeTab01 … PrimeTab15,PrimeCover,Units,Kummer,Main}.lean`
by `tools/gen_real_core.py 29` and `tools/gen_fourteen_{basic,primes,units,kummer,main}.py`
(the table needs PARI/GP for the search, a minute and a half; about seven minutes of
processor time to check everything for 29);
`Fermat/ThirtyOne/Fifteen/` except `Frontier.lean` by `tools/gen_real_core.py 31` and
`tools/gen_fifteen_{basic,primes,principal,units,kummer,main}.py` (the search takes 25
minutes; 13 MB of table, about a quarter of an hour of processor time to check, 1.1 GB
compiled);
`Fermat/ThirtySeven/Eighteen/` except `Frontier.lean` by `tools/gen_real_core.py 37` and
`tools/gen_eighteen_{basic,primes,principal,units,kummer,pair,main}.py` (the search takes 50
minutes; 31 MB of table, 43 minutes of processor time to check, 2.5 GB compiled; the file
that uses the table needs 9 GB of memory to compile);
`Fermat/FortyOne/Twenty/` and `Fermat/FortyThree/TwentyOne/` except `Frontier.lean` by
`tools/gen_real_core.py 41` (`43`), `tools/gen_real_{basic,units,kummer,principal}.py 41`
(`43`), `tools/gen_twenty_{primes,main}.py` and `tools/gen_twentyone_{primes,main}.py` (the
tables need PARI/GP for the search; 10 and 36 minutes of processor time to
check them, 1.1 GB and 2.2 GB compiled; `Principal.lean` needs 8.5 GB and 9.4 GB of
memory to compile). Everything under `Fermat/Thirteen/`, `Fermat/Seventeen/` and
`Fermat/Nineteen/` except `Nineteen/Frontier.lean` is
generated by `tools/gen_unit_cert.py <p> <Name>` and `tools/gen_pid.py <p> <Name>` (the second
needs PARI/GP). The 28 files of principal primes for 19 take about five minutes to check and
1.4 GB compiled. Everything under `Fermat/TwentyThree/`, `Fermat/TwentyNine/` and
`Fermat/ThirtyOne/` except `ThirtyOne/Frontier.lean` and the directories `TwentyThree/Eleven/`, `TwentyNine/Fourteen/` and `ThirtyOne/Fifteen/` is generated by
`tools/gen_unit_cert.py <p> <Name>` and `tools/gen_pid_real.py <p> <Name>` (needs PARI/GP);
the files `Real*.lean` under Thirteen, Seventeen and Nineteen by the same script with
`--suffix "'"`. The certificates for 29 and 31 take about 5 and 13 minutes to check and
1.2 GB and 3.5 GB compiled. The certificate files under `Fermat/CaseI/` (`Range_*.lean`, `Families.lean`) and
`Fermat/GermainPlan/` (`Lists.lean`, `Complete.lean`) and everything under `Fermat/CaseIMillion/`
are generated (`tools/gen_case1_v2.py 0 100000 --dir Fermat/CaseI --prefix Fermat.CaseI`, `tools/gen_case1_v2.py 100000 1000000`, `tools/gen_families.py`, `tools/gen_germain_plan.py`,
`tools/gen_restrictive_complete.py`); the generators only search,
and Lean re-checks every line.

Experiments (Python, some with sympy, and PARI/GP) are in `experiments/`. The rank computation for the exponent-7
curve used PARI/GP inside the container; it guided the proof and is not part of it.
