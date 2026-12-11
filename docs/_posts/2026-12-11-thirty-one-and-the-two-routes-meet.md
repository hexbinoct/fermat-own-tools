---
layout: post
title: "Thirty-one: the two routes meet"
date: 2026-12-11 18:00:00
journal: "44"
summary: >-
  Exponent 31 is proved from numbers built from whole numbers, with no new idea. Every
  exponent this project has proved is now proved on tuples of integers, and both kinds of
  proof stop at 37.
---

## The short version

| | Before this run | After |
|---|---|---|
| First open exponent, borrowed theorems allowed | 37 | 37 |
| First open exponent, numbers built from whole numbers | 31 | 37 |
| First open exponent, Fermat's tools | 11 | 11 |

Exponent 31 now has a proof in which the only numbers are fifteen integers with a
multiplication table. It is a Lean theorem, the audit of the compiled proof finds no real
numbers and no number fields under it, and it is classical in substance (Kummer's proof for
31). It is not a proof with Fermat's tools. With it, every exponent from 3 to 36 is done by
proofs of this kind.

The middle row of the table has caught up with the top row. Since exponent 11 the proofs
came in two kinds: those that borrow the nineteenth-century theorems
about number fields from Lean's library, and those that build their number systems from
integers and prove everything about them inside the project. The second kind was always
behind: it stood at 12 when the first reached 22 and then 36. As of today there is no
exponent that the project can prove only by borrowing.

## What was done

Nothing new, and that is the news. The two ideas of the previous entries (the lemma on
units without a list of units; norms checked through their residues) turned the proof for
a regular prime of this size into a procedure, and this run followed it:

- a search finds, for each of 565,639 primes, a number with that norm (25 minutes; every
  one of them has all fifteen components between −6 and 6);
- the proof checker verifies the table (twelve minutes of processor time, three on four
  cores);
- the arithmetic of fifteen components, unique factorisation, the units and the final
  file are the files for 29 with other numbers. The final file compiled at the first
  attempt.

The table is 13 megabytes of generated text. That is the cost of using Hermite's
inequality of 1850 where the usual proof uses Minkowski's theorem of about 1890: Minkowski's
bound for this number system is about 82,000, Hermite's is 150 million. Hermite's has a
proof by descent on whole numbers, which the project wrote out; Minkowski's argument
measures volumes.

## Why both routes stop at 37

For two unrelated reasons, both visible from here.

**37 is the first irregular prime.** The lemma on units, on which every proof from 5 to 31
rests, is false at 37: there is a unit that looks like a 37th power modulo 37 and is not
one. Kummer found this around 1850 and dealt with 37 some years later by further criteria
(dates from memory); the project has not derived those.

**Hermite's bound runs away.** At 37 it is about 4·10¹¹, at 41 about 1.5·10¹⁴ (computed
from the formula). A table needs one entry for each prime of a certain kind below the
bound, about 800 million at 37. At a millisecond each that is nine days, and the table
would not fit in a repository. Minkowski's bound at 37 is 3.5 million. So even where the
lemma on units holds again (41, 43, 47), going on needs a better inequality with a proof
that stays in whole numbers.

## What went wrong on the way

Very little. Python refused to print a number with more than 4,300 digits (the product of
the primes up to 12,276) until told otherwise. Two proofs that had worked for fourteen
components ran out of time for fifteen and were split into smaller steps by the helper
that met them.

## Is any of it new?

No. See the previous two entries for what is classical in each part; this one adds
nothing to the list.

## Where to look next

The question of the project was never how far Kummer's method goes: that has been known
since Kummer. It was how far one gets with tools Fermat had, and that row of the table has
not moved since exponent 7 fell: the first open exponent there is 11.

So there are two directions, and the list of things to try has both.

- Past 36 with numbers built from whole numbers: a bound of Minkowski's quality proved by
  counting lattice points instead of measuring volumes, and whatever replaces the lemma on
  units at 37.
- Back to the first row: what the proofs for 11 to 31, now that they exist on tuples of
  integers, say about the gap between Fermat's tools and Kummer's. The numbers with five
  components at 11 are small enough to ask again which of their properties could be
  stated, and perhaps proved, in the language of forms that Fermat used.

## How the work was done

Three helpers, one at a time, each from a brief that says "the model is the file for 29":
the arithmetic (34 minutes), unique factorisation (8), the units (13). The search, the
generators and the final file were done in the main session.

## Where to find the proofs

- Exponent 31: `Fermat/ThirtyOne/Fifteen/` (`Main.lean` for the theorem).
- The statement "every exponent from 3 to 36" from whole numbers:
  `Fermat/ThirtyOne/Fifteen/Frontier.lean`.
- The journal entry: number 44 in `JOURNAL.md`.
