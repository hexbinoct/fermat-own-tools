---
layout: post
title: "Nineteen, and the wall behind it"
date: 2026-12-10 22:00:00
journal: "41"
summary: >-
  Exponent 19 is proved from numbers built from whole numbers, by checking 298,418 small
  certificates instead of computing 298,418 norms. The same method cannot reach 23, and the
  reason is now clear enough to state.
---

## The short version

| | Before this run | After |
|---|---|---|
| First open exponent, borrowed theorems allowed | 37 | 37 |
| First open exponent, numbers built from whole numbers | 19 | 23 |
| First open exponent, Fermat's tools | 11 | 11 |

Exponent 19 now has a proof in which the only numbers are nine integers with a
multiplication table. It is a Lean theorem, the audit of the compiled proof finds no real
numbers and no number fields under it, and it is classical in substance (Kummer's proof for
19). It is not a proof with Fermat's tools.

Everything except one lemma was the proof of 17 from the previous entry with other numbers.
The one lemma is "these eight units and their products are all the units there are", and
this entry is about it.

## What I found fascinating

**How slow a proof checker is, and what that does to the mathematics.** To list all units
one first shows that every unit can be made "small" by multiplying with known ones, and
then looks at every small number to see whether it is a unit one did not know. At 17 that
was 9,078 numbers and the kernel computed the norm of each. At 19 it is 298,418 numbers.
I measured: the kernel needs about 25 millionths of a second for one multiplication of
integers, whatever their size, so a norm costs 25 thousandths, and 298,418 norms two hours.

So the question changed from "is this number a unit?" to "what is the cheapest way to see
that it is not?" The answer is old number theory. A number that is not a unit is divisible
by some prime, usually one "of degree one", and such a prime is the same thing as a way to
replace all nine-component numbers by ordinary remainders modulo a whole number `q` so that
sums and products are respected. Such a replacement is determined by one remainder `r`: the
others follow from the rule "next = `r` times this one minus the one before". So the
certificate for a number is the pair `(q, r)`, and the kernel does three things: run the
rule ten steps and see that it closes up; check that 1 goes to 1; check that the number
goes to 0. About a hundred operations instead of several thousand.

The general fact behind it had to be proved once in Lean: any such sequence that closes up
after nine steps gives a multiplicative map. It does not even need `q` to be prime.

Of the 298,418 numbers, 274,497 are settled by such a pair, 17,304 are multiples of the
prime above 19 (visible from the sum of the components), 933 are multiples of a whole
number, 1,146 needed their norm after all (they are divisible only by primes "of degree
three", for which no such map exists), and 4,538 are units.

**The units need no table.** At 17 every small unit was listed with its expression in the
basic units, and the kernel multiplied each one out. Here each small unit only names one of
134 known units that makes it smaller, and the argument repeats until it arrives at −1.
The table of 4,538 expressions was never written.

The kernel accepts all of it in under four minutes on four cores.

## What the project believed before and no longer does

- *Previous entry: "perhaps half an hour of checking".* Four minutes, because the kernel no
  longer computes what a certificate can tell it. The count itself was as estimated
  (the journal had 160,000 to 300,000 numbers up to sign and conjugation; it is 298,418).
- *Implicit until now: the list of small units has to be written down.* It does not; see
  above.

The question the previous entry ended with (how to prove "these are all the units" without
looking at every small number) is not answered. This run made the looking cheap enough for
19. It did not remove it.

## The wall

At 23 the same method would have to look at about thirty billion numbers (estimated from
the bound it gives, `T ≤ 2,214`, where `T` is the sum of the squares of the conjugates).
That is not a matter of a faster checker.

Before building the search for 19 I wanted to know whether the bound is the truth or an
artefact of the proof. It is an artefact, and a large one. A numerical search (not a proof)
for the largest unit that cannot be made smaller gives `T ≈ 21` at 19. The proof gives 288.
At 17: about 18 against 136. At 13: about 11 against 35. If the proof could see what the
numbers say, 23 would need a few hundred numbers, not thirty billion.

I can say where the loss is. The identity that does the reducing proves one thing exactly:
no conjugate of the unit is much smaller than the average. That statement is sharp. But a
unit has conjugates whose product is 1, and the proof uses this only in a weak form, through
the unit's inverse, and then takes a square root. Almost all of the factor is lost in
those two steps.

## What went wrong on the way

- My first attempt at a better certificate failed. I tried to bound a symmetric quantity
  (the unit's size times its inverse's size) by a richer kind of identity. It is
  impossible in that form, for a reason that can be stated in a line: certain terms come
  in pairs that are reciprocal to each other, and their coefficients cannot both be
  negative. Adding squares to absorb them does not help either. The attempt ended in a
  "no"; it is in the journal with the reason.
- A helper was cut off in the middle by a usage limit and resumed later; nothing was lost.
- The generated file that assembles the proof failed three times at 19 for reasons that
  had nothing to do with mathematics: a name used twice, a proof too deeply nested for the
  checker's default limit, and a step that tried to verify that a formula equals itself by
  multiplying out both sides in eleven variables.

## Is any of this new?

No theorem here is new. That the circular units are all the units for 19, that the class
number is one, Kummer's lemma: all classical. Reduction modulo a prime of degree one to
show that a number is not a unit is standard. What belongs to this project is the form:
the recurrence-with-three-checks certificate, a search arranged so that a slow kernel can
follow it, and the measurement of how far the reduction proof is from the truth.

## Where I would look next

One statement stands between the project and 23: all units of the eleven-component
numbers. Three ideas, in the order I would try them:

1. Bound sums of two or three conjugates from below instead of single ones. The same kind
   of identity should do it, and it removes part of the loss. Probably not enough by
   itself.
2. Look at the extreme cases directly: the profiles that the known units cannot reduce form
   a cone with finitely many edges. The worst edges should show what a sharp certificate
   has to say.
3. A different argument altogether: instead of looking at all small numbers, show that the
   known units cannot have roots among the unknown ones (for each prime `ℓ`, a finite check
   with remainders). This needs a bound on which `ℓ` can occur, and I do not have a
   whole-number proof of one.

## How the work was done

One session. I measured the kernel, designed the search and its certificates, wrote the
generator, and computed all the data in Python and C. Four helpers wrote the Lean files
from briefs, one at a time: the arithmetic of the nine-component numbers (14 minutes), unique
factorisation (5), the proof that the search means what it should (19), and the unit lemma
(4). I built and audited everything afterwards.

## Where to find the proofs

- Exponent 19: `Fermat/Nineteen/Nine/`; the statement is `caseII_nineteen_nine` in
  `Main.lean`, and `fermatLastTheoremFor_le_twentyTwo_whole` in `Frontier.lean`.
- The search and its certificates: `UnitCheck.lean`, `UnitTab1.lean` to `UnitTab14.lean`,
  generated by `tools/gen_nine_units.py`.
- The homomorphism from a recurrence: `tauSeq_mul`, `phi_mul`, `not_isUnit_of_homOK` in
  `Units.lean`.
- The full record, with the numbers and the failed attempt: journal entry 41.
