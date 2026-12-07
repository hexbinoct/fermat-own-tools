# The seventh-power case in plain words

This is the proof that `x⁷ + y⁷ = z⁷` has no solution in positive whole numbers, written out
for a reader with school algebra. Every step below is machine-checked in `Fermat/Seven/`; the
name of the Lean statement is given beside each step. Nothing here uses any number other than
ordinary integers.

The tools are four, and Fermat had all of them:

1. expanding and comparing polynomials;
2. remainders on division by a fixed number (here 2, 7 and powers of 2);
3. if two numbers with no common factor multiply to a fourth power, each is a fourth power up
   to sign (and up to how a fixed number such as `2⁴ · 7³` is shared out between them);
4. infinite descent: a solution would produce a smaller one, forever, which is impossible.

In outline this is the 19th-century proof (recalled: the route through symmetric functions is
usually credited to Genocchi, after Lamé's much longer first proof). It was re-derived here
without consulting it; see `JOURNAL.md`, entry 4.

## Part 1. From seventh powers to one equation of degree four

Move everything to one side and allow negative numbers: we must show that

    x⁷ + y⁷ + z⁷ = 0

forces one of `x, y, z` to be zero.

The equation does not change when `x, y, z` are permuted. Anything with that property can be
written in terms of three quantities:

    s = x + y + z,     p = xy + yz + zx,     q = xyz.

Do this for `x⁷ + y⁷ + z⁷` and something unexpected appears: `q` occurs only to the first and
second power. So for fixed `s` and `p` the equation is a *quadratic* in `q`, and a quadratic
with a whole-number root has a discriminant that is a perfect square. Written out with
`m = x² + y² + z²`, that is the following identity, true for all integers
(`key_identity`, checked by expanding both sides):

    7 U² = 7 m⁴ + 42 m² s⁴ − s⁸ + 64 s (x⁷ + y⁷ + z⁷),
    where U = 4 (2 s q + s⁴ − 3 s² p + p²).

For a solution the last term vanishes:

    7 U² = 7 m⁴ + 42 m² s⁴ − s⁸.

Every term but the last is divisible by 7, so `7` divides `s⁸`, so `7` divides `s`. Write
`s = 7t` and `k = 7t²`, so that `s² = 7k`. Dividing by 7:

    (A)    U² = m⁴ + 294 m² k² − 343 k⁴.

**Claim.** Equation (A) has no solution in integers with `k ≠ 0`. (`quartic`; Part 2.)

Granting the claim, `k = 0`, so `s = 0`, that is `z = −x − y`. Substituting,

    x⁷ + y⁷ − (x + y)⁷ = −7 x y (x + y) (x² + xy + y²)²,

and this is zero only if `x = 0`, `y = 0`, `x + y = 0` (then `z = 0`), or `x² + xy + y² = 0`
(only for `x = y = 0`). So one of the three numbers is zero (`mul_eq_zero_of_quartic`), which
is Fermat's statement for the exponent 7 (`fermatLastTheoremSeven`).

Why this trick is special to 7: for the exponents 5, 7, 11, 13 the equation has degree
1, 2, 3, 4 in `q`. Only at 7 is there a discriminant to exploit (`JOURNAL.md`, entry 5).

## Part 2. The descent

Two equations pass a solution back and forth, and it shrinks on each round trip:

    (A)    U² = m⁴ + 294 m² k² − 343 k⁴
    (B)    N² = M⁴ − 147 M² e² + 5488 e⁴

Note `343 = 7³` and `5488 = 2⁴ · 7³`.

### Preliminaries on (A)

Take a solution with `k ≠ 0`. Dividing `m` and `k` by their greatest common factor `g` (and
`U` by `g²`) gives another solution, so assume `m` and `k` have no common factor. Then:

- `m` and `k` are not both odd: comparing remainders on division by a power of 2 gives a
  contradiction (`not_both_odd`). They are not both even either, so exactly one is even.
- `7` does not divide `m`: otherwise the right side is divisible by `7³` exactly in a way no
  square can be (`not_seven_dvd_m`).
- `m² ≥ 4`: if `m` were `0` or `±1` the right side would be negative (`four_le_sq`).

### Step 1: from (A) to (B) (`A_to_B`)

Complete the square. With `P = m² + 147 k²`,

    P² − U² = 2⁶ · 7³ · k⁴,     that is     (P − U)(P + U) = 2⁶ · 7³ · k⁴.

`P` and `U` are odd, so `A = (P − U)/2` and `B = (P + U)/2` are whole numbers with

    A + B = m² + 147 k²,     A · B = 2⁴ · 7³ · k⁴.

They have no common factor (a common prime would divide both `P` and `2 · 7 · k`, and `P` is
odd, prime to 7 and prime to `k`), and both are positive. Tool 3 now says how the right side
is shared out: all of `2⁴` goes to one of them, all of `7³` goes to one of them, and `k⁴`
splits as `u⁴ · v⁴` with `u v = ± k`. Calling the even one `A`, there are two cases.

- `A = 2⁴ · 7³ · u⁴`, `B = v⁴`. Adding: `m² + 147 u² v² = 5488 u⁴ + v⁴`, which is

      m² = v⁴ − 147 v² u² + 5488 u⁴,

  a solution `(M, e, N) = (v, u, m)` of (B).
- `A = 2⁴ · u⁴`, `B = 7³ · v⁴`. Adding and multiplying by 16:

      (4m)² = (4u)⁴ − 147 (4u)² v² + 5488 v⁴,

  a solution `(M, e, N) = (4u, v, 4m)` of (B).

Either way `e` is a nonzero divisor of `k`, and `M`, `e` have no common factor.

### Step 2: from (B) back to (A) (`B_to_A`)

Again `7` does not divide `M` (`not_seven_dvd_M`). Complete the square the other way: with
`W = 2M² − 147 e²`,

    (2N − W)(2N + W) = 7³ · e⁴.

Suppose first `e` is odd. The two factors have no common factor, so by tool 3 one is
`± 7³ u⁴` and the other `± v⁴` with `u v = ± e` and `7` not dividing `v`. Their difference is
`2W = 4M² − 294 e²`, so

    4M² − 294 u² v² = ± (v⁴ − 343 u⁴).

- With the plus sign: `(2M)² = v⁴ + 294 v² u² − 343 u⁴`. This is equation (A) again, with
  `(m, k, U) = (v, u, 2M)`.
- With the minus sign: `(2M)² + v⁴` is divisible by 7. But the squares leave remainders
  `0, 1, 2, 4` on division by 7, and no two nonzero ones add up to a multiple of 7. So `7`
  would divide `v`, which it does not. This branch is empty (`seven_dvd_of_sum`).

If `e` is even, write `e = 2e₁`; the same computation with `W = M² − 294 e₁²` and
`(N − W)(N + W) = 4 · 7³ · e₁⁴` gives a solution `(m, k, U) = (v, u, M)` of (A) with
`u v = ± e₁`.

### The solution shrank (`quartic_aux`)

Start with `(m, k)` in (A), no common factor, `k ≠ 0`. Step 1 gives `e` dividing `k`. Step 2
gives a new solution `(m', k')` of (A) with `k' ≠ 0` and `|m' k'| ≤ |e| ≤ |k|`. But
`|m| ≥ 2`, so

    |m' k'| ≤ |k| < |m k|.

The positive whole number `|m k|` has become strictly smaller, and the new solution again has
`k' ≠ 0`. Repeating gives an endless decreasing chain of positive whole numbers. There is no
such chain, so (A) has no solution with `k ≠ 0`. That is the claim.

## What Fermat would have needed

Nothing in Part 2 goes beyond what he did for `x⁴ − y⁴ = z²`, his one surviving proof: a
difference of squares, coprime factors, descent. The hard part is Part 1: seeing that the
seventh-power equation is a quadratic in `xyz`, and carrying out the expansion. That is a
page of algebra once the idea is there, but nothing in his surviving work points toward it,
and the idea gives nothing at 11 or 13. So this proof shows that exponent 7 was within reach
of his tools; it does not suggest that he had it.
