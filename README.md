# Fermat's Last Theorem with Fermat's own tools

An attempt to get as far as possible toward `x^n + y^n = z^n` having no solutions (n ≥ 3)
using only techniques available in the 17th century: factorisation, coprimality, the little
theorem, infinite descent, composition of forms, symmetric functions. Everything claimed as
proved is checked by Lean 4 + Mathlib (`lake build`, no `sorry`, standard axioms only).

**Status: proved for every exponent from 3 to 10** (and every multiple of 3, 4, 5, 7).
Case I is proved for every prime exponent below 100,000.
No proof of the full theorem was found. The first open exponents are 11 and 13.

What the results suggest about Fermat's own claim is in [`RECONSTRUCTION.md`](RECONSTRUCTION.md).
The work is ongoing; every round, including the failures, is logged in [`JOURNAL.md`](JOURNAL.md).

This project was carried out with an AI assistant (Claude). The Lean proofs are checked by the
Lean kernel and do not depend on trusting how they were written; the experiments and the
historical discussion should be read with ordinary care.

## What is machine-checked

| Statement | Where |
|---|---|
| **Exponent 5**, complete | `Fermat/Five/Descent.lean` `fermatLastTheoremFive` |
| **Exponent 7**, complete, integers only | `Fermat/Seven/Quartic.lean` `fermatLastTheoremSeven` |
| Every exponent 3 ≤ n ≤ 10 | `Fermat/Frontier.lean` `fermatLastTheoremFor_le_ten` |
| Exact remaining gap: Case II for primes 11 ≤ p < 100,000, everything for p ≥ 100,000 | `Fermat/CaseI/Below100000.lean` `fermatLastTheorem_of_gap_100000` |
| Sophie Germain's theorem, general auxiliary-prime form | `Fermat/Germain.lean` `caseI` |
| Case I for every prime exponent p < 100,000 (9,591 exponents, one auxiliary prime each) | `Fermat/CaseI/Below100000.lean` `caseI_nat_lt_100000` |
| Any solution for exponent 11 has `xyz` divisible by `23·89·947·1409`; similar for 13, 17, 19, 23 | `Fermat/GermainPlan/Lists.lean` `dvd_11` … `dvd_23` |
| Case I forces `p² ∣ x+y+z` and `x^p ≡ x (mod p²)` | `Fermat/FermatQuotient.lean` `caseI_sq_dvd` |
| The descent lemma is not a general principle: false for cubes with `a² + 23b²`, `a² + 26b²`, for fifth powers with `a² + 47b²` | `Fermat/Reconstruction.lean` |
| Barriers: no derivation on ℤ; `(1, ω, ω²)` is a solution over any ring with a cube root of unity; unit solutions mod every prime `q ≡ 1 (mod 3)` | `Fermat/Barriers.lean` |

Exponents 3 and 4 are Mathlib's. "Case I" = `p` divides none of `x, y, z`; "Case II" = exactly one.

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

## Routes tried and where each stops

| | Route | Outcome |
|---|---|---|
| A | Congruences alone | Dead: `1 + (−1) + 0 = 0` is a real solution, and unit solutions exist mod every `q ≡ 1 (3)`. |
| B | Factor `x^p + y^p`, coprime factors are p-th powers, one auxiliary prime | Case I: Lean for every p < 100,000 (the hardest is 88,807, which needs `q = 2·113·p + 1`). Whether an auxiliary prime always exists is open. Cannot touch Case II. |
| J | Sophie Germain's larger plan: primes `q` such that the equation mod `q` forces `q ∣ xyz`; each divides `xyz` in both cases, and infinitely many would finish the proof | Only finitely many exist for each exponent: for 11 they are 23, 89, 947, 1409 and no other up to 200,000 (`experiments/path_j_germain_plan.py`). What survives is a Lean-checked divisibility: any solution for 11 has `xyz` divisible by 2,731,359,181. |
| C | Descent by composition of binary forms | Works for 3 (Mathlib) and, with a second layer, for 5 (here). For p ≥ 7 the two forms have degree (p−1)/2 in `x, y` and the lemma no longer returns `x, y`. |
| D | Descent on the Frey curve `Y² = X(X − a^p)(X + b^p)` | Descent speaks about points on the curve, not whether the curve can exist. No elementary counterpart found. |
| E | Integer analogue of the derivative proof for polynomials | Dead: ℤ has no nonzero derivation. |
| F | Symmetric functions, discriminant must be a square | Complete proof for 7. Degree in `q` grows as n/3, so no collapse from 11 on. |
| G | Look for any hidden low-dimensional piece at 11 | None. The symmetric quotient for 11 has zeta polynomial `3125T¹⁰ + 75T⁵ + 1` over F₅, irreducible: one 5-dimensional block. Among all primes only 7 has a 1-dimensional block; 13 has a 2-dimensional one (`experiments/path_g_quotient_zeta.gp`). |
| I | Exponent 13's two-dimensional block (quotient of `w¹³ = a(1−a)³` by the order-3 symmetry; model `y² = x⁶ − 8x⁴ − 8x³ + 8x² + 12x − 8`, matched against direct point counts) | Dead for descent, two independent reasons. No rational half-step: Frobenius acts irreducibly on the 2-torsion, so no difference-of-squares factorisation exists. And the block is not finite: it has a rational point of infinite order (no torsion, `L(1) = 0`, `L'(1) ≈ 1.13`), and the curve has at least three rational points while Fermat's equation contributes one (`experiments/path_i_block13*.gp`). |
| H | Use the remaining symmetry (p-th roots of unity): numbers with p−1 integer components | Needs unique factorisation (true for p ≤ 19, class number 3 at p = 23) and a lemma on units, tested by linear algebra mod p: holds at 11…31, **fails at 37, 59, 67, 101, 103, 131, 149, 157** (`experiments/path_h_unit_lemma.py`). At 37, 59, 67 the failing unit is exhibited, multiplied out mod p, and shown not to be a p-th power of anything by witness primes (`experiments/path_h_certify.py`). Not uniform. |

## Running

Lean runs in a container (sources bind-mounted, Mathlib in a named volume):

```
python tools/dk.py up                    # build image, start container
python tools/dk.py sh "lake update"      # first time only: fetch Mathlib + cache (~7 GB)
python tools/dk.py build                 # check everything
python tools/dk.py lean Fermat/Seven/Quartic.lean
```

The certificate files under `Fermat/CaseI/` and `Fermat/GermainPlan/Lists.lean` are generated
(`tools/gen_case1.py --all 100000`, `tools/gen_germain_plan.py`); the generators only search,
and Lean re-checks every line.

Experiments (Python + sympy) are in `experiments/`. The rank computation for the exponent-7
curve used PARI/GP inside the container; it guided the proof and is not part of it.
