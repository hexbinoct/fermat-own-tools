import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Tactic.Ring

/-!
# The inequality of the means for six sums of squares, as an identity

For real numbers `a₁, …, a₆ ≥ 0` the inequality of the arithmetic and the geometric mean says
`6⁶·a₁a₂a₃a₄a₅a₆ ≤ (a₁ + … + a₆)⁶`. This file proves the same thing with no real numbers and no
order at all, in any commutative ring: if the six elements are sums of squares, then

    2·((a₁ + … + a₆)⁶ − 6⁶·a₁a₂a₃a₄a₅a₆)

is again a sum of squares (`isSumSq_amgm_six`). It is meant for number systems built from tuples
of whole numbers, where "a whole number that is a sum of squares is `≥ 0`" is available
(`Fermat/Kummer/Conjugations.lean`) and turns the statement into an inequality between integers.

The proof is two explicit identities, each checked by `ring`.

* Three terms (`isSumSq_amgm_three`):

      2((a+b+c)³ − 27abc) = (a+b+c)·((a−b)² + (b−c)² + (c−a)²) + 6·(a(b−c)² + b(c−a)² + c(a−b)²).

* Six terms, split into two triples with sums `S₁`, `S₂` and products `Π₁`, `Π₂`:

      2((S₁+S₂)⁶ − 6⁶Π₁Π₂) = 2(S₁−S₂)²·((S₁+S₂)⁴ + 4(S₁+S₂)²S₁S₂ + 16S₁²S₂²)
                               + 64·(S₁³·E₂ + 27Π₂·E₁),      E_i = 2(S_i³ − 27Π_i),

  that is: first the two means against each other (`(S₁+S₂)² − 4S₁S₂ = (S₁−S₂)²`), then each
  triple by the three-term identity.

Both identities are classical (they are the usual proofs of the inequality of the means for
three terms and for two terms, written without division).
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- **The inequality of the means for three sums of squares**: twice `(a+b+c)³ − 27abc` is a
sum of squares. -/
theorem isSumSq_amgm_three {a b c : R} (ha : IsSumSq a) (hb : IsSumSq b) (hc : IsSumSq c) :
    IsSumSq (2 * ((a + b + c) ^ 3 - 27 * (a * b * c))) := by
  have e : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) +
        ((6 : ℕ) : R) * (a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) +
          c * ((a - b) * (a - b))) := by
    push_cast; ring
  rw [e]
  have hab : IsSumSq ((a - b) * (a - b)) := .mul_self _
  have hbc : IsSumSq ((b - c) * (b - c)) := .mul_self _
  have hca : IsSumSq ((c - a) * (c - a)) := .mul_self _
  exact (((ha.add hb).add hc).mul ((hab.add hbc).add hca)).add
    ((IsSumSq.natCast 6).mul (((ha.mul hbc).add (hb.mul hca)).add (hc.mul hab)))

/-- **The inequality of the means for six sums of squares**: twice
`(a₁+a₂+a₃+b₁+b₂+b₃)⁶ − 6⁶·a₁a₂a₃b₁b₂b₃` is a sum of squares. -/
theorem isSumSq_amgm_six {a₁ a₂ a₃ b₁ b₂ b₃ : R} (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂)
    (ha₃ : IsSumSq a₃) (hb₁ : IsSumSq b₁) (hb₂ : IsSumSq b₂) (hb₃ : IsSumSq b₃) :
    IsSumSq (2 * ((a₁ + a₂ + a₃ + b₁ + b₂ + b₃) ^ 6 -
      6 ^ 6 * (a₁ * a₂ * a₃ * b₁ * b₂ * b₃))) := by
  have hS₁ : IsSumSq (a₁ + a₂ + a₃) := (ha₁.add ha₂).add ha₃
  have hS₂ : IsSumSq (b₁ + b₂ + b₃) := (hb₁.add hb₂).add hb₃
  have hE₁ := isSumSq_amgm_three ha₁ ha₂ ha₃
  have hE₂ := isSumSq_amgm_three hb₁ hb₂ hb₃
  have hP₂ : IsSumSq (b₁ * b₂ * b₃) := (hb₁.mul hb₂).mul hb₃
  have e : 2 * ((a₁ + a₂ + a₃ + b₁ + b₂ + b₃) ^ 6 - 6 ^ 6 * (a₁ * a₂ * a₃ * b₁ * b₂ * b₃)) =
      ((2 : ℕ) : R) * (((a₁ + a₂ + a₃) - (b₁ + b₂ + b₃)) * ((a₁ + a₂ + a₃) - (b₁ + b₂ + b₃))) *
        ((((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃)) ^ 2 * ((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃)) ^ 2) +
          ((4 : ℕ) : R) * ((((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃)) * ((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃))) *
            ((a₁ + a₂ + a₃) * (b₁ + b₂ + b₃))) +
          ((16 : ℕ) : R) * (((a₁ + a₂ + a₃) * (b₁ + b₂ + b₃)) *
            ((a₁ + a₂ + a₃) * (b₁ + b₂ + b₃)))) +
      ((64 : ℕ) : R) * ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃) * (a₁ + a₂ + a₃) *
          (2 * ((b₁ + b₂ + b₃) ^ 3 - 27 * (b₁ * b₂ * b₃))) +
        ((27 : ℕ) : R) * (b₁ * b₂ * b₃) * (2 * ((a₁ + a₂ + a₃) ^ 3 - 27 * (a₁ * a₂ * a₃)))) := by
    push_cast; ring
  rw [e]
  have hd : IsSumSq (((a₁ + a₂ + a₃) - (b₁ + b₂ + b₃)) * ((a₁ + a₂ + a₃) - (b₁ + b₂ + b₃))) :=
    .mul_self _
  have h4 : IsSumSq (((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃)) ^ 2 *
      ((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃)) ^ 2) := .mul_self _
  have h2 : IsSumSq (((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃)) *
      ((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃))) := .mul_self _
  have h0 : IsSumSq (((a₁ + a₂ + a₃) * (b₁ + b₂ + b₃)) * ((a₁ + a₂ + a₃) * (b₁ + b₂ + b₃))) :=
    .mul_self _
  exact (((IsSumSq.natCast 2).mul hd).mul
      ((h4.add ((IsSumSq.natCast 4).mul (h2.mul (hS₁.mul hS₂)))).add
        ((IsSumSq.natCast 16).mul h0))).add
    ((IsSumSq.natCast 64).mul ((((hS₁.mul hS₁).mul hS₁).mul hE₂).add
      (((IsSumSq.natCast 27).mul hP₂).mul hE₁)))

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_six
