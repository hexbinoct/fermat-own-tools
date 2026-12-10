import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Tactic.Ring

/-!
# The inequality of the means for eight sums of squares, as an identity

For real numbers `a₁, …, a₈ ≥ 0` the inequality of the arithmetic and the geometric mean says
`8⁸·a₁a₂…a₈ ≤ (a₁ + … + a₈)⁸`. This file proves the same thing with no real numbers and no
order at all, in any commutative ring: if the eight elements are sums of squares, then

    (a₁ + … + a₈)⁸ − 8⁸·a₁a₂…a₈

is again a sum of squares (`isSumSq_amgm_eight`). It is the companion of `Fermat/Kummer/AmGm.lean`
(three and six terms) and is used in the same way: in a number system built from tuples of
whole numbers, "a whole number that is a sum of squares is `≥ 0`"
(`Fermat/Kummer/Conjugations.lean`) turns the statement into an inequality between integers.

For a number of terms that is a power of two no factor 2 is needed, and the proof is the usual
one by doubling, written without division. With `S₁`, `S₂` the sums of the two halves, `Π₁`, `Π₂`
their products, `m` the size of a half and `E_i = S_i^m − m^m·Π_i`:

* two terms (`isSumSq_amgm_two`):

      (a + b)² − 4ab = (a − b)²;

* four terms (`isSumSq_amgm_four`, `m = 2`):

      (S₁+S₂)⁴ − 4⁴Π₁Π₂ = (S₁−S₂)²·((S₁+S₂)² + 4S₁S₂) + 16·(S₁²·E₂ + 4Π₂·E₁);

* eight terms (`isSumSq_amgm_eight`, `m = 4`):

      (S₁+S₂)⁸ − 8⁸Π₁Π₂ = (S₁−S₂)²·((S₁+S₂)² + 4S₁S₂)·((S₁+S₂)⁴ + 16S₁²S₂²)
                            + 256·(S₁⁴·E₂ + 256Π₂·E₁).

That is: first the two half-sums against each other (`(S₁+S₂)^(2m) − (4S₁S₂)^m` has the factor
`(S₁+S₂)² − 4S₁S₂ = (S₁−S₂)²`, and the other factor is a sum of squares), then each half by the
previous case. Each identity is checked by `ring`. All of this is classical (Cauchy's proof of
the inequality of the means for `2^k` terms).
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- **The inequality of the means for two sums of squares**: `(a+b)² − 4ab` is a square. (The
hypotheses are not used; they are there so that the three statements have the same shape.) -/
theorem isSumSq_amgm_two {a b : R} (_ha : IsSumSq a) (_hb : IsSumSq b) :
    IsSumSq ((a + b) ^ 2 - 2 ^ 2 * (a * b)) := by
  have e : (a + b) ^ 2 - 2 ^ 2 * (a * b) = (a - b) * (a - b) := by ring
  rw [e]
  exact .mul_self _

/-- **The inequality of the means for four sums of squares**: `(a+b+c+d)⁴ − 4⁴·abcd` is a sum
of squares. -/
theorem isSumSq_amgm_four {a b c d : R} (ha : IsSumSq a) (hb : IsSumSq b) (hc : IsSumSq c)
    (hd : IsSumSq d) : IsSumSq ((a + b + c + d) ^ 4 - 4 ^ 4 * (a * b * c * d)) := by
  have hS₁ : IsSumSq (a + b) := ha.add hb
  have hS₂ : IsSumSq (c + d) := hc.add hd
  have hE₁ := isSumSq_amgm_two ha hb
  have hE₂ := isSumSq_amgm_two hc hd
  have hP₂ : IsSumSq (c * d) := hc.mul hd
  have e : (a + b + c + d) ^ 4 - 4 ^ 4 * (a * b * c * d) =
      (((a + b) - (c + d)) * ((a + b) - (c + d))) *
        ((((a + b) + (c + d)) * ((a + b) + (c + d))) + ((4 : ℕ) : R) * ((a + b) * (c + d))) +
      ((16 : ℕ) : R) * ((a + b) * (a + b) * ((c + d) ^ 2 - 2 ^ 2 * (c * d)) +
        ((4 : ℕ) : R) * (c * d) * ((a + b) ^ 2 - 2 ^ 2 * (a * b))) := by
    push_cast; ring
  rw [e]
  have hdf : IsSumSq (((a + b) - (c + d)) * ((a + b) - (c + d))) := .mul_self _
  have h2 : IsSumSq (((a + b) + (c + d)) * ((a + b) + (c + d))) := .mul_self _
  exact (hdf.mul (h2.add ((IsSumSq.natCast 4).mul (hS₁.mul hS₂)))).add
    ((IsSumSq.natCast 16).mul (((hS₁.mul hS₁).mul hE₂).add
      (((IsSumSq.natCast 4).mul hP₂).mul hE₁)))

/-- The identity for eight terms, in the two half-sums and the two half-products. -/
private theorem amgm_eight_aux (S₁ S₂ P₁ P₂ : R) :
    (S₁ + S₂) ^ 8 - 8 ^ 8 * (P₁ * P₂) =
      ((S₁ - S₂) * (S₁ - S₂)) * (((S₁ + S₂) * (S₁ + S₂)) + ((4 : ℕ) : R) * (S₁ * S₂)) *
        (((S₁ + S₂) ^ 2 * (S₁ + S₂) ^ 2) + ((16 : ℕ) : R) * ((S₁ * S₂) * (S₁ * S₂))) +
      ((256 : ℕ) : R) * ((S₁ * S₁) * (S₁ * S₁) * (S₂ ^ 4 - 4 ^ 4 * P₂) +
        ((256 : ℕ) : R) * P₂ * (S₁ ^ 4 - 4 ^ 4 * P₁)) := by
  push_cast; ring

/-- **The inequality of the means for eight sums of squares**:
`(a₁+a₂+a₃+a₄+b₁+b₂+b₃+b₄)⁸ − 8⁸·a₁a₂a₃a₄b₁b₂b₃b₄` is a sum of squares. -/
theorem isSumSq_amgm_eight {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : R} (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂)
    (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (hb₁ : IsSumSq b₁) (hb₂ : IsSumSq b₂)
    (hb₃ : IsSumSq b₃) (hb₄ : IsSumSq b₄) :
    IsSumSq ((a₁ + a₂ + a₃ + a₄ + b₁ + b₂ + b₃ + b₄) ^ 8 -
      8 ^ 8 * (a₁ * a₂ * a₃ * a₄ * b₁ * b₂ * b₃ * b₄)) := by
  have hS₁ : IsSumSq (a₁ + a₂ + a₃ + a₄) := ((ha₁.add ha₂).add ha₃).add ha₄
  have hS₂ : IsSumSq (b₁ + b₂ + b₃ + b₄) := ((hb₁.add hb₂).add hb₃).add hb₄
  have hE₁ := isSumSq_amgm_four ha₁ ha₂ ha₃ ha₄
  have hE₂ := isSumSq_amgm_four hb₁ hb₂ hb₃ hb₄
  have hP₂ : IsSumSq (b₁ * b₂ * b₃ * b₄) := ((hb₁.mul hb₂).mul hb₃).mul hb₄
  have es : a₁ + a₂ + a₃ + a₄ + b₁ + b₂ + b₃ + b₄ = (a₁ + a₂ + a₃ + a₄) + (b₁ + b₂ + b₃ + b₄) := by
    ring
  have ep : a₁ * a₂ * a₃ * a₄ * b₁ * b₂ * b₃ * b₄ = (a₁ * a₂ * a₃ * a₄) * (b₁ * b₂ * b₃ * b₄) := by
    ring
  rw [es, ep, amgm_eight_aux]
  exact (((IsSumSq.mul_self _).mul
        ((IsSumSq.mul_self _).add ((IsSumSq.natCast 4).mul (hS₁.mul hS₂)))).mul
      ((IsSumSq.mul_self _).add ((IsSumSq.natCast 16).mul (.mul_self _)))).add
    ((IsSumSq.natCast 256).mul (((IsSumSq.mul_self _).mul hE₂).add
      (((IsSumSq.natCast 256).mul hP₂).mul hE₁)))

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_eight
