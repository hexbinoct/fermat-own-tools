import Fermat.Kummer.AmGmEleven

/-!
# The inequality of the means for eighteen sums of squares, as an identity

For real numbers `a₁, …, a₁₈ ≥ 0` the inequality of the arithmetic and the geometric mean says
`18¹⁸·a₁a₂…a₁₈ ≤ (a₁ + … + a₁₈)¹⁸`. This file proves, with no real numbers and no order at all,
in any commutative ring: if the eighteen elements are sums of squares, with sum `S` and product
`Π`, then

    32³²·S¹⁴·(S¹⁸ − 18¹⁸·Π)

is again a sum of squares (`isSumSq_amgm_eighteen`). The factor `32³²·S¹⁴` costs nothing where
the statement is used: in a number system built from tuples of whole numbers, "a whole number
that is a sum of squares is `≥ 0`" (`Fermat/Kummer/Conjugations.lean`) turns it into an
inequality between integers, and there `S` is a whole number `≥ 0`, which can be divided out
when it is not zero.

Eighteen is above sixteen, the largest power of two that the files for fewer terms needed, so
the proof has two steps, both classical (Cauchy's proof of the inequality of the means: first
the powers of two by doubling, then backwards to any number of terms by filling up with the
mean), written without division.

* Thirty-two terms (`isSumSq_amgm_thirtyTwo`): `(a₁ + … + a₃₂)³² − 32³²·a₁…a₃₂` is a sum of
  squares. This is the doubling step of `AmGmEight.lean` and `AmGmEleven.lean` once more. With
  `S₁`, `S₂` the sums of the two halves, `Π₁`, `Π₂` their products and `E_i = S_i¹⁶ − 16¹⁶·Π_i`
  (sums of squares by the sixteen-term statement `isSumSq_amgm_sixteen`):

      (S₁+S₂)³² − 32³²Π₁Π₂ = (S₁−S₂)²·((S₁+S₂)² + 4S₁S₂)·((S₁+S₂)⁴ + 16S₁²S₂²)
                               ·((S₁+S₂)⁸ + 256S₁⁴S₂⁴)·((S₁+S₂)¹⁶ + 65536S₁⁸S₂⁸)
                             + 4¹⁶·(S₁¹⁶·E₂ + 16¹⁶Π₂·E₁)

  (`(S₁+S₂)³² − (4S₁S₂)¹⁶` has the factor `(S₁+S₂)² − 4S₁S₂ = (S₁−S₂)²`, and the other factors
  are sums of squares; `32³² = 4¹⁶·16¹⁶·16¹⁶`).
* Eighteen terms: apply the thirty-two-term statement to `18a₁, …, 18a₁₈` and fourteen times
  `S`. Their sum is `32S` and their product is `18¹⁸·Π·S¹⁴`, and

      (32S)³² − 32³²·18¹⁸·Π·S¹⁴ = 32³²·S¹⁴·(S¹⁸ − 18¹⁸·Π).

  (With real numbers one would take the mean `S/18` fourteen times; multiplying the first
  eighteen terms by 18 instead avoids the division. Eighteen is `2·9`, so one could also group
  into two halves of nine, with the nine-term statement of `Fermat/Kummer/AmGmNine.lean`; the
  step backwards from thirty-two is the one that works for every number of terms up to
  thirty-two.)

Each identity is checked by `ring`.
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- The identity for thirty-two terms, in the two half-sums and the two half-products
(`4294967296 = 4¹⁶`, `18446744073709551616 = 16¹⁶`). -/
private theorem amgm_thirtyTwo_aux (S₁ S₂ P₁ P₂ : R) :
    (S₁ + S₂) ^ 32 - 32 ^ 32 * (P₁ * P₂) =
      ((S₁ - S₂) * (S₁ - S₂)) * (((S₁ + S₂) * (S₁ + S₂)) + ((4 : ℕ) : R) * (S₁ * S₂)) *
        (((S₁ + S₂) ^ 2 * (S₁ + S₂) ^ 2) + ((16 : ℕ) : R) * ((S₁ * S₂) * (S₁ * S₂))) *
        (((S₁ + S₂) ^ 4 * (S₁ + S₂) ^ 4) +
          ((256 : ℕ) : R) * ((S₁ * S₂) ^ 2 * (S₁ * S₂) ^ 2)) *
        (((S₁ + S₂) ^ 8 * (S₁ + S₂) ^ 8) +
          ((65536 : ℕ) : R) * ((S₁ * S₂) ^ 4 * (S₁ * S₂) ^ 4)) +
      ((4294967296 : ℕ) : R) * ((S₁ ^ 8 * S₁ ^ 8) * (S₂ ^ 16 - 16 ^ 16 * P₂) +
        ((18446744073709551616 : ℕ) : R) * P₂ * (S₁ ^ 16 - 16 ^ 16 * P₁)) := by
  push_cast; ring

/-- **The inequality of the means for thirty-two sums of squares**:
`(a₁+…+a₁₆+b₁+…+b₁₆)³² − 32³²·a₁…a₁₆b₁…b₁₆` is a sum of squares. -/
theorem isSumSq_amgm_thirtyTwo {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ b₁ b₂ b₃ b₄
    b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅ b₁₆ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (hb₁ : IsSumSq b₁) (hb₂ : IsSumSq b₂)
    (hb₃ : IsSumSq b₃) (hb₄ : IsSumSq b₄) (hb₅ : IsSumSq b₅) (hb₆ : IsSumSq b₆) (hb₇ : IsSumSq b₇)
    (hb₈ : IsSumSq b₈) (hb₉ : IsSumSq b₉) (hb₁₀ : IsSumSq b₁₀) (hb₁₁ : IsSumSq b₁₁)
    (hb₁₂ : IsSumSq b₁₂) (hb₁₃ : IsSumSq b₁₃) (hb₁₄ : IsSumSq b₁₄) (hb₁₅ : IsSumSq b₁₅)
    (hb₁₆ : IsSumSq b₁₆) :
    IsSumSq ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
      b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₁₀ + b₁₁ + b₁₂ + b₁₃ + b₁₄ + b₁₅ + b₁₆) ^ 32 -
      32 ^ 32 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ * b₁ *
          b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈ * b₉ * b₁₀ * b₁₁ * b₁₂ * b₁₃ * b₁₄ * b₁₅ * b₁₆)) := by
  have hS₁ : IsSumSq (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ +
      a₁₅ + a₁₆) :=
    ((((((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add ha₉).add
      ha₁₀).add ha₁₁).add ha₁₂).add ha₁₃).add ha₁₄).add ha₁₅).add ha₁₆
  have hS₂ : IsSumSq (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₁₀ + b₁₁ + b₁₂ + b₁₃ + b₁₄ +
      b₁₅ + b₁₆) :=
    ((((((((((((((hb₁.add hb₂).add hb₃).add hb₄).add hb₅).add hb₆).add hb₇).add hb₈).add hb₉).add
      hb₁₀).add hb₁₁).add hb₁₂).add hb₁₃).add hb₁₄).add hb₁₅).add hb₁₆
  have hE₁ := isSumSq_amgm_sixteen ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ ha₁₂ ha₁₃ ha₁₄ ha₁₅
    ha₁₆
  have hE₂ := isSumSq_amgm_sixteen hb₁ hb₂ hb₃ hb₄ hb₅ hb₆ hb₇ hb₈ hb₉ hb₁₀ hb₁₁ hb₁₂ hb₁₃ hb₁₄ hb₁₅
    hb₁₆
  have hP₂ : IsSumSq (b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈ * b₉ * b₁₀ * b₁₁ * b₁₂ * b₁₃ * b₁₄ *
      b₁₅ * b₁₆) :=
    ((((((((((((((hb₁.mul hb₂).mul hb₃).mul hb₄).mul hb₅).mul hb₆).mul hb₇).mul hb₈).mul hb₉).mul
      hb₁₀).mul hb₁₁).mul hb₁₂).mul hb₁₃).mul hb₁₄).mul hb₁₅).mul hb₁₆
  have es : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
      b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₁₀ + b₁₁ + b₁₂ + b₁₃ + b₁₄ + b₁₅ + b₁₆ =
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆) +
        (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₁₀ + b₁₁ + b₁₂ + b₁₃ + b₁₄ + b₁₅ + b₁₆) := by
    ring
  have ep : a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
      b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈ * b₉ * b₁₀ * b₁₁ * b₁₂ * b₁₃ * b₁₄ * b₁₅ * b₁₆ =
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆) *
        (b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈ * b₉ * b₁₀ * b₁₁ * b₁₂ * b₁₃ * b₁₄ * b₁₅ * b₁₆) := by
    ring
  rw [es, ep, amgm_thirtyTwo_aux]
  exact (((((IsSumSq.mul_self _).mul
            ((IsSumSq.mul_self _).add ((IsSumSq.natCast 4).mul (hS₁.mul hS₂)))).mul
          ((IsSumSq.mul_self _).add ((IsSumSq.natCast 16).mul (.mul_self _)))).mul
        ((IsSumSq.mul_self _).add ((IsSumSq.natCast 256).mul (.mul_self _)))).mul
      ((IsSumSq.mul_self _).add ((IsSumSq.natCast 65536).mul (.mul_self _)))).add
    ((IsSumSq.natCast 4294967296).mul (((IsSumSq.mul_self _).mul hE₂).add
      (((IsSumSq.natCast 18446744073709551616).mul hP₂).mul hE₁)))

/-- The step from thirty-two terms back to eighteen, with the sum `S` of the eighteen as a
letter of its own (so that `ring` does not expand its powers): the thirty-two terms are
`18a₁, …, 18a₁₈` and fourteen times `S`. -/
private theorem amgm_eighteen_aux {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇
    a₁₈ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (ha₁₇ : IsSumSq a₁₇) (ha₁₈ : IsSumSq a₁₈) (S : R)
    (hS : S = a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
      a₁₇ + a₁₈)
    (hs : IsSumSq S) :
    IsSumSq (32 ^ 32 * (S ^ 14 * (S ^ 18 - 18 ^ 18 *
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ * a₁₇ *
        a₁₈)))) := by
  have n : IsSumSq ((18 : ℕ) : R) := IsSumSq.natCast 18
  have h := isSumSq_amgm_thirtyTwo (n.mul ha₁) (n.mul ha₂) (n.mul ha₃) (n.mul ha₄) (n.mul ha₅)
    (n.mul ha₆) (n.mul ha₇) (n.mul ha₈) (n.mul ha₉) (n.mul ha₁₀) (n.mul ha₁₁) (n.mul ha₁₂)
    (n.mul ha₁₃) (n.mul ha₁₄) (n.mul ha₁₅) (n.mul ha₁₆) (n.mul ha₁₇) (n.mul ha₁₈) hs hs hs hs hs hs
    hs hs hs hs hs hs hs hs
  have es : ((18 : ℕ) : R) * a₁ + ((18 : ℕ) : R) * a₂ + ((18 : ℕ) : R) * a₃ + ((18 : ℕ) : R) * a₄ +
      ((18 : ℕ) : R) * a₅ + ((18 : ℕ) : R) * a₆ + ((18 : ℕ) : R) * a₇ + ((18 : ℕ) : R) * a₈ +
      ((18 : ℕ) : R) * a₉ + ((18 : ℕ) : R) * a₁₀ + ((18 : ℕ) : R) * a₁₁ + ((18 : ℕ) : R) * a₁₂ +
      ((18 : ℕ) : R) * a₁₃ + ((18 : ℕ) : R) * a₁₄ + ((18 : ℕ) : R) * a₁₅ + ((18 : ℕ) : R) * a₁₆ +
      ((18 : ℕ) : R) * a₁₇ + ((18 : ℕ) : R) * a₁₈ + S + S + S + S + S + S + S + S + S + S + S + S +
      S + S = 32 * S := by
    have e : ((18 : ℕ) : R) * a₁ + ((18 : ℕ) : R) * a₂ + ((18 : ℕ) : R) * a₃ + ((18 : ℕ) : R) * a₄ +
        ((18 : ℕ) : R) * a₅ + ((18 : ℕ) : R) * a₆ + ((18 : ℕ) : R) * a₇ + ((18 : ℕ) : R) * a₈ +
        ((18 : ℕ) : R) * a₉ + ((18 : ℕ) : R) * a₁₀ + ((18 : ℕ) : R) * a₁₁ + ((18 : ℕ) : R) * a₁₂ +
        ((18 : ℕ) : R) * a₁₃ + ((18 : ℕ) : R) * a₁₄ + ((18 : ℕ) : R) * a₁₅ + ((18 : ℕ) : R) * a₁₆ +
        ((18 : ℕ) : R) * a₁₇ + ((18 : ℕ) : R) * a₁₈ + S + S + S + S + S + S + S + S + S + S + S +
        S + S + S =
        18 * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
          a₁₇ + a₁₈) + 14 * S := by
      push_cast; ring
    rw [e, ← hS]; ring
  have ep : ((18 : ℕ) : R) * a₁ * (((18 : ℕ) : R) * a₂) * (((18 : ℕ) : R) * a₃) *
      (((18 : ℕ) : R) * a₄) * (((18 : ℕ) : R) * a₅) * (((18 : ℕ) : R) * a₆) *
      (((18 : ℕ) : R) * a₇) * (((18 : ℕ) : R) * a₈) * (((18 : ℕ) : R) * a₉) *
      (((18 : ℕ) : R) * a₁₀) * (((18 : ℕ) : R) * a₁₁) * (((18 : ℕ) : R) * a₁₂) *
      (((18 : ℕ) : R) * a₁₃) * (((18 : ℕ) : R) * a₁₄) * (((18 : ℕ) : R) * a₁₅) *
      (((18 : ℕ) : R) * a₁₆) * (((18 : ℕ) : R) * a₁₇) * (((18 : ℕ) : R) * a₁₈) * S * S * S * S * S *
      S * S * S * S * S * S * S * S * S =
      18 ^ 18 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ *
        a₁₆ * a₁₇ * a₁₈) * S ^ 14 := by
    push_cast; ring
  have e : (32 * S) ^ 32 - 32 ^ 32 *
      (18 ^ 18 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ *
        a₁₆ * a₁₇ * a₁₈) * S ^ 14) =
      32 ^ 32 * (S ^ 14 * (S ^ 18 - 18 ^ 18 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
          a₁₇ * a₁₈))) := by
    ring
  rw [es, ep, e] at h
  exact h

/-- **The inequality of the means for eighteen sums of squares**: with `S = a₁ + … + a₁₈` and
`Π = a₁·…·a₁₈`, the element `32³²·S¹⁴·(S¹⁸ − 18¹⁸·Π)` is a sum of squares. -/
theorem isSumSq_amgm_eighteen {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (ha₁₇ : IsSumSq a₁₇) (ha₁₈ : IsSumSq a₁₈) :
    IsSumSq (32 ^ 32 *
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ + a₁₇ +
        a₁₈) ^ 14 *
        ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
          a₁₇ + a₁₈) ^ 18 -
          18 ^ 18 *
            (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
              a₁₇ * a₁₈)))) :=
  amgm_eighteen_aux ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ ha₁₂ ha₁₃ ha₁₄ ha₁₅ ha₁₆ ha₁₇ ha₁₈
    _ rfl
    (((((((((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add ha₉).add
      ha₁₀).add ha₁₁).add ha₁₂).add ha₁₃).add ha₁₄).add ha₁₅).add ha₁₆).add ha₁₇).add ha₁₈)

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_thirtyTwo
#print axioms Fermat.Kummer.isSumSq_amgm_eighteen
