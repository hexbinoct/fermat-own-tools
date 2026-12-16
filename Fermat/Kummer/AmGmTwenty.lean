import Fermat.Kummer.AmGmEighteen

/-!
# The inequality of the means for twenty and for twenty-one sums of squares, as identities

For real numbers `a₁, …, a_n ≥ 0` the inequality of the arithmetic and the geometric mean says
`nⁿ·a₁a₂…a_n ≤ (a₁ + … + a_n)ⁿ`. This file proves, with no real numbers and no order at all, in
any commutative ring: if twenty elements are sums of squares, with sum `S` and product `Π`, then

    32³²·S¹²·(S²⁰ − 20²⁰·Π)

is again a sum of squares (`isSumSq_amgm_twenty`), and if twenty-one elements are sums of
squares, with sum `S` and product `Π`, then

    32³²·S¹¹·(S²¹ − 21²¹·Π)

is again a sum of squares (`isSumSq_amgm_twentyOne`). The factors `32³²·S¹²` and `32³²·S¹¹`
cost nothing where the statements are used: in a number system built from tuples of whole
numbers, "a whole number that is a sum of squares is `≥ 0`" (`Fermat/Kummer/Conjugations.lean`)
turns them into inequalities between integers, and there `S` is a whole number `≥ 0`, which can
be divided out when it is not zero.

Both are the second step of `Fermat/Kummer/AmGmEighteen.lean` once more (Cauchy's proof of the
inequality of the means, backwards from a power of two by filling up with the mean; classical),
written without division, from the thirty-two-term statement `isSumSq_amgm_thirtyTwo` of that
file.

* Twenty terms: apply it to `20a₁, …, 20a₂₀` and twelve times `S`. Their sum is `32S` and their
  product is `20²⁰·Π·S¹²`, and

      (32S)³² − 32³²·20²⁰·Π·S¹² = 32³²·S¹²·(S²⁰ − 20²⁰·Π).

* Twenty-one terms: apply it to `21a₁, …, 21a₂₁` and eleven times `S`. Their sum is `32S` and
  their product is `21²¹·Π·S¹¹`, and

      (32S)³² − 32³²·21²¹·Π·S¹¹ = 32³²·S¹¹·(S²¹ − 21²¹·Π).

(With real numbers one would take the mean `S/20` twelve times, resp. `S/21` eleven times;
multiplying the first terms by 20, resp. 21, instead avoids the division.)

Each identity is checked by `ring`.
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- The step from thirty-two terms back to twenty, with the sum `S` of the twenty as a
letter of its own (so that `ring` does not expand its powers): the thirty-two terms are
`20a₁, …, 20a₂₀` and twelve times `S`. -/
private theorem amgm_twenty_aux {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉
    a₂₀ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (ha₁₇ : IsSumSq a₁₇) (ha₁₈ : IsSumSq a₁₈)
    (ha₁₉ : IsSumSq a₁₉) (ha₂₀ : IsSumSq a₂₀) (S : R)
    (hS : S = a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
      a₁₇ + a₁₈ + a₁₉ + a₂₀)
    (hs : IsSumSq S) :
    IsSumSq (32 ^ 32 * (S ^ 12 * (S ^ 20 - 20 ^ 20 *
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ * a₁₇ *
        a₁₈ * a₁₉ * a₂₀)))) := by
  have n : IsSumSq ((20 : ℕ) : R) := IsSumSq.natCast 20
  have h := isSumSq_amgm_thirtyTwo (n.mul ha₁) (n.mul ha₂) (n.mul ha₃) (n.mul ha₄) (n.mul ha₅)
    (n.mul ha₆) (n.mul ha₇) (n.mul ha₈) (n.mul ha₉) (n.mul ha₁₀) (n.mul ha₁₁) (n.mul ha₁₂)
    (n.mul ha₁₃) (n.mul ha₁₄) (n.mul ha₁₅) (n.mul ha₁₆) (n.mul ha₁₇) (n.mul ha₁₈) (n.mul ha₁₉)
    (n.mul ha₂₀) hs hs hs hs hs hs hs hs hs hs hs hs
  have es : ((20 : ℕ) : R) * a₁ + ((20 : ℕ) : R) * a₂ + ((20 : ℕ) : R) * a₃ + ((20 : ℕ) : R) * a₄ +
      ((20 : ℕ) : R) * a₅ + ((20 : ℕ) : R) * a₆ + ((20 : ℕ) : R) * a₇ + ((20 : ℕ) : R) * a₈ +
      ((20 : ℕ) : R) * a₉ + ((20 : ℕ) : R) * a₁₀ + ((20 : ℕ) : R) * a₁₁ + ((20 : ℕ) : R) * a₁₂ +
      ((20 : ℕ) : R) * a₁₃ + ((20 : ℕ) : R) * a₁₄ + ((20 : ℕ) : R) * a₁₅ + ((20 : ℕ) : R) * a₁₆ +
      ((20 : ℕ) : R) * a₁₇ + ((20 : ℕ) : R) * a₁₈ + ((20 : ℕ) : R) * a₁₉ + ((20 : ℕ) : R) * a₂₀ +
      S + S + S + S + S + S + S + S + S + S + S + S = 32 * S := by
    have e : ((20 : ℕ) : R) * a₁ + ((20 : ℕ) : R) * a₂ + ((20 : ℕ) : R) * a₃ + ((20 : ℕ) : R) * a₄ +
        ((20 : ℕ) : R) * a₅ + ((20 : ℕ) : R) * a₆ + ((20 : ℕ) : R) * a₇ + ((20 : ℕ) : R) * a₈ +
        ((20 : ℕ) : R) * a₉ + ((20 : ℕ) : R) * a₁₀ + ((20 : ℕ) : R) * a₁₁ + ((20 : ℕ) : R) * a₁₂ +
        ((20 : ℕ) : R) * a₁₃ + ((20 : ℕ) : R) * a₁₄ + ((20 : ℕ) : R) * a₁₅ + ((20 : ℕ) : R) * a₁₆ +
        ((20 : ℕ) : R) * a₁₇ + ((20 : ℕ) : R) * a₁₈ + ((20 : ℕ) : R) * a₁₉ + ((20 : ℕ) : R) * a₂₀ +
        S + S + S + S + S + S + S + S + S + S + S + S =
        20 * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
          a₁₇ + a₁₈ + a₁₉ + a₂₀) + 12 * S := by
      push_cast; ring
    rw [e, ← hS]; ring
  have ep : ((20 : ℕ) : R) * a₁ * (((20 : ℕ) : R) * a₂) * (((20 : ℕ) : R) * a₃) *
      (((20 : ℕ) : R) * a₄) * (((20 : ℕ) : R) * a₅) * (((20 : ℕ) : R) * a₆) *
      (((20 : ℕ) : R) * a₇) * (((20 : ℕ) : R) * a₈) * (((20 : ℕ) : R) * a₉) *
      (((20 : ℕ) : R) * a₁₀) * (((20 : ℕ) : R) * a₁₁) * (((20 : ℕ) : R) * a₁₂) *
      (((20 : ℕ) : R) * a₁₃) * (((20 : ℕ) : R) * a₁₄) * (((20 : ℕ) : R) * a₁₅) *
      (((20 : ℕ) : R) * a₁₆) * (((20 : ℕ) : R) * a₁₇) * (((20 : ℕ) : R) * a₁₈) *
      (((20 : ℕ) : R) * a₁₉) * (((20 : ℕ) : R) * a₂₀) * S * S * S * S * S * S * S * S * S * S * S *
      S =
      20 ^ 20 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ *
        a₁₆ * a₁₇ * a₁₈ * a₁₉ * a₂₀) * S ^ 12 := by
    push_cast; ring
  have e : (32 * S) ^ 32 - 32 ^ 32 *
      (20 ^ 20 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ *
        a₁₆ * a₁₇ * a₁₈ * a₁₉ * a₂₀) * S ^ 12) =
      32 ^ 32 * (S ^ 12 * (S ^ 20 - 20 ^ 20 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
          a₁₇ * a₁₈ * a₁₉ * a₂₀))) := by
    ring
  rw [es, ep, e] at h
  exact h

/-- **The inequality of the means for twenty sums of squares**: with `S = a₁ + … + a₂₀` and
`Π = a₁·…·a₂₀`, the element `32³²·S¹²·(S²⁰ − 20²⁰·Π)` is a sum of squares. -/
theorem isSumSq_amgm_twenty {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉
    a₂₀ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (ha₁₇ : IsSumSq a₁₇) (ha₁₈ : IsSumSq a₁₈)
    (ha₁₉ : IsSumSq a₁₉) (ha₂₀ : IsSumSq a₂₀) :
    IsSumSq (32 ^ 32 *
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ + a₁₇ +
        a₁₈ + a₁₉ + a₂₀) ^ 12 *
        ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
          a₁₇ + a₁₈ + a₁₉ + a₂₀) ^ 20 -
          20 ^ 20 *
            (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
              a₁₇ * a₁₈ * a₁₉ * a₂₀)))) :=
  amgm_twenty_aux ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ ha₁₂ ha₁₃ ha₁₄ ha₁₅ ha₁₆ ha₁₇ ha₁₈
    ha₁₉ ha₂₀
    _ rfl
    (((((((((((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add
      ha₉).add ha₁₀).add ha₁₁).add ha₁₂).add ha₁₃).add ha₁₄).add ha₁₅).add ha₁₆).add ha₁₇).add
      ha₁₈).add ha₁₉).add ha₂₀)

/-- The step from thirty-two terms back to twenty-one, with the sum `S` of the twenty-one as a
letter of its own (so that `ring` does not expand its powers): the thirty-two terms are
`21a₁, …, 21a₂₁` and eleven times `S`. -/
private theorem amgm_twentyOne_aux {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈
    a₁₉ a₂₀ a₂₁ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (ha₁₇ : IsSumSq a₁₇) (ha₁₈ : IsSumSq a₁₈)
    (ha₁₉ : IsSumSq a₁₉) (ha₂₀ : IsSumSq a₂₀) (ha₂₁ : IsSumSq a₂₁) (S : R)
    (hS : S = a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
      a₁₇ + a₁₈ + a₁₉ + a₂₀ + a₂₁)
    (hs : IsSumSq S) :
    IsSumSq (32 ^ 32 * (S ^ 11 * (S ^ 21 - 21 ^ 21 *
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ * a₁₇ *
        a₁₈ * a₁₉ * a₂₀ * a₂₁)))) := by
  have n : IsSumSq ((21 : ℕ) : R) := IsSumSq.natCast 21
  have h := isSumSq_amgm_thirtyTwo (n.mul ha₁) (n.mul ha₂) (n.mul ha₃) (n.mul ha₄) (n.mul ha₅)
    (n.mul ha₆) (n.mul ha₇) (n.mul ha₈) (n.mul ha₉) (n.mul ha₁₀) (n.mul ha₁₁) (n.mul ha₁₂)
    (n.mul ha₁₃) (n.mul ha₁₄) (n.mul ha₁₅) (n.mul ha₁₆) (n.mul ha₁₇) (n.mul ha₁₈) (n.mul ha₁₉)
    (n.mul ha₂₀) (n.mul ha₂₁) hs hs hs hs hs hs hs hs hs hs hs
  have es : ((21 : ℕ) : R) * a₁ + ((21 : ℕ) : R) * a₂ + ((21 : ℕ) : R) * a₃ + ((21 : ℕ) : R) * a₄ +
      ((21 : ℕ) : R) * a₅ + ((21 : ℕ) : R) * a₆ + ((21 : ℕ) : R) * a₇ + ((21 : ℕ) : R) * a₈ +
      ((21 : ℕ) : R) * a₉ + ((21 : ℕ) : R) * a₁₀ + ((21 : ℕ) : R) * a₁₁ + ((21 : ℕ) : R) * a₁₂ +
      ((21 : ℕ) : R) * a₁₃ + ((21 : ℕ) : R) * a₁₄ + ((21 : ℕ) : R) * a₁₅ + ((21 : ℕ) : R) * a₁₆ +
      ((21 : ℕ) : R) * a₁₇ + ((21 : ℕ) : R) * a₁₈ + ((21 : ℕ) : R) * a₁₉ + ((21 : ℕ) : R) * a₂₀ +
      ((21 : ℕ) : R) * a₂₁ + S + S + S + S + S + S + S + S + S + S + S = 32 * S := by
    have e : ((21 : ℕ) : R) * a₁ + ((21 : ℕ) : R) * a₂ + ((21 : ℕ) : R) * a₃ + ((21 : ℕ) : R) * a₄ +
        ((21 : ℕ) : R) * a₅ + ((21 : ℕ) : R) * a₆ + ((21 : ℕ) : R) * a₇ + ((21 : ℕ) : R) * a₈ +
        ((21 : ℕ) : R) * a₉ + ((21 : ℕ) : R) * a₁₀ + ((21 : ℕ) : R) * a₁₁ + ((21 : ℕ) : R) * a₁₂ +
        ((21 : ℕ) : R) * a₁₃ + ((21 : ℕ) : R) * a₁₄ + ((21 : ℕ) : R) * a₁₅ + ((21 : ℕ) : R) * a₁₆ +
        ((21 : ℕ) : R) * a₁₇ + ((21 : ℕ) : R) * a₁₈ + ((21 : ℕ) : R) * a₁₉ + ((21 : ℕ) : R) * a₂₀ +
        ((21 : ℕ) : R) * a₂₁ + S + S + S + S + S + S + S + S + S + S + S =
        21 * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
          a₁₇ + a₁₈ + a₁₉ + a₂₀ + a₂₁) + 11 * S := by
      push_cast; ring
    rw [e, ← hS]; ring
  have ep : ((21 : ℕ) : R) * a₁ * (((21 : ℕ) : R) * a₂) * (((21 : ℕ) : R) * a₃) *
      (((21 : ℕ) : R) * a₄) * (((21 : ℕ) : R) * a₅) * (((21 : ℕ) : R) * a₆) *
      (((21 : ℕ) : R) * a₇) * (((21 : ℕ) : R) * a₈) * (((21 : ℕ) : R) * a₉) *
      (((21 : ℕ) : R) * a₁₀) * (((21 : ℕ) : R) * a₁₁) * (((21 : ℕ) : R) * a₁₂) *
      (((21 : ℕ) : R) * a₁₃) * (((21 : ℕ) : R) * a₁₄) * (((21 : ℕ) : R) * a₁₅) *
      (((21 : ℕ) : R) * a₁₆) * (((21 : ℕ) : R) * a₁₇) * (((21 : ℕ) : R) * a₁₈) *
      (((21 : ℕ) : R) * a₁₉) * (((21 : ℕ) : R) * a₂₀) * (((21 : ℕ) : R) * a₂₁) * S * S * S * S * S *
      S * S * S * S * S * S =
      21 ^ 21 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ *
        a₁₆ * a₁₇ * a₁₈ * a₁₉ * a₂₀ * a₂₁) * S ^ 11 := by
    push_cast; ring
  have e : (32 * S) ^ 32 - 32 ^ 32 *
      (21 ^ 21 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ *
        a₁₆ * a₁₇ * a₁₈ * a₁₉ * a₂₀ * a₂₁) * S ^ 11) =
      32 ^ 32 * (S ^ 11 * (S ^ 21 - 21 ^ 21 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
          a₁₇ * a₁₈ * a₁₉ * a₂₀ * a₂₁))) := by
    ring
  rw [es, ep, e] at h
  exact h

/-- **The inequality of the means for twenty-one sums of squares**: with `S = a₁ + … + a₂₁` and
`Π = a₁·…·a₂₁`, the element `32³²·S¹¹·(S²¹ − 21²¹·Π)` is a sum of squares. -/
theorem isSumSq_amgm_twentyOne {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉
    a₂₀ a₂₁ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (ha₁₆ : IsSumSq a₁₆) (ha₁₇ : IsSumSq a₁₇) (ha₁₈ : IsSumSq a₁₈)
    (ha₁₉ : IsSumSq a₁₉) (ha₂₀ : IsSumSq a₂₀) (ha₂₁ : IsSumSq a₂₁) :
    IsSumSq (32 ^ 32 *
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ + a₁₇ +
        a₁₈ + a₁₉ + a₂₀ + a₂₁) ^ 11 *
        ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ +
          a₁₇ + a₁₈ + a₁₉ + a₂₀ + a₂₁) ^ 21 -
          21 ^ 21 *
            (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅ * a₁₆ *
              a₁₇ * a₁₈ * a₁₉ * a₂₀ * a₂₁)))) :=
  amgm_twentyOne_aux ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ ha₁₂ ha₁₃ ha₁₄ ha₁₅ ha₁₆ ha₁₇
    ha₁₈ ha₁₉ ha₂₀ ha₂₁
    _ rfl
    ((((((((((((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add
      ha₉).add ha₁₀).add ha₁₁).add ha₁₂).add ha₁₃).add ha₁₄).add ha₁₅).add ha₁₆).add ha₁₇).add
      ha₁₈).add ha₁₉).add ha₂₀).add ha₂₁)

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_twenty
#print axioms Fermat.Kummer.isSumSq_amgm_twentyOne
