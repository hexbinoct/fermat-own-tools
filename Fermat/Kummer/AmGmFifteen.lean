import Fermat.Kummer.AmGmEleven

/-!
# The inequality of the means for fifteen sums of squares, as an identity

For real numbers `a₁, …, a₁₅ ≥ 0` the inequality of the arithmetic and the geometric mean says
`15¹⁵·a₁a₂…a₁₅ ≤ (a₁ + … + a₁₅)¹⁵`. This file proves, with no real numbers and no order at all,
in any commutative ring: if the fifteen elements are sums of squares, with sum `S` and product
`Π`, then

    16¹⁶·S·(S¹⁵ − 15¹⁵·Π)

is again a sum of squares (`isSumSq_amgm_fifteen`). The factor `16¹⁶·S` costs nothing where the
statement is used: in a number system built from tuples of whole numbers, "a whole number that
is a sum of squares is `≥ 0`" (`Fermat/Kummer/Conjugations.lean`) turns it into an inequality
between integers, and there `S` is a whole number `≥ 0`, which can be divided out when it is not
zero.

The proof is the second step of `Fermat/Kummer/AmGmEleven.lean` once more (Cauchy's proof of the
inequality of the means, backwards from a power of two by filling up with the mean; classical),
written without division: apply the sixteen-term statement `isSumSq_amgm_sixteen` of that file
to `15a₁, …, 15a₁₅, S`. Their sum is `16S` and their product is `15¹⁵·Π·S`, and

    (16S)¹⁶ − 16¹⁶·15¹⁵·Π·S = 16¹⁶·S·(S¹⁵ − 15¹⁵·Π).

(With real numbers one would take the mean `S/15` once; multiplying the first fifteen terms by
15 instead avoids the division. Fifteen is `3·5`, so one could also group into three fives or
five threes; that would need a five-term statement, which is again obtained backwards from
eight. The direct step from sixteen is shorter, and it is the shortest of the kind: only one
place is filled up.)

Each identity is checked by `ring`.
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- The step from sixteen terms back to fifteen, with the sum `S` of the fifteen as a letter of
its own (so that `ring` does not expand its powers): the sixteen terms are `15a₁, …, 15a₁₅` and
`S`. -/
private theorem amgm_fifteen_aux {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) (S : R)
    (hS : S = a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅)
    (hs : IsSumSq S) :
    IsSumSq (16 ^ 16 * (S * (S ^ 15 - 15 ^ 15 *
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅)))) := by
  have n : IsSumSq ((15 : ℕ) : R) := IsSumSq.natCast 15
  have h := isSumSq_amgm_sixteen (n.mul ha₁) (n.mul ha₂) (n.mul ha₃) (n.mul ha₄) (n.mul ha₅)
    (n.mul ha₆) (n.mul ha₇) (n.mul ha₈) (n.mul ha₉) (n.mul ha₁₀) (n.mul ha₁₁) (n.mul ha₁₂)
    (n.mul ha₁₃) (n.mul ha₁₄) (n.mul ha₁₅) hs
  have es : ((15 : ℕ) : R) * a₁ + ((15 : ℕ) : R) * a₂ + ((15 : ℕ) : R) * a₃ + ((15 : ℕ) : R) * a₄ +
      ((15 : ℕ) : R) * a₅ + ((15 : ℕ) : R) * a₆ + ((15 : ℕ) : R) * a₇ + ((15 : ℕ) : R) * a₈ +
      ((15 : ℕ) : R) * a₉ + ((15 : ℕ) : R) * a₁₀ + ((15 : ℕ) : R) * a₁₁ + ((15 : ℕ) : R) * a₁₂ +
      ((15 : ℕ) : R) * a₁₃ + ((15 : ℕ) : R) * a₁₄ + ((15 : ℕ) : R) * a₁₅ + S = 16 * S := by
    have e : ((15 : ℕ) : R) * a₁ + ((15 : ℕ) : R) * a₂ + ((15 : ℕ) : R) * a₃ + ((15 : ℕ) : R) * a₄ +
        ((15 : ℕ) : R) * a₅ + ((15 : ℕ) : R) * a₆ + ((15 : ℕ) : R) * a₇ + ((15 : ℕ) : R) * a₈ +
        ((15 : ℕ) : R) * a₉ + ((15 : ℕ) : R) * a₁₀ + ((15 : ℕ) : R) * a₁₁ + ((15 : ℕ) : R) * a₁₂ +
        ((15 : ℕ) : R) * a₁₃ + ((15 : ℕ) : R) * a₁₄ + ((15 : ℕ) : R) * a₁₅ + S =
        15 * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅) +
          S := by
      push_cast; ring
    rw [e, ← hS]; ring
  have ep : ((15 : ℕ) : R) * a₁ * (((15 : ℕ) : R) * a₂) * (((15 : ℕ) : R) * a₃) *
      (((15 : ℕ) : R) * a₄) * (((15 : ℕ) : R) * a₅) * (((15 : ℕ) : R) * a₆) *
      (((15 : ℕ) : R) * a₇) * (((15 : ℕ) : R) * a₈) * (((15 : ℕ) : R) * a₉) *
      (((15 : ℕ) : R) * a₁₀) * (((15 : ℕ) : R) * a₁₁) * (((15 : ℕ) : R) * a₁₂) *
      (((15 : ℕ) : R) * a₁₃) * (((15 : ℕ) : R) * a₁₄) * (((15 : ℕ) : R) * a₁₅) * S =
      15 ^ 15 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅) *
        S := by
    push_cast; ring
  have e : (16 * S) ^ 16 - 16 ^ 16 *
      (15 ^ 15 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅) *
        S) =
      16 ^ 16 * (S * (S ^ 15 - 15 ^ 15 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅))) := by
    ring
  rw [es, ep, e] at h
  exact h

/-- **The inequality of the means for fifteen sums of squares**: with `S = a₁ + … + a₁₅` and
`Π = a₁·…·a₁₅`, the element `16¹⁶·S·(S¹⁵ − 15¹⁵·Π)` is a sum of squares. -/
theorem isSumSq_amgm_fifteen {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀)
    (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂) (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄)
    (ha₁₅ : IsSumSq a₁₅) :
    IsSumSq (16 ^ 16 *
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅) *
        ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅) ^ 15 -
          15 ^ 15 *
            (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄ * a₁₅)))) :=
  amgm_fifteen_aux ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ ha₁₂ ha₁₃ ha₁₄ ha₁₅ _ rfl
    ((((((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add ha₉).add
      ha₁₀).add ha₁₁).add ha₁₂).add ha₁₃).add ha₁₄).add ha₁₅)

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_fifteen
