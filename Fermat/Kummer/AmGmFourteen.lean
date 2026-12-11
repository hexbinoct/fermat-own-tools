import Fermat.Kummer.AmGmEleven

/-!
# The inequality of the means for fourteen sums of squares, as an identity

For real numbers `a₁, …, a₁₄ ≥ 0` the inequality of the arithmetic and the geometric mean says
`14¹⁴·a₁a₂…a₁₄ ≤ (a₁ + … + a₁₄)¹⁴`. This file proves, with no real numbers and no order at all,
in any commutative ring: if the fourteen elements are sums of squares, with sum `S` and product
`Π`, then

    16¹⁶·S²·(S¹⁴ − 14¹⁴·Π)

is again a sum of squares (`isSumSq_amgm_fourteen`). The factor `16¹⁶·S²` costs nothing where
the statement is used: in a number system built from tuples of whole numbers, "a whole number
that is a sum of squares is `≥ 0`" (`Fermat/Kummer/Conjugations.lean`) turns it into an
inequality between integers, and there `S` is a whole number `≥ 0`, which can be divided out
when it is not zero.

The proof is the second step of `Fermat/Kummer/AmGmEleven.lean` once more (Cauchy's proof of the
inequality of the means, backwards from a power of two by filling up with the mean; classical),
written without division: apply the sixteen-term statement `isSumSq_amgm_sixteen` of that file
to `14a₁, …, 14a₁₄, S, S`. Their sum is `16S` and their product is `14¹⁴·Π·S²`, and

    (16S)¹⁶ − 16¹⁶·14¹⁴·Π·S² = 16¹⁶·S²·(S¹⁴ − 14¹⁴·Π).

(With real numbers one would take the mean `S/14` twice; multiplying the first fourteen terms
by 14 instead avoids the division. Fourteen is `2·7`, so one could also group into two halves
of seven; that would need a seven-term statement, which is again obtained backwards from eight.
The direct step from sixteen is shorter.)

Each identity is checked by `ring`.
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- The step from sixteen terms back to fourteen, with the sum `S` of the fourteen as a letter
of its own (so that `ring` does not expand its powers): the sixteen terms are `14a₁, …, 14a₁₄`
and twice `S`. -/
private theorem amgm_fourteen_aux {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄)
    (ha₅ : IsSumSq a₅) (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈)
    (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀) (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂)
    (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄) (S : R)
    (hS : S = a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄)
    (hs : IsSumSq S) :
    IsSumSq (16 ^ 16 * (S ^ 2 * (S ^ 14 - 14 ^ 14 *
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄)))) := by
  have n : IsSumSq ((14 : ℕ) : R) := IsSumSq.natCast 14
  have h := isSumSq_amgm_sixteen (n.mul ha₁) (n.mul ha₂) (n.mul ha₃) (n.mul ha₄) (n.mul ha₅)
    (n.mul ha₆) (n.mul ha₇) (n.mul ha₈) (n.mul ha₉) (n.mul ha₁₀) (n.mul ha₁₁) (n.mul ha₁₂)
    (n.mul ha₁₃) (n.mul ha₁₄) hs hs
  have es : ((14 : ℕ) : R) * a₁ + ((14 : ℕ) : R) * a₂ + ((14 : ℕ) : R) * a₃ +
      ((14 : ℕ) : R) * a₄ + ((14 : ℕ) : R) * a₅ + ((14 : ℕ) : R) * a₆ + ((14 : ℕ) : R) * a₇ +
      ((14 : ℕ) : R) * a₈ + ((14 : ℕ) : R) * a₉ + ((14 : ℕ) : R) * a₁₀ + ((14 : ℕ) : R) * a₁₁ +
      ((14 : ℕ) : R) * a₁₂ + ((14 : ℕ) : R) * a₁₃ + ((14 : ℕ) : R) * a₁₄ + S + S = 16 * S := by
    have e : ((14 : ℕ) : R) * a₁ + ((14 : ℕ) : R) * a₂ + ((14 : ℕ) : R) * a₃ +
        ((14 : ℕ) : R) * a₄ + ((14 : ℕ) : R) * a₅ + ((14 : ℕ) : R) * a₆ + ((14 : ℕ) : R) * a₇ +
        ((14 : ℕ) : R) * a₈ + ((14 : ℕ) : R) * a₉ + ((14 : ℕ) : R) * a₁₀ +
        ((14 : ℕ) : R) * a₁₁ + ((14 : ℕ) : R) * a₁₂ + ((14 : ℕ) : R) * a₁₃ +
        ((14 : ℕ) : R) * a₁₄ + S + S =
        14 * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄) +
          2 * S := by
      push_cast; ring
    rw [e, ← hS]; ring
  have ep : ((14 : ℕ) : R) * a₁ * (((14 : ℕ) : R) * a₂) * (((14 : ℕ) : R) * a₃) *
      (((14 : ℕ) : R) * a₄) * (((14 : ℕ) : R) * a₅) * (((14 : ℕ) : R) * a₆) *
      (((14 : ℕ) : R) * a₇) * (((14 : ℕ) : R) * a₈) * (((14 : ℕ) : R) * a₉) *
      (((14 : ℕ) : R) * a₁₀) * (((14 : ℕ) : R) * a₁₁) * (((14 : ℕ) : R) * a₁₂) *
      (((14 : ℕ) : R) * a₁₃) * (((14 : ℕ) : R) * a₁₄) * S * S =
      14 ^ 14 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄) *
        S ^ 2 := by
    push_cast; ring
  have e : (16 * S) ^ 16 - 16 ^ 16 *
      (14 ^ 14 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄) *
        S ^ 2) =
      16 ^ 16 * (S ^ 2 * (S ^ 14 - 14 ^ 14 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄))) := by
    ring
  rw [es, ep, e] at h
  exact h

/-- **The inequality of the means for fourteen sums of squares**: with `S = a₁ + … + a₁₄` and
`Π = a₁·…·a₁₄`, the element `16¹⁶·S²·(S¹⁴ − 14¹⁴·Π)` is a sum of squares. -/
theorem isSumSq_amgm_fourteen {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄)
    (ha₅ : IsSumSq a₅) (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈)
    (ha₉ : IsSumSq a₉) (ha₁₀ : IsSumSq a₁₀) (ha₁₁ : IsSumSq a₁₁) (ha₁₂ : IsSumSq a₁₂)
    (ha₁₃ : IsSumSq a₁₃) (ha₁₄ : IsSumSq a₁₄) :
    IsSumSq (16 ^ 16 *
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄) ^ 2 *
        ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄) ^ 14 -
          14 ^ 14 *
            (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁ * a₁₂ * a₁₃ * a₁₄)))) :=
  amgm_fourteen_aux ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ ha₁₂ ha₁₃ ha₁₄ _ rfl
    (((((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add
      ha₉).add ha₁₀).add ha₁₁).add ha₁₂).add ha₁₃).add ha₁₄)

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_fourteen
