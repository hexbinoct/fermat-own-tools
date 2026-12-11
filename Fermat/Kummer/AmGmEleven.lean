import Fermat.Kummer.AmGmEight

/-!
# The inequality of the means for eleven sums of squares, as an identity

For real numbers `a₁, …, a₁₁ ≥ 0` the inequality of the arithmetic and the geometric mean says
`11¹¹·a₁a₂…a₁₁ ≤ (a₁ + … + a₁₁)¹¹`. Eleven is prime, so there is no grouping into halves or
triples as for eight (`Fermat/Kummer/AmGmEight.lean`) and nine (`Fermat/Kummer/AmGmNine.lean`)
terms. This file proves, with no real numbers and no order at all, in any commutative ring: if
the eleven elements are sums of squares, with sum `S` and product `Π`, then

    16¹⁶·S⁵·(S¹¹ − 11¹¹·Π)

is again a sum of squares (`isSumSq_amgm_eleven`). The factor `16¹⁶·S⁵` costs nothing where the
statement is used: in a number system built from tuples of whole numbers, "a whole number that
is a sum of squares is `≥ 0`" (`Fermat/Kummer/Conjugations.lean`) turns it into an inequality
between integers, and there `S` is a whole number `≥ 0`, which can be divided out when it is not
zero.

The proof has two steps, both classical (Cauchy's proof of the inequality of the means: first
the powers of two by doubling, then backwards to any number of terms by filling up with the
mean), written without division.

* Sixteen terms (`isSumSq_amgm_sixteen`): `(a₁ + … + a₁₆)¹⁶ − 16¹⁶·a₁…a₁₆` is a sum of squares.
  This is the doubling step of `AmGmEight.lean` once more. With `S₁`, `S₂` the sums of the two
  halves, `Π₁`, `Π₂` their products and `E_i = S_i⁸ − 8⁸·Π_i` (sums of squares by the
  eight-term statement):

      (S₁+S₂)¹⁶ − 16¹⁶Π₁Π₂ = (S₁−S₂)²·((S₁+S₂)² + 4S₁S₂)·((S₁+S₂)⁴ + 16S₁²S₂²)
                               ·((S₁+S₂)⁸ + 256S₁⁴S₂⁴)
                             + 4⁸·(S₁⁸·E₂ + 8⁸Π₂·E₁)

  (`(S₁+S₂)¹⁶ − (4S₁S₂)⁸` has the factor `(S₁+S₂)² − 4S₁S₂ = (S₁−S₂)²`, and the other factors
  are sums of squares).
* Eleven terms: apply the sixteen-term statement to `11a₁, …, 11a₁₁, S, S, S, S, S`. Their sum
  is `16S` and their product is `11¹¹·Π·S⁵`, and

      (16S)¹⁶ − 16¹⁶·11¹¹·Π·S⁵ = 16¹⁶·S⁵·(S¹¹ − 11¹¹·Π).

  (With real numbers one would take the mean `S/11` five times; multiplying the first eleven
  terms by 11 instead avoids the division.)

Each identity is checked by `ring`.
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- The identity for sixteen terms, in the two half-sums and the two half-products. -/
private theorem amgm_sixteen_aux (S₁ S₂ P₁ P₂ : R) :
    (S₁ + S₂) ^ 16 - 16 ^ 16 * (P₁ * P₂) =
      ((S₁ - S₂) * (S₁ - S₂)) * (((S₁ + S₂) * (S₁ + S₂)) + ((4 : ℕ) : R) * (S₁ * S₂)) *
        (((S₁ + S₂) ^ 2 * (S₁ + S₂) ^ 2) + ((16 : ℕ) : R) * ((S₁ * S₂) * (S₁ * S₂))) *
        (((S₁ + S₂) ^ 4 * (S₁ + S₂) ^ 4) +
          ((256 : ℕ) : R) * ((S₁ * S₂) ^ 2 * (S₁ * S₂) ^ 2)) +
      ((65536 : ℕ) : R) * ((S₁ ^ 4 * S₁ ^ 4) * (S₂ ^ 8 - 8 ^ 8 * P₂) +
        ((16777216 : ℕ) : R) * P₂ * (S₁ ^ 8 - 8 ^ 8 * P₁)) := by
  push_cast; ring

/-- **The inequality of the means for sixteen sums of squares**:
`(a₁+…+a₈+b₁+…+b₈)¹⁶ − 16¹⁶·a₁…a₈b₁…b₈` is a sum of squares. -/
theorem isSumSq_amgm_sixteen {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : R}
    (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄)
    (ha₅ : IsSumSq a₅) (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈)
    (hb₁ : IsSumSq b₁) (hb₂ : IsSumSq b₂) (hb₃ : IsSumSq b₃) (hb₄ : IsSumSq b₄)
    (hb₅ : IsSumSq b₅) (hb₆ : IsSumSq b₆) (hb₇ : IsSumSq b₇) (hb₈ : IsSumSq b₈) :
    IsSumSq ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈) ^ 16 -
      16 ^ 16 *
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈)) := by
  have hS₁ : IsSumSq (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) :=
    ((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈
  have hS₂ : IsSumSq (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈) :=
    ((((((hb₁.add hb₂).add hb₃).add hb₄).add hb₅).add hb₆).add hb₇).add hb₈
  have hE₁ := isSumSq_amgm_eight ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈
  have hE₂ := isSumSq_amgm_eight hb₁ hb₂ hb₃ hb₄ hb₅ hb₆ hb₇ hb₈
  have hP₂ : IsSumSq (b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈) :=
    ((((((hb₁.mul hb₂).mul hb₃).mul hb₄).mul hb₅).mul hb₆).mul hb₇).mul hb₈
  have es : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ =
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) + (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈) := by
    ring
  have ep : a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈ =
      (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈) * (b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈) := by
    ring
  rw [es, ep, amgm_sixteen_aux]
  exact ((((IsSumSq.mul_self _).mul
          ((IsSumSq.mul_self _).add ((IsSumSq.natCast 4).mul (hS₁.mul hS₂)))).mul
        ((IsSumSq.mul_self _).add ((IsSumSq.natCast 16).mul (.mul_self _)))).mul
      ((IsSumSq.mul_self _).add ((IsSumSq.natCast 256).mul (.mul_self _)))).add
    ((IsSumSq.natCast 65536).mul (((IsSumSq.mul_self _).mul hE₂).add
      (((IsSumSq.natCast 16777216).mul hP₂).mul hE₁)))

/-- The step from sixteen terms back to eleven, with the sum `S` of the eleven as a letter of
its own (so that `ring` does not expand its powers): the sixteen terms are `11a₁, …, 11a₁₁` and
five times `S`. -/
private theorem amgm_eleven_aux {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ : R} (ha₁ : IsSumSq a₁)
    (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉)
    (ha₁₀ : IsSumSq a₁₀) (ha₁₁ : IsSumSq a₁₁) (S : R)
    (hS : S = a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) (hs : IsSumSq S) :
    IsSumSq (16 ^ 16 * (S ^ 5 *
      (S ^ 11 - 11 ^ 11 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁)))) := by
  have n : IsSumSq ((11 : ℕ) : R) := IsSumSq.natCast 11
  have h := isSumSq_amgm_sixteen (n.mul ha₁) (n.mul ha₂) (n.mul ha₃) (n.mul ha₄) (n.mul ha₅)
    (n.mul ha₆) (n.mul ha₇) (n.mul ha₈) (n.mul ha₉) (n.mul ha₁₀) (n.mul ha₁₁) hs hs hs hs hs
  have es : ((11 : ℕ) : R) * a₁ + ((11 : ℕ) : R) * a₂ + ((11 : ℕ) : R) * a₃ +
      ((11 : ℕ) : R) * a₄ + ((11 : ℕ) : R) * a₅ + ((11 : ℕ) : R) * a₆ + ((11 : ℕ) : R) * a₇ +
      ((11 : ℕ) : R) * a₈ + ((11 : ℕ) : R) * a₉ + ((11 : ℕ) : R) * a₁₀ + ((11 : ℕ) : R) * a₁₁ +
      S + S + S + S + S = 16 * S := by
    have e : ((11 : ℕ) : R) * a₁ + ((11 : ℕ) : R) * a₂ + ((11 : ℕ) : R) * a₃ +
        ((11 : ℕ) : R) * a₄ + ((11 : ℕ) : R) * a₅ + ((11 : ℕ) : R) * a₆ + ((11 : ℕ) : R) * a₇ +
        ((11 : ℕ) : R) * a₈ + ((11 : ℕ) : R) * a₉ + ((11 : ℕ) : R) * a₁₀ + ((11 : ℕ) : R) * a₁₁ +
        S + S + S + S + S =
        11 * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) + 5 * S := by
      push_cast; ring
    rw [e, ← hS]; ring
  have ep : ((11 : ℕ) : R) * a₁ * (((11 : ℕ) : R) * a₂) * (((11 : ℕ) : R) * a₃) *
      (((11 : ℕ) : R) * a₄) * (((11 : ℕ) : R) * a₅) * (((11 : ℕ) : R) * a₆) *
      (((11 : ℕ) : R) * a₇) * (((11 : ℕ) : R) * a₈) * (((11 : ℕ) : R) * a₉) *
      (((11 : ℕ) : R) * a₁₀) * (((11 : ℕ) : R) * a₁₁) * S * S * S * S * S =
      11 ^ 11 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁) * S ^ 5 := by
    push_cast; ring
  have e : (16 * S) ^ 16 -
      16 ^ 16 * (11 ^ 11 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁) * S ^ 5) =
      16 ^ 16 * (S ^ 5 *
        (S ^ 11 - 11 ^ 11 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁))) := by
    ring
  rw [es, ep, e] at h
  exact h

/-- **The inequality of the means for eleven sums of squares**: with `S = a₁ + … + a₁₁` and
`Π = a₁·…·a₁₁`, the element `16¹⁶·S⁵·(S¹¹ − 11¹¹·Π)` is a sum of squares. -/
theorem isSumSq_amgm_eleven {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ : R} (ha₁ : IsSumSq a₁)
    (ha₂ : IsSumSq a₂) (ha₃ : IsSumSq a₃) (ha₄ : IsSumSq a₄) (ha₅ : IsSumSq a₅)
    (ha₆ : IsSumSq a₆) (ha₇ : IsSumSq a₇) (ha₈ : IsSumSq a₈) (ha₉ : IsSumSq a₉)
    (ha₁₀ : IsSumSq a₁₀) (ha₁₁ : IsSumSq a₁₁) :
    IsSumSq (16 ^ 16 * ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) ^ 5 *
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) ^ 11 -
        11 ^ 11 * (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ * a₁₁)))) :=
  amgm_eleven_aux ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ ha₇ ha₈ ha₉ ha₁₀ ha₁₁ _ rfl
    ((((((((((ha₁.add ha₂).add ha₃).add ha₄).add ha₅).add ha₆).add ha₇).add ha₈).add ha₉).add
      ha₁₀).add ha₁₁)

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_sixteen
#print axioms Fermat.Kummer.isSumSq_amgm_eleven
