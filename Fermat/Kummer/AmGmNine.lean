import Fermat.Kummer.AmGm

/-!
# The inequality of the means for nine sums of squares, as an identity

For real numbers `a₁, …, a₉ ≥ 0` the inequality of the arithmetic and the geometric mean says
`9⁹·a₁a₂…a₉ ≤ (a₁ + … + a₉)⁹`. This file proves the same thing with no real numbers and no
order at all, in any commutative ring: if the nine elements are sums of squares, then

    2·((a₁ + … + a₉)⁹ − 9⁹·a₁a₂…a₉)

is again a sum of squares (`isSumSq_amgm_nine`). It is the companion of `Fermat/Kummer/AmGm.lean`
(three and six terms) and of `Fermat/Kummer/AmGmEight.lean` (eight terms), and is used in the
same way: in a number system built from tuples of whole numbers, "a whole number that is a sum
of squares is `≥ 0`" (`Fermat/Kummer/Conjugations.lean`) turns the statement into an inequality
between integers.

The proof is the three-term statement (`isSumSq_amgm_three`, with its factor 2) used twice, as
for a number of terms that is a power of three. Split the nine terms into three triples with
sums `S₁, S₂, S₃` and products `Π₁, Π₂, Π₃`, and put `S = S₁ + S₂ + S₃`, `Q = S₁S₂S₃`,

    E_i = 2(S_i³ − 27Π_i),      F = 2(S³ − 27Q);

all four are sums of squares by the three-term statement (`F` because the `S_i` are sums of
squares). Then (`amgm_nine_aux`, checked by `ring`)

    2(S⁹ − 9⁹Π₁Π₂Π₃) = F·(S⁶ + 27·S³·Q + 729·Q²)
                        + 27³·(E₁·S₂³·S₃³ + 27·Π₁·E₂·S₃³ + 27²·Π₁·Π₂·E₃).

That is: first the three triple-sums against each other (`S⁹ − (27Q)³` has the factor
`S³ − 27Q`, and the other factor is a sum of squares), then each triple by the three-term
statement, one after the other (`Q³ − 27³Π₁Π₂Π₃` is a telescoping sum). The factor 2 of the
three-term statement is passed on once, not twice. All of this is classical (Cauchy's proof of
the inequality of the means by grouping, written without division).
-/

namespace Fermat.Kummer

variable {R : Type*} [CommRing R]

/-- The identity for nine terms, in the three triple-sums and the three triple-products. -/
private theorem amgm_nine_aux (S₁ S₂ S₃ P₁ P₂ P₃ : R) :
    2 * ((S₁ + S₂ + S₃) ^ 9 - 9 ^ 9 * (P₁ * P₂ * P₃)) =
      (2 * ((S₁ + S₂ + S₃) ^ 3 - 27 * (S₁ * S₂ * S₃))) *
        (((S₁ + S₂ + S₃) ^ 3 * (S₁ + S₂ + S₃) ^ 3) +
          ((27 : ℕ) : R) * ((S₁ + S₂ + S₃) * ((S₁ + S₂ + S₃) * (S₁ + S₂ + S₃)) *
            (S₁ * S₂ * S₃)) +
          ((729 : ℕ) : R) * ((S₁ * S₂ * S₃) * (S₁ * S₂ * S₃))) +
      ((19683 : ℕ) : R) *
        ((2 * (S₁ ^ 3 - 27 * P₁)) * (S₂ * (S₂ * S₂)) * (S₃ * (S₃ * S₃)) +
          ((27 : ℕ) : R) * P₁ * (2 * (S₂ ^ 3 - 27 * P₂)) * (S₃ * (S₃ * S₃)) +
          ((729 : ℕ) : R) * P₁ * P₂ * (2 * (S₃ ^ 3 - 27 * P₃))) := by
  push_cast; ring

/-- **The inequality of the means for nine sums of squares**: twice
`(a₁+a₂+a₃+b₁+b₂+b₃+c₁+c₂+c₃)⁹ − 9⁹·a₁a₂a₃b₁b₂b₃c₁c₂c₃` is a sum of squares. -/
theorem isSumSq_amgm_nine {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : R} (ha₁ : IsSumSq a₁) (ha₂ : IsSumSq a₂)
    (ha₃ : IsSumSq a₃) (hb₁ : IsSumSq b₁) (hb₂ : IsSumSq b₂) (hb₃ : IsSumSq b₃)
    (hc₁ : IsSumSq c₁) (hc₂ : IsSumSq c₂) (hc₃ : IsSumSq c₃) :
    IsSumSq (2 * ((a₁ + a₂ + a₃ + b₁ + b₂ + b₃ + c₁ + c₂ + c₃) ^ 9 -
      9 ^ 9 * (a₁ * a₂ * a₃ * b₁ * b₂ * b₃ * c₁ * c₂ * c₃))) := by
  have hS₁ : IsSumSq (a₁ + a₂ + a₃) := (ha₁.add ha₂).add ha₃
  have hS₂ : IsSumSq (b₁ + b₂ + b₃) := (hb₁.add hb₂).add hb₃
  have hS₃ : IsSumSq (c₁ + c₂ + c₃) := (hc₁.add hc₂).add hc₃
  have hS : IsSumSq ((a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) + (c₁ + c₂ + c₃)) := (hS₁.add hS₂).add hS₃
  have hQ : IsSumSq ((a₁ + a₂ + a₃) * (b₁ + b₂ + b₃) * (c₁ + c₂ + c₃)) := (hS₁.mul hS₂).mul hS₃
  have hE₁ := isSumSq_amgm_three ha₁ ha₂ ha₃
  have hE₂ := isSumSq_amgm_three hb₁ hb₂ hb₃
  have hE₃ := isSumSq_amgm_three hc₁ hc₂ hc₃
  have hF := isSumSq_amgm_three hS₁ hS₂ hS₃
  have hP₁ : IsSumSq (a₁ * a₂ * a₃) := (ha₁.mul ha₂).mul ha₃
  have hP₂ : IsSumSq (b₁ * b₂ * b₃) := (hb₁.mul hb₂).mul hb₃
  have es : a₁ + a₂ + a₃ + b₁ + b₂ + b₃ + c₁ + c₂ + c₃ =
      (a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) + (c₁ + c₂ + c₃) := by
    ring
  have ep : a₁ * a₂ * a₃ * b₁ * b₂ * b₃ * c₁ * c₂ * c₃ =
      (a₁ * a₂ * a₃) * (b₁ * b₂ * b₃) * (c₁ * c₂ * c₃) := by
    ring
  rw [es, ep, amgm_nine_aux]
  exact (hF.mul (((IsSumSq.mul_self _).add
        ((IsSumSq.natCast 27).mul ((hS.mul (.mul_self _)).mul hQ))).add
      ((IsSumSq.natCast 729).mul (.mul_self _)))).add
    ((IsSumSq.natCast 19683).mul
      ((((hE₁.mul (hS₂.mul (.mul_self _))).mul (hS₃.mul (.mul_self _))).add
        ((((IsSumSq.natCast 27).mul hP₁).mul hE₂).mul (hS₃.mul (.mul_self _)))).add
      ((((IsSumSq.natCast 729).mul hP₁).mul hP₂).mul hE₃)))

end Fermat.Kummer

#print axioms Fermat.Kummer.isSumSq_amgm_nine
