import Fermat.Zeta5.Congruence
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# `x⁵ + y⁵ = 2z⁵` with `5 ∤ z`: the descent through numbers with four components

> **Theorem** (`Z5.first_case`). If `x`, `y` are integers without common factor,
> `x⁵ + y⁵ = 2z⁵` and `5 ∤ z`, then `x = y`.

This is the half of the equation that the pairs `(a, b)` of `Fermat/Other/FiveTwo.lean` could not
reach (`FiveTwo.FirstCase`, journal entry 23, queue item Q16). The statement is classical
(Dénes 1952, by Kummer's methods; recalled, not checked against the text). The proof below was
worked out from the sketch in the journal, which turned out to be right in outline; the points
where it had to be made precise are marked **(!)**.

## The statement the descent runs on

Not the integers: the *real* numbers of `Z5`, those equal to their conjugate (`p + qη`).

> (`Z5.descent`) There are no real `X`, `Y` without common factor and no `Z` with `λ ∤ Z`,
> `X⁵ + Y⁵ = 2Z⁵` and `X ≠ Y`.

The quantity that goes down is the power of `λ` in `X − Y`: one step produces a new solution
`(X', Y', Z')` of the same kind such that `λᵐ ∣ X' − Y'` implies `λᵐ⁺⁶ ∣ X − Y` (for `m ≥ 1`),
and every solution has `λ⁶ ∣ X − Y`. So if `λⁿ ∤ X − Y`, then `n > 6` and `λⁿ⁻⁶ ∤ X' − Y'`.
(In terms of `√5 ~ λ²`: the power of `√5` in `X − Y` drops by 3, as the journal said.)

## One step (`Z5.step`)

Let `X`, `Y` be real and coprime, `X⁵ + Y⁵ = 2Z⁵`, `λ ∤ Z`.

1. `X ≡ Y (mod λ)`: the equation modulo `λ⁵`, which is the count modulo 25
   (`lam_dvd_sub_of_eq`).
2. The five numbers `X + ζᵏY` are pairwise coprime (`isCoprime_cyclotomic`) and their product is
   `2Z⁵`. The prime 2 divides exactly one of them, and each is a unit times a fifth power, the
   one with the 2 apart from that 2 (`exists_two_mul_unit_pow`). The 2 sits in `X + Y`: the
   conjugate of `X + ζᵏY` is `X + ζ⁻ᵏY`, and two different factors cannot both be even
   (`first_half`).
3. **(!)** `X + Y = 2·ε·E⁵` with `ε` a real unit and `E` real
   (`exists_real_of_eq_unit_mul_pow`). Replacing `(X, Y, Z)` by `ε⁴·(X, Y, Z)` makes
   `X + Y = 2E⁵`. (Over the integers this step is invisible: there `ε = ±1`.)
4. Write `X = E⁵ + V`, `Y = E⁵ − V`; `V` is real, so `λ² ∣ V`. Then
   `X + ζY = (1 + ζ)E⁵ + λV = ε₁α⁵`. Modulo `λ³` this says `(ε₁/(1 + ζ))·α⁵ ≡ E⁵`, so
   `ε₁/(1 + ζ)` is a fifth power (`unit_eq_pow_five_of_I3`, Kummer's lemma) and can be moved
   into `α`: `X + ζY = (1 + ζ)α⁵`. Conjugating: `ζX + Y = (1 + ζ)·conj α⁵`. Hence
   `α⁵ + conj α⁵ = 2E⁵` — **the same equation, one level up** — and
   `(1 + ζ)(α⁵ − conj α⁵) = λ(X − Y)`, `(1 + ζ)(α⁵ − E⁵) = λV`.
5. **(!)** `α ≡ E (mod λ)`, so `α ≡ ζʲE (mod λ²)` for some `j`; replace `α` by `ζ⁻ʲα`. Now
   `λ⁶ ∣ α⁵ − E⁵` (`lam_pow_six_dvd`), so `λ⁵ ∣ V`, so `λ⁶ ∣ V` (real). This is the lower bound
   `λ⁶ ∣ X − Y`; for integers it says `25 ∣ x − y`, which no congruence between integers shows.
   Then `λ⁷ ∣ α⁵ − E⁵` gives `λ³ ∣ α − E` (`lam_pow_dvd_of_pow_five`), and the same for `conj α`.
6. The numbers `ρₖ = ζ²ᵏ(α + ζᵏ·conj α)` are real, pairwise coprime, prime to `λ`, with product
   `α⁵ + conj α⁵ = 2E⁵`; so again each is a unit times a fifth power and one of them carries the
   2. They satisfy `ρ₁ + ρ₄ = (ζ² + ζ³)ρ₀`, `ρ₂ + ρ₃ = (ζ + ζ⁴)ρ₀` (the coefficients are units),
   and `ρₖ ≡ ρ₋ₖ (mod λ³)`.
7. **(!)** Where is the 2? Take the triple `(a, b, r) = (ρₖ, ρ₋ₖ, ρ₀)` with `a + b = c·r`
   and `a ≡ b (mod λ³)`. Kummer's lemma makes all three the *same* unit `u` times fifth powers
   of real numbers (`normalize`). If the 2 is in `a`: `2ux⁵ + uy⁵ = uz⁵`, that is
   `z⁵ + (−y)⁵ = 2x⁵`, so by step 1 `z ≡ −y (mod λ)`; but `z⁵ ≡ 2y⁵` gives `z ≡ 2y`, so
   `λ ∣ 3y`: impossible (`triple_false`). The same for `b`. So the 2 is in `ρ₀`, and the triple
   `(ρ₁, ρ₄, ρ₀)` gives `ux⁵ + uy⁵ = 2uz⁵`: the new solution `(x, y, z)`, with
   `ρ₁ − ρ₄ = u(x⁵ − y⁵)` (`triple_step`). (The journal put the 2 in `ρ₀` by a count modulo 25;
   that is not available when `λ⁶` exactly divides `X − Y`. The argument here works always.)
8. The count: if `λᵐ ∣ x − y` then `λᵐ⁺⁴ ∣ x⁵ − y⁵ = (ρ₁ − ρ₄)/u = ζ²λ(α − conj α)/u`, so
   `λᵐ⁺³ ∣ α − conj α`, so `λᵐ⁺⁷ ∣ α⁵ − conj α⁵`, so `λᵐ⁺⁶ ∣ X − Y`.

Every step is a statement about quadruples of integers; the audit (`tools/Audit.lean`) reports
no foreign area under `Z5.first_case`.
-/

namespace Fermat.Zeta5

namespace Z5

/-! ### Pairwise coprime factors whose product is twice a fifth power -/

/-- If finitely many pairwise coprime numbers have product `2z⁵`, then one of them is twice a unit
times a fifth power, and the others are units times fifth powers. -/
theorem exists_two_mul_unit_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → Z5) (z : Z5)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (a i) (a j)) (h : ∏ i ∈ s, a i = 2 * z ^ 5) :
    ∃ j ∈ s, (∃ ε β : Z5, IsUnit ε ∧ a j = 2 * (ε * β ^ 5)) ∧
      ∀ i ∈ s, i ≠ j → ∃ ε β : Z5, IsUnit ε ∧ a i = ε * β ^ 5 := by
  have h2 : (2 : Z5) ∣ ∏ i ∈ s, a i := ⟨z ^ 5, h⟩
  obtain ⟨j, hj, σ, hσ⟩ := (Prime.dvd_finsetProd_iff prime_two _).mp h2
  have e1 : σ * ∏ i ∈ s.erase j, a i = z ^ 5 := by
    apply mul_left_cancel₀ prime_two.ne_zero
    rw [← h, ← Finset.mul_prod_erase s a hj, hσ]; ring
  have hσj : σ ∣ a j := ⟨2, by rw [hσ]; ring⟩
  refine ⟨j, hj, ?_, ?_⟩
  · have hc : IsCoprime σ (∏ i ∈ s.erase j, a i) :=
      IsCoprime.of_isCoprime_of_dvd_left (IsCoprime.prod_right fun i hi =>
        hcop j hj i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm) hσj
    obtain ⟨ε, β, hε, hβ⟩ := exists_eq_unit_mul_pow hc e1
    exact ⟨ε, β, hε, by rw [hσ, hβ]⟩
  · intro i hi hij
    have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
    have e2 : a i * (σ * ∏ l ∈ (s.erase j).erase i, a l) = z ^ 5 := by
      rw [← e1, ← Finset.mul_prod_erase (s.erase j) a hi']; ring
    have hc : IsCoprime (a i) (σ * ∏ l ∈ (s.erase j).erase i, a l) :=
      IsCoprime.mul_right (IsCoprime.of_isCoprime_of_dvd_right (hcop i hi j hj hij) hσj)
        (IsCoprime.prod_right fun l hl => hcop i hi l
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl).symm)
    exact exists_eq_unit_mul_pow hc e2

/-! ### The five factors `x + ζᵏy` -/

theorem Nm_ζ_pow_sub : ∀ k < 5, ∀ l < 5, k ≠ l → Nm (ζ ^ l - ζ ^ k) = 5 := by decide

theorem not_lam_dvd_add_ζ_pow_mul {x y : Z5} (hl : ¬ lam ∣ x + y) (k : ℕ) :
    ¬ lam ∣ x + ζ ^ k * y := fun hd => hl (by
  have e : x + y = (x + ζ ^ k * y) - (ζ ^ k - 1) * y := by ring
  rw [e]
  exact dvd_sub hd (Dvd.dvd.mul_right (lam_dvd_ζ_pow_sub_one k) _))

/-- **The numbers `x + ζᵏy` are pairwise coprime**, when `x`, `y` are coprime and `λ ∤ x + y`. -/
theorem isCoprime_cyclotomic {x y : Z5} (hxy : IsCoprime x y) (hl : ¬ lam ∣ x + y) {k l : ℕ}
    (hk : k < 5) (hl5 : l < 5) (hkl : k ≠ l) : IsCoprime (x + ζ ^ k * y) (x + ζ ^ l * y) := by
  obtain ⟨s, t, hst⟩ := hxy
  obtain ⟨v, hv⟩ : lam ∣ ζ ^ l - ζ ^ k := by
    have := dvd_sub (lam_dvd_ζ_pow_sub_one l) (lam_dvd_ζ_pow_sub_one k)
    rwa [sub_sub_sub_cancel_right] at this
  have hNv : Nm v = 1 := by
    have := Nm_ζ_pow_sub k hk l hl5 hkl
    rw [hv, Nm_mul, Nm_lam] at this
    linarith
  obtain ⟨v', hv'⟩ := (isUnit_iff.mpr hNv).exists_left_inv
  have e : ζ ^ l - ζ ^ k =
      (s * ζ ^ l - t) * (x + ζ ^ k * y) + (t - s * ζ ^ k) * (x + ζ ^ l * y) := by
    linear_combination (-(ζ ^ l - ζ ^ k)) * hst
  have hlam : lam = (v' * (s * ζ ^ l - t)) * (x + ζ ^ k * y) +
      (v' * (t - s * ζ ^ k)) * (x + ζ ^ l * y) := by
    have h1 : lam = v' * (ζ ^ l - ζ ^ k) := by rw [hv]; linear_combination (-lam) * hv'
    rw [h1, e]; ring
  obtain ⟨r, r', hr⟩ := isCoprime_of_prime_of_not_dvd prime_lam (not_lam_dvd_add_ζ_pow_mul hl k)
  exact ⟨r * (v' * (s * ζ ^ l - t)) + r', r * (v' * (t - s * ζ ^ k)), by
    linear_combination hr - r * hlam⟩

theorem prod_range_five (x y : Z5) : ∏ k ∈ Finset.range 5, (x + ζ ^ k * y) = x ^ 5 + y ^ 5 := by
  have := pow_five_sub_pow_five x (-y)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul]
  linear_combination -this

/-- **The first half of a step**: for a real solution, `λ ∤ X + Y`, `X + Y` is twice a unit times
a fifth power, and `X + ζY` is a unit times a fifth power. -/
theorem first_half {X Y Z : Z5} (hX : conj X = X) (hY : conj Y = Y)
    (h : X ^ 5 + Y ^ 5 = 2 * Z ^ 5) (hXY : IsCoprime X Y) (hZ : ¬ lam ∣ Z) :
    ¬ lam ∣ X + Y ∧ (∃ ε β : Z5, IsUnit ε ∧ X + Y = 2 * (ε * β ^ 5)) ∧
      ∃ ε β : Z5, IsUnit ε ∧ X + ζ * Y = ε * β ^ 5 := by
  have hl : ¬ lam ∣ X + Y := fun hd => by
    have h1 : lam ∣ 2 * Z ^ 5 := by
      rw [← h]
      exact dvd_trans hd (Odd.add_dvd_pow_add_pow X Y (by decide))
    rcases prime_lam.dvd_or_dvd h1 with h2 | h2
    · exact not_lam_dvd_two h2
    · exact hZ (prime_lam.dvd_of_dvd_pow h2)
  refine ⟨hl, ?_⟩
  obtain ⟨j, hj, hj2, hrest⟩ := exists_two_mul_unit_pow (Finset.range 5)
    (fun k => X + ζ ^ k * Y) Z
    (fun i hi j hj hij => isCoprime_cyclotomic hXY hl (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) hij)
    (by rw [prod_range_five, h])
  have hj5 := Finset.mem_range.mp hj
  have hj0 : j = 0 := by
    by_contra hne
    obtain ⟨ε, β, -, hβ⟩ := hj2
    have hd1 : (2 : Z5) ∣ X + ζ ^ j * Y := ⟨_, hβ⟩
    have hd2 : (2 : Z5) ∣ X + ζ ^ ((4 * j) % 5) * Y := by
      have := map_dvd conj hd1
      rw [map_ofNat, map_add, map_mul, map_pow, conj_ζ, hX, hY, ← pow_mul, ζ_pow_mod] at this
      exact this
    have hne' : j ≠ (4 * j) % 5 := by omega
    have := isCoprime_cyclotomic hXY hl hj5 (Nat.mod_lt _ (by norm_num)) hne'
    exact prime_two.not_isUnit (this.isUnit_of_dvd' hd1 hd2)
  subst hj0
  refine ⟨?_, ?_⟩
  · obtain ⟨ε, β, hε, hβ⟩ := hj2
    simp only [pow_zero, one_mul] at hβ
    exact ⟨ε, β, hε, hβ⟩
  · obtain ⟨ε, β, hε, hβ⟩ := hrest 1 (by simp) (by norm_num)
    simp only [pow_one] at hβ
    exact ⟨ε, β, hε, hβ⟩

/-! ### Three real numbers with `a + b = c·r` and `a ≡ b (mod λ³)` -/

theorem not_lam_dvd_intCast_mul {n : ℤ} {x : Z5} (hn : ¬ (5 : ℤ) ∣ n) (hx : ¬ lam ∣ x) :
    ¬ lam ∣ (n : Z5) * x := fun hd =>
  (prime_lam.dvd_or_dvd hd).elim (fun h => hn (lam_dvd_intCast.mp h)) hx

/-- **One unit for all three.** Let `a`, `b`, `r` be real, `a + b = c·r` with `c` a unit,
`a ≡ b (mod λ³)`, `λ ∤ b`, and let `a`, `b`, `r` be units times fifth powers up to integer
factors `nₐ`, `1`, `nᵣ` prime to 5. Then `a = nₐ·u·x⁵`, `b = u·y⁵`, `c·r = nᵣ·u·z⁵` with one
unit `u` and real `x`, `y`, `z`. -/
theorem normalize {a b r c : Z5} {na nr : ℤ} (hna : ¬ (5 : ℤ) ∣ na) (hnr : ¬ (5 : ℤ) ∣ nr)
    (ha : conj a = a) (hb : conj b = b) (hr : conj r = r) (hc : IsUnit c)
    (hrel : a + b = c * r) (h3 : lam ^ 3 ∣ a - b) (hlb : ¬ lam ∣ b)
    (Fa : ∃ ε β : Z5, IsUnit ε ∧ a = (na : Z5) * (ε * β ^ 5))
    (Fb : ∃ ε β : Z5, IsUnit ε ∧ b = ε * β ^ 5)
    (Fr : ∃ ε β : Z5, IsUnit ε ∧ r = (nr : Z5) * (ε * β ^ 5)) :
    ∃ u x y z : Z5, IsUnit u ∧ conj x = x ∧ conj y = y ∧ conj z = z ∧
      a = (na : Z5) * (u * x ^ 5) ∧ b = u * y ^ 5 ∧ c * r = (nr : Z5) * (u * z ^ 5) := by
  have h1 : lam ∣ a - b := dvd_trans (dvd_pow_self lam (by norm_num)) h3
  have hla : ¬ lam ∣ a := fun hd => hlb (by have := dvd_sub hd h1; rwa [sub_sub_cancel] at this)
  have hlr : ¬ lam ∣ r := fun hd => hlb (by
    have h2 : lam ∣ 2 * b := by
      have e : 2 * b = c * r - (a - b) := by linear_combination hrel
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left hd _) h1
    exact (prime_lam.dvd_or_dvd h2).resolve_left not_lam_dvd_two)
  have hna0 : (na : Z5) ≠ 0 := fun h0 => hna (lam_dvd_intCast.mp (h0 ▸ dvd_zero lam))
  have hnr0 : (nr : Z5) ≠ 0 := fun h0 => hnr (lam_dvd_intCast.mp (h0 ▸ dvd_zero lam))
  -- real forms of the three numbers
  obtain ⟨ε₁, β₁, hε₁, hβ₁⟩ := Fa
  have hsa : conj (ε₁ * β₁ ^ 5) = ε₁ * β₁ ^ 5 := by
    apply mul_left_cancel₀ hna0
    have := ha
    rw [hβ₁, map_mul, conj_intCast] at this
    exact this
  have hlsa : ¬ lam ∣ ε₁ * β₁ ^ 5 := fun hd => hla (by rw [hβ₁]; exact Dvd.dvd.mul_left hd _)
  obtain ⟨εa, βa, hεa, -, hβa, ea⟩ := exists_real_of_eq_unit_mul_pow hsa hlsa hε₁ rfl
  rw [ea] at hβ₁
  obtain ⟨ε₂, β₂, hε₂, hβ₂⟩ := Fb
  obtain ⟨εb, βb, hεb, -, hβb, eb⟩ := exists_real_of_eq_unit_mul_pow hb hlb hε₂ hβ₂
  obtain ⟨ε₃, β₃, hε₃, hβ₃⟩ := Fr
  have hsr : conj (ε₃ * β₃ ^ 5) = ε₃ * β₃ ^ 5 := by
    apply mul_left_cancel₀ hnr0
    have := hr
    rw [hβ₃, map_mul, conj_intCast] at this
    exact this
  have hlsr : ¬ lam ∣ ε₃ * β₃ ^ 5 := fun hd => hlr (by rw [hβ₃]; exact Dvd.dvd.mul_left hd _)
  obtain ⟨εr, βr, hεr, -, hβr, er⟩ := exists_real_of_eq_unit_mul_pow hsr hlsr hε₃ rfl
  rw [er] at hβ₃
  obtain ⟨εb', hεb'⟩ := hεb.exists_left_inv
  have hεb'u : IsUnit εb' := IsUnit.of_mul_eq_one εb hεb'
  -- the unit of `a` against the unit of `b`
  have hla5 : ¬ lam ∣ (na : Z5) * βa ^ 5 := not_lam_dvd_intCast_mul hna (fun hd => hla (by
    rw [hβ₁]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hd _) _))
  obtain ⟨δ₁, -, hδ₁r, e₁⟩ := unit_eq_pow_five_of_I3 (u := εb' * εa) (hεb'u.mul hεa) hla5
    ((I3_intCast na).mul (I3_pow_five βa))
    ((I3_pow_five βb).congr (by
      have e : βb ^ 5 - εb' * εa * ((na : Z5) * βa ^ 5) = -(εb' * (a - b)) := by
        linear_combination εb' * hβ₁ - εb' * eb - βb ^ 5 * hεb'
      rw [e]
      exact dvd_neg.mpr (Dvd.dvd.mul_left h3 _)))
  have ea' : εa = εb * δ₁ ^ 5 := by linear_combination εb * e₁ - εa * hεb'
  -- the unit of `c·r` against the unit of `b`
  have hlr5 : ¬ lam ∣ (nr : Z5) * βr ^ 5 := not_lam_dvd_intCast_mul hnr (fun hd => hlr (by
    rw [hβ₃]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hd _) _))
  obtain ⟨δ₂, -, hδ₂r, e₂⟩ := unit_eq_pow_five_of_I3 (u := εb' * (c * εr))
    (hεb'u.mul (hc.mul hεr)) hlr5 ((I3_intCast nr).mul (I3_pow_five βr))
    ((I3_two.mul (I3_pow_five βb)).congr (by
      have e : 2 * βb ^ 5 - εb' * (c * εr) * ((nr : Z5) * βr ^ 5) = -(εb' * (a - b)) := by
        linear_combination εb' * c * hβ₃ + εb' * hrel - 2 * εb' * eb - 2 * βb ^ 5 * hεb'
      rw [e]
      exact dvd_neg.mpr (Dvd.dvd.mul_left h3 _)))
  have er' : c * εr = εb * δ₂ ^ 5 := by linear_combination εb * e₂ - (c * εr) * hεb'
  refine ⟨εb, δ₁ * βa, βb, δ₂ * βr, hεb, by rw [map_mul, hδ₁r, hβa], hβb,
    by rw [map_mul, hδ₂r, hβr], by rw [hβ₁, ea']; ring, eb, ?_⟩
  rw [hβ₃]
  linear_combination ((nr : Z5) * βr ^ 5) * er'

/-- **The 2 is not in `a`.** With `a`, `b`, `r` as in `normalize`: `a` cannot be twice a unit
times a fifth power while `b` and `r` are units times fifth powers. -/
theorem triple_false {a b r c : Z5} (ha : conj a = a) (hb : conj b = b) (hr : conj r = r)
    (hc : IsUnit c) (hrel : a + b = c * r) (h3 : lam ^ 3 ∣ a - b) (hlb : ¬ lam ∣ b)
    (Fa : ∃ ε β : Z5, IsUnit ε ∧ a = 2 * (ε * β ^ 5)) (Fb : ∃ ε β : Z5, IsUnit ε ∧ b = ε * β ^ 5)
    (Fr : ∃ ε β : Z5, IsUnit ε ∧ r = ε * β ^ 5) : False := by
  obtain ⟨u, x, y, z, hu, -, -, -, ea, eb, er⟩ := normalize (na := 2) (nr := 1) (by norm_num)
    (by norm_num) ha hb hr hc hrel h3 hlb (by simpa using Fa) Fb (by simpa using Fr)
  rw [Int.cast_ofNat] at ea
  rw [Int.cast_one, one_mul] at er
  have h1 : lam ∣ a - b := dvd_trans (dvd_pow_self lam (by norm_num)) h3
  have hla : ¬ lam ∣ a := fun hd => hlb (by have := dvd_sub hd h1; rwa [sub_sub_cancel] at this)
  -- `z⁵ + (−y)⁵ = 2x⁵`
  have heq : z ^ 5 + (-y) ^ 5 = 2 * x ^ 5 := by
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination -er + eb - hrel + ea
  have hlx : ¬ lam ∣ x := fun hd => hla (by
    rw [ea]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow hd (by norm_num)) _) _)
  have h4 := lam_dvd_sub_of_eq heq hlx
  have h5 : lam ∣ z ^ 5 - 2 * y ^ 5 := by
    have e : u * (z ^ 5 - 2 * y ^ 5) = a - b := by linear_combination -er + 2 * eb - hrel
    rw [← e] at h1
    exact (prime_lam.dvd_or_dvd h1).resolve_left (not_lam_dvd_of_isUnit hu)
  have h6 : lam ∣ z - 2 * y := by
    have e : z - 2 * y = (z ^ 5 - 2 * y ^ 5) - (z ^ 5 - z) + 2 * (y ^ 5 - y) := by ring
    rw [e]
    exact dvd_add (dvd_sub h5 (lam_dvd_pow_five_sub z))
      (Dvd.dvd.mul_left (lam_dvd_pow_five_sub y) 2)
  have h7 : lam ∣ 3 * y := by
    have e : 3 * y = (z - -y) - (z - 2 * y) := by ring
    rw [e]
    exact dvd_sub h4 h6
  rcases prime_lam.dvd_or_dvd h7 with h | h
  · rw [lam_dvd_iff] at h
    revert h
    decide
  · exact hlb (by rw [eb]; exact Dvd.dvd.mul_left (dvd_pow h (by norm_num)) _)

/-- **The 2 is in `r`: a new solution.** With `a`, `b`, `r` as in `normalize`, `a` and `b` units
times fifth powers and `r` twice a unit times a fifth power: there are real `X'`, `Y'` and `Z'`
with `X'⁵ + Y'⁵ = 2Z'⁵` and `a − b = u·(X'⁵ − Y'⁵)`. -/
theorem triple_step {a b r c : Z5} (ha : conj a = a) (hb : conj b = b) (hr : conj r = r)
    (hc : IsUnit c) (hrel : a + b = c * r) (h3 : lam ^ 3 ∣ a - b) (hlb : ¬ lam ∣ b)
    (hab : IsCoprime a b)
    (Fa : ∃ ε β : Z5, IsUnit ε ∧ a = ε * β ^ 5) (Fb : ∃ ε β : Z5, IsUnit ε ∧ b = ε * β ^ 5)
    (Fr : ∃ ε β : Z5, IsUnit ε ∧ r = 2 * (ε * β ^ 5)) :
    ∃ X' Y' Z' u : Z5, conj X' = X' ∧ conj Y' = Y' ∧ X' ^ 5 + Y' ^ 5 = 2 * Z' ^ 5 ∧
      IsCoprime X' Y' ∧ ¬ lam ∣ Z' ∧ a - b = u * (X' ^ 5 - Y' ^ 5) := by
  obtain ⟨u, x, y, z, hu, hx, hy, -, ea, eb, er⟩ := normalize (na := 1) (nr := 2) (by norm_num)
    (by norm_num) ha hb hr hc hrel h3 hlb (by simpa using Fa) Fb (by simpa using Fr)
  rw [Int.cast_one, one_mul] at ea
  rw [Int.cast_ofNat] at er
  have h1 : lam ∣ a - b := dvd_trans (dvd_pow_self lam (by norm_num)) h3
  refine ⟨x, y, z, u, hx, hy, ?_, ?_, ?_, by rw [ea, eb]; ring⟩
  · apply mul_left_cancel₀ hu.ne_zero
    linear_combination -ea - eb + hrel + er
  · exact (hab.of_isCoprime_of_dvd_left ⟨u * x ^ 4, by rw [ea]; ring⟩).of_isCoprime_of_dvd_right
      ⟨u * y ^ 4, by rw [eb]; ring⟩
  · intro hd
    have h2 : lam ∣ 2 * b := by
      have e : 2 * b = 2 * (u * z ^ 5) - (a - b) := by linear_combination hrel + er
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow hd (by norm_num)) _) _) h1
    exact hlb ((prime_lam.dvd_or_dvd h2).resolve_left not_lam_dvd_two)

/-! ### The real numbers `ρₖ = ζ²ᵏ(α + ζᵏ·conj α)` -/

/-- `ρₖ = ζ²ᵏ·(α + ζᵏ·conj α) = ζ⁻³ᵏα + ζ³ᵏ·conj α`. -/
def rho (α : Z5) (k : ℕ) : Z5 := ζ ^ (2 * k) * (α + ζ ^ k * conj α)

theorem conj_rho (α : Z5) (k : ℕ) : conj (rho α k) = rho α k := by
  unfold rho
  rw [map_mul, map_add, map_mul, map_pow, map_pow, conj_ζ, conj_conj]
  have e1 : (ζ ^ 4) ^ (2 * k) = ζ ^ (3 * k) := by
    rw [← pow_mul, show 4 * (2 * k) = 5 * k + 3 * k by ring, pow_add, pow_mul, ζ_pow_five,
      one_pow, one_mul]
  have e2 : (ζ ^ 4) ^ (2 * k) * (ζ ^ 4) ^ k = ζ ^ (2 * k) := by
    rw [← pow_add, ← pow_mul, show 4 * (2 * k + k) = 5 * (2 * k) + 2 * k by ring, pow_add,
      pow_mul, ζ_pow_five, one_pow, one_mul]
  have e3 : ζ ^ (2 * k) * ζ ^ k = ζ ^ (3 * k) := by
    rw [← pow_add]; congr 1; ring
  linear_combination conj α * e1 + α * e2 - conj α * e3

theorem rho_one_add_four (α : Z5) : rho α 1 + rho α 4 = (ζ ^ 2 + ζ ^ 3) * rho α 0 := by
  unfold rho
  linear_combination (ζ ^ 3 * α + ζ ^ 2 * (ζ ^ 5 + 1) * conj α) * ζ_pow_five

theorem rho_two_add_three (α : Z5) : rho α 2 + rho α 3 = (ζ + ζ ^ 4) * rho α 0 := by
  unfold rho
  linear_combination (ζ * α + (ζ + ζ ^ 4) * conj α) * ζ_pow_five

theorem rho_one_sub_four (α : Z5) : rho α 1 - rho α 4 = ζ ^ 2 * lam * (α - conj α) := by
  unfold rho
  rw [lam_eq]
  linear_combination (-ζ ^ 3 * α - ζ ^ 2 * (ζ ^ 5 + 1) * conj α) * ζ_pow_five

theorem rho_two_sub_three (α : Z5) : rho α 2 - rho α 3 = (ζ ^ 4 - ζ) * (α - conj α) := by
  unfold rho
  linear_combination (-ζ * α + (ζ - ζ ^ 4) * conj α) * ζ_pow_five

/-! ### One step of the descent -/

/-- **One step.** `X`, `Y` real and coprime, `X + Y = 2E⁵` with `E` real and prime to `λ`,
`X ≡ Y (mod λ)`, and `X + ζY` a unit times a fifth power. Then `λ⁶ ∣ X − Y`, and there is a real
solution `X'⁵ + Y'⁵ = 2Z'⁵` in which `λᵐ ∣ X' − Y'` forces `λᵐ⁺⁶ ∣ X − Y`. -/
theorem step {X Y E : Z5} (hX : conj X = X) (hY : conj Y = Y) (hE : conj E = E)
    (hXY : IsCoprime X Y) (hsum : X + Y = 2 * E ^ 5) (hlE : ¬ lam ∣ E) (hlXY : lam ∣ X - Y)
    (hF : ∃ ε α : Z5, IsUnit ε ∧ X + ζ * Y = ε * α ^ 5) :
    lam ^ 6 ∣ X - Y ∧ ∃ X' Y' Z' : Z5, conj X' = X' ∧ conj Y' = Y' ∧
      X' ^ 5 + Y' ^ 5 = 2 * Z' ^ 5 ∧ IsCoprime X' Y' ∧ ¬ lam ∣ Z' ∧
      ∀ m : ℕ, 1 ≤ m → lam ^ m ∣ X' - Y' → lam ^ (m + 6) ∣ X - Y := by
  have hlE5 : ¬ lam ∣ E ^ 5 := fun hd => hlE (prime_lam.dvd_of_dvd_pow hd)
  have hl2E5 : ¬ lam ∣ 2 * E ^ 5 := fun hd =>
    (prime_lam.dvd_or_dvd hd).elim not_lam_dvd_two hlE5
  have hlsum : ¬ lam ∣ X + Y := by rw [hsum]; exact hl2E5
  -- `X = E⁵ + V`, `Y = E⁵ − V`
  obtain ⟨V, hVdef⟩ : ∃ V, V = E ^ 5 - Y := ⟨_, rfl⟩
  have hVr : conj V = V := by rw [hVdef, map_sub, map_pow, hE, hY]
  have hXV : X - Y = 2 * V := by rw [hVdef]; linear_combination hsum
  have hlV : lam ∣ V := by
    rw [hXV] at hlXY
    exact (prime_lam.dvd_or_dvd hlXY).resolve_left not_lam_dvd_two
  have h2V : lam ^ 2 ∣ V := real_lam_pow_succ 0 hVr (by simpa using hlV)
  have K1 : X + ζ * Y = (1 + ζ) * E ^ 5 + lam * V := by
    rw [hVdef, lam_eq]; linear_combination (1 : Z5) * hsum
  have hι : (1 + ζ) * (⟨0, -1, 0, -1⟩ : Z5) = 1 := by decide
  obtain ⟨ι, hιdef⟩ : ∃ ι : Z5, ι = ⟨0, -1, 0, -1⟩ := ⟨_, rfl⟩
  rw [← hιdef] at hι
  have hu1 : IsUnit (1 + ζ) := IsUnit.of_mul_eq_one ι hι
  have hιu : IsUnit ι := IsUnit.of_mul_eq_one (1 + ζ) (by rw [mul_comm]; exact hι)
  -- remove the unit of `X + ζY`
  obtain ⟨ε, α₀, hε, hα₀⟩ := hF
  have hlF : ¬ lam ∣ X + ζ * Y := by
    have := not_lam_dvd_add_ζ_pow_mul hlsum 1
    rwa [pow_one] at this
  have hlα₀ : ¬ lam ∣ α₀ ^ 5 := fun hd => hlF (by rw [hα₀]; exact Dvd.dvd.mul_left hd _)
  obtain ⟨δ, -, -, eδ⟩ := unit_eq_pow_five_of_I3 (u := ι * ε) (hιu.mul hε) hlα₀
    (I3_pow_five α₀) ((I3_pow_five E).congr (by
      have e : E ^ 5 - ι * ε * α₀ ^ 5 = -(ι * lam * V) := by
        linear_combination ι * hα₀ - ι * K1 - E ^ 5 * hι
      rw [e]
      obtain ⟨t, ht⟩ := h2V
      exact dvd_neg.mpr ⟨ι * t, by rw [ht]; ring⟩))
  have hε' : ε = (1 + ζ) * δ ^ 5 := by linear_combination (1 + ζ) * eδ - ε * hι
  have star₁ : X + ζ * Y = (1 + ζ) * (δ * α₀) ^ 5 := by rw [hα₀, hε']; ring
  -- `α ≡ E (mod λ²)` after multiplying by a power of `ζ`
  have hl1 : lam ∣ δ * α₀ - E := by
    have h5 : lam ∣ (δ * α₀) ^ 5 - E ^ 5 := by
      have e : (1 + ζ) * ((δ * α₀) ^ 5 - E ^ 5) = lam * V := by linear_combination -star₁ + K1
      have : lam ∣ (1 + ζ) * ((δ * α₀) ^ 5 - E ^ 5) := ⟨V, e⟩
      exact (prime_lam.dvd_or_dvd this).resolve_left (not_lam_dvd_of_isUnit hu1)
    have e : δ * α₀ - E = ((δ * α₀) ^ 5 - E ^ 5) - ((δ * α₀) ^ 5 - δ * α₀) + (E ^ 5 - E) := by
      ring
    rw [e]
    exact dvd_add (dvd_sub h5 (lam_dvd_pow_five_sub _)) (lam_dvd_pow_five_sub E)
  obtain ⟨j, -, hj⟩ := exists_lam_sq_dvd hlE hl1
  have hz : ζ ^ (4 * j) * ζ ^ j = 1 := by
    rw [← pow_add, show 4 * j + j = 5 * j by ring, pow_mul, ζ_pow_five, one_pow]
  obtain ⟨α, hαdef⟩ : ∃ α, α = ζ ^ (4 * j) * (δ * α₀) := ⟨_, rfl⟩
  have hpow : α ^ 5 = (δ * α₀) ^ 5 := by
    rw [hαdef, mul_pow, ← pow_mul, show 4 * j * 5 = 5 * (4 * j) by ring, pow_mul, ζ_pow_five,
      one_pow, one_mul]
  have hα2 : lam ^ 2 ∣ α - E := by
    have e : α - E = ζ ^ (4 * j) * (δ * α₀ - ζ ^ j * E) := by
      rw [hαdef]; linear_combination E * hz
    rw [e]
    exact Dvd.dvd.mul_left hj _
  have star : X + ζ * Y = (1 + ζ) * α ^ 5 := by rw [hpow]; exact star₁
  have D1 : (1 + ζ) * (α ^ 5 - E ^ 5) = lam * V := by linear_combination -star + K1
  -- the lower bound `λ⁶ ∣ V`
  have h6 : lam ^ 6 ∣ α ^ 5 - E ^ 5 :=
    lam_pow_six_dvd hlE (dvd_trans (dvd_pow_self lam (by norm_num)) hα2)
  have h5V : lam ^ 5 ∣ V := by
    have h : lam * lam ^ 5 ∣ lam * V := by
      rw [← D1, ← pow_succ']
      exact Dvd.dvd.mul_left h6 _
    exact (mul_dvd_mul_iff_left lam_ne_zero).mp h
  have h6V : lam ^ 6 ∣ V := real_lam_pow_succ 2 hVr h5V
  have hres : lam ^ 6 ∣ X - Y := by rw [hXV]; exact Dvd.dvd.mul_left h6V _
  refine ⟨hres, ?_⟩
  -- `α ≡ E (mod λ³)`, and the same for the conjugate
  have hα3 : lam ^ 3 ∣ α - E := by
    apply lam_pow_dvd_of_pow_five hlE hα2
    have h : lam ^ 7 ∣ (1 + ζ) * (α ^ 5 - E ^ 5) := by
      rw [D1, show lam ^ 7 = lam * lam ^ 6 by ring]
      exact mul_dvd_mul_left lam h6V
    exact (IsUnit.dvd_mul_left hu1).mp h
  have hαc3 : lam ^ 3 ∣ conj α - E := by
    have := lam_pow_dvd_conj hα3
    rwa [map_sub, hE] at this
  have hαα3 : lam ^ 3 ∣ α - conj α := by
    have := dvd_sub hα3 hαc3
    rwa [sub_sub_sub_cancel_right] at this
  -- the conjugate relation, and the equation one level up
  have starc : X + ζ ^ 4 * Y = (1 + ζ ^ 4) * conj α ^ 5 := by
    have := congrArg conj star
    rw [map_add, map_mul, conj_ζ, hX, hY, map_mul, map_add, map_one, conj_ζ, map_pow] at this
    exact this
  have hc2 : ζ * X + Y = (1 + ζ) * conj α ^ 5 := by
    linear_combination ζ * starc + (conj α ^ 5 - Y) * ζ_pow_five
  have hu1ne : (1 + ζ : Z5) ≠ 0 := hu1.ne_zero
  have hsum5 : α ^ 5 + conj α ^ 5 = 2 * E ^ 5 := by
    apply mul_left_cancel₀ hu1ne
    linear_combination -star - hc2 + (1 + ζ) * hsum
  have hdiff : (1 + ζ) * (α ^ 5 - conj α ^ 5) = lam * (X - Y) := by
    rw [lam_eq]; linear_combination -star + hc2
  -- `α` and `conj α` are coprime, and `λ ∤ α + conj α`
  have hcop : IsCoprime α (conj α) := by
    have hB := isCoprime_cyclotomic hXY hlsum (k := 1) (l := 4) (by norm_num) (by norm_num)
      (by norm_num)
    have h1 : α ^ 5 ∣ X + ζ ^ 1 * Y := ⟨1 + ζ, by rw [pow_one, star]; ring⟩
    have h2 : conj α ^ 5 ∣ X + ζ ^ 4 * Y := ⟨1 + ζ ^ 4, by rw [starc]; ring⟩
    have := (hB.of_isCoprime_of_dvd_left h1).of_isCoprime_of_dvd_right h2
    exact (IsCoprime.pow_left_iff (by norm_num)).mp
      ((IsCoprime.pow_right_iff (by norm_num)).mp this)
  have hlαα : ¬ lam ∣ α + conj α := fun hd => by
    have h2E : lam ∣ 2 * E := by
      have e : 2 * E = (α + conj α) - (α - E) - (conj α - E) := by ring
      rw [e]
      exact dvd_sub (dvd_sub hd (dvd_trans (dvd_pow_self lam (by norm_num)) hα3))
        (dvd_trans (dvd_pow_self lam (by norm_num)) hαc3)
    exact (prime_lam.dvd_or_dvd h2E).elim not_lam_dvd_two hlE
  -- the five numbers `α + ζᵏ·conj α`
  obtain ⟨j, hj, hj2, hrest⟩ := exists_two_mul_unit_pow (Finset.range 5)
    (fun k => α + ζ ^ k * conj α) E
    (fun i hi j hj hij => isCoprime_cyclotomic hcop hlαα (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) hij)
    (by rw [prod_range_five, hsum5])
  have hj5 := Finset.mem_range.mp hj
  have hρl : ∀ k, ¬ lam ∣ rho α k := fun k hd =>
    not_lam_dvd_add_ζ_pow_mul hlαα k
      ((prime_lam.dvd_or_dvd hd).resolve_left (not_lam_dvd_of_isUnit (isUnit_ζ.pow _)))
  have hρF : ∀ i, i < 5 → i ≠ j → ∃ ε β : Z5, IsUnit ε ∧ rho α i = ε * β ^ 5 := by
    intro i hi hij
    obtain ⟨ε, β, hε, hβ⟩ := hrest i (Finset.mem_range.mpr hi) hij
    exact ⟨ζ ^ (2 * i) * ε, β, (isUnit_ζ.pow _).mul hε, by
      unfold rho; rw [hβ]; ring⟩
  have hρ2 : ∃ ε β : Z5, IsUnit ε ∧ rho α j = 2 * (ε * β ^ 5) := by
    obtain ⟨ε, β, hε, hβ⟩ := hj2
    exact ⟨ζ ^ (2 * j) * ε, β, (isUnit_ζ.pow _).mul hε, by
      unfold rho; rw [hβ]; ring⟩
  have hc1 : IsUnit (ζ ^ 2 + ζ ^ 3 : Z5) := IsUnit.of_mul_eq_one (1 - η) (by decide)
  have hc2' : IsUnit (ζ + ζ ^ 4 : Z5) := IsUnit.of_mul_eq_one η (by decide)
  have d14 : lam ^ 3 ∣ rho α 1 - rho α 4 := by
    rw [rho_one_sub_four]; exact Dvd.dvd.mul_left hαα3 _
  have d23 : lam ^ 3 ∣ rho α 2 - rho α 3 := by
    rw [rho_two_sub_three]; exact Dvd.dvd.mul_left hαα3 _
  have d41 : lam ^ 3 ∣ rho α 4 - rho α 1 := by
    rw [← neg_sub]; exact dvd_neg.mpr d14
  have d32 : lam ^ 3 ∣ rho α 3 - rho α 2 := by
    rw [← neg_sub]; exact dvd_neg.mpr d23
  have r41 : rho α 4 + rho α 1 = (ζ ^ 2 + ζ ^ 3) * rho α 0 := by
    rw [add_comm]; exact rho_one_add_four α
  have r32 : rho α 3 + rho α 2 = (ζ + ζ ^ 4) * rho α 0 := by
    rw [add_comm]; exact rho_two_add_three α
  -- where is the 2?
  have hj0 : j = 0 := by
    by_contra hne
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact triple_false (conj_rho α 1) (conj_rho α 4) (conj_rho α 0) hc1 (rho_one_add_four α)
        d14 (hρl 4) hρ2 (hρF 4 (by norm_num) (by norm_num)) (hρF 0 (by norm_num) (by norm_num))
    · exact triple_false (conj_rho α 2) (conj_rho α 3) (conj_rho α 0) hc2' (rho_two_add_three α)
        d23 (hρl 3) hρ2 (hρF 3 (by norm_num) (by norm_num)) (hρF 0 (by norm_num) (by norm_num))
    · exact triple_false (conj_rho α 3) (conj_rho α 2) (conj_rho α 0) hc2' r32
        d32 (hρl 2) hρ2 (hρF 2 (by norm_num) (by norm_num)) (hρF 0 (by norm_num) (by norm_num))
    · exact triple_false (conj_rho α 4) (conj_rho α 1) (conj_rho α 0) hc1 r41
        d41 (hρl 1) hρ2 (hρF 1 (by norm_num) (by norm_num)) (hρF 0 (by norm_num) (by norm_num))
  subst hj0
  have hcop14 : IsCoprime (rho α 1) (rho α 4) := by
    unfold rho
    exact (isCoprime_mul_unit_left_left (isUnit_ζ.pow _) _ _).mpr
      ((isCoprime_mul_unit_left_right (isUnit_ζ.pow _) _ _).mpr
        (isCoprime_cyclotomic hcop hlαα (k := 1) (l := 4) (by norm_num) (by norm_num)
          (by norm_num)))
  obtain ⟨X', Y', Z', u, hX', hY', h', hXY', hlZ', hd'⟩ :=
    triple_step (conj_rho α 1) (conj_rho α 4) (conj_rho α 0) hc1 (rho_one_add_four α) d14
      (hρl 4) hcop14 (hρF 1 (by norm_num) (by norm_num)) (hρF 4 (by norm_num) (by norm_num)) hρ2
  refine ⟨X', Y', Z', hX', hY', h', hXY', hlZ', fun m hm hd => ?_⟩
  -- the count
  have s1 : lam ^ (m + 4) ∣ ζ ^ 2 * lam * (α - conj α) := by
    rw [← rho_one_sub_four, hd']
    exact Dvd.dvd.mul_left (lam_pow_add_four_dvd hm hd) _
  have s2 : lam ^ (m + 3) ∣ α - conj α := by
    have h : lam * lam ^ (m + 3) ∣ lam * (ζ ^ 2 * (α - conj α)) := by
      have e : lam * (ζ ^ 2 * (α - conj α)) = ζ ^ 2 * lam * (α - conj α) := by ring
      rw [e, ← pow_succ']
      exact s1
    exact (IsUnit.dvd_mul_left (isUnit_ζ.pow 2)).mp ((mul_dvd_mul_iff_left lam_ne_zero).mp h)
  have s3 : lam ^ (m + 3 + 4) ∣ α ^ 5 - conj α ^ 5 := lam_pow_add_four_dvd (by omega) s2
  have s4 : lam * lam ^ (m + 6) ∣ lam * (X - Y) := by
    rw [← hdiff, ← pow_succ']
    exact Dvd.dvd.mul_left s3 _
  exact (mul_dvd_mul_iff_left lam_ne_zero).mp s4

/-! ### The descent -/

/-- **The descent.** There is no real solution `X⁵ + Y⁵ = 2Z⁵` with `X`, `Y` coprime, `λ ∤ Z`
and `λⁿ ∤ X − Y`. Induction on `n`: every solution has `λ⁶ ∣ X − Y`, and one step turns a
solution with `λⁿ ∤ X − Y` into one with `λⁿ⁻⁶ ∤ X' − Y'`. -/
theorem descent : ∀ (n : ℕ) (X Y Z : Z5), conj X = X → conj Y = Y →
    X ^ 5 + Y ^ 5 = 2 * Z ^ 5 → IsCoprime X Y → ¬ lam ∣ Z → ¬ lam ^ n ∣ X - Y → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y Z hX hY h hXY hZ hn
    obtain ⟨hl, ⟨ε₀, β₀, hε₀, hsum⟩, ⟨ε₁, α₁, hε₁, hF⟩⟩ := first_half hX hY h hXY hZ
    -- `X + Y = 2·ε·E₀⁵` with `ε`, `E₀` real
    have hUr : conj (ε₀ * β₀ ^ 5) = ε₀ * β₀ ^ 5 := by
      apply mul_left_cancel₀ prime_two.ne_zero
      have := congrArg conj hsum
      rw [map_add, hX, hY, map_mul, map_ofNat] at this
      rw [← this, hsum]
    have hUl : ¬ lam ∣ ε₀ * β₀ ^ 5 := fun hd => hl (by rw [hsum]; exact Dvd.dvd.mul_left hd _)
    obtain ⟨ε, E₀, hε, hεr, hE₀r, hU⟩ := exists_real_of_eq_unit_mul_pow hUr hUl hε₀ rfl
    rw [hU] at hsum hUl
    -- scale by `ε⁴`
    have hw : IsUnit (ε ^ 4) := hε.pow 4
    have hwr : conj (ε ^ 4) = ε ^ 4 := by rw [map_pow, hεr]
    have hlE : ¬ lam ∣ ε * E₀ := fun hd => hUl (by
      have h2 : lam ∣ E₀ := (prime_lam.dvd_or_dvd hd).resolve_left (not_lam_dvd_of_isUnit hε)
      exact Dvd.dvd.mul_left (dvd_pow h2 (by norm_num)) _)
    obtain ⟨hdvd6, X', Y', Z', hX', hY', h', hXY', hlZ', hchain⟩ :=
      step (X := ε ^ 4 * X) (Y := ε ^ 4 * Y) (E := ε * E₀)
        (by rw [map_mul, hwr, hX]) (by rw [map_mul, hwr, hY]) (by rw [map_mul, hεr, hE₀r])
        ((isCoprime_mul_unit_left_left hw _ _).mpr
          ((isCoprime_mul_unit_left_right hw _ _).mpr hXY))
        (by linear_combination ε ^ 4 * hsum) hlE
        (by rw [← mul_sub]; exact Dvd.dvd.mul_left (lam_dvd_sub_of_eq h hZ) _)
        ⟨ε ^ 4 * ε₁, α₁, hw.mul hε₁, by linear_combination ε ^ 4 * hF⟩
    rw [← mul_sub] at hdvd6
    have hd6 : lam ^ 6 ∣ X - Y := (IsUnit.dvd_mul_left hw).mp hdvd6
    have hn6 : 6 < n := by
      by_contra hle
      exact hn (dvd_trans (pow_dvd_pow lam (by omega)) hd6)
    refine ih (n - 6) (by omega) X' Y' Z' hX' hY' h' hXY' hlZ' (fun hd => hn ?_)
    have := hchain (n - 6) (by omega) hd
    rw [show n - 6 + 6 = n by omega, ← mul_sub] at this
    exact (IsUnit.dvd_mul_left hw).mp this

/-- **Real solutions.** If `X`, `Y` are real and coprime, `X⁵ + Y⁵ = 2Z⁵` and `λ ∤ Z`, then
`X = Y`. -/
theorem eq_of_real {X Y Z : Z5} (hX : conj X = X) (hY : conj Y = Y)
    (h : X ^ 5 + Y ^ 5 = 2 * Z ^ 5) (hXY : IsCoprime X Y) (hZ : ¬ lam ∣ Z) : X = Y := by
  by_contra hne
  have h0 : X - Y ≠ 0 := sub_ne_zero.mpr hne
  refine descent (Nm (X - Y)).toNat X Y Z hX hY h hXY hZ (fun hd => ?_)
  have h1 := Nm_dvd hd
  rw [Nm_pow, Nm_lam] at h1
  have h2 := Int.le_of_dvd (Nm_pos h0) h1
  have h3 : ((Nm (X - Y)).toNat : ℤ) = Nm (X - Y) := Int.toNat_of_nonneg (Nm_nonneg _)
  have h4 : (Nm (X - Y)).toNat < 5 ^ (Nm (X - Y)).toNat := Nat.lt_pow_self (by norm_num)
  have h5 : ((Nm (X - Y)).toNat : ℤ) < (5 : ℤ) ^ (Nm (X - Y)).toNat := by exact_mod_cast h4
  omega

/-- **The first case of `x⁵ + y⁵ = 2z⁵`.** If the integers `x`, `y` have no common factor,
`x⁵ + y⁵ = 2z⁵` and `5 ∤ z`, then `x = y`. -/
theorem first_case (x y z : ℤ) (hxy : IsCoprime x y) (h : x ^ 5 + y ^ 5 = 2 * z ^ 5)
    (hz : ¬ (5 : ℤ) ∣ z) : x = y := by
  have hc : IsCoprime (x : Z5) (y : Z5) := by
    obtain ⟨s, t, hst⟩ := hxy
    exact ⟨s, t, by
      have := congrArg (Int.cast : ℤ → Z5) hst
      push_cast at this
      exact this⟩
  have he : (x : Z5) ^ 5 + (y : Z5) ^ 5 = 2 * (z : Z5) ^ 5 := by
    have := congrArg (Int.cast : ℤ → Z5) h
    push_cast at this
    exact this
  have := eq_of_real (conj_intCast x) (conj_intCast y) he hc
    (fun hd => hz (lam_dvd_intCast.mp hd))
  exact congrArg Z5.a this

end Z5

end Fermat.Zeta5
