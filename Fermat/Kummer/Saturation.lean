import Mathlib

attribute [-instance] NormMulClass.toNoZeroDivisors

/-!
# The lemma on units from a subgroup of known units

The descent uses the units through one lemma: a unit that is congruent to a whole number
modulo `p` is the `p`-th power of a unit. This file proves that the lemma follows from three
weaker facts about a subgroup `C` of known units (`kummer_of_saturated`):

* every unit has a power in `C` (`exists_pow_mem_of_finite` gives this from a finite set of
  representatives);
* an element of `C` that is a `p`-th power of a unit is a `p`-th power of an element of `C`
  (`saturated_of_characters` gives this from homomorphisms to `(ℤ/q)ˣ`);
* the lemma holds for the elements of `C`.

Everything is abstract: commutative groups and commutative rings, whole numbers, `ZMod`.
The method (characters modulo auxiliary primes to show that a group of units is saturated
at `p`) is classical.
-/

namespace Fermat.Kummer.Saturation

/-! ### 1. Words -/

section Words

variable {G : Type*} [CommGroup G]

/-- A sign times a product of integer powers of the generators. -/
def word {m : ℕ} (g : Fin m → G) (ε : G) (e : Fin m → ℤ) : G := ε * ∏ k, g k ^ e k

theorem word_mul {m : ℕ} (g : Fin m → G) (ε ε' : G) (e e' : Fin m → ℤ) :
    word g ε e * word g ε' e' = word g (ε * ε') (e + e') := by
  simp only [word, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

theorem word_inv {m : ℕ} (g : Fin m → G) (ε : G) (e : Fin m → ℤ) :
    (word g ε e)⁻¹ = word g ε⁻¹ (-e) := by
  simp only [word, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, mul_inv]

theorem word_pow {m : ℕ} (g : Fin m → G) (ε : G) (e : Fin m → ℤ) (n : ℕ) :
    word g ε e ^ n = word g (ε ^ n) (fun k => (n : ℤ) * e k) := by
  simp only [word, mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

/-- The subgroup of all words with sign `1` or `s` where `s * s = 1`. -/
def std {m : ℕ} (g : Fin m → G) (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {u | ∃ (ε : G) (e : Fin m → ℤ), (ε = 1 ∨ ε = s) ∧ u = word g ε e}
  mul_mem' := by
    rintro _ _ ⟨ε, e, hε, rfl⟩ ⟨ε', e', hε', rfl⟩
    refine ⟨ε * ε', e + e', ?_, word_mul g ε ε' e e'⟩
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp [hs]
  one_mem' := ⟨1, 0, Or.inl rfl, by simp [word]⟩
  inv_mem' := by
    rintro _ ⟨ε, e, hε, rfl⟩
    refine ⟨ε⁻¹, -e, ?_, word_inv g ε e⟩
    rcases hε with rfl | rfl
    · left; simp
    · right; exact inv_eq_of_mul_eq_one_left hs

theorem mem_std {m : ℕ} {g : Fin m → G} {s : G} {hs : s * s = 1} {u : G} :
    u ∈ std g s hs ↔ ∃ (ε : G) (e : Fin m → ℤ), (ε = 1 ∨ ε = s) ∧ u = word g ε e :=
  Iff.rfl

theorem gen_mem_std {m : ℕ} {g : Fin m → G} {s : G} {hs : s * s = 1} (k : Fin m) :
    g k ∈ std g s hs := by
  classical
  refine ⟨1, fun i => if i = k then 1 else 0, Or.inl rfl, ?_⟩
  simp [word, Finset.prod_ite_eq']

theorem sign_mem_std {m : ℕ} {g : Fin m → G} {s : G} {hs : s * s = 1} :
    s ∈ std g s hs :=
  ⟨s, 0, Or.inr rfl, by simp [word]⟩

end Words

/-! ### 2. Finitely many classes give torsion -/

/-- If every unit can be moved into a finite set by an element of `C`, every unit has a
positive power in `C`. -/
theorem exists_pow_mem_of_finite {R : Type*} [CommRing R] (C : Subgroup Rˣ) (S : Set R)
    (hS : S.Finite) (h : ∀ u : Rˣ, ∃ c ∈ C, ((u * c : Rˣ) : R) ∈ S) (u : Rˣ) :
    ∃ m : ℕ, 0 < m ∧ u ^ m ∈ C := by
  choose c hc hcS using fun i : ℕ => h (u ^ i)
  have hmaps : Set.MapsTo (fun i : ℕ => ((u ^ i * c i : Rˣ) : R)) Set.univ S := fun i _ => hcS i
  obtain ⟨i, -, j, -, hij, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmaps hS
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have heq' : u ^ i * c i = u ^ j * c j := Units.ext heq
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have hpow : u ^ (j - i) = c i * (c j)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj (u ^ i), ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hlt.le, heq']
  rw [hpow]
  exact C.mul_mem (hc i) (C.inv_mem (hc j))

/-! ### 3. Characters detect `p`-th powers -/

theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {α : Type*} (s : Finset α) (z : G)
    (f : α → ℤ) : ∏ k ∈ s, z ^ f k = z ^ ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- If a word is a `p`-th power, and homomorphisms `ψ j` to `(ℤ/q j)ˣ` have a table of
exponents `A` on the generators that is invertible modulo `p`, then all exponents of the
word are divisible by `p`. -/
theorem dvd_exponents_of_characters {G : Type*} [CommGroup G] {p m : ℕ} (hp : p.Prime)
    (g : Fin m → G)
    {ι : Type*} (q : ι → ℕ) [∀ j, Fact (q j).Prime]
    (ψ : ∀ j, G →* (ZMod (q j))ˣ)
    (z : ∀ j, (ZMod (q j))ˣ) (hz1 : ∀ j, z j ≠ 1) (hzp : ∀ j, z j ^ p = 1)
    (d : ι → ℕ) (hd : ∀ j, q j - 1 = p * d j)
    (A : ι → Fin m → ℤ)
    (hA : ∀ j k, ψ j (g k) ^ d j = z j ^ A j k)
    (B : Fin m → ι → ℤ) [Fintype ι]
    (hBA : ∀ i k, (p : ℤ) ∣ (∑ j, B i j * A j k) - (if i = k then 1 else 0))
    (ε : G) (hε : ∀ j, ψ j ε ^ d j = 1)
    (e : Fin m → ℤ) (w : G) (h : word g ε e = w ^ p) :
    ∀ k, (p : ℤ) ∣ e k := by
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ j, (p : ℤ) ∣ ∑ k, A j k * e k := by
    intro j
    have h1 : ψ j (word g ε e) ^ d j = 1 := by
      rw [h, map_pow, ← pow_mul, ← hd j]
      exact ZMod.units_pow_card_sub_one_eq_one (q j) _
    have h2 : ψ j (word g ε e) ^ d j = z j ^ ∑ k, A j k * e k := by
      rw [← prod_zpow_eq_zpow_sum]
      simp only [word, map_mul, map_prod, map_zpow, mul_pow, hε j, one_mul, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hA j k, ← zpow_mul]
    have hord : orderOf (z j) = p := orderOf_eq_prime (hzp j) (hz1 j)
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr (h2 ▸ h1)
  intro i
  have h3 : (p : ℤ) ∣ ∑ k, ((∑ j, B i j * A j k) - (if i = k then 1 else 0)) * e k :=
    Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (hBA i k) _
  have h4 : (p : ℤ) ∣ ∑ j, B i j * ∑ k, A j k * e k :=
    Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (key j) _
  have h5 : ∑ k, ((∑ j, B i j * A j k) - (if i = k then 1 else 0)) * e k
      = (∑ j, B i j * ∑ k, A j k * e k) - e i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [h5] at h3
  simpa using dvd_sub h4 h3

/-- The subgroup of words is saturated at `p`: a word that is a `p`-th power is the `p`-th
power of a word. -/
theorem saturated_of_characters {G : Type*} [CommGroup G] {p m : ℕ} (hp : p.Prime)
    (hodd : Odd p) (g : Fin m → G)
    {ι : Type*} (q : ι → ℕ) [∀ j, Fact (q j).Prime]
    (ψ : ∀ j, G →* (ZMod (q j))ˣ)
    (z : ∀ j, (ZMod (q j))ˣ) (hz1 : ∀ j, z j ≠ 1) (hzp : ∀ j, z j ^ p = 1)
    (d : ι → ℕ) (hd : ∀ j, q j - 1 = p * d j)
    (A : ι → Fin m → ℤ)
    (hA : ∀ j k, ψ j (g k) ^ d j = z j ^ A j k)
    (B : Fin m → ι → ℤ) [Fintype ι]
    (hBA : ∀ i k, (p : ℤ) ∣ (∑ j, B i j * A j k) - (if i = k then 1 else 0))
    (s : G) (hs' : s * s = 1) (hs : ∀ j, ψ j s ^ d j = 1) :
    ∀ c ∈ std g s hs', (∃ w : G, c = w ^ p) → ∃ v ∈ std g s hs', c = v ^ p := by
  rintro c ⟨ε, e, hε, rfl⟩ ⟨w, hw⟩
  have hε' : ∀ j, ψ j ε ^ d j = 1 := by
    rcases hε with rfl | rfl
    · intro j; simp
    · exact hs
  have hdvd := dvd_exponents_of_characters hp g q ψ z hz1 hzp d hd A hA B hBA ε hε' e w hw
  choose f hf using hdvd
  refine ⟨word g ε f, ⟨ε, f, hε, rfl⟩, ?_⟩
  have hεp : ε ^ p = ε := by
    rcases hε with rfl | rfl
    · simp
    · obtain ⟨k, rfl⟩ := hodd
      rw [pow_succ, pow_mul, pow_two, hs', one_pow, one_mul]
  rw [word_pow, hεp]
  congr 1
  funext k
  exact hf k

/-! ### 4. The lemma on units from saturation -/

/-- A unit congruent to a whole number modulo `p` is a `p`-th power of a unit, if this holds
on a subgroup `C` that every unit reaches by a power, that is saturated at `p`, and if `1` is
the only `p`-th root of `1`. -/
theorem kummer_of_saturated {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (C : Subgroup Rˣ)
    (htors : ∀ u : Rˣ, ∃ m : ℕ, 0 < m ∧ u ^ m ∈ C)
    (hsat : ∀ c ∈ C, (∃ w : Rˣ, c = w ^ p) → ∃ v ∈ C, c = v ^ p)
    (hlog : ∀ c ∈ C, (∃ k : ℤ, (p : R) ∣ (c : R) - k) → ∃ v : Rˣ, c = v ^ p)
    (hroot : ∀ x : Rˣ, x ^ p = 1 → x = 1)
    (u : Rˣ) (h : ∃ k : ℤ, (p : R) ∣ (u : R) - k) : ∃ v : Rˣ, u = v ^ p := by
  -- (a) powers of a unit congruent to a whole number are congruent to whole numbers
  have hpowcong : ∀ (w : Rˣ) (n : ℕ), (∃ k : ℤ, (p : R) ∣ (w : R) - k) →
      ∃ k : ℤ, (p : R) ∣ ((w ^ n : Rˣ) : R) - k := by
    rintro w n ⟨k, hk⟩
    refine ⟨k ^ n, ?_⟩
    rw [Units.val_pow_eq_pow_val, Int.cast_pow]
    exact hk.trans (sub_dvd_pow_sub_pow _ _ n)
  -- (b) the lemma for units with a `p`-power power in `C`
  have claim : ∀ a : ℕ, ∀ w : Rˣ, (∃ k : ℤ, (p : R) ∣ (w : R) - k) → w ^ (p ^ a) ∈ C →
      ∃ v : Rˣ, w = v ^ p := by
    intro a
    induction a with
    | zero =>
      intro w hw hC
      exact hlog w (by simpa using hC) hw
    | succ a ih =>
      intro w hw hC
      have hC' : (w ^ (p ^ a)) ^ p ∈ C := by rwa [← pow_mul, ← pow_succ]
      obtain ⟨v, hvC, hv⟩ := hsat _ hC' ⟨_, rfl⟩
      have h1 : w ^ (p ^ a) * v⁻¹ = 1 :=
        hroot _ (by rw [mul_pow, hv, inv_pow, mul_inv_cancel])
      have h2 : w ^ (p ^ a) = v := by rwa [mul_inv_eq_one] at h1
      exact ih w hw (h2 ▸ hvC)
  -- (c) split the exponent
  obtain ⟨m, hm, hmC⟩ := htors u
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hwC : (u ^ m') ^ (p ^ a) ∈ C := by rwa [← pow_mul, mul_comm]
  obtain ⟨v, hv⟩ := claim a (u ^ m') (hpowcong u m' h) hwC
  have hcop : IsCoprime (p : ℤ) (m' : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  obtain ⟨x, y, hxy⟩ := hcop
  refine ⟨u ^ x * v ^ y, ?_⟩
  calc u = u ^ (x * (p : ℤ) + y * (m' : ℤ)) := by rw [hxy, zpow_one]
    _ = (u ^ x) ^ p * ((u ^ m') ^ y) := by
      rw [zpow_add, zpow_mul, zpow_natCast, mul_comm y, zpow_mul, zpow_natCast]
    _ = (u ^ x * v ^ y) ^ p := by
      rw [hv, mul_pow]
      congr 1
      rw [← zpow_natCast v p, ← zpow_natCast (v ^ y) p, ← zpow_mul, ← zpow_mul, mul_comm]

/-! ### 5. Roots of one -/

/-- For `p = 2n + 1` prime, `p ∣ μ ^ n` and `μ ∣ t`: the binomial expansion of `(t + 1) ^ p`
is `1 + p t` up to a multiple of `p t μ`. -/
theorem mul_dvd_add_one_pow_sub {R : Type*} [CommRing R] {p n : ℕ} (hp : p.Prime)
    (hn : p = 2 * n + 1) (hn1 : 1 ≤ n) (μ t : R) (hpμ : (p : R) ∣ μ ^ n) (hμt : μ ∣ t) :
    (p : R) * t * μ ∣ (t + 1) ^ p - 1 - p * t := by
  have hexp : (t + 1) ^ p - 1 - p * t
      = ∑ j ∈ Finset.range (2 * n), t ^ (j + 2) * (p.choose (j + 2) : R) := by
    have hp1 : p + 1 = 2 * n + 1 + 1 := by omega
    rw [add_pow, hp1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
      pow_one, Nat.choose_one_right]
    ring
  rw [hexp]
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hj2 : j + 2 < p
  · have hc : (p : R) ∣ (p.choose (j + 2) : R) :=
      Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) hj2)
    have h1 : t * μ ∣ t ^ (j + 2) := by
      rw [show j + 2 = 1 + 1 + j by omega, pow_add, pow_add, pow_one]
      exact Dvd.dvd.mul_right (mul_dvd_mul (dvd_refl t) hμt) _
    have h2 := mul_dvd_mul h1 hc
    rwa [show t * μ * (p : R) = p * t * μ by ring] at h2
  · have hj' : j + 2 = p := by omega
    have hpt : (p : R) ∣ t ^ n := hpμ.trans (pow_dvd_pow_of_dvd hμt n)
    have hμn : μ ∣ t ^ n := hμt.trans (dvd_pow_self t (by omega))
    have ht : t ^ p = t ^ n * t * t ^ n := by rw [hn]; ring
    rw [hj', Nat.choose_self, Nat.cast_one, mul_one, ht]
    exact mul_dvd_mul (mul_dvd_mul hpt (dvd_refl t)) hμn

/-- In a domain where `p = 2n + 1` is, up to a unit, the `n`-th power of a non-unit `μ`,
the only `p`-th root of `1` congruent to `1` modulo `μ` is `1`. -/
theorem eq_one_of_pow_prime_eq_one {R : Type*} [CommRing R] [IsDomain R] {p n : ℕ}
    (hp : p.Prime) (hn : p = 2 * n + 1) (hn1 : 1 ≤ n) (μ : R)
    (hμ : ¬ IsUnit μ) (hassoc : Associated (μ ^ n) (p : R))
    (hp0 : (p : R) ≠ 0)
    (x : R) (hx1 : μ ∣ x - 1) (hx : x ^ p = 1) : x = 1 := by
  obtain ⟨c, hc⟩ := mul_dvd_add_one_pow_sub hp hn hn1 μ (x - 1) hassoc.symm.dvd hx1
  have h0 : (p : R) * (x - 1) * (μ * c + 1) = 0 := by
    have hx' : (x - 1 + 1) ^ p = 1 := by rw [sub_add_cancel]; exact hx
    rw [hx'] at hc
    linear_combination -hc
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp0
    · exact sub_eq_zero.mp h
  · exact absurd (isUnit_iff_exists_inv.mpr ⟨-c, by linear_combination -h⟩) hμ

/-- The same for units. -/
theorem units_eq_one_of_pow_prime_eq_one {R : Type*} [CommRing R] [IsDomain R] {p n : ℕ}
    (hp : p.Prime) (hn : p = 2 * n + 1) (hn1 : 1 ≤ n) (μ : R)
    (hμ : ¬ IsUnit μ) (hassoc : Associated (μ ^ n) (p : R))
    (hp0 : (p : R) ≠ 0)
    (x : Rˣ) (hx1 : μ ∣ (x : R) - 1) (hx : x ^ p = 1) : x = 1 :=
  Units.ext (eq_one_of_pow_prime_eq_one hp hn hn1 μ hμ hassoc hp0 x hx1
    (by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]))

end Fermat.Kummer.Saturation

#print axioms Fermat.Kummer.Saturation.mem_std
#print axioms Fermat.Kummer.Saturation.gen_mem_std
#print axioms Fermat.Kummer.Saturation.sign_mem_std
#print axioms Fermat.Kummer.Saturation.exists_pow_mem_of_finite
#print axioms Fermat.Kummer.Saturation.dvd_exponents_of_characters
#print axioms Fermat.Kummer.Saturation.saturated_of_characters
#print axioms Fermat.Kummer.Saturation.kummer_of_saturated
#print axioms Fermat.Kummer.Saturation.eq_one_of_pow_prime_eq_one
#print axioms Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one
