import Mathlib

/-!
# Path B: factor, compare coprime factors, add one auxiliary prime

Everything in this file uses only tools Fermat demonstrably had:
* the factorisation `y ^ p + z ^ p = (y + z) * (y^(p-1) - y^(p-2) z + ... + z^(p-1))`,
* "a product of two coprime numbers is a `p`-th power only if both are",
* his own little theorem (arithmetic modulo an auxiliary prime `q`).

Main result (`Fermat.caseI`): if an auxiliary prime `q` satisfies Sophie Germain's two
conditions for the exponent `p`, then `x ^ p + y ^ p + z ^ p = 0` forces `p ∣ x * y * z`.
`Fermat.auxPrime_of_sophieGermain` shows `q = 2 p + 1` always qualifies when it is prime.
-/

open Finset

namespace Fermat

/-- The cofactor of `y + z` in `y ^ p + z ^ p`, for odd `p`. -/
def cof (p : ℕ) (y z : ℤ) : ℤ := ∑ i ∈ range p, y ^ i * (-z) ^ (p - 1 - i)

theorem sum_pow_mul_pow_self {R : Type*} [CommSemiring R] (p : ℕ) (y : R) :
    ∑ i ∈ range p, y ^ i * y ^ (p - 1 - i) = p * y ^ (p - 1) := by
  have h : ∀ i ∈ range p, y ^ i * y ^ (p - 1 - i) = y ^ (p - 1) := fun i hi => by
    rw [← pow_add]
    congr 1
    have := mem_range.mp hi
    omega
  rw [sum_congr rfl h]
  simp

theorem add_mul_cof {p : ℕ} (hp : Odd p) (y z : ℤ) : (y + z) * cof p y z = y ^ p + z ^ p := by
  have h := geom_sum₂_mul y (-z) p
  rw [hp.neg_pow] at h
  unfold cof
  linear_combination h

/-- Modulo `y + z` the cofactor is `p * y ^ (p - 1)`. -/
theorem add_dvd_cof_sub (p : ℕ) (y z : ℤ) : y + z ∣ cof p y z - p * y ^ (p - 1) := by
  have h : cof p y z - p * y ^ (p - 1) =
      ∑ i ∈ range p, y ^ i * ((-z) ^ (p - 1 - i) - y ^ (p - 1 - i)) := by
    rw [← sum_pow_mul_pow_self, cof, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  refine dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
  have := sub_dvd_pow_sub_pow (-z) y (p - 1 - i)
  rwa [show -z - y = -(y + z) by ring, neg_dvd] at this

/-- The two factors of `y ^ p + z ^ p` are coprime when `p` does not divide the product. -/
theorem isCoprime_add_cof {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : y ^ p + z ^ p = x ^ p) (hyz : IsCoprime y z) (hpx : ¬ (p : ℤ) ∣ x) :
    IsCoprime (y + z) (cof p y z) := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : IsCoprime (y + z) y := by
    have := hyz.symm.add_mul_left_left 1
    rwa [mul_one, add_comm] at this
  have h2 : IsCoprime (y + z) (p : ℤ) := by
    have hxp : IsCoprime (x ^ p) (p : ℤ) := ((hprime.coprime_iff_not_dvd.mpr hpx).symm).pow_left
    rw [← h, ← add_mul_cof hodd] at hxp
    exact hxp.of_mul_left_left
  obtain ⟨t, ht⟩ := add_dvd_cof_sub p y z
  have : cof p y z = p * y ^ (p - 1) + (y + z) * t := by linarith
  rw [this]
  exact (h2.mul_right h1.pow_right).add_mul_left_right t

/-- **Barlow–Abel relations.** In Case I each of `y + z` and its cofactor is a `p`-th power. -/
theorem barlow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0) (hyz : IsCoprime y z) (hpx : ¬ (p : ℤ) ∣ x) :
    ∃ a α : ℤ, y + z = a ^ p ∧ cof p y z = α ^ p := by
  have h' : y ^ p + z ^ p = (-x) ^ p := by rw [hodd.neg_pow]; linarith
  have hcop := isCoprime_add_cof hp hodd h' hyz (by rwa [dvd_neg])
  have hmul : (y + z) * cof p y z = (-x) ^ p := by rw [add_mul_cof hodd, h']
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hmul
  obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd hmul
  exact ⟨a, α, ha, hα⟩

/-- Sophie Germain's two conditions on an auxiliary prime `q` for the exponent `p`. -/
structure AuxPrime (p q : ℕ) : Prop where
  prime : q.Prime
  /-- the equation has only trivial solutions modulo `q` -/
  c1 : ∀ u v w : ZMod q, u ^ p + v ^ p + w ^ p = 0 → u * v * w = 0
  /-- `p` is not a `p`-th power modulo `q` -/
  c2 : ∀ u : ZMod q, u ^ p ≠ (p : ZMod q)

theorem core {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (aux : AuxPrime p q) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z)
    (hqx : (q : ℤ) ∣ x) : False := by
  have : Fact q.Prime := ⟨aux.prime⟩
  obtain ⟨a, α, ha, hα⟩ := barlow hp hodd h hyz hpx
  obtain ⟨b, -, hb, -⟩ := barlow hp hodd (x := y) (y := z) (z := x) (by linarith) hzx hpy
  obtain ⟨c, -, hc, -⟩ := barlow hp hodd (x := z) (y := x) (z := y) (by linarith) hxy hpz
  have hx0 : (x : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hqx
  have ha' : (y : ZMod q) + z = (a : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) ha
  have hb' : (z : ZMod q) + x = (b : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hb
  have hc' : (x : ZMod q) + y = (c : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hc
  -- `b^p + c^p - a^p = 2x ≡ 0 (mod q)`, so `q ∣ abc` by the first condition
  have hsum : (b : ZMod q) ^ p + (c : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
    rw [hodd.neg_pow, ← ha', ← hb', ← hc', hx0]; ring
  have hprod := aux.c1 _ _ _ hsum
  have hqnu : ¬ IsUnit (q : ℤ) := (Nat.prime_iff_prime_int.mp aux.prime).not_isUnit
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro hb0
    have hz0 : (z : ZMod q) = 0 := by
      have := hb'
      rwa [hb0, hx0, add_zero, zero_pow hp.ne_zero] at this
    exact hqnu (hzx.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hz0) hqx)
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro hc0
    have hy0 : (y : ZMod q) = 0 := by
      have := hc'
      rwa [hc0, hx0, zero_add, zero_pow hp.ne_zero] at this
    exact hqnu (hxy.isUnit_of_dvd' hqx ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy0))
  have ha0 : (a : ZMod q) = 0 := by simpa [hb0, hc0] using hprod
  -- hence `z ≡ -y`, the cofactor collapses to `p * y^(p-1)`, and `y ≡ c^p`
  have hzy : (z : ZMod q) = -y := by
    have := ha'
    rw [ha0, zero_pow hp.ne_zero] at this
    linear_combination this
  have hyc : (y : ZMod q) = (c : ZMod q) ^ p := by rw [← hc', hx0, zero_add]
  have hα' : (α : ZMod q) ^ p = p * (y : ZMod q) ^ (p - 1) := by
    have := congrArg (Int.cast : ℤ → ZMod q) hα
    simp only [cof, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg] at this
    rw [← this, hzy, neg_neg, sum_pow_mul_pow_self]
  -- so `p` is a `p`-th power modulo `q`, contradicting the second condition
  apply aux.c2 (α * ((c : ZMod q) ^ (p - 1))⁻¹)
  rw [mul_pow, inv_pow, hα', hyc, ← pow_mul, ← pow_mul, mul_comm p (p - 1), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hc0), mul_one]

/-- **Sophie Germain's theorem** (general auxiliary-prime form): Case I of Fermat's Last
Theorem holds for the exponent `p` as soon as one auxiliary prime exists. -/
theorem caseI {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (aux : AuxPrime p q) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hpxyz
  have hpx : ¬ (p : ℤ) ∣ x := fun hd => hpxyz ((hd.mul_right y).mul_right z)
  have hpy : ¬ (p : ℤ) ∣ y := fun hd => hpxyz ((hd.mul_left x).mul_right z)
  have hpz : ¬ (p : ℤ) ∣ z := fun hd => hpxyz (hd.mul_left (x * y))
  have : Fact q.Prime := ⟨aux.prime⟩
  have hq : (x : ZMod q) * y * z = 0 := by
    apply aux.c1
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) h
  rcases mul_eq_zero.mp hq with hq | hq
  · rcases mul_eq_zero.mp hq with hq | hq
    · exact core hp hodd aux h hxy hyz hzx hpx hpy hpz
        ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hq)
    · exact core hp hodd aux (x := y) (y := z) (z := x) (by linarith) hyz hzx hxy hpy hpz hpx
        ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hq)
  · exact core hp hodd aux (x := z) (y := x) (z := y) (by linarith) hzx hxy hyz hpz hpx hpy
      ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hq)

/-- If `2 p + 1` is prime it is an auxiliary prime for `p` (Germain's original case). -/
theorem auxPrime_of_sophieGermain {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : (2 * p + 1).Prime) : AuxPrime p (2 * p + 1) := by
  have : Fact (2 * p + 1).Prime := ⟨hq⟩
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    have := hp.two_le
    omega
  -- every `p`-th power modulo `q = 2p+1` is `0`, `1` or `-1`
  have key : ∀ u : ZMod (2 * p + 1), u = 0 ∨ u ^ p = 1 ∨ u ^ p = -1 := by
    intro u
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      have h1 : u ^ p * u ^ p = 1 := by
        have := ZMod.pow_card_sub_one_eq_one hu
        rw [← pow_add, ← two_mul]
        simpa using this
      exact mul_self_eq_one_iff.mp h1
  have ncast : ∀ n : ℕ, 0 < n → n < 2 * p + 1 → ((n : ℕ) : ZMod (2 * p + 1)) ≠ 0 := by
    intro n h0 hlt h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have h1 : (1 : ZMod (2 * p + 1)) ≠ 0 := one_ne_zero
  have h3 : (3 : ZMod (2 * p + 1)) ≠ 0 := by
    have := ncast 3 (by norm_num) (by omega)
    exact_mod_cast this
  refine ⟨hq, ?_, ?_⟩
  · intro u v w h
    rcases key u with hu | hu | hu
    · simp [hu]
    all_goals rcases key v with hv | hv | hv
    any_goals (simp [hv]; done)
    all_goals rcases key w with hw | hw | hw
    any_goals (simp [hw]; done)
    all_goals
      rw [hu, hv, hw] at h
      first
        | exact absurd (by linear_combination h) h1
        | exact absurd (by linear_combination -h) h1
        | exact absurd (by linear_combination h) h3
        | exact absurd (by linear_combination -h) h3
  · intro u hu
    have hp0 : (p : ZMod (2 * p + 1)) ≠ 0 := ncast p hp.pos (by omega)
    rcases key u with h0 | h | h
    · rw [h0, zero_pow hp.ne_zero] at hu
      exact hp0 hu.symm
    · have := ncast (p - 1) (by omega) (by omega)
      apply this
      rw [Nat.cast_sub hp.one_le, ← hu, h]
      simp
    · have := ncast (p + 1) (by omega) (by omega)
      apply this
      rw [Nat.cast_add, ← hu, h]
      simp

/-- Case I of Fermat's Last Theorem for every Sophie Germain prime
(`5, 11, 23, 29, 41, 53, 83, 89, ...`). -/
theorem caseI_of_sophieGermain {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : (2 * p + 1).Prime)
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z :=
  caseI hp hodd (auxPrime_of_sophieGermain hp hodd hq) h hxy hyz hzx

/-! ### A cheap certificate for auxiliary primes `q = 2 k p + 1`

Modulo such a `q` the `p`-th powers are exactly the `2k`-th roots of unity, so both of
Germain's conditions become statements about `2k`-th powers that a computer (or a patient
17th-century calculator) can check with `q` multiplications. -/

theorem auxPrime_of_check {p k : ℕ} (hp : p.Prime) (hq : (2 * k * p + 1).Prime)
    (h1 : ∀ h : ZMod (2 * k * p + 1), h ^ (2 * k) = 1 → (h + 1) ^ (2 * k) ≠ 1)
    (h2 : (p : ZMod (2 * k * p + 1)) ^ (2 * k) ≠ 1) : AuxPrime p (2 * k * p + 1) := by
  have : Fact (2 * k * p + 1).Prime := ⟨hq⟩
  -- Fermat's little theorem in the form we need
  have hk : k ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one (by simpa using hq)
  have flt : ∀ u : ZMod (2 * k * p + 1), u ≠ 0 → (u ^ p) ^ (2 * k) = 1 := by
    intro u hu
    have h : u ^ (2 * k * p) = 1 := by simpa using ZMod.pow_card_sub_one_eq_one hu
    rw [← pow_mul, ← h]
    congr 1
    ring
  refine ⟨hq, ?_, ?_⟩
  · intro u v w h
    by_contra hne
    have hu : u ≠ 0 := fun h0 => hne (by simp [h0])
    have hv : v ≠ 0 := fun h0 => hne (by simp [h0])
    have hw : w ≠ 0 := fun h0 => hne (by simp [h0])
    have hwp : w ^ p ≠ 0 := pow_ne_zero _ hw
    apply h1 (u ^ p * (w ^ p)⁻¹)
    · rw [mul_pow, inv_pow, flt u hu, flt w hw]; simp
    · have hv' : u ^ p * (w ^ p)⁻¹ + 1 = -(v ^ p) * (w ^ p)⁻¹ := by
        field_simp
        linear_combination h
      rw [hv', mul_pow, inv_pow, flt w hw, Even.neg_pow (even_two_mul k), flt v hv]
      simp
  · intro u hu
    have hp0 : (p : ZMod (2 * k * p + 1)) ≠ 0 := by
      intro h
      have hd : 2 * k * p + 1 ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp h
      have hle := Nat.le_of_dvd hp.pos hd
      have hge : p ≤ 2 * k * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero] at hu
      exact hp0 hu.symm
    apply h2
    rw [← hu]
    exact flt u hu0

/-- Case I for a concrete exponent, from a concrete certificate. -/
theorem caseI_of_check {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : (2 * k * p + 1).Prime)
    (h1 : ∀ h : ZMod (2 * k * p + 1), h ^ (2 * k) = 1 → (h + 1) ^ (2 * k) ≠ 1)
    (h2 : (p : ZMod (2 * k * p + 1)) ^ (2 * k) ≠ 1)
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z :=
  caseI hp hodd (auxPrime_of_check hp hq h1 h2) h hxy hyz hzx

end Fermat
