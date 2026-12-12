import Fermat.Kummer.RealDescent

/-!
# The real descent without the lemma on units

`Fermat/Kummer/RealDescent.lean` uses the units once. A solution of
`x^p + y^p = ε·(μ^m·z)^p` gives, with `s = x + y` and `P = xy`, for every `j`

    s² − cⱼ·P = cⱼ · ηⱼ · ρⱼ^p,        ηⱼ a unit,

and two of these relations combine to a new solution as soon as the quotient of their two
units is a `p`-th power. There the first two are taken, and the lemma on units (a unit that is
a whole number modulo `p` is a `p`-th power) is applied to `η₁/η₂`.

At an irregular prime that lemma is false. But the descent does not need it for a given pair:
it needs **some** pair `i ≠ j` for which `ηᵢ/ηⱼ` is a `p`-th power, and it has `n = (p − 1)/2`
relations to choose from. `RealPairSetting` asks for exactly this (`pair`), and gives the
proof of it everything the descent knows at that point: the `n` relations, that `s` and `P`
are coprime, and that every quotient `ηᵢ/ηⱼ` is a whole number modulo `p`.

`RealSetting.toPair` shows that the old hypothesis implies the new one, so nothing is lost.
What the new one is good for is in `Fermat/ThirtySeven/`: at 37 the units that are whole
numbers modulo 37 are the 37th powers times the powers of one unit `E`, and an auxiliary prime
(149) in which `E` is not a 37th power residue picks the pair.

The idea of an auxiliary prime in which the exceptional units are not `p`-th power residues
is Vandiver's (recalled, not checked against a source). The form used here, a choice among
the `n` relations of the descent on the real numbers, was derived in this project (journal,
entry 45); whether it coincides with a published argument has not been checked.
-/

open Finset

namespace Fermat.Kummer

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R]

/-- What the real descent needs when the lemma on units is replaced by a choice among the `n`
relations. The fields are those of `RealSetting` except `pair`. -/
structure RealPairSetting (p n : ℕ) (μ : R) (c : Fin n → R) (N : R → ℕ) : Prop where
  prime : p.Prime
  hn : p = 2 * n + 1
  two_le : 2 ≤ n
  mu_prime : Prime μ
  assoc : Associated (μ ^ n) (p : R)
  /-- Each `cⱼ` is `μ` up to a unit. -/
  c_assoc : ∀ j, Associated μ (c j)
  /-- So is each difference `cᵢ − cⱼ`. -/
  c_sub : ∀ i j, i ≠ j → Associated μ (c i - c j)
  /-- The factorisation of `x^p + y^p` over the real numbers. -/
  factor : ∀ x y : R, x ^ p + y ^ p = (x + y) * ∏ j, ((x + y) ^ 2 - c j * (x * y))
  /-- Every element is a whole number modulo `μ`. -/
  int_mod : ∀ x : R, ∃ k : ℤ, μ ∣ x - k
  /-- `μ` divides a whole number only if `p` does. -/
  int_dvd : ∀ k : ℤ, μ ∣ (k : R) → (p : ℤ) ∣ k
  /-- Among `n` relations `s² − cⱼP = cⱼ·ηⱼ·ρⱼ^p` whose units have quotients that are whole
  numbers modulo `p`, two have units whose quotient is a `p`-th power. -/
  pair : ∀ (s P : R) (ρ : Fin n → R) (η : Fin n → Rˣ), IsCoprime s P →
    (∀ j, s ^ 2 - c j * P = c j * (η j * ρ j ^ p)) →
    (∀ i j, ∃ k : ℤ, (p : R) ∣ ((η i * (η j)⁻¹ : Rˣ) : R) - k) →
    ∃ i j, i ≠ j ∧ ∃ v : Rˣ, η i = η j * v ^ p
  N_mul : ∀ a b, N (a * b) = N a * N b
  N_ne_zero : ∀ a, a ≠ 0 → N a ≠ 0
  /-- The one inequality: `x + y` is not larger than `x^p + y^p` allows. -/
  N_add : ∀ x y : R, N (x + y) ^ p ≤ N 2 ^ (p - 1) * N (x ^ p + y ^ p)
  N_two : N 2 ^ (p - 1) < N μ ^ (p * n)

/-- The lemma on units gives the pair: the first two relations will do. -/
theorem RealSetting.toPair {p n : ℕ} {μ : R} {c : Fin n → R} {N : R → ℕ}
    (S : RealSetting p n μ c N) : RealPairSetting p n μ c N where
  prime := S.prime
  hn := S.hn
  two_le := S.two_le
  mu_prime := S.mu_prime
  assoc := S.assoc
  c_assoc := S.c_assoc
  c_sub := S.c_sub
  factor := S.factor
  int_mod := S.int_mod
  int_dvd := S.int_dvd
  pair := by
    intro s P ρ η _ _ hint
    have hn2 := S.two_le
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
    obtain ⟨v, hv⟩ := S.kummer _ (hint ⟨0, by omega⟩ ⟨1, by omega⟩)
    exact ⟨v, by rw [← hv]; simp⟩
  N_mul := S.N_mul
  N_ne_zero := S.N_ne_zero
  N_add := S.N_add
  N_two := S.N_two

namespace RealPairSetting

variable {p n : ℕ} {μ : R} {c : Fin n → R} {N : R → ℕ} (S : RealPairSetting p n μ c N)
include S

lemma n_lt : n < p := by have := S.hn; omega

lemma p_dvd_mu_pow {k : ℕ} (hk : n ≤ k) : (p : R) ∣ μ ^ k :=
  S.assoc.symm.dvd.trans (pow_dvd_pow _ hk)

lemma mu_dvd_p : μ ∣ (p : R) :=
  (dvd_pow_self μ (by have := S.two_le; omega)).trans S.assoc.dvd

/-- Every `p`-th power is a whole number modulo `p`. -/
lemma pow_prime_int (x : R) : ∃ k : ℤ, (p : R) ∣ x ^ p - k := by
  obtain ⟨k, t, ht⟩ := S.int_mod x
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq S.prime (k : R) (μ * t)
  obtain ⟨d, hd⟩ := S.p_dvd_mu_pow (k := p) S.n_lt.le
  have hx : x = k + μ * t := by linear_combination ht
  refine ⟨k ^ p, (k : R) * (μ * t) * r + d * t ^ p, ?_⟩
  rw [hx, hr, mul_pow, hd]
  push_cast
  ring

lemma N_one : N 1 = 1 := by
  have h := S.N_mul 1 1
  rw [mul_one] at h
  have h0 : 0 < N 1 := Nat.pos_of_ne_zero (S.N_ne_zero 1 one_ne_zero)
  exact Nat.eq_of_mul_eq_mul_left h0 (by rw [mul_one]; exact h.symm)

lemma N_unit (u : Rˣ) : N (u : R) = 1 := by
  have h := S.N_mul (u : R) ((u⁻¹ : Rˣ) : R)
  rw [Units.mul_inv, S.N_one] at h
  exact Nat.eq_one_of_mul_eq_one_right h.symm

lemma N_pow (a : R) (k : ℕ) : N (a ^ k) = N a ^ k := by
  induction k with
  | zero => simpa using S.N_one
  | succ k ih => rw [pow_succ, pow_succ, S.N_mul, ih]

variable [IsPrincipalIdealRing R]

/-- **One step of the real descent.** A solution yields another, with a smaller `z`. The
first part (up to "each factor is a `p`-th power up to a unit") is that of
`RealSetting.step`. -/
theorem step {m : ℕ} {x y z : R} {ε : Rˣ} (hm : 1 ≤ m) (hxy : IsCoprime x y)
    (hz : ¬μ ∣ z) (h : x ^ p + y ^ p = ε * (μ ^ m * z) ^ p) :
    ∃ (x' y' z' : R) (ε' : Rˣ) (m' : ℕ), 1 ≤ m' ∧ IsCoprime x' y' ∧ ¬μ ∣ z' ∧
      x' ^ p + y' ^ p = ε' * (μ ^ m' * z') ^ p ∧ N z' < N z := by
  classical
  have hp := S.prime
  have hpos := hp.pos
  have hn := S.hn
  have hn2 := S.two_le
  have hμ := S.mu_prime
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hz0 : z ≠ 0 := fun h0 => hz (h0 ▸ dvd_zero μ)
  have hH := S.N_add x y
  obtain ⟨s, hs⟩ : ∃ s, s = x + y := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = x * y := ⟨_, rfl⟩
  have hfac : x ^ p + y ^ p = s * ∏ j, (s ^ 2 - c j * P) := by
    rw [hs, hP]; exact S.factor x y
  choose u hu using S.c_assoc
  -- `μ` divides `s`
  have hsum : μ ∣ x ^ p + y ^ p := by
    rw [h, mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.mul_pos hm hpos).ne') _) _
  have hμs : μ ∣ s := by
    rw [hfac, hμ.dvd_mul, hμ.dvd_finsetProd_iff] at hsum
    rcases hsum with h1 | ⟨j, -, hj⟩
    · exact h1
    · have h2 : μ ∣ c j * P := (Dvd.intro _ (hu j)).mul_right P
      have h3 : μ ∣ s ^ 2 := by simpa using dvd_add hj h2
      exact hμ.dvd_of_dvd_pow h3
  -- `μ` does not divide `P`
  have hμP : ¬μ ∣ P := by
    intro hd
    rw [hP] at hd
    rcases hμ.dvd_or_dvd hd with hx | hy
    · have hy : μ ∣ y := by simpa [hs] using dvd_sub hμs hx
      exact hμ.not_isUnit (hxy.isUnit_of_dvd' hx hy)
    · have hx : μ ∣ x := by simpa [hs] using dvd_sub hμs hy
      exact hμ.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  -- `s` and `P` are coprime
  have hsP : IsCoprime s P := by
    obtain ⟨a, b, hab⟩ := id hxy
    have hsx : IsCoprime s x := ⟨b, a - b, by rw [hs]; linear_combination hab⟩
    have hsy : IsCoprime s y := ⟨a, b - a, by rw [hs]; linear_combination hab⟩
    rw [hP]
    exact hsx.mul_right hsy
  obtain ⟨s₁, hs₁⟩ := hμs
  -- the factors divided by `μ`
  obtain ⟨w, hw⟩ : ∃ w : Fin n → R, ∀ j, w j = μ * s₁ ^ 2 - u j * P := ⟨_, fun _ => rfl⟩
  have hNw : ∀ j, s ^ 2 - c j * P = μ * w j := fun j => by
    rw [hw, ← hu j, hs₁]; ring
  have hwμ : ∀ j, ¬μ ∣ w j := fun j hd => by
    have h1 : μ ∣ ↑(u j) * P := by
      have := dvd_sub (dvd_mul_right μ (s₁ ^ 2)) hd
      rwa [hw, sub_sub_cancel] at this
    exact hμP ((Units.dvd_mul_left).mp h1)
  have hprod : s * (μ ^ n * ∏ j, w j) = ε * (μ ^ m * z) ^ p := by
    rw [← h, hfac, Finset.prod_congr rfl (fun j _ => hNw j), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the power of `μ` in `s`
  obtain ⟨t, ht⟩ : ∃ t, t = m * p - n := ⟨_, rfl⟩
  have htn : n + t = m * p := by
    have : p ≤ m * p := Nat.le_mul_of_pos_left p hm
    omega
  have ht1 : 1 ≤ t := by
    have : p ≤ m * p := Nat.le_mul_of_pos_left p hm
    omega
  have hprod2 : s * ∏ j, w j = μ ^ t * (ε * z ^ p) := by
    apply mul_left_cancel₀ (pow_ne_zero n hμ0)
    calc μ ^ n * (s * ∏ j, w j) = s * (μ ^ n * ∏ j, w j) := by ring
      _ = ε * (μ ^ m * z) ^ p := hprod
      _ = μ ^ (n + t) * (ε * z ^ p) := by rw [htn, mul_pow, ← pow_mul]; ring
      _ = μ ^ n * (μ ^ t * (ε * z ^ p)) := by rw [pow_add]; ring
  have hμprod : ¬μ ∣ ∏ j, w j := by
    rw [hμ.dvd_finsetProd_iff]
    rintro ⟨j, -, hj⟩
    exact hwμ j hj
  obtain ⟨s', hs'⟩ : μ ^ t ∣ s := hμ.pow_dvd_of_dvd_mul_right t hμprod ⟨_, hprod2⟩
  have hprod3 : s' * ∏ j, w j = ε * z ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero t hμ0)
    rw [← mul_assoc, ← hs', hprod2]
  have hs'μ : ¬μ ∣ s' := by
    intro hd
    have h1 : μ ∣ (ε : R) * z ^ p := by
      rw [← hprod3]; exact Dvd.dvd.mul_right hd _
    exact hz (hμ.dvd_of_dvd_pow ((Units.dvd_mul_left).mp h1))
  have hs₁' : s₁ = μ ^ (t - 1) * s' := by
    apply mul_left_cancel₀ hμ0
    rw [← hs₁, hs', ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht1]
  -- the factors are pairwise coprime
  have hcop_w : ∀ i j, i ≠ j → IsCoprime (w i) (w j) := by
    intro i j hij
    obtain ⟨v, hv⟩ := S.c_sub i j hij
    have hvu : (v : R) = u i - u j :=
      mul_left_cancel₀ hμ0 (by rw [hv, ← hu i, ← hu j]; ring)
    have e1 : w i - w j = -(v * P) := by rw [hw, hw, hvu]; ring
    have e2 : u j * w i - u i * w j = -(v * (μ * s₁ ^ 2)) := by rw [hw, hw, hvu]; ring
    have hcop : IsCoprime (μ * s₁ ^ 2) P := by
      have h1 : IsCoprime (μ * s₁) P := hs₁ ▸ hsP
      exact (h1.of_mul_left_left).mul_left (h1.of_mul_left_right).pow_left
    obtain ⟨α, β, hαβ⟩ := hcop
    refine ⟨-(α * ↑v⁻¹ * u j) - β * ↑v⁻¹, α * ↑v⁻¹ * u i + β * ↑v⁻¹, ?_⟩
    have hv1 : (↑v⁻¹ : R) * v = 1 := Units.inv_mul v
    linear_combination hαβ + (-(α * ↑v⁻¹)) * e2 + (-(β * ↑v⁻¹)) * e1 +
      (α * (μ * s₁ ^ 2) + β * P) * hv1
  have hcop_s : ∀ j, IsCoprime s' (w j) := by
    intro j
    have hs'P : IsCoprime s' P := by
      have h1 : IsCoprime (μ ^ t * s') P := hs' ▸ hsP
      exact h1.of_mul_left_right
    have h2 : IsCoprime s' (↑(u j) * P) :=
      (isCoprime_mul_unit_left_right (u j).isUnit s' P).mpr hs'P
    have h3 : w j = -(↑(u j) * P) + s' * (μ * (μ ^ (t - 1)) ^ 2 * s') := by
      rw [hw, hs₁']; ring
    rw [h3]
    exact h2.neg_right.add_mul_left_right _
  -- so each is a `p`-th power up to a unit
  have hpow_s : ∃ d : R, Associated (d ^ p) s' := by
    refine exists_associated_pow_of_associated_pow_mul (b := ∏ j, w j) (c := z)
      (IsCoprime.prod_right fun j _ => hcop_s j) ?_
    rw [hprod3]
    exact ⟨ε, mul_comm _ _⟩
  have hpow_w : ∀ i, ∃ d : R, Associated (d ^ p) (w i) := fun i => by
    refine exists_associated_pow_of_associated_pow_mul
      (b := s' * ∏ j ∈ (univ : Finset (Fin n)).erase i, w j) (c := z)
      ((hcop_s i).symm.mul_right (IsCoprime.prod_right fun j hj =>
        hcop_w i j (Finset.ne_of_mem_erase hj).symm)) ?_
    have : w i * (s' * ∏ j ∈ (univ : Finset (Fin n)).erase i, w j) = s' * ∏ j, w j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
    rw [this, hprod3]
    exact ⟨ε, mul_comm _ _⟩
  obtain ⟨σ, e₀, hσ⟩ := hpow_s
  choose ρ e hρ using hpow_w
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_pow hpos.ne', zero_mul] at hσ
    exact hs'μ (hσ ▸ dvd_zero μ)
  have hσμ : ¬μ ∣ σ := fun hd =>
    hs'μ (hσ ▸ Dvd.dvd.mul_right (dvd_pow hd hpos.ne') _)
  have hρμ : ∀ j, ¬μ ∣ ρ j := fun j hd =>
    hwμ j (hρ j ▸ Dvd.dvd.mul_right (dvd_pow hd hpos.ne') _)
  have hexp : 2 * (t - 1) + 1 = (2 * m - 1) * p := by
    have h1 : 2 * (t - 1) + 1 + 2 * n + 1 = 2 * (m * p) := by omega
    have h2 : (2 * m - 1) * p + p = 2 * (m * p) := by
      have : 2 * m - 1 + 1 = 2 * m := by omega
      calc (2 * m - 1) * p + p = (2 * m - 1 + 1) * p := by ring
        _ = 2 * (m * p) := by rw [this]; ring
    omega
  -- the units of the relations `s² − cⱼP = cⱼ·ηⱼ·ρⱼ^p`
  obtain ⟨η, hη⟩ : ∃ η : Fin n → Rˣ, ∀ j, η j = e j * (u j)⁻¹ := ⟨_, fun _ => rfl⟩
  have huinv : ∀ j, ((u j)⁻¹ : Rˣ) * (u j : R) = 1 := fun j => Units.inv_mul (u j)
  have hrel : ∀ j, s ^ 2 - c j * P = c j * (η j * ρ j ^ p) := by
    intro j
    rw [hNw j, ← hρ j, ← hu j, hη j, Units.val_mul]
    linear_combination (-(μ * ρ j ^ p * (e j : R))) * huinv j
  -- each `ηⱼ·ρⱼ^p` is `−P` modulo `p`
  have hmodP : ∀ j, (p : R) ∣ η j * ρ j ^ p + P := by
    intro j
    obtain ⟨q, hq⟩ : (p : R) ∣ μ ^ ((2 * m - 1) * p) := by
      refine S.p_dvd_mu_pow ?_
      have h1 : 1 ≤ 2 * m - 1 := by omega
      have h2 : p ≤ (2 * m - 1) * p := Nat.le_mul_of_pos_left p h1
      have := S.n_lt
      omega
    refine ⟨q * s' ^ 2 * ((u j)⁻¹ : Rˣ), ?_⟩
    have h1 : (η j : R) * ρ j ^ p = w j * ((u j)⁻¹ : Rˣ) := by
      rw [← hρ j, hη j, Units.val_mul]; ring
    have h2 : μ * s₁ ^ 2 = μ ^ ((2 * m - 1) * p) * s' ^ 2 := by
      rw [hs₁', ← hexp, pow_succ, mul_pow, ← pow_mul]; ring
    rw [h1, hw j, h2, hq]
    linear_combination (-P) * huinv j
  -- so every quotient of two of the units is a whole number modulo `p`
  have hint : ∀ i j, ∃ k : ℤ, (p : R) ∣ ((η i * (η j)⁻¹ : Rˣ) : R) - k := by
    intro i j
    obtain ⟨a₁, q₁, hq₁⟩ := S.pow_prime_int (ρ i)
    obtain ⟨a₂, q₂, hq₂⟩ := S.pow_prime_int (ρ j)
    obtain ⟨r₁, hr₁⟩ := hmodP i
    obtain ⟨r₂, hr₂⟩ := hmodP j
    have ha₁ : ¬(p : ℤ) ∣ a₁ := by
      rintro ⟨d, hd⟩
      have h1 : μ ∣ (a₁ : R) := by
        rw [hd]; push_cast; exact Dvd.dvd.mul_right S.mu_dvd_p _
      have h2 : μ ∣ ρ i ^ p - a₁ := S.mu_dvd_p.trans ⟨q₁, hq₁⟩
      have h3 : μ ∣ ρ i ^ p := by simpa using dvd_add h2 h1
      exact hρμ i (hμ.dvd_of_dvd_pow h3)
    obtain ⟨d, b', hb⟩ :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ha₁
    have hbR : (d : R) * p + b' * a₁ = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hb
    have hjinv : ((η j)⁻¹ : Rˣ) * (η j : R) = 1 := Units.inv_mul (η j)
    refine ⟨a₂ * b', (η i : R) * ((η j)⁻¹ : Rˣ) * d +
      b' * ((η j)⁻¹ : Rˣ) * (r₁ - r₂ - η i * q₁ + η j * q₂), ?_⟩
    rw [Units.val_mul]
    push_cast
    linear_combination (-((η i : R) * ((η j)⁻¹ : Rˣ))) * hbR +
      (b' : R) * ((η j)⁻¹ : Rˣ) * (hr₁ - hr₂) - (b' : R) * ((η j)⁻¹ : Rˣ) * η i * hq₁ +
      (b' : R) * ((η j)⁻¹ : Rˣ) * η j * hq₂ + (a₂ : R) * b' * hjinv
  -- two of the relations whose units differ by a `p`-th power
  obtain ⟨i₁, i₂, h12, κ, hκ⟩ := S.pair s P ρ η hsP hrel hint
  obtain ⟨v, hv⟩ := S.c_sub i₁ i₂ h12
  have hvu : (v : R) = u i₁ - u i₂ :=
    mul_left_cancel₀ hμ0 (by rw [hv, ← hu i₁, ← hu i₂]; ring)
  have hodd : Odd p := hp.odd_of_ne_two (by have := S.two_le; omega)
  -- the linear relation between the two factors and `s²`
  obtain ⟨ε₃, hε₃⟩ : ∃ ε₃ : Rˣ, ε₃ = -(v * e₀ ^ 2 * (u i₁)⁻¹ * (u i₂)⁻¹ * (η i₂)⁻¹) := ⟨_, rfl⟩
  have hE : (κ * ρ i₁) ^ p + (-ρ i₂) ^ p = ε₃ * (μ ^ (2 * m - 1) * σ ^ 2) ^ p := by
    have h1 : (η i₁ : R) * ρ i₁ ^ p = w i₁ * ((u i₁)⁻¹ : Rˣ) := by
      rw [← hρ i₁, hη i₁, Units.val_mul]; ring
    have h2 : (η i₂ : R) * ρ i₂ ^ p = w i₂ * ((u i₂)⁻¹ : Rˣ) := by
      rw [← hρ i₂, hη i₂, Units.val_mul]; ring
    have h3 : μ * s₁ ^ 2 = (μ ^ (2 * m - 1) * σ ^ 2) ^ p * (e₀ : R) ^ 2 := by
      rw [hs₁', ← hσ, mul_pow (μ ^ (2 * m - 1)), ← pow_mul, ← hexp]; ring
    have h4 : (η i₁ : R) = η i₂ * (κ : R) ^ p := by
      rw [hκ, Units.val_mul, Units.val_pow_eq_pow_val]
    have h5 : ((η i₂)⁻¹ : Rˣ) * (η i₂ : R) = 1 := Units.inv_mul (η i₂)
    rw [hw i₁, h3] at h1
    rw [hw i₂, h3] at h2
    rw [hε₃, mul_pow, hodd.neg_pow]
    simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination ((η i₂)⁻¹ : Rˣ) * (h1 - h2) - ((η i₂)⁻¹ : Rˣ) * ρ i₁ ^ p * h4 -
      ((κ : R) ^ p * ρ i₁ ^ p - ρ i₂ ^ p) * h5 -
      ((η i₂)⁻¹ : Rˣ) * P * (huinv i₁ - huinv i₂) +
      ((η i₂)⁻¹ : Rˣ) * (μ ^ (2 * m - 1) * σ ^ 2) ^ p * (e₀ : R) ^ 2 *
        (((u i₁)⁻¹ : Rˣ) * ((u i₂)⁻¹ : Rˣ) * hvu
          + ((u i₂)⁻¹ : Rˣ) * huinv i₁ - ((u i₁)⁻¹ : Rˣ) * huinv i₂)
  -- the new solution
  refine ⟨κ * ρ i₁, -ρ i₂, σ ^ 2, ε₃, 2 * m - 1, by omega, ?_, ?_, hE, ?_⟩
  · have h1 : IsCoprime (ρ i₁ ^ p * e i₁) (ρ i₂ ^ p * e i₂) := by
      rw [hρ i₁, hρ i₂]; exact hcop_w i₁ i₂ h12
    have h2 : IsCoprime (ρ i₁ ^ p) (ρ i₂ ^ p) :=
      (isCoprime_mul_unit_right_left (e i₁).isUnit _ _).mp
        ((isCoprime_mul_unit_right_right (e i₂).isUnit _ _).mp h1)
    exact ((isCoprime_mul_unit_left_left κ.isUnit _ _).mpr
      ((IsCoprime.pow_iff hpos hpos).mp h2)).neg_right
  · exact fun hd => hσμ (hμ.dvd_of_dvd_pow hd)
  · -- the size of `z` went down
    have hA : 0 < N μ := Nat.pos_of_ne_zero (S.N_ne_zero μ hμ0)
    have hσ1 : 0 < N σ := Nat.pos_of_ne_zero (S.N_ne_zero σ hσ0)
    have hNs : N (x + y) = N μ ^ t * N σ ^ p := by
      rw [← hs, hs', ← hσ, S.N_mul, S.N_mul, S.N_pow, S.N_pow, S.N_unit, mul_one]
    have hNr : N (x ^ p + y ^ p) = (N μ ^ m * N z) ^ p := by
      rw [h, S.N_mul, S.N_unit, one_mul, S.N_pow, S.N_mul, S.N_pow]
    rw [hNs, hNr] at hH
    rw [S.N_pow]
    by_contra hnot
    rw [not_lt] at hnot
    have htmn : (m + n) * p ≤ t * p := by
      refine Nat.mul_le_mul_right p ?_
      have h1 : m + 2 * n ≤ m * p := by
        rw [hn]
        nlinarith [Nat.mul_le_mul_right n hm]
      omega
    have h1 : (N μ ^ m * N z) ^ p ≤ (N μ ^ m * N σ ^ 2) ^ p :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hnot) p
    have h3 : N μ ^ (m * p) * N μ ^ (n * p) * N σ ^ (p * p) ≤ (N μ ^ t * N σ ^ p) ^ p := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA htmn)
    have h4 : (N μ ^ m * N σ ^ 2) ^ p ≤ N μ ^ (m * p) * N σ ^ (p * p) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hσ1 (Nat.mul_le_mul_right p hp.two_le))
    have h5 : N μ ^ (m * p) * N σ ^ (p * p) * N μ ^ (n * p) ≤
        N μ ^ (m * p) * N σ ^ (p * p) * N 2 ^ (p - 1) := by
      calc N μ ^ (m * p) * N σ ^ (p * p) * N μ ^ (n * p)
          = N μ ^ (m * p) * N μ ^ (n * p) * N σ ^ (p * p) := by ring
        _ ≤ (N μ ^ t * N σ ^ p) ^ p := h3
        _ ≤ N 2 ^ (p - 1) * (N μ ^ m * N z) ^ p := hH
        _ ≤ N 2 ^ (p - 1) * (N μ ^ m * N σ ^ 2) ^ p := Nat.mul_le_mul_left _ h1
        _ ≤ N 2 ^ (p - 1) * (N μ ^ (m * p) * N σ ^ (p * p)) := Nat.mul_le_mul_left _ h4
        _ = N μ ^ (m * p) * N σ ^ (p * p) * N 2 ^ (p - 1) := by ring
    have h6 : N μ ^ (n * p) ≤ N 2 ^ (p - 1) :=
      Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos (Nat.pow_pos hA) (Nat.pow_pos hσ1))
    have h7 := S.N_two
    rw [mul_comm p n] at h7
    omega

/-- **The real descent.** With the hypotheses of `RealPairSetting`, the equation
`x^p + y^p = ε·(μ^m·z)^p` has no solution with `x, y` coprime, `μ ∤ z` and `m ≥ 1`. -/
theorem no_solution (x y z : R) (ε : Rˣ) (m : ℕ) (hm : 1 ≤ m) (hxy : IsCoprime x y)
    (hz : ¬μ ∣ z) : x ^ p + y ^ p ≠ ε * (μ ^ m * z) ^ p := by
  suffices H : ∀ k : ℕ, ∀ (x y z : R) (ε : Rˣ) (m : ℕ), N z = k → 1 ≤ m → IsCoprime x y →
      ¬μ ∣ z → x ^ p + y ^ p ≠ ε * (μ ^ m * z) ^ p from H _ x y z ε m rfl hm hxy hz
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z ε m hk hm hxy hz h
    obtain ⟨x', y', z', ε', m', hm', hxy', hz', h', hlt⟩ := S.step hm hxy hz h
    exact ih (N z') (hk ▸ hlt) x' y' z' ε' m' rfl hm' hxy' hz' h'

/-- Case II with the multiple of `p` in the third place. -/
theorem caseII_aux {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hz : (p : ℤ) ∣ z) : z = 0 := by
  by_contra hz0
  have hp := S.prime
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hz0⟩
  obtain ⟨z', hz', hpz'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set k := multiplicity (p : ℤ) z
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, one_mul] at hz'
      exact absurd (hz' ▸ hz) hpz'
    · exact h0
  obtain ⟨u, hu⟩ := S.assoc
  have hzR : (z : R) = μ ^ (n * k) * (↑(u ^ k) * (z' : R)) := by
    rw [hz']
    push_cast
    rw [← hu, pow_mul]
    ring
  refine S.no_solution (x : R) (y : R) (↑(u ^ k) * (z' : R)) (-1) (n * k)
    (Nat.mul_pos (by have := S.two_le; omega) hk) (hxy.intCast)
    (fun hd => hpz' (S.int_dvd z' ((Units.dvd_mul_left).mp hd))) ?_
  rw [← hzR]
  have hR := congrArg (Int.cast : ℤ → R) h
  push_cast at hR ⊢
  linear_combination hR

/-- **Case II for the exponent `p`**, from the hypotheses of `RealSetting`. -/
theorem caseII : CaseII p := by
  intro x y z h hxy hyz hzx hdvd
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp S.prime
  rcases hp.dvd_or_dvd hdvd with hd | hd
  · rcases hp.dvd_or_dvd hd with hd | hd
    · have := S.caseII_aux (x := y) (y := z) (z := x) (by linear_combination h) hyz hd
      simp [this]
    · have := S.caseII_aux (x := z) (y := x) (z := y) (by linear_combination h) hzx hd
      simp [this]
  · have := S.caseII_aux h hxy hd
    simp [this]

end RealPairSetting

end Fermat.Kummer

#print axioms Fermat.Kummer.RealPairSetting.no_solution
#print axioms Fermat.Kummer.RealPairSetting.caseII
