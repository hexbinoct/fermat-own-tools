import Fermat.Kummer.CaseII

/-!
# The descent on the real half of the numbers

`Fermat/Kummer/Descent.lean` splits `x^p + y^p` into `p` linear factors and needs unique
factorisation for the numbers with `p − 1` components. This file runs a descent that never
leaves the *real* numbers among them: those built from `θ = ζ + ζ⁻¹`, with `n = (p − 1)/2`
components.

Pair the linear factors: `(x + ζʲy)(x + ζ⁻ʲy) = (x + y)² − cⱼ·xy` with `cⱼ = 2 − ζʲ − ζ⁻ʲ`. So

    x^p + y^p = (x + y) · ∏ⱼ ((x + y)² − cⱼ·xy),      j = 1, …, n,

a product of `n + 1` factors, each a quadratic expression in `s = x + y` and `P = xy` with real
coefficients. Each `cⱼ` is the prime `μ` above `p` up to a unit, and so is each `cᵢ − cⱼ`.
For a solution of `x^p + y^p = ε·(μ^m·z)^p`:

* the factors `s² − cⱼP` are divisible by `μ` exactly once, `s` takes the rest, and after that
  the `n + 1` factors are pairwise coprime; so each is a unit times a `p`-th power:
  `s = μ^(mp−n)·e₀·σ^p`, `s² − cⱼP = μ·eⱼ·ρⱼ^p`;
* two of the factors and `s²` satisfy a linear relation, `c₂(s² − c₁P) − c₁(s² − c₂P) =
  (c₂ − c₁)s²`, which reads `ρ₁^p + η·ρ₂^p = ε'·(μ^(2m−1)·σ²)^p` with units `η, ε'`;
* `η` is a whole number modulo `p`, so by the lemma on units it is a `p`-th power, and
  `(ρ₁, κρ₂, σ²)` is a solution of the same kind.

The exponent of `μ` goes *up* (from `m` to `2m − 1`), so it cannot serve as the measure.
What goes down is the size of `z`: the new `z` is `σ²`, and `|norm σ|^p < |norm z|`. That
needs one inequality, `|norm (x + y)|^p ≤ |norm 2|^(p−1) · |norm (x^p + y^p)|`, which holds
for real numbers because `2^(p−1)(x^p + y^p) = s·(s^(p−1) + … )` with the bracket a sum of
squares times positive whole numbers, the first of them `s^(p−1)`.

`RealSetting` lists what is used; `RealSetting.no_solution` is the descent and
`RealSetting.caseII` the statement for whole numbers. What is asked of the number system:
unique factorisation for the *real* numbers only, and the lemma on units. The first holds
at 23, where it fails for the full system.

Classical, in substance: descents for Case II that work with the factors paired in the real
subfield go back to Kummer and Vandiver (recalled, not checked against a source; Washington's
book on cyclotomic fields has an argument of this shape in its chapter on Fermat's theorem).
Derived here from the question of what the two-factor template of `RECONSTRUCTION.md` becomes
when `x^p + y^p` is split as far as the real numbers allow. Not a tool Fermat had.
-/

open Finset

namespace Fermat.Kummer

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R]

/-- What the real descent needs from the number system `R`, the exponent `p = 2n + 1`, the
prime `μ` above `p`, the numbers `cⱼ` and a multiplicative size `N`. -/
structure RealSetting (p n : ℕ) (μ : R) (c : Fin n → R) (N : R → ℕ) : Prop where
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
  /-- The lemma on units. -/
  kummer : ∀ u : Rˣ, (∃ k : ℤ, (p : R) ∣ (u : R) - k) → ∃ v : Rˣ, u = v ^ p
  N_mul : ∀ a b, N (a * b) = N a * N b
  N_ne_zero : ∀ a, a ≠ 0 → N a ≠ 0
  /-- The one inequality: `x + y` is not larger than `x^p + y^p` allows. -/
  N_add : ∀ x y : R, N (x + y) ^ p ≤ N 2 ^ (p - 1) * N (x ^ p + y ^ p)
  N_two : N 2 ^ (p - 1) < N μ ^ (p * n)

namespace RealSetting

variable {p n : ℕ} {μ : R} {c : Fin n → R} {N : R → ℕ} (S : RealSetting p n μ c N)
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

/-- **One step of the real descent.** A solution yields another, with a smaller `z`. -/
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
  -- two of the factors
  obtain ⟨i₁, i₂, h12⟩ : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨σ, e₀, hσ⟩ := hpow_s
  obtain ⟨ρ₁, e₁, hρ₁⟩ := hpow_w i₁
  obtain ⟨ρ₂, e₂, hρ₂⟩ := hpow_w i₂
  obtain ⟨v, hv⟩ := S.c_sub i₁ i₂ h12
  have hvu : (v : R) = u i₁ - u i₂ :=
    mul_left_cancel₀ hμ0 (by rw [hv, ← hu i₁, ← hu i₂]; ring)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_pow hpos.ne', zero_mul] at hσ
    exact hs'μ (hσ ▸ dvd_zero μ)
  have hσμ : ¬μ ∣ σ := fun hd =>
    hs'μ (hσ ▸ Dvd.dvd.mul_right (dvd_pow hd hpos.ne') _)
  have hρ₂μ : ¬μ ∣ ρ₂ := fun hd =>
    hwμ i₂ (hρ₂ ▸ Dvd.dvd.mul_right (dvd_pow hd hpos.ne') _)
  -- the linear relation between two factors and `s²`
  have hexp : 2 * (t - 1) + 1 = (2 * m - 1) * p := by
    have h1 : 2 * (t - 1) + 1 + 2 * n + 1 = 2 * (m * p) := by omega
    have h2 : (2 * m - 1) * p + p = 2 * (m * p) := by
      have : 2 * m - 1 + 1 = 2 * m := by omega
      calc (2 * m - 1) * p + p = (2 * m - 1 + 1) * p := by ring
        _ = 2 * (m * p) := by rw [this]; ring
    omega
  have key : (u i₂ : R) * (ρ₁ ^ p * e₁) - u i₁ * (ρ₂ ^ p * e₂) =
      -(v * (e₀ : R) ^ 2 * (μ ^ (2 * m - 1) * σ ^ 2) ^ p) := by
    rw [hρ₁, hρ₂, hw, hw, hvu, hs₁', ← hσ, mul_pow (μ ^ (2 * m - 1)), ← pow_mul, ← hexp]
    ring
  obtain ⟨g, hg⟩ : ∃ g : Rˣ, g = u i₂ * e₁ := ⟨_, rfl⟩
  have hg1 : ((g⁻¹ : Rˣ) : R) * g = 1 := Units.inv_mul g
  obtain ⟨η, hη⟩ : ∃ η : Rˣ, η = -(u i₁ * e₂ * g⁻¹) := ⟨_, rfl⟩
  obtain ⟨ε₃, hε₃⟩ : ∃ ε₃ : Rˣ, ε₃ = -(v * e₀ ^ 2 * g⁻¹) := ⟨_, rfl⟩
  have hE : ρ₁ ^ p + η * ρ₂ ^ p = ε₃ * (μ ^ (2 * m - 1) * σ ^ 2) ^ p := by
    have hgR : (g : R) = u i₂ * e₁ := by rw [hg, Units.val_mul]
    rw [hη, hε₃]
    simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination ((g⁻¹ : Rˣ) : R) * key - ρ₁ ^ p * hg1 +
      ((g⁻¹ : Rˣ) : R) * ρ₁ ^ p * hgR
  -- the unit `η` is a whole number modulo `p`
  have hηint : ∃ k : ℤ, (p : R) ∣ (η : R) - k := by
    obtain ⟨a₁, q₁, hq₁⟩ := S.pow_prime_int ρ₁
    obtain ⟨a₂, q₂, hq₂⟩ := S.pow_prime_int ρ₂
    obtain ⟨q₃, hq₃⟩ : (p : R) ∣ (μ ^ (2 * m - 1) * σ ^ 2) ^ p := by
      rw [mul_pow, ← pow_mul]
      refine Dvd.dvd.mul_right (S.p_dvd_mu_pow ?_) _
      have h1 : 1 ≤ 2 * m - 1 := by omega
      have h2 : p ≤ (2 * m - 1) * p := Nat.le_mul_of_pos_left p h1
      have := S.n_lt
      omega
    have ha₂ : ¬(p : ℤ) ∣ a₂ := by
      rintro ⟨d, hd⟩
      have h1 : μ ∣ (a₂ : R) := by
        rw [hd]; push_cast; exact Dvd.dvd.mul_right S.mu_dvd_p _
      have h2 : μ ∣ ρ₂ ^ p - a₂ := S.mu_dvd_p.trans ⟨q₂, hq₂⟩
      have h3 : μ ∣ ρ₂ ^ p := by simpa using dvd_add h2 h1
      exact hρ₂μ (hμ.dvd_of_dvd_pow h3)
    obtain ⟨d, b', hb⟩ :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ha₂
    have hbR : (d : R) * p + b' * a₂ = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hb
    refine ⟨-(a₁ * b'), (η : R) * d + b' * (ε₃ * q₃ - q₁ - η * q₂), ?_⟩
    push_cast
    linear_combination (-(η : R)) * hbR + (b' : R) * hE - (b' : R) * hq₁ -
      (b' : R) * η * hq₂ + (b' : R) * ε₃ * hq₃
  obtain ⟨κ, hκ⟩ := S.kummer η hηint
  -- the new solution
  refine ⟨ρ₁, κ * ρ₂, σ ^ 2, ε₃, 2 * m - 1, by omega, ?_, ?_, ?_, ?_⟩
  · have h1 : IsCoprime (ρ₁ ^ p * e₁) (ρ₂ ^ p * e₂) := by
      rw [hρ₁, hρ₂]; exact hcop_w i₁ i₂ h12
    have h2 : IsCoprime (ρ₁ ^ p) (ρ₂ ^ p) :=
      (isCoprime_mul_unit_right_left e₁.isUnit _ _).mp
        ((isCoprime_mul_unit_right_right e₂.isUnit _ _).mp h1)
    exact (isCoprime_mul_unit_left_right κ.isUnit _ _).mpr
      ((IsCoprime.pow_iff hpos hpos).mp h2)
  · exact fun hd => hσμ (hμ.dvd_of_dvd_pow hd)
  · rw [mul_pow, ← Units.val_pow_eq_pow_val, ← hκ]
    exact hE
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

/-- **The real descent.** With the hypotheses of `RealSetting`, the equation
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

end RealSetting

end Fermat.Kummer

#print axioms Fermat.Kummer.RealSetting.no_solution
#print axioms Fermat.Kummer.RealSetting.caseII
