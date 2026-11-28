import Fermat.Germain

/-!
# Sophie Germain's larger plan

Call a prime `q` *restrictive* for the exponent `p` if

  `u ^ p + v ^ p + w ^ p = 0 (mod q)` forces `q ∣ u v w`.

Such a `q` divides `x y z` for **every** integer solution of `x ^ p + y ^ p + z ^ p = 0`, with
no assumption about Case I or Case II. Germain's plan was to find infinitely many restrictive
primes for one exponent: then `x y z` would be divisible by infinitely many primes, which is
impossible unless it is zero.

This file has the general statement and a certificate that the kernel can check. The lists for
individual exponents are in `Fermat/GermainPlan/Lists.lean`.
-/

namespace Fermat

/-- `q` is restrictive for the exponent `p`. -/
def Restrictive (p q : ℕ) : Prop :=
  ∀ u v w : ZMod q, u ^ p + v ^ p + w ^ p = 0 → u * v * w = 0

/-- A restrictive prime divides `x y z` for every solution. -/
theorem dvd_of_restrictive {p q : ℕ} (hq : q.Prime) (h : Restrictive p q) {x y z : ℤ}
    (e : x ^ p + y ^ p + z ^ p = 0) : (q : ℤ) ∣ x * y * z := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) e
  have := h _ _ _ h0
  rw [← Int.cast_mul, ← Int.cast_mul] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp this

theorem natAbs_dvd_of_restrictive {p q : ℕ} (hq : q.Prime) (h : Restrictive p q) {x y z : ℤ}
    (e : x ^ p + y ^ p + z ^ p = 0) : q ∣ (x * y * z).natAbs :=
  Int.natCast_dvd.mp (dvd_of_restrictive hq h e)

/-- Restrictive from a check over all residues: no two consecutive nonzero `p`-th powers. -/
theorem restrictive_of_check {p k : ℕ} (hq : (2 * k * p + 1).Prime)
    (h1 : ∀ h : ZMod (2 * k * p + 1), h ^ (2 * k) = 1 → (h + 1) ^ (2 * k) ≠ 1) :
    Restrictive p (2 * k * p + 1) := by
  have : Fact (2 * k * p + 1).Prime := ⟨hq⟩
  have flt : ∀ u : ZMod (2 * k * p + 1), u ≠ 0 → (u ^ p) ^ (2 * k) = 1 := by
    intro u hu
    have h : u ^ (2 * k * p) = 1 := by simpa using ZMod.pow_card_sub_one_eq_one hu
    rw [← pow_mul, ← h]
    congr 1
    ring
  intro u v w h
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

/-- Restrictive from a residue `g` of exact order `2k` and `2k` arithmetic checks. -/
theorem restrictive_of_root {p k : ℕ} (g : ℕ) (hq : (2 * k * p + 1).Prime)
    (hg1 : g ^ (2 * k) % (2 * k * p + 1) = 1)
    (hg : ∀ i < 2 * k, 0 < i → g ^ i % (2 * k * p + 1) ≠ 1)
    (h1 : ∀ i < 2 * k, (g ^ i % (2 * k * p + 1) + 1) ^ (2 * k) % (2 * k * p + 1) ≠ 1) :
    Restrictive p (2 * k * p + 1) := by
  have : Fact (2 * k * p + 1).Prime := ⟨hq⟩
  have hq1 : 1 < 2 * k * p + 1 := hq.one_lt
  have cast_eq_one : ∀ a : ℕ, ((a : ZMod (2 * k * p + 1)) = 1 ↔ a % (2 * k * p + 1) = 1) := by
    intro a
    have := ZMod.natCast_eq_natCast_iff' a 1 (2 * k * p + 1)
    rw [Nat.cast_one, Nat.mod_eq_of_lt hq1] at this
    exact this
  have hk : 0 < 2 * k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd hq (by simpa using Nat.not_prime_one)
    · omega
  have : NeZero (2 * k) := ⟨hk.ne'⟩
  refine restrictive_of_check hq ?_
  intro h hh
  have hζ : IsPrimitiveRoot (g : ZMod (2 * k * p + 1)) (2 * k) := by
    refine IsPrimitiveRoot.mk_of_lt _ hk ?_ ?_
    · rw [← Nat.cast_pow, cast_eq_one]; exact hg1
    · intro l hl0 hl
      rw [← Nat.cast_pow, Ne, cast_eq_one]; exact hg l hl hl0
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hh
  have e : ((g : ZMod (2 * k * p + 1)) ^ i + 1) ^ (2 * k) =
      (((g ^ i % (2 * k * p + 1) + 1) ^ (2 * k) : ℕ) : ZMod (2 * k * p + 1)) := by
    rw [Nat.cast_pow, Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
  rw [e, Ne, cast_eq_one]
  exact h1 i hi

end Fermat
