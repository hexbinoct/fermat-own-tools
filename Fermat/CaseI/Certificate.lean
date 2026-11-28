import Fermat.Germain

/-!
# A cheaper certificate for Germain's auxiliary prime

`auxPrime_of_check` asks for a check over every residue modulo `q = 2kp + 1`. Only the `2k`
residues `h` with `h ^ (2k) = 1` matter, and they are the powers of any one residue `g` of
exact order `2k`. So the certificate can be: such a `g`, then `2k` checks. Everything is stated
with natural numbers and remainders, so the kernel verifies it by plain arithmetic.

The mathematics is still only Fermat's little theorem plus "a polynomial of degree `n` has at
most `n` roots modulo a prime".
-/

namespace Fermat

/-- Germain's conditions from a residue `g` of exact order `2k` modulo `q = 2kp + 1`. -/
theorem auxPrime_of_root {p k : ℕ} (g : ℕ) (hp : p.Prime) (hq : (2 * k * p + 1).Prime)
    (hg1 : g ^ (2 * k) % (2 * k * p + 1) = 1)
    (hg : ∀ i < 2 * k, 0 < i → g ^ i % (2 * k * p + 1) ≠ 1)
    (h1 : ∀ i < 2 * k, (g ^ i % (2 * k * p + 1) + 1) ^ (2 * k) % (2 * k * p + 1) ≠ 1)
    (h2 : p ^ (2 * k) % (2 * k * p + 1) ≠ 1) : AuxPrime p (2 * k * p + 1) := by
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
  refine auxPrime_of_check hp hq ?_ ?_
  · intro h hh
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
  · rw [← Nat.cast_pow, Ne, cast_eq_one]
    exact h2

/-- Case I in Fermat's own formulation, from an auxiliary prime: if `x ^ p + y ^ p = z ^ p` in
coprime natural numbers then `p` divides one of `x`, `y`, `z`. -/
theorem caseI_nat {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (aux : AuxPrime p q) {x y z : ℕ}
    (h : x ^ p + y ^ p = z ^ p) (hxy : Nat.Coprime x y) : p ∣ x * y * z := by
  have hZ : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast h
  have h0 : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    rw [hodd.neg_pow, hZ]; ring
  have cxy : IsCoprime (x : ℤ) y := Nat.isCoprime_iff_coprime.mpr hxy
  have cyz : IsCoprime (y : ℤ) z := by
    have : IsCoprime (y : ℤ) ((x : ℤ) ^ p + (y : ℤ) * (y : ℤ) ^ (p - 1)) :=
      (cxy.symm.pow_right).add_mul_left_right _
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hZ] at this
    exact (IsCoprime.pow_right_iff hp.pos).mp this
  have czx : IsCoprime (z : ℤ) x := by
    have : IsCoprime (x : ℤ) ((y : ℤ) ^ p + (x : ℤ) * (x : ℤ) ^ (p - 1)) :=
      (cxy.pow_right).add_mul_left_right _
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, add_comm, hZ] at this
    exact ((IsCoprime.pow_right_iff hp.pos).mp this).symm
  have := caseI hp hodd aux h0 cxy cyz.neg_right czx.neg_left
  rw [mul_neg, dvd_neg] at this
  exact_mod_cast this

set_option maxRecDepth 100000 in
/-- Test on the exponent that was out of reach of the full-table check. -/
example : AuxPrime 751 52571 :=
  auxPrime_of_root (p := 751) (k := 35) 1920 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The hardest exponent below 100,000 (it needs `k = 113`). -/
example : AuxPrime 88807 20070383 :=
  auxPrime_of_root (p := 88807) (k := 113) 129153 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Fermat
