import Fermat.Three.Form

/-!
# Two cubes are never twice a cube: `x³ + y³ = 2z³`

The equation `x³ + y³ = 2z³` has only the obvious whole-number solutions: `x = y = z`, and
`x = −y` with `z = 0`. Said with a picture: three cubes in arithmetic progression,
`x³, z³, y³`, are either all equal or `−y³, 0, y³`. In particular three different cubes of
positive whole numbers are never in arithmetic progression.

The result is classical (Euler, *Algebra*, 1770). The proof here uses whole numbers only: the
same key lemma on the form `a² + 3b²` as the cube case of Fermat's Last Theorem
(`Fermat/Three/Form.lean`), and descent.

## The descent

Let `x`, `y` have no common factor, `x ≠ y`, `z ≠ 0`. Then `x`, `y` are odd; write `x = u + v`,
`y = u − v`. The equation becomes

  `u·(u² + 3v²) = z³`,

with `u`, `v` without common factor, of opposite parity, both not zero.

* **3 does not divide `u`.** The factors `u` and `u² + 3v²` have no common factor, so each is a
  cube. The key lemma gives `u = s(s − 3t)(s + 3t)`, three factors pairwise without common
  factor, so `s = A³`, `s − 3t = B³`, `s + 3t = C³`, and `B³ + C³ = 2A³`.
* **3 divides `u`**, `u = 3w`. Then `9w·(v² + 3w²) = z³`, and the key lemma for the pair `(v, w)`
  gives `w = 3t(s − t)(s + t)`, so `t = A³`, `s − t = B³`, `s + t = C³`, and `C³ + (−B)³ = 2A³`.

In both cases the new solution is again not one of the obvious ones, and `A³` is a proper divisor
of `z³` (`cubeTwo_descent`). So there is no solution other than the obvious ones
(`eq_of_cube_add_cube_eq_two_cube`, `cube_add_cube_eq_two_cube_iff`).
-/

namespace Fermat.Other

open Fermat.Three

/-- **The descent step.** -/
theorem cubeTwo_descent {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3)
    (hne : x ≠ y) (hz : z ≠ 0) :
    ∃ x' y' z' : ℤ, IsCoprime x' y' ∧ x' ^ 3 + y' ^ 3 = 2 * z' ^ 3 ∧ x' ≠ y' ∧ z' ≠ 0 ∧
      z'.natAbs < z.natAbs := by
  -- `x`, `y` are odd
  have hx3 := cube_emod_two x
  have hy3 := cube_emod_two y
  have hxodd : x % 2 = 1 := by
    by_contra hx
    have hx0 : x % 2 = 0 := by omega
    have hy0 : y % 2 = 0 := by omega
    have h2 : IsUnit (2 : ℤ) :=
      hxy.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx0) (Int.dvd_of_emod_eq_zero hy0)
    rw [Int.isUnit_iff] at h2
    omega
  have hyodd : y % 2 = 1 := by omega
  -- `x = u + v`, `y = u − v`
  obtain ⟨u, hu⟩ : ∃ u, x + y = 2 * u := ⟨(x + y) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, x - y = 2 * v := ⟨(x - y) / 2, by omega⟩
  obtain rfl : x = u + v := by linarith
  obtain rfl : y = u - v := by linarith
  have huv : IsCoprime u v := by
    obtain ⟨a, b, hab⟩ := hxy
    exact ⟨a + b, a - b, by linear_combination hab⟩
  have hv0 : v ≠ 0 := by omega
  have hprod : u * (u ^ 2 + 3 * v ^ 2) = z ^ 3 :=
    mul_left_cancel₀ (two_ne_zero) (by linear_combination h)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hz
    have : z ^ 3 = 0 := by linear_combination -hprod
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hNodd : (u ^ 2 + 3 * v ^ 2) % 2 = 1 := by rw [form_emod_two]; exact hxodd
  by_cases h3 : (3 : ℤ) ∣ u
  · -- 3 divides `u`
    obtain ⟨w, rfl⟩ := h3
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hu0 (by ring)
    have h3v : IsCoprime (3 : ℤ) v := huv.of_mul_left_left
    have hwv : IsCoprime w v := huv.of_mul_left_right
    have hNodd' : (v ^ 2 + 3 * w ^ 2) % 2 = 1 := by rw [form_emod_two]; omega
    have hcop : IsCoprime (9 * w) (v ^ 2 + 3 * w ^ 2) := by
      have c3 : IsCoprime (3 : ℤ) (v ^ 2 + 3 * w ^ 2) := (h3v.pow_right).add_mul_left_right _
      have cw : IsCoprime w (v ^ 2 + 3 * w ^ 2) := by
        have := (hwv.pow_right (n := 2)).add_mul_left_right (3 * w)
        convert this using 1
        ring
      have := (c3.mul_left c3).mul_left cw
      convert this using 1
      ring
    have hprod' : 9 * w * (v ^ 2 + 3 * w ^ 2) = z ^ 3 := by linear_combination hprod
    obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod'
    obtain ⟨r, hr⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hprod'
    have hrodd : r % 2 = 1 := by
      have := cube_emod_two r
      omega
    obtain ⟨s, t, hs, ht, hrst, hst⟩ := cube_form hwv.symm hrodd hr
    have hstodd : (s + t) % 2 = 1 := by rw [← form_emod_two, ← hrst]; exact hrodd
    obtain ⟨β, rfl⟩ : (3 : ℤ) ∣ α :=
      Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨3 * w, by rw [← hα]; ring⟩
    have hβ : t * (s - t) * (s + t) = β ^ 3 := by
      have : (27 : ℤ) * (t * (s - t) * (s + t)) = 27 * β ^ 3 := by
        linear_combination hα - 9 * ht
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨c1, c2, c3, -, -⟩ := isCoprime_factors_im hst hstodd
    obtain ⟨A, B, C, hA, hB, hC⟩ := cubes_of_mul_eq_cube c1 c2 c3 hβ
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hw0
      rw [ht]; ring
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hv0
      rw [hs]; ring
    have hBC : IsCoprime B C := by
      have : IsCoprime (B ^ 3) (C ^ 3) := by rw [← hB, ← hC]; exact c3
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
    have hN1 : 1 < v ^ 2 + 3 * w ^ 2 := by
      have : 0 < w ^ 2 := by positivity
      nlinarith [sq_nonneg v]
    have hsize := natAbs_lt_of_cube (A := A) (z := z) (m := t)
      (k := 27 * ((s - t) * (s + t))) (N := v ^ 2 + 3 * w ^ 2) hA.symm
      (by rw [← hprod', ht]; ring) ht0
      (mul_ne_zero (by norm_num) (mul_ne_zero (by omega) (by omega))) hN1
    refine ⟨C, -B, A, hBC.symm.neg_right, by linear_combination hB - hC + 2 * hA, ?_, ?_, hsize⟩
    · intro hCB
      rw [hCB] at hC
      have : 2 * s = 0 := by linear_combination hC + hB
      omega
    · rintro rfl
      apply ht0
      rw [hA]; ring
  · -- 3 does not divide `u`
    have h3u : IsCoprime u 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have hcop : IsCoprime u (u ^ 2 + 3 * v ^ 2) := by
      have := (h3u.mul_right (huv.pow_right (n := 2))).add_mul_left_right u
      convert this using 1
      ring
    obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod
    obtain ⟨r, hr⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hprod
    have hrodd : r % 2 = 1 := by
      have := cube_emod_two r
      omega
    obtain ⟨s, t, hs, ht, hrst, hst⟩ := cube_form huv hrodd hr
    have hstodd : (s + t) % 2 = 1 := by rw [← form_emod_two, ← hrst]; exact hrodd
    have h3s : ¬ (3 : ℤ) ∣ s := fun ⟨k, hk⟩ =>
      h3 ⟨k * (s ^ 2 - 9 * t ^ 2), by rw [hs, hk]; ring⟩
    have hα' : s * (s - 3 * t) * (s + 3 * t) = α ^ 3 := by rw [← hα, hs]; ring
    obtain ⟨c1, c2, c3, -, -⟩ := isCoprime_factors_re hst hstodd h3s
    obtain ⟨A, B, C, hA, hB, hC⟩ := cubes_of_mul_eq_cube c1 c2 c3 hα'
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hu0
      rw [hs]; ring
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hv0
      rw [ht]; ring
    have hBC : IsCoprime B C := by
      have : IsCoprime (B ^ 3) (C ^ 3) := by rw [← hB, ← hC]; exact c3
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
    have hN1 : 1 < u ^ 2 + 3 * v ^ 2 := by
      have : 0 < v ^ 2 := by positivity
      nlinarith [sq_nonneg u]
    have hsize := natAbs_lt_of_cube (A := A) (z := z) (m := s)
      (k := (s - 3 * t) * (s + 3 * t)) (N := u ^ 2 + 3 * v ^ 2) hA.symm
      (by rw [← hprod, hs]; ring) hs0 (mul_ne_zero (by omega) (by omega)) hN1
    refine ⟨B, C, A, hBC, by linear_combination 2 * hA - hB - hC, ?_, ?_, hsize⟩
    · intro hBC'
      rw [hBC'] at hB
      have : 6 * t = 0 := by linear_combination hC - hB
      omega
    · rintro rfl
      apply hs0
      rw [hA]; ring

/-- The case without common factor, by descent on `|z|`. -/
theorem cubeTwo_coprime : ∀ (n : ℕ) (x y z : ℤ), z.natAbs = n → IsCoprime x y →
    x ^ 3 + y ^ 3 = 2 * z ^ 3 → x = y ∨ z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn hxy h
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x', y', z', hxy', h', hne', hz', hlt⟩ := cubeTwo_descent hxy h hcon.1 hcon.2
    rcases ih _ (hn ▸ hlt) x' y' z' rfl hxy' h' with h1 | h1
    · exact hne' h1
    · exact hz' h1

/-- **`x³ + y³ = 2z³` has only the obvious solutions**: `x = y`, or `z = 0`. -/
theorem eq_of_cube_add_cube_eq_two_cube {x y z : ℤ} (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) :
    x = y ∨ z = 0 := by
  by_cases h0 : x = 0 ∧ y = 0
  · left
    rw [h0.1, h0.2]
  -- divide out the common factor `d` of `x` and `y`; it divides `z`
  have hg : 0 < Int.gcd x y := Int.gcd_pos_iff.mpr (by tauto)
  obtain ⟨x', y', hcop, hx, hy⟩ := Int.exists_gcd_one hg
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact_mod_cast hg.ne'
  rw [← hd] at hx hy
  have hcop' : IsCoprime x' y' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have e1 : d ^ 3 * (x' ^ 3 + y' ^ 3) = 2 * z ^ 3 := by rw [← h, hx, hy]; ring
  have hdz : d ∣ 2 * z := by
    apply (Int.pow_dvd_pow_iff (n := 3) (by norm_num)).mp
    exact ⟨4 * (x' ^ 3 + y' ^ 3), by linear_combination (-4) * e1⟩
  obtain ⟨w, hw⟩ := hdz
  have e2 : 4 * (x' ^ 3 + y' ^ 3) = w ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd0)
    have e : (2 * z) ^ 3 = (d * w) ^ 3 := by rw [hw]
    linear_combination 4 * e1 + e
  obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' := ⟨w / 2, by
    have := cube_emod_two w
    omega⟩
  have e3 : x' ^ 3 + y' ^ 3 = 2 * w' ^ 3 :=
    mul_left_cancel₀ (four_ne_zero) (by linear_combination e2)
  rcases cubeTwo_coprime _ x' y' w' rfl hcop' e3 with h1 | h1
  · left
    rw [hx, hy, h1]
  · right
    rw [h1] at hw
    have : 2 * z = 0 := by rw [hw]; ring
    omega

/-- All solutions of `x³ + y³ = 2z³`: either `x = y = z`, or `x = −y` and `z = 0`. -/
theorem cube_add_cube_eq_two_cube_iff {x y z : ℤ} :
    x ^ 3 + y ^ 3 = 2 * z ^ 3 ↔ (x = z ∧ y = z) ∨ (x = -y ∧ z = 0) := by
  have hinj := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).injective
  constructor
  · intro h
    rcases eq_of_cube_add_cube_eq_two_cube h with rfl | rfl
    · left
      have : x = z := hinj (by show x ^ 3 = z ^ 3; linarith)
      exact ⟨this, this⟩
    · right
      exact ⟨hinj (by show x ^ 3 = (-y) ^ 3; linear_combination h), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- **Three cubes of natural numbers in arithmetic progression are equal.** -/
theorem nat_cubes_arith_prog {a b c : ℕ} (h : a ^ 3 + c ^ 3 = 2 * b ^ 3) : a = b ∧ c = b := by
  have h' : (a : ℤ) ^ 3 + (c : ℤ) ^ 3 = 2 * (b : ℤ) ^ 3 := by exact_mod_cast h
  rcases cube_add_cube_eq_two_cube_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · omega

end Fermat.Other

#print axioms Fermat.Other.eq_of_cube_add_cube_eq_two_cube
#print axioms Fermat.Other.cube_add_cube_eq_two_cube_iff
#print axioms Fermat.Other.nat_cubes_arith_prog
