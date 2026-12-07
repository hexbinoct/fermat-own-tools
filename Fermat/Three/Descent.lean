import Fermat.Three.Form
import Mathlib.NumberTheory.FLT.Basic

/-!
# Exponent 3: the descent

Fermat's Last Theorem for cubes, with whole numbers only. This is Euler's proof (*Algebra*,
1770), with the gap in his key lemma closed in `Fermat/Three/Form.lean`. The result is classical;
Mathlib proves it too (`fermatLastTheoremThree`), through the numbers `a + b·ζ` with `ζ³ = 1`.
Here there are no such numbers: only the form `a² + 3b²`, which Fermat knew well.

## How it goes

Take `x³ + y³ + z³ = 0` with `x`, `y` without common factor and `z` even, `z ≠ 0`. Then `x`, `y`
are odd; write `x = u + v`, `y = u − v`. Then

  `x³ + y³ = 2u·(u² + 3v²) = (−z)³`,

with `u`, `v` without common factor and of opposite parity.

* **3 does not divide `u`.** The two factors `2u` and `u² + 3v²` have no common factor, so each is
  a cube. The key lemma gives `u = s(s − 3t)(s + 3t)`. Now `2u = 2s·(s − 3t)·(s + 3t)` is a cube
  and the three factors are pairwise without common factor, so
  `2s = A³`, `s − 3t = B³`, `s + 3t = C³`, and `B³ + C³ = A³`.
* **3 divides `u`**, `u = 3w`. Then `18w·(v² + 3w²) = (−z)³`, again two factors without common
  factor. The key lemma, applied to the pair `(v, w)`, gives `w = 3t(s − t)(s + t)`, so
  `2t·(s − t)·(s + t)` is a cube, and `2t = A³`, `s − t = B³`, `s + t = C³`, and `A³ + B³ = C³`.

In both cases `A` is even and not zero, and `A³` is a proper divisor of `z³`: a smaller solution
of the same kind (`descent`). This cannot go on for ever (`no_solution`).

The final statement is `fermatLastTheoremThree'`; for integers, `fermatLastTheoremWith_int_three`.
From Mathlib only the statement `FermatLastTheoremFor` and the reduction to three numbers without
a common factor are used. The passage from integers to natural numbers is done by hand, because
Mathlib's own lemma for it goes through the rational numbers.
-/

namespace Fermat.Three

/-- The identity behind the descent. -/
theorem add_cube_add_sub_cube (u v : ℤ) :
    (u + v) ^ 3 + (u - v) ^ 3 = 2 * u * (u ^ 2 + 3 * v ^ 2) := by
  ring

/-- **The descent step.** From a solution of `x³ + y³ + z³ = 0` with `x`, `y` without common
factor and `z` even and not zero, to another one with a smaller `|z|`. -/
theorem descent {x y z : ℤ} (hxy : IsCoprime x y) (hz : z ≠ 0) (hzev : z % 2 = 0)
    (h : x ^ 3 + y ^ 3 + z ^ 3 = 0) :
    ∃ x' y' z' : ℤ, IsCoprime x' y' ∧ z' ≠ 0 ∧ z' % 2 = 0 ∧ x' ^ 3 + y' ^ 3 + z' ^ 3 = 0 ∧
      z'.natAbs < z.natAbs := by
  -- `x`, `y` are odd
  have hx3 := cube_emod_two x
  have hy3 := cube_emod_two y
  have hz3 := cube_emod_two z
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
  have hprod : 2 * u * (u ^ 2 + 3 * v ^ 2) = (-z) ^ 3 := by linear_combination h
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hz
    have : z ^ 3 = 0 := by linear_combination h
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
    have hcop : IsCoprime (18 * w) (v ^ 2 + 3 * w ^ 2) := by
      have c2 : IsCoprime (2 : ℤ) (v ^ 2 + 3 * w ^ 2) := isCoprime_two_of_odd hNodd'
      have c3 : IsCoprime (3 : ℤ) (v ^ 2 + 3 * w ^ 2) := (h3v.pow_right).add_mul_left_right _
      have cw : IsCoprime w (v ^ 2 + 3 * w ^ 2) := by
        have := (hwv.pow_right (n := 2)).add_mul_left_right (3 * w)
        convert this using 1
        ring
      have := ((c2.mul_left c3).mul_left c3).mul_left cw
      convert this using 1
      ring
    have hprod' : 18 * w * (v ^ 2 + 3 * w ^ 2) = (-z) ^ 3 := by linear_combination hprod
    obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod'
    obtain ⟨r, hr⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hprod'
    have hrodd : r % 2 = 1 := by
      have := cube_emod_two r
      omega
    obtain ⟨s, t, hs, ht, hrst, hst⟩ := cube_form hwv.symm hr
    have hstodd : (s + t) % 2 = 1 := by rw [← form_emod_two, ← hrst]; exact hrodd
    obtain ⟨β, rfl⟩ : (3 : ℤ) ∣ α :=
      Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨6 * w, by rw [← hα]; ring⟩
    have hβ : 2 * t * (s - t) * (s + t) = β ^ 3 := by
      have : (27 : ℤ) * (2 * t * (s - t) * (s + t)) = 27 * β ^ 3 := by
        linear_combination hα - 18 * ht
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨-, -, c3, c4, c5⟩ := isCoprime_factors_im hst hstodd
    obtain ⟨A, B, C, hA, hB, hC⟩ := cubes_of_mul_eq_cube c4 c5 c3 hβ
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hw0
      rw [ht]; ring
    have hBC : IsCoprime B C := by
      have : IsCoprime (B ^ 3) (C ^ 3) := by rw [← hB, ← hC]; exact c3
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
    have hN1 : 1 < v ^ 2 + 3 * w ^ 2 := by
      have : 0 < w ^ 2 := by positivity
      nlinarith [sq_nonneg v]
    have hsize := natAbs_lt_of_cube (A := A) (z := -z) (m := 2 * t)
      (k := 27 * ((s - t) * (s + t))) (N := v ^ 2 + 3 * w ^ 2) hA.symm
      (by rw [← hprod', ht]; ring) (by omega)
      (mul_ne_zero (by norm_num) (mul_ne_zero (by omega) (by omega))) hN1
    rw [Int.natAbs_neg] at hsize
    refine ⟨B, -C, A, hBC.neg_right, ?_, ?_, by linear_combination hC - hB - hA, hsize⟩
    · rintro rfl
      have : 2 * t = 0 := by rw [hA]; ring
      omega
    · have := cube_emod_two A
      omega
  · -- 3 does not divide `u`
    have h3u : IsCoprime u 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have hcop : IsCoprime (2 * u) (u ^ 2 + 3 * v ^ 2) := by
      have c2 : IsCoprime (2 : ℤ) (u ^ 2 + 3 * v ^ 2) := isCoprime_two_of_odd hNodd
      have cu : IsCoprime u (u ^ 2 + 3 * v ^ 2) := by
        have := (h3u.mul_right (huv.pow_right (n := 2))).add_mul_left_right u
        convert this using 1
        ring
      exact c2.mul_left cu
    obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) hprod
    obtain ⟨r, hr⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop (by decide) hprod
    have hrodd : r % 2 = 1 := by
      have := cube_emod_two r
      omega
    obtain ⟨s, t, hs, ht, hrst, hst⟩ := cube_form huv hr
    have hstodd : (s + t) % 2 = 1 := by rw [← form_emod_two, ← hrst]; exact hrodd
    have h3s : ¬ (3 : ℤ) ∣ s := fun ⟨k, hk⟩ =>
      h3 ⟨k * (s ^ 2 - 9 * t ^ 2), by rw [hs, hk]; ring⟩
    have hα' : 2 * s * (s - 3 * t) * (s + 3 * t) = α ^ 3 := by rw [← hα, hs]; ring
    obtain ⟨-, -, c3, c4, c5⟩ := isCoprime_factors_re hst hstodd h3s
    obtain ⟨A, B, C, hA, hB, hC⟩ := cubes_of_mul_eq_cube c4 c5 c3 hα'
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hu0
      rw [hs]; ring
    -- `u` is even, so `v` is odd; in particular `v ≠ 0`
    have hv0 : v ≠ 0 := by
      have := cube_emod_two α
      obtain ⟨α₁, rfl⟩ : ∃ α₁, α = 2 * α₁ := ⟨α / 2, by omega⟩
      have e : (2 * α₁) ^ 3 = 2 * (4 * α₁ ^ 3) := by ring
      rw [e] at hα
      omega
    have hBC : IsCoprime B C := by
      have : IsCoprime (B ^ 3) (C ^ 3) := by rw [← hB, ← hC]; exact c3
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
    have hN1 : 1 < u ^ 2 + 3 * v ^ 2 := by
      have : 0 < v ^ 2 := by positivity
      nlinarith [sq_nonneg u]
    have hsize := natAbs_lt_of_cube (A := A) (z := -z) (m := 2 * s)
      (k := (s - 3 * t) * (s + 3 * t)) (N := u ^ 2 + 3 * v ^ 2) hA.symm
      (by rw [← hprod, hs]; ring) (by omega) (mul_ne_zero (by omega) (by omega)) hN1
    rw [Int.natAbs_neg] at hsize
    refine ⟨B, C, -A, hBC, ?_, ?_, by linear_combination hA - hB - hC, ?_⟩
    · rw [neg_ne_zero]
      rintro rfl
      have : 2 * s = 0 := by rw [hA]; ring
      omega
    · have := cube_emod_two A
      omega
    · rw [Int.natAbs_neg]
      exact hsize

/-- **There is nothing to descend from.** -/
theorem no_solution : ∀ (n : ℕ) (x y z : ℤ), z.natAbs = n → IsCoprime x y → z ≠ 0 →
    z % 2 = 0 → x ^ 3 + y ^ 3 + z ^ 3 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn hxy hz hzev h
    obtain ⟨x', y', z', hxy', hz', hzev', h', hlt⟩ := descent hxy hz hzev h
    exact ih _ (hn ▸ hlt) x' y' z' rfl hxy' hz' hzev' h'

/-- The cube case for integers: `a³ + b³ = c³` has no solution in non-zero integers. -/
theorem fermatLastTheoremWith_int_three : FermatLastTheoremWith ℤ 3 := by
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hgcd heq
  have h0 : a ^ 3 + b ^ 3 + (-c) ^ 3 = 0 := by linear_combination heq
  -- no common factor, pairwise
  have cab : IsCoprime a b := by
    refine isCoprime_of_prime_dvd (by rintro ⟨rfl, -⟩; exact ha rfl)
      fun r hr hra hrb => hr.not_dvd_one ?_
    have hrc : r ∣ c := hr.dvd_of_dvd_pow (n := 3)
      (heq ▸ dvd_add (dvd_pow hra (by norm_num)) (dvd_pow hrb (by norm_num)))
    rw [← hgcd]
    refine Finset.dvd_gcd fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have cbc : IsCoprime b c := by
    have h1 : IsCoprime b (a ^ 3 + b * b ^ 2) := (cab.symm.pow_right).add_mul_left_right _
    have e : a ^ 3 + b * b ^ 2 = c ^ 3 := by rw [← heq]; ring
    rw [e] at h1
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h1
  have cac : IsCoprime a c := by
    have h1 : IsCoprime a (b ^ 3 + a * a ^ 2) := (cab.pow_right).add_mul_left_right _
    have e : b ^ 3 + a * a ^ 2 = c ^ 3 := by rw [← heq]; ring
    rw [e] at h1
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h1
  -- exactly one of the three is even; put it last
  rcases Int.emod_two_eq_zero_or_one c with hc2 | hc2
  · exact no_solution _ a b (-c) rfl cab (neg_ne_zero.mpr hc) (by omega) h0
  rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · exact no_solution _ b (-c) a rfl cbc.neg_right ha ha2 (by linear_combination h0)
  rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
  · exact no_solution _ a (-c) b rfl cac.neg_right hb hb2 (by linear_combination h0)
  · have := cube_emod_two a
    have := cube_emod_two b
    have := cube_emod_two c
    omega

/-- **Fermat's Last Theorem for the exponent 3**, with whole numbers only (Euler's descent). -/
theorem fermatLastTheoremThree' : FermatLastTheoremFor 3 := by
  intro a b c ha hb hc h
  exact fermatLastTheoremWith_int_three a b c (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast h)

end Fermat.Three
