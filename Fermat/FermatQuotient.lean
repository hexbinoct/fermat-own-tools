import Fermat.Germain

/-!
# Path B, second consequence: Case I forces `x ^ p ≡ x (mod p²)`

From the Barlow–Abel relations alone (no auxiliary prime): the cofactor of `y + z` is a
`p`-th power `α ^ p` and is `≡ (y + z) ^ (p - 1) ≡ 1 (mod p)`, so by the little theorem
`α ≡ 1 (mod p)` and hence `α ^ p ≡ 1 (mod p²)`. Therefore `x ^ p + y + z ≡ 0 (mod p²)`,
cyclically, and adding the three congruences gives `p² ∣ x + y + z`.

So a Case I solution would have to consist of three numbers whose "Fermat quotients"
`(x ^ (p-1) - 1) / p` all vanish modulo `p` and which sum to zero modulo `p²`.
-/

namespace Fermat

/-- In Case I the cofactor of `y + z` is `≡ 1 (mod p²)`. -/
theorem sq_dvd_cof_sub_one {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0) (hyz : IsCoprime y z) (hpx : ¬ (p : ℤ) ∣ x) :
    (p : ℤ) ^ 2 ∣ cof p y z - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, α, -, hα⟩ := barlow hp hodd h hyz hpx
  have hmul : (y + z) * cof p y z = y ^ p + z ^ p := add_mul_cof hodd y z
  have e := congrArg (Int.cast : ℤ → ZMod p) hmul
  push_cast at e
  -- `y + z` is a unit mod `p`, because `p ∤ x`
  have hne : (y : ZMod p) + z ≠ 0 := by
    intro h0
    have hx : (x : ZMod p) ^ p = 0 := by
      have e' := congrArg (Int.cast : ℤ → ZMod p) h
      push_cast at e'
      rw [h0, zero_mul] at e
      linear_combination e' + e
    exact hpx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (pow_eq_zero_iff hp.ne_zero |>.mp hx))
  -- Frobenius: `(y+z) * cof = y^p + z^p = y + z` mod `p`
  have hcof : ((cof p y z : ℤ) : ZMod p) = 1 := by
    rw [ZMod.pow_card, ZMod.pow_card] at e
    exact mul_left_cancel₀ hne (by rw [e, mul_one])
  have hα1 : (α : ZMod p) = 1 := by
    have e2 := congrArg (Int.cast : ℤ → ZMod p) hα
    push_cast at e2
    rw [ZMod.pow_card] at e2
    rw [← e2, hcof]
  have hdvd : (p : ℤ) ∣ α - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hα1, sub_self]
  have := dvd_sub_pow_of_dvd_sub hdvd 1
  simpa [hα] using this

/-- **Case I forces vanishing Fermat quotients**: `p² ∣ x + y + z` and `p² ∣ x ^ p - x`
(likewise for `y`, `z`). -/
theorem caseI_sq_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z) :
    (p : ℤ) ^ 2 ∣ x + y + z ∧
      (p : ℤ) ^ 2 ∣ x ^ p - x ∧ (p : ℤ) ^ 2 ∣ y ^ p - y ∧ (p : ℤ) ^ 2 ∣ z ^ p - z := by
  have key : ∀ {x y z : ℤ}, x ^ p + y ^ p + z ^ p = 0 → IsCoprime y z → ¬ (p : ℤ) ∣ x →
      (p : ℤ) ^ 2 ∣ x ^ p + (y + z) := by
    intro x y z h hyz hpx
    have h1 := sq_dvd_cof_sub_one hp hodd h hyz hpx
    have hmul := add_mul_cof hodd y z
    have e : x ^ p + (y + z) = -((y + z) * (cof p y z - 1)) := by
      linear_combination h + hmul
    rw [e]
    exact (h1.mul_left _).neg_right
  have kx := key h hyz hpx
  have ky := key (x := y) (y := z) (z := x) (by linarith) hzx hpy
  have kz := key (x := z) (y := x) (z := y) (by linarith) hxy hpz
  have h2s : (p : ℤ) ^ 2 ∣ 2 * (x + y + z) := by
    have e : 2 * (x + y + z) = (x ^ p + (y + z)) + (y ^ p + (z + x)) + (z ^ p + (x + y)) := by
      linear_combination -h
    rw [e]
    exact (kx.add ky).add kz
  have hs : (p : ℤ) ^ 2 ∣ x + y + z := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd hodd (by decide)
    have hc : IsCoprime ((p : ℤ) ^ 2) 2 := by
      apply IsCoprime.pow_left
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
    exact hc.dvd_of_dvd_mul_left h2s
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [show x ^ p - x = (x ^ p + (y + z)) - (x + y + z) by ring]
    exact dvd_sub kx hs
  · rw [show y ^ p - y = (y ^ p + (z + x)) - (x + y + z) by ring]
    exact dvd_sub ky hs
  · rw [show z ^ p - z = (z ^ p + (x + y)) - (x + y + z) by ring]
    exact dvd_sub kz hs

end Fermat

#print axioms Fermat.caseI_sq_dvd
