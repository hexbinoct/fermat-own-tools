import Fermat.Zeta5.Basic
import Mathlib.Algebra.EuclideanDomain.Basic

/-!
# Division with remainder for the numbers with four components

> **Theorem** (`Z5.div_rem`). For `α` and `β ≠ 0` there are `κ`, `ρ` with `α = κβ + ρ` and
> `Nm ρ < Nm β`.

So Euclid's algorithm runs on these numbers, exactly as on the integers. This is classical: the
statement is in substance Kummer's (1844), and proofs through the "trace form" used below go back
to the 19th century (the modern reference is Lenstra, 1975). The proof here was found again from
scratch; the particular two-candidate rounding argument is, as far as I know, just a convenient
way to make the classical bound provable by `nlinarith`.

## The proof

1. **Scale to integers.** With `n = Nm β > 0` and `β' = σ₂β · σ₃β · conj β` we have `ββ' = n`
   (`mul_adj`). Put `γ = αβ'`. If `κ` is such that `Nm (γ − nκ) < n⁴`, then `ρ = α − κβ`
   satisfies `ρβ' = γ − nκ`, so `Nm ρ · n³ < n⁴`.
2. **The inequality** (`Z5.four_Nm_le`): `4·Nm ≤ Tr²`, where `Tr` is the positive quadratic form
   `2·Tr(x) = 5·Σxᵢ² − (Σxᵢ)²`. So it is enough to find `κ` with `Tr (γ − nκ) < 2n²`.
3. **Rounding** (`exists_small`). Rounding each of the four components to the nearest multiple of
   `n` is *not* enough, and not only for this bound: at `(−n/2, n/2, n/2, −n/2)` the norm of the
   remainder is `(25/16)·n⁴ > n⁴` (and `Tr` reaches `5n²/2` at `(n/2, n/2, −n/2, −n/2)`).
   Use two candidates instead. Let `rᵢ` be the remainder of `γᵢ` of least absolute value, and
   `rᵢ'` the remainder in `(−n, 0]`. Since `Tr` does not change when the same number is added to
   all *five* components `(x₀, x₁, x₂, x₃, 0)`,
   `8·Tr(r') = 5·(Σ(2rᵢ' + n)² + n²) − (2Σrᵢ' + 5n)² ≤ 5·Σ(2rᵢ' + n)² + 5n²`,
   and `8·Tr(r) ≤ 20·Σrᵢ²`. For each component `4rᵢ² + (2rᵢ' + n)² ≤ n²` (`exists_two`). Adding up:
   `8·Tr(r) + 8·Tr(r') ≤ 25n² < 32n²`, so one of the two candidates has `Tr < 2n²`.

**The margin.** The argument gives `Tr ≤ (25/16)·n²` for the better candidate, hence
`Nm ρ ≤ (625/1024)·Nm β`. (The true worst case, recalled and not proved here, is much smaller;
the covering radius of the lattice gives `Tr ≤ n²`, that is `Nm ρ ≤ Nm β / 4`.)
Numerical checks: `experiments/path_n_zeta5_euclid.py`.

The last section packages the result as an instance of Mathlib's `EuclideanDomain`, so that the
general theory (greatest common divisors, Bézout) applies in `Fermat/Zeta5/Factor.lean`.
-/

namespace Fermat.Zeta5

namespace Z5

/-! ### Scaling to integers -/

/-- The product of the other three conjugates: `β · adj β = Nm β`. -/
def adj (x : Z5) : Z5 := sig2 x * sig3 x * conj x

theorem mul_adj (x : Z5) : x * adj x = (Nm x : Z5) := by
  rw [Nm_eq, adj]; ring

theorem Nm_adj (x : Z5) : Nm (adj x) = Nm x ^ 3 := by
  rw [adj, Nm_mul, Nm_mul, Nm_sig2, Nm_sig3, Nm_conj]; ring

/-! ### Rounding -/

/-- Two remainders of `g` modulo `n`: `r` of least absolute value and `r'` in `(−n, 0]`. Together
they satisfy `4r² + (2r' + n)² ≤ n²`. -/
theorem exists_two (g : ℤ) {n : ℤ} (hn : 0 < n) :
    ∃ k r k' r' : ℤ, g = n * k + r ∧ g = n * k' + r' ∧ 4 * r ^ 2 + (2 * r' + n) ^ 2 ≤ n ^ 2 := by
  obtain ⟨k, r, h1, h2, h3⟩ := Fermat.Five.Plain.exists_balanced g hn
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨k, r, k, r, h1, h1, by nlinarith⟩
  · exact ⟨k, r, k + 1, r - n, h1, by linarith, by nlinarith⟩

/-- **Rounding.** Every number is within `Tr < 2n²` of a multiple of `n`. -/
theorem exists_small (g : Z5) {n : ℤ} (hn : 0 < n) :
    ∃ k : Z5, Tr (g - (n : Z5) * k) < 2 * n ^ 2 := by
  obtain ⟨ka, ra, ka', ra', ha, ha', ia⟩ := exists_two g.a hn
  obtain ⟨kb, rb, kb', rb', hb, hb', ib⟩ := exists_two g.b hn
  obtain ⟨kc, rc, kc', rc', hc, hc', ic⟩ := exists_two g.c hn
  obtain ⟨kd, rd, kd', rd', hd, hd', id⟩ := exists_two g.d hn
  have e1 : g - (n : Z5) * ⟨ka, kb, kc, kd⟩ = ⟨ra, rb, rc, rd⟩ := by
    ext <;> simp only [sub_a, sub_b, sub_c, sub_d, mul_a, mul_b, mul_c, mul_d, intCast_a,
      intCast_b, intCast_c, intCast_d] <;> linarith
  have e2 : g - (n : Z5) * ⟨ka', kb', kc', kd'⟩ = ⟨ra', rb', rc', rd'⟩ := by
    ext <;> simp only [sub_a, sub_b, sub_c, sub_d, mul_a, mul_b, mul_c, mul_d, intCast_a,
      intCast_b, intCast_c, intCast_d] <;> linarith
  have t1 := two_Tr (⟨ra, rb, rc, rd⟩ : Z5)
  have t2 := two_Tr (⟨ra', rb', rc', rd'⟩ : Z5)
  simp only at t1 t2
  -- the second candidate, shifted by `n/2` in all five components
  have t3 : 8 * Tr (⟨ra', rb', rc', rd'⟩ : Z5) ≤
      5 * ((2 * ra' + n) ^ 2 + (2 * rb' + n) ^ 2 + (2 * rc' + n) ^ 2 + (2 * rd' + n) ^ 2) +
        5 * n ^ 2 := by
    nlinarith [sq_nonneg (2 * (ra' + rb' + rc' + rd') + 5 * n)]
  have t4 : 8 * Tr (⟨ra, rb, rc, rd⟩ : Z5) ≤ 20 * (ra ^ 2 + rb ^ 2 + rc ^ 2 + rd ^ 2) := by
    nlinarith [sq_nonneg (ra + rb + rc + rd)]
  have hn2 : 0 < n ^ 2 := by positivity
  by_cases h : Tr (⟨ra, rb, rc, rd⟩ : Z5) < 2 * n ^ 2
  · exact ⟨⟨ka, kb, kc, kd⟩, by rw [e1]; exact h⟩
  · exact ⟨⟨ka', kb', kc', kd'⟩, by rw [e2]; linarith⟩

/-! ### Division with remainder -/

/-- **Division with remainder.** -/
theorem div_rem (x : Z5) {y : Z5} (hy : y ≠ 0) : ∃ q r : Z5, x = q * y + r ∧ Nm r < Nm y := by
  have hn : 0 < Nm y := Nm_pos hy
  obtain ⟨k, hk⟩ := exists_small (x * adj y) hn
  refine ⟨k, x - k * y, by ring, ?_⟩
  have e1 : (x - k * y) * adj y = x * adj y - (Nm y : Z5) * k := by
    rw [← mul_adj y]; ring
  have e2 : Nm (x - k * y) * Nm y ^ 3 = Nm (x * adj y - (Nm y : Z5) * k) := by
    rw [← e1, Nm_mul, Nm_adj]
  have h4 := four_Nm_le (x * adj y - (Nm y : Z5) * k)
  have h0 := Tr_nonneg (x * adj y - (Nm y : Z5) * k)
  have h5 : Tr (x * adj y - (Nm y : Z5) * k) ^ 2 < (2 * Nm y ^ 2) ^ 2 :=
    pow_lt_pow_left₀ hk h0 two_ne_zero
  have h6 : Nm (x - k * y) * Nm y ^ 3 < Nm y * Nm y ^ 3 := by rw [e2]; nlinarith
  exact lt_of_mul_lt_mul_right h6 (by positivity)

/-! ### As an instance of Mathlib's `EuclideanDomain` -/

open Classical in
/-- The quotient of a division with remainder (chosen; `0` when dividing by `0`). -/
noncomputable def quot (x y : Z5) : Z5 :=
  if h : y = 0 then 0 else (div_rem x h).choose

/-- The remainder of a division with remainder. -/
noncomputable def rem (x y : Z5) : Z5 := x - y * quot x y

theorem Nm_rem_lt (x : Z5) {y : Z5} (hy : y ≠ 0) : Nm (rem x y) < Nm y := by
  obtain ⟨r, h1, h2⟩ := (div_rem x hy).choose_spec
  have hq : quot x y = (div_rem x hy).choose := by simp [quot, hy]
  have e : rem x y = r := by
    rw [rem, hq]
    linear_combination h1
  rw [e]
  exact h2

noncomputable instance : EuclideanDomain Z5 where
  quotient := quot
  quotient_zero x := by simp [quot]
  remainder := rem
  quotient_mul_add_remainder_eq x y := by rw [rem]; ring
  r x y := Nm x < Nm y
  r_wellFounded :=
    Subrelation.wf (r := fun x y : Z5 => (Nm x).toNat < (Nm y).toNat)
      (fun {x y} (h : Nm x < Nm y) => by
        have := Nm_nonneg x
        show (Nm x).toNat < (Nm y).toNat
        omega)
      (InvImage.wf (fun x : Z5 => (Nm x).toNat) Nat.lt_wfRel.wf)
  remainder_lt x {y} hy := Nm_rem_lt x hy
  mul_left_not_lt x {y} hy := by
    have h1 := Nm_pos hy
    have h2 := Nm_nonneg x
    rw [Nm_mul, not_lt]
    nlinarith

end Z5

end Fermat.Zeta5
