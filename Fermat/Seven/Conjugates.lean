import Fermat.Seven.Quartic

/-!
# Exponent 7 for conjugate numbers, and what the two-factor template hides

Two things, both by expanding polynomials on top of `Fermat/Seven/Quartic.lean`.

**1. The proof of exponent 7 never used that `x, y, z` are whole numbers.** It used only their
symmetric functions `s = x + y + z`, `p = xy + yz + zx`, `q = xyz`. So it proves more
(`sum_eq_zero_of_powerSum7`): if the seventh powers of the three roots of
`t³ − s t² + p t − q` (whole `s, p, q`) add up to zero, then `s = 0`, and then `p = 0` or
`q = 0`. In particular (`conj_pair`): for a pair of conjugate quadratic numbers `a ± b√d` and a
whole number `c`, `(a + b√d)⁷ + (a − b√d)⁷ + c⁷ = 0` only in the trivial cases and for the
cube roots of unity (`3a² + d b² = 0`, `c = −2a`: the numbers `c, cω, cω²`). The same holds
for three conjugate cubic numbers (`sum_eq_zero_of_roots`).

Classical: that the Fermat curve of degree 7 has no further points over quadratic and cubic
fields is known in much greater generality (recalled: Gross and Rohrlich 1978, Tzermias
1998). What is recorded here is that the whole-number proof of this project already covers
the conjugate case, with no change.

**2. Why this matters for the template of `RECONSTRUCTION.md`.** The cofactor of `x + y` in
`x⁷ + y⁷` is a value of the pair form `a² + 7b²` (at cubic expressions `Y, Z` in `x, y`), but
it is also a value of a *cubic* form at quadratic expressions (`cofactor_seven`):

    (x⁷ + y⁷)/(x + y) = A³ − 7A²B + 14AB² − 7B³,   A = (x + y)²,  B = xy.

At 5 the corresponding form is quadratic (`cofactor_five`), and that is the form on which the
descent of `Fermat/Five/` closes. At 7 the cubic form is the norm of `A − c·B` for the
three-component numbers built from `c = 2 − ζ − 1/ζ`; the "lemma" then returns a triple, not
a pair, and the next equation is Fermat's equation again for three conjugate numbers, which
is the situation of part 1. The pair form sees only a third of this: the seventh power of a
pair has coordinates that split further into cubic factors over the whole numbers
(`pair_seventh_re`, `pair_seventh_im`), and those cubic factors are the norms from the
three-component numbers. See `JOURNAL.md`, entry 33, and `Fermat/Kummer/RealDescent.lean` for
the descent this leads to.
-/

namespace Fermat.Seven

/-- The sum of the seventh powers of the three roots of `t³ − s t² + p t − q`. -/
def powerSum7 (s p q : ℤ) : ℤ :=
  s ^ 7 - 7 * p * s ^ 5 + 7 * q * s ^ 4 + 14 * p ^ 2 * s ^ 3 - 21 * q * p * s ^ 2
    - 7 * p ^ 3 * s + 7 * q ^ 2 * s + 7 * q * p ^ 2

theorem powerSum7_eq (x y z : ℤ) :
    powerSum7 (x + y + z) (x * y + y * z + z * x) (x * y * z) = x ^ 7 + y ^ 7 + z ^ 7 := by
  unfold powerSum7; ring

/-- The discriminant identity of `key_identity`, written in the symmetric functions. -/
theorem key_identity_sym (s p q : ℤ) :
    7 * (4 * (2 * s * q + s ^ 4 - 3 * s ^ 2 * p + p ^ 2)) ^ 2 =
      7 * (s ^ 2 - 2 * p) ^ 4 + 42 * (s ^ 2 - 2 * p) ^ 2 * s ^ 4 - s ^ 8
        + 64 * s * powerSum7 s p q := by
  unfold powerSum7; ring

/-- **Exponent 7 in the symmetric functions.** If the seventh powers of the roots of
`t³ − s t² + p t − q` add up to zero, the roots add up to zero. -/
theorem sum_eq_zero_of_powerSum7 {s p q : ℤ} (h : powerSum7 s p q = 0) : s = 0 := by
  have hid := key_identity_sym s p q
  rw [h, mul_zero, add_zero] at hid
  generalize 4 * (2 * s * q + s ^ 4 - 3 * s ^ 2 * p + p ^ 2) = U at hid
  generalize s ^ 2 - 2 * p = m at hid
  have h7 : (7 : ℤ) ∣ s ^ 8 := ⟨m ^ 4 + 6 * m ^ 2 * s ^ 4 - U ^ 2, by linarith⟩
  obtain ⟨t, ht⟩ := prime_seven.dvd_of_dvd_pow h7
  rw [ht] at hid
  have hq : U ^ 2 = m ^ 4 + 294 * m ^ 2 * (7 * t ^ 2) ^ 2 - 343 * (7 * t ^ 2) ^ 4 := by
    have : (7 : ℤ) * U ^ 2 =
        7 * (m ^ 4 + 294 * m ^ 2 * (7 * t ^ 2) ^ 2 - 343 * (7 * t ^ 2) ^ 4) := by
      rw [hid]
      ring
    exact mul_left_cancel₀ (by norm_num) this
  have hk := quartic U m (7 * t ^ 2) hq
  have ht0 : t = 0 := by
    have : t ^ 2 = 0 := by omega
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  rw [ht, ht0, mul_zero]

/-- And then `p = 0` or `q = 0`: with `s = 0` the sum of seventh powers is `7 p² q`. -/
theorem eq_zero_of_powerSum7 {s p q : ℤ} (h : powerSum7 s p q = 0) :
    s = 0 ∧ (p = 0 ∨ q = 0) := by
  have hs := sum_eq_zero_of_powerSum7 h
  refine ⟨hs, ?_⟩
  subst hs
  have h2 : 7 * (q * p ^ 2) = 0 := by
    rw [← h]; unfold powerSum7; ring
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num)) with hq | hp
  · exact Or.inr hq
  · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp hp)

/-- The same for three numbers of any kind whose symmetric functions are whole numbers: three
conjugate cubic numbers, or a conjugate pair and a whole number. -/
theorem sum_eq_zero_of_roots {R : Type*} [CommRing R] [CharZero R] {x y z : R} {s p q : ℤ}
    (hs : x + y + z = s) (hp : x * y + y * z + z * x = p) (hq : x * y * z = q)
    (h : x ^ 7 + y ^ 7 + z ^ 7 = 0) : s = 0 ∧ (p = 0 ∨ q = 0) := by
  apply eq_zero_of_powerSum7
  have h1 : ((powerSum7 s p q : ℤ) : R) = x ^ 7 + y ^ 7 + z ^ 7 := by
    unfold powerSum7
    push_cast
    rw [← hs, ← hp, ← hq]
    ring
  exact_mod_cast h1.trans h

/-- **Exponent 7 for a conjugate pair and a whole number.** The left side is
`(a + b√d)⁷ + (a − b√d)⁷ + c⁷`. It vanishes only if `c = −2a` and one of: `a = 0` (then
`c = 0` and the pair is `±b√d`); `a² = d b²` (one of the pair is zero); `3a² + d b² = 0`
(the three numbers are `c, cω, cω²` with `ω` a cube root of unity). -/
theorem conj_pair {a b c d : ℤ}
    (h : 2 * (a ^ 7 + 21 * a ^ 5 * b ^ 2 * d + 35 * a ^ 3 * b ^ 4 * d ^ 2
      + 7 * a * b ^ 6 * d ^ 3) + c ^ 7 = 0) :
    c = -2 * a ∧ (a = 0 ∨ a ^ 2 = d * b ^ 2 ∨ 3 * a ^ 2 + d * b ^ 2 = 0) := by
  have h0 : powerSum7 (2 * a + c) (a ^ 2 - d * b ^ 2 + 2 * a * c) ((a ^ 2 - d * b ^ 2) * c)
      = 0 := by
    rw [← h]; unfold powerSum7; ring
  obtain ⟨hs, hpq⟩ := eq_zero_of_powerSum7 h0
  have hc : c = -2 * a := by linarith
  refine ⟨hc, ?_⟩
  rcases hpq with hp | hq
  · right; right
    rw [hc] at hp
    linarith
  · rcases mul_eq_zero.mp hq with h1 | h1
    · right; left; linarith
    · left; linarith

/-! ## The forms behind the template -/

/-- Exponent 5: the cofactor of `x + y` is a *quadratic* form at `((x + y)², xy)`. -/
theorem cofactor_five (x y : ℤ) :
    x ^ 5 + y ^ 5 =
      (x + y) * (((x + y) ^ 2) ^ 2 - 5 * (x + y) ^ 2 * (x * y) + 5 * (x * y) ^ 2) := by
  ring

/-- Exponent 7: the cofactor of `x + y` is a *cubic* form at `((x + y)², xy)`. Its three
linear factors `A − c·B` live in the three-component numbers, `c³ − 7c² + 14c − 7 = 0`. -/
theorem cofactor_seven (x y : ℤ) :
    x ^ 7 + y ^ 7 =
      (x + y) * (((x + y) ^ 2) ^ 3 - 7 * ((x + y) ^ 2) ^ 2 * (x * y)
        + 14 * (x + y) ^ 2 * (x * y) ^ 2 - 7 * (x * y) ^ 3) := by
  ring

/-- The same cofactor as a value of the pair form `a² + 7b²`, at cubic expressions in
`u = (x + y)/2`, `v = (x − y)/2`. The first coordinate contains the form itself. -/
theorem cofactor_seven_pair (u v : ℤ) :
    (u + v) ^ 7 + (u - v) ^ 7 =
      2 * u * ((u * (u ^ 2 + 7 * v ^ 2)) ^ 2 + 7 * (v * (u ^ 2 - v ^ 2)) ^ 2) := by
  ring

/-- The first coordinate of the seventh power of the pair `(c, d)` for the form `a² + 7b²`
(that is, the rational part of `(c + d√−7)⁷`) is `c` times two cubic forms. Each cubic form
is a norm from the three-component numbers. -/
theorem pair_seventh_re (c d : ℤ) :
    c ^ 7 - 147 * c ^ 5 * d ^ 2 + 1715 * c ^ 3 * d ^ 4 - 2401 * c * d ^ 6 =
      c * (c ^ 3 - 7 * c ^ 2 * d - 49 * c * d ^ 2 - 49 * d ^ 3)
        * (c ^ 3 + 7 * c ^ 2 * d - 49 * c * d ^ 2 + 49 * d ^ 3) := by
  ring

/-- The second coordinate likewise. -/
theorem pair_seventh_im (c d : ℤ) :
    7 * c ^ 6 * d - 245 * c ^ 4 * d ^ 3 + 1029 * c ^ 2 * d ^ 5 - 343 * d ^ 7 =
      7 * d * (c ^ 3 - 7 * c ^ 2 * d + 7 * c * d ^ 2 + 7 * d ^ 3)
        * (c ^ 3 + 7 * c ^ 2 * d + 7 * c * d ^ 2 - 7 * d ^ 3) := by
  ring

/-- The linear relation that turns three conjugate factors into Fermat's equation again: for
any three numbers `c₁, c₂, c₃` the factors `A − cⱼ·B` satisfy one linear relation. When each
factor is a unit times a seventh power, this is `ε₁X⁷ + ε₂Y⁷ + ε₃Z⁷ = 0` for three conjugate
numbers `X, Y, Z`. -/
theorem three_factor_relation {R : Type*} [CommRing R] (A B c₁ c₂ c₃ : R) :
    (c₂ - c₃) * (A - c₁ * B) + (c₃ - c₁) * (A - c₂ * B) + (c₁ - c₂) * (A - c₃ * B) = 0 := by
  ring

end Fermat.Seven

#print axioms Fermat.Seven.conj_pair
