import Fermat.Zeta5.Units

/-!
# Congruences modulo powers of `λ`, and real numbers

The tools the descent for `x⁵ + y⁵ = 2z⁵` (`Fermat/Zeta5/Descent.lean`) is assembled from. Each
is an elementary consequence of `Factor.lean` and `Units.lean`. All classical (they are the
standard local lemmas of Kummer's theory, specialised to 5).

* **Fifth powers and powers of `λ`.** If `λᵐ ∣ α − β` with `m ≥ 1`, then `λᵐ⁺⁴ ∣ α⁵ − β⁵`
  (`lam_pow_add_four_dvd`). Conversely, if `λ² ∣ α − β`, `λ ∤ β` and `λᵐ⁺⁴ ∣ α⁵ − β⁵`, then
  `λᵐ ∣ α − β` (`lam_pow_dvd_of_pow_five`). If `α ≡ β (mod λ)` and `λ ∤ β`, then
  `α ≡ ζʲβ (mod λ²)` for some `j` (`exists_lam_sq_dvd`). `α⁵ ≡ α (mod λ)` (`lam_dvd_pow_five_sub`).
* **The equation modulo `λ⁵`** (`lam_dvd_sub_of_eq`): if `X⁵ + Y⁵ = 2Z⁵` and `λ ∤ Z`, then
  `X ≡ Y (mod λ)`. This is the count modulo 25 of `Fermat/Other/FiveTwo.lean`
  (`five_dvd_sub_of_not_dvd`), now for numbers with four components.
* **Units** (`unit_eq_pow_five_of_I3`): if `ε` is a unit, `λ ∤ ω`, and both `ω` and `εω` are
  congruent to integers modulo `λ³`, then `ε` is the fifth power of a real unit. Fifth powers are
  congruent to integers modulo `λ³` (`I3_pow_five`), so this is how every unit that appears in
  the descent is removed.
* **Real numbers** (those equal to their conjugate). A real number divisible by `λ` is divisible
  by `λ²`, with real quotient by `λ·conj λ` (`real_of_lam_dvd`); so divisibility by an odd power
  of `λ` gives one more (`real_lam_pow_succ`). A real number prime to `λ` that is a unit times a
  fifth power is a real unit times the fifth power of a real number
  (`exists_real_of_eq_unit_mul_pow`).
-/

namespace Fermat.Zeta5

namespace Z5

theorem lam_ne_zero : lam ≠ 0 := by decide

/-! ### Fifth powers and powers of `λ` -/

/-- If `λᵐ ∣ α − β`, `m ≥ 1`, then `λᵐ⁺⁴ ∣ α⁵ − β⁵`. -/
theorem lam_pow_add_four_dvd {x y : Z5} {m : ℕ} (hm : 1 ≤ m) (h : lam ^ m ∣ x - y) :
    lam ^ (m + 4) ∣ x ^ 5 - y ^ 5 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := sub_ζ_mul x y
  rw [pow_five_sub_pow_five, h1, h2, h3, h4, ht]
  exact ⟨t * (lam ^ m' * t + y) * (lam ^ m' * t + (1 + ζ) * y) *
    (lam ^ m' * t + (1 + ζ + ζ ^ 2) * y) * (lam ^ m' * t + (1 + ζ + ζ ^ 2 + ζ ^ 3) * y), by ring⟩

theorem not_lam_dvd_add_mul {t c y : Z5} (hc : ¬ lam ∣ c) (hy : ¬ lam ∣ y) :
    ¬ lam ∣ lam * t + c * y := fun hd =>
  (prime_lam.dvd_or_dvd ((dvd_add_right (dvd_mul_right lam t)).mp hd)).elim hc hy

/-- If `λ² ∣ α − β`, `λ ∤ β` and `λᵐ⁺⁴ ∣ α⁵ − β⁵`, then `λᵐ ∣ α − β`: the other four factors
`α − ζᵏβ` are divisible by `λ` exactly once. -/
theorem lam_pow_dvd_of_pow_five {x y : Z5} {m : ℕ} (hy : ¬ lam ∣ y) (h2 : lam ^ 2 ∣ x - y)
    (h : lam ^ (m + 4) ∣ x ^ 5 - y ^ 5) : lam ^ m ∣ x - y := by
  obtain ⟨t, ht⟩ := h2
  obtain ⟨h1, h2', h3, h4⟩ := sub_ζ_mul x y
  have e : x ^ 5 - y ^ 5 = lam ^ 4 * ((x - y) * ((lam * t + 1 * y) * (lam * t + (1 + ζ) * y) *
      (lam * t + (1 + ζ + ζ ^ 2) * y) * (lam * t + (1 + ζ + ζ ^ 2 + ζ ^ 3) * y))) := by
    rw [pow_five_sub_pow_five, h1, h2', h3, h4, ht]; ring
  rw [e, pow_add, mul_comm (lam ^ m) (lam ^ 4)] at h
  have h' := (mul_dvd_mul_iff_left (pow_ne_zero 4 lam_ne_zero)).mp h
  refine prime_lam.pow_dvd_of_dvd_mul_right m ?_ h'
  have c1 : ¬ lam ∣ (1 : Z5) := by rw [lam_dvd_iff]; decide
  have c2 : ¬ lam ∣ (1 + ζ : Z5) := by rw [lam_dvd_iff]; decide
  have c3 : ¬ lam ∣ (1 + ζ + ζ ^ 2 : Z5) := by rw [lam_dvd_iff]; decide
  have c4 : ¬ lam ∣ (1 + ζ + ζ ^ 2 + ζ ^ 3 : Z5) := by rw [lam_dvd_iff]; decide
  intro hd
  rcases prime_lam.dvd_or_dvd hd with hd | hd
  · rcases prime_lam.dvd_or_dvd hd with hd | hd
    · rcases prime_lam.dvd_or_dvd hd with hd | hd
      · exact not_lam_dvd_add_mul c1 hy hd
      · exact not_lam_dvd_add_mul c2 hy hd
    · exact not_lam_dvd_add_mul c3 hy hd
  · exact not_lam_dvd_add_mul c4 hy hd

theorem lam_dvd_add_mul {m c y : Z5} {k : ℤ} (hc : ev c = k) (h : (5 : ℤ) ∣ ev m + k * ev y) :
    lam ∣ m + c * y := by
  rw [lam_dvd_iff, ev_add]
  have := five_dvd_ev_mul_sub c y
  rw [hc] at this
  have e : ev m + ev (c * y) = (ev m + k * ev y) + (ev (c * y) - k * ev y) := by ring
  rw [e]
  exact dvd_add h this

/-- If `α ≡ β (mod λ)` and `λ ∤ β`, then `α ≡ ζʲβ (mod λ²)` for some `j < 5`. -/
theorem exists_lam_sq_dvd {x y : Z5} (hy : ¬ lam ∣ y) (h : lam ∣ x - y) :
    ∃ j : ℕ, j < 5 ∧ lam ^ 2 ∣ x - ζ ^ j * y := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := sub_ζ_mul x y
  rw [lam_dvd_iff] at hy
  have hcase : (5 : ℤ) ∣ ev m + 0 * ev y ∨ (5 : ℤ) ∣ ev m + 1 * ev y ∨ (5 : ℤ) ∣ ev m + 2 * ev y ∨
      (5 : ℤ) ∣ ev m + 3 * ev y ∨ (5 : ℤ) ∣ ev m + 4 * ev y := by
    have a0 := Int.emod_add_mul_ediv (ev m) 5
    have a1 := Int.emod_nonneg (ev m) (by norm_num : (5 : ℤ) ≠ 0)
    have a2 := Int.emod_lt_of_pos (ev m) (by norm_num : (0 : ℤ) < 5)
    have b0 := Int.emod_add_mul_ediv (ev y) 5
    have b1 := Int.emod_nonneg (ev y) (by norm_num : (5 : ℤ) ≠ 0)
    have b2 := Int.emod_lt_of_pos (ev y) (by norm_num : (0 : ℤ) < 5)
    generalize ev m % 5 = r at a0 a1 a2
    generalize ev y % 5 = s at b0 b1 b2
    interval_cases r <;> interval_cases s <;> omega
  have step : ∀ c : Z5, lam ∣ m + c * y → lam ^ 2 ∣ (x - y) + lam * (c * y) := by
    rintro c ⟨t, ht⟩
    exact ⟨t, by rw [hm]; linear_combination lam * ht⟩
  rcases hcase with c | c | c | c | c
  · refine ⟨0, by norm_num, ?_⟩
    have := step 0 (lam_dvd_add_mul (by decide) c)
    simpa using this
  · refine ⟨1, by norm_num, ?_⟩
    have := step 1 (lam_dvd_add_mul (by decide) c)
    rw [pow_one, h1]
    simpa using this
  · refine ⟨2, by norm_num, ?_⟩
    rw [h2]
    exact step _ (lam_dvd_add_mul (by decide) c)
  · refine ⟨3, by norm_num, ?_⟩
    rw [h3]
    exact step _ (lam_dvd_add_mul (by decide) c)
  · refine ⟨4, by norm_num, ?_⟩
    rw [h4]
    exact step _ (lam_dvd_add_mul (by decide) c)

theorem int_pow_five_modEq (n : ℤ) : n ^ 5 ≡ n [ZMOD 5] := by
  have h : n ≡ n % 5 [ZMOD 5] := (Int.mod_modEq n 5).symm
  have h1 := Int.emod_nonneg n (by norm_num : (5 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 5)
  have h5 : (n % 5) ^ 5 ≡ n % 5 [ZMOD 5] := by
    generalize n % 5 = r at h1 h2
    interval_cases r <;> decide
  exact (h.pow 5).trans (h5.trans h.symm)

/-- `α⁵ ≡ α (mod λ)`. -/
theorem lam_dvd_pow_five_sub (x : Z5) : lam ∣ x ^ 5 - x := by
  have h1 : lam ∣ x ^ 5 - ((ev x : ℤ) : Z5) ^ 5 :=
    dvd_trans (dvd_pow_self lam (by norm_num)) (lam_pow_five_dvd_pow_sub_ev x)
  have h2 : lam ∣ ((ev x ^ 5 - ev x : ℤ) : Z5) :=
    lam_dvd_intCast.mpr (Int.ModEq.dvd (int_pow_five_modEq (ev x)).symm)
  have e : x ^ 5 - x = (x ^ 5 - ((ev x : ℤ) : Z5) ^ 5) + ((ev x ^ 5 - ev x : ℤ) : Z5) -
      (x - (ev x : Z5)) := by push_cast; ring
  rw [e]
  exact dvd_sub (dvd_add h1 h2) (lam_dvd_sub_ev x)

/-! ### The equation modulo `λ⁵` -/

/-- An integer divisible by `λ⁵` is divisible by 25. -/
theorem int_dvd_of_lam_pow_five {n : ℤ} (h : lam ^ 5 ∣ (n : Z5)) : (25 : ℤ) ∣ n := by
  obtain ⟨k, rfl⟩ : (5 : ℤ) ∣ n := lam_dvd_intCast.mp (dvd_trans (dvd_pow_self lam (by norm_num)) h)
  have e : ((5 * k : ℤ) : Z5) = lam ^ 4 * (⟨-1, -1, 0, 1⟩ * (k : Z5)) := by
    push_cast; rw [five_eq]; ring
  rw [e, show lam ^ 5 = lam ^ 4 * lam by ring] at h
  have h' := (mul_dvd_mul_iff_left (pow_ne_zero 4 lam_ne_zero)).mp h
  have hw : ¬ lam ∣ (⟨-1, -1, 0, 1⟩ : Z5) := by rw [lam_dvd_iff]; decide
  obtain ⟨j, rfl⟩ := lam_dvd_intCast.mp ((prime_lam.dvd_or_dvd h').resolve_left hw)
  exact ⟨j, by ring⟩

/-- Fifth powers modulo 25 depend only on the residue modulo 5. -/
theorem int_pow_five_mod25 (r t : ℤ) : (25 : ℤ) ∣ (r + 5 * t) ^ 5 - r ^ 5 :=
  ⟨t * (t * ((r + 5 * t) ^ 3 + 2 * (r + 5 * t) ^ 2 * r + 3 * (r + 5 * t) * r ^ 2 + 4 * r ^ 3) +
    r ^ 4), by ring⟩

/-- The count modulo 25: if `a⁵ + b⁵ ≡ 2c⁵ (mod 25)` and `5 ∤ c`, then `a ≡ b (mod 5)`. -/
theorem int_mod25 {a b c : ℤ} (h : (25 : ℤ) ∣ a ^ 5 + b ^ 5 - 2 * c ^ 5) (hc : ¬ (5 : ℤ) ∣ c) :
    (5 : ℤ) ∣ a - b := by
  have red : ∀ n : ℤ, ∃ r t : ℤ, n = r + 5 * t ∧ 0 ≤ r ∧ r < 5 := fun n =>
    ⟨n % 5, n / 5, (Int.emod_add_mul_ediv n 5).symm, Int.emod_nonneg n (by norm_num),
      Int.emod_lt_of_pos n (by norm_num)⟩
  obtain ⟨ra, ta, rfl, a1, a2⟩ := red a
  obtain ⟨rb, tb, rfl, b1, b2⟩ := red b
  obtain ⟨rc, tc, rfl, c1, c2⟩ := red c
  have h' : (25 : ℤ) ∣ ra ^ 5 + rb ^ 5 - 2 * rc ^ 5 := by
    have e : ra ^ 5 + rb ^ 5 - 2 * rc ^ 5 = ((ra + 5 * ta) ^ 5 + (rb + 5 * tb) ^ 5 -
        2 * (rc + 5 * tc) ^ 5) - ((ra + 5 * ta) ^ 5 - ra ^ 5) - ((rb + 5 * tb) ^ 5 - rb ^ 5) +
        2 * ((rc + 5 * tc) ^ 5 - rc ^ 5) := by ring
    rw [e]
    exact dvd_add (dvd_sub (dvd_sub h (int_pow_five_mod25 ra ta)) (int_pow_five_mod25 rb tb))
      (Dvd.dvd.mul_left (int_pow_five_mod25 rc tc) 2)
  clear h
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> omega

/-- **The equation modulo `λ⁵`.** If `X⁵ + Y⁵ = 2Z⁵` and `λ ∤ Z`, then `X ≡ Y (mod λ)`. -/
theorem lam_dvd_sub_of_eq {X Y Z : Z5} (h : X ^ 5 + Y ^ 5 = 2 * Z ^ 5) (hZ : ¬ lam ∣ Z) :
    lam ∣ X - Y := by
  have h1 := lam_pow_five_dvd_pow_sub_ev X
  have h2 := lam_pow_five_dvd_pow_sub_ev Y
  have h3 := lam_pow_five_dvd_pow_sub_ev Z
  have h4 : lam ^ 5 ∣ ((ev X ^ 5 + ev Y ^ 5 - 2 * ev Z ^ 5 : ℤ) : Z5) := by
    have e : ((ev X ^ 5 + ev Y ^ 5 - 2 * ev Z ^ 5 : ℤ) : Z5) =
        2 * (Z ^ 5 - ((ev Z : ℤ) : Z5) ^ 5) - (X ^ 5 - ((ev X : ℤ) : Z5) ^ 5) -
          (Y ^ 5 - ((ev Y : ℤ) : Z5) ^ 5) := by
      push_cast; linear_combination h
    rw [e]
    exact dvd_sub (dvd_sub (Dvd.dvd.mul_left h3 2) h1) h2
  have h5 := int_mod25 (int_dvd_of_lam_pow_five h4) (fun hd => hZ (lam_dvd_iff.mpr hd))
  rw [lam_dvd_iff, ev_sub]
  exact h5

/-! ### Units: congruent to an integer modulo `λ³` -/

/-- `ω` is congruent to an integer modulo `λ³`. -/
def I3 (w : Z5) : Prop := ∃ c : ℤ, lam ^ 3 ∣ w - (c : Z5)

theorem I3.mul {w w' : Z5} (h : I3 w) (h' : I3 w') : I3 (w * w') := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c * c', ?_⟩
  have e : w * w' - ((c * c' : ℤ) : Z5) = (w - (c : Z5)) * w' + (c : Z5) * (w' - (c' : Z5)) := by
    push_cast; ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hc _) (Dvd.dvd.mul_left hc' _)

theorem I3_intCast (n : ℤ) : I3 (n : Z5) := ⟨n, by rw [sub_self]; exact dvd_zero _⟩

theorem I3_two : I3 2 := I3_intCast 2

theorem I3_pow_five (x : Z5) : I3 (x ^ 5) :=
  ⟨ev x ^ 5, by
    rw [Int.cast_pow]
    exact dvd_trans (pow_dvd_pow lam (by norm_num)) (lam_pow_five_dvd_pow_sub_ev x)⟩

theorem I3.congr {w w' : Z5} (h : I3 w) (hd : lam ^ 3 ∣ w - w') : I3 w' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by have := dvd_sub hc hd; rwa [sub_sub_sub_cancel_left] at this⟩

/-- An integer prime to 5 has an inverse modulo 5. (Elementary; stated so as not to go through
the general theory of principal ideal rings.) -/
theorem int_exists_inv_mod_five {c : ℤ} (h : ¬ (5 : ℤ) ∣ c) : ∃ s t : ℤ, s * 5 + t * c = 1 := by
  have h0 := Int.emod_add_mul_ediv c 5
  have h1 := Int.emod_nonneg c (by norm_num : (5 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 5)
  have h3 : c % 5 ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
  generalize c % 5 = r at h0 h1 h2 h3
  interval_cases r
  · exact absurd rfl h3
  · exact ⟨-(c / 5), 1, by omega⟩
  · exact ⟨-(3 * (c / 5)) - 1, 3, by omega⟩
  · exact ⟨-(2 * (c / 5)) - 1, 2, by omega⟩
  · exact ⟨-(4 * (c / 5)) - 3, 4, by omega⟩

/-- **Removing a unit.** If `ε` is a unit, `λ ∤ ω`, and both `ω` and `εω` are congruent to
integers modulo `λ³`, then `ε` is the fifth power of a real unit. -/
theorem unit_eq_pow_five_of_I3 {u w : Z5} (hu : IsUnit u) (hw : ¬ lam ∣ w) (h1 : I3 w)
    (h2 : I3 (u * w)) : ∃ δ : Z5, IsUnit δ ∧ conj δ = δ ∧ u = δ ^ 5 := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨c', hc'⟩ := h2
  have h5c : ¬ (5 : ℤ) ∣ c := fun hd => hw (by
    have h3 : lam ∣ w - (c : Z5) := dvd_trans (dvd_pow_self lam (by norm_num)) hc
    have := dvd_add h3 (lam_dvd_intCast.mpr hd)
    rwa [sub_add_cancel] at this)
  obtain ⟨s, t, hst⟩ := int_exists_inv_mod_five h5c
  apply unit_eq_pow_five hu (c := t * c')
  have hst' : (s : Z5) * 5 + (t : Z5) * (c : Z5) = 1 := by
    have := congrArg (Int.cast : ℤ → Z5) hst
    push_cast at this
    exact this
  have e : u - ((t * c' : ℤ) : Z5) = u * (s : Z5) * 5 - u * (t : Z5) * (w - (c : Z5)) +
      (t : Z5) * (u * w - (c' : Z5)) := by
    push_cast
    linear_combination (-u) * hst'
  rw [e]
  exact dvd_add (dvd_sub (Dvd.dvd.mul_left lam_pow_three_dvd_five _) (Dvd.dvd.mul_left hc _))
    (Dvd.dvd.mul_left hc' _)

/-! ### Real numbers -/

theorem lam_pow_dvd_conj {x : Z5} {m : ℕ} (h : lam ^ m ∣ x) : lam ^ m ∣ conj x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨(-ζ ^ 4) ^ m * conj y, by rw [map_mul, map_pow, conj_lam]; ring⟩

/-- **A real number divisible by `λ` is `λ·conj λ = −ζ⁴λ²` times a real number.** -/
theorem real_of_lam_dvd {v : Z5} (hv : conj v = v) (h : lam ∣ v) :
    ∃ v' : Z5, conj v' = v' ∧ v = lam ^ 2 * (-ζ ^ 4 * v') := by
  rw [eq_ofPair_of_conj hv] at h ⊢
  generalize v.a = p at h ⊢
  generalize -v.c = q at h ⊢
  rw [lam_dvd_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp : p = 2 * q + 5 * k := by
    simp only [ev, ofPair] at hk
    linarith
  refine ⟨ofPair (q + 2 * k) (q + k), conj_ofPair _ _, ?_⟩
  have e : lam ^ 2 * -ζ ^ 4 = ⟨3, 0, 1, 1⟩ := by decide
  rw [← mul_assoc, e, hp]
  ext <;> simp only [ofPair, mul_a, mul_b, mul_c, mul_d] <;> ring

/-- A real number divisible by an odd power of `λ` is divisible by the next power. -/
theorem real_lam_pow_succ : ∀ (i : ℕ) {v : Z5}, conj v = v → lam ^ (2 * i + 1) ∣ v →
    lam ^ (2 * i + 2) ∣ v := by
  intro i
  induction i with
  | zero =>
    intro v hv h
    obtain ⟨v', -, e⟩ := real_of_lam_dvd hv (by simpa using h)
    exact ⟨-ζ ^ 4 * v', by rw [e]⟩
  | succ i ih =>
    intro v hv h
    obtain ⟨v', hv', e⟩ := real_of_lam_dvd hv (dvd_trans (dvd_pow_self lam (by omega)) h)
    rw [e, show 2 * (i + 1) + 1 = 2 + (2 * i + 1) by ring, pow_add] at h
    have h1 := (mul_dvd_mul_iff_left (pow_ne_zero 2 lam_ne_zero)).mp h
    have h2 : lam ^ (2 * i + 1) ∣ v' := by
      have := Dvd.dvd.mul_right h1 (-ζ)
      have e2 : -ζ ^ 4 * v' * -ζ = v' := by linear_combination v' * ζ_pow_five
      rwa [e2] at this
    obtain ⟨t, ht⟩ := ih hv' h2
    exact ⟨-ζ ^ 4 * t, by rw [e, ht]; ring⟩

/-- If `aⁿ ∣ bⁿ` then `a ∣ b`. -/
theorem dvd_of_pow_dvd_pow {a b : Z5} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∣ b ^ n) : a ∣ b := by
  by_cases ha : a = 0
  · rw [ha, zero_pow hn] at h
    rw [ha, pow_eq_zero_iff hn |>.mp (zero_dvd_iff.mp h)]
  obtain ⟨g, s, t, ⟨a', ha'⟩, ⟨b', hb'⟩, hg⟩ := bezout a b
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact ha (by rw [ha', zero_mul])
  have hcop : IsCoprime a' b' := ⟨s, t, by
    apply mul_left_cancel₀ hg0
    rw [ha', hb'] at hg
    linear_combination -hg⟩
  rw [ha', hb', mul_pow, mul_pow] at h
  have h' := (mul_dvd_mul_iff_left (pow_ne_zero n hg0)).mp h
  have hu : IsUnit a' :=
    (isUnit_pow_iff hn).mp ((hcop.pow (m := n) (n := n)).isUnit_of_dvd' (dvd_refl _) h')
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  exact dvd_trans ⟨w, by rw [ha', mul_assoc, hw, mul_one]⟩ ⟨b', hb'⟩

/-- **A real number, prime to `λ`, that is a unit times a fifth power is a real unit times the
fifth power of a real number.** -/
theorem exists_real_of_eq_unit_mul_pow {ρ ε β : Z5} (hρ : conj ρ = ρ) (hl : ¬ lam ∣ ρ)
    (hε : IsUnit ε) (h : ρ = ε * β ^ 5) :
    ∃ ε' β' : Z5, IsUnit ε' ∧ conj ε' = ε' ∧ conj β' = β' ∧ ρ = ε' * β' ^ 5 := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hl (by rw [h]; simp)
  have hc : conj ε * conj β ^ 5 = ε * β ^ 5 := by rw [← map_pow, ← map_mul, ← h, hρ]
  have hd : β ^ 5 ∣ conj β ^ 5 := by
    have : β ^ 5 ∣ conj β ^ 5 * conj ε := ⟨ε, by linear_combination hc⟩
    exact (IsUnit.dvd_mul_right (hε.map conj)).mp this
  obtain ⟨ω, hω⟩ := dvd_of_pow_dvd_pow (by norm_num) hd
  have hω1 : ω * conj ω = 1 := by
    apply mul_left_cancel₀ hβ0
    have := congrArg conj hω
    rw [conj_conj, map_mul] at this
    rw [mul_one]
    nth_rewrite 2 [this]
    rw [hω]; ring
  obtain ⟨k, -, hk⟩ := eq_of_mul_conj_eq_one hω1
  have hz1 : (ζ ^ 4) ^ (3 * k) * ζ ^ k = ζ ^ (3 * k) := by
    rw [← pow_mul, ← pow_add, show 4 * (3 * k) + k = 5 * (2 * k) + 3 * k by ring, pow_add,
      pow_mul, ζ_pow_five, one_pow, one_mul]
  have hz2 : (ζ ^ (3 * k)) ^ 5 = 1 := by
    rw [← pow_mul, show 3 * k * 5 = 5 * (3 * k) by ring, pow_mul, ζ_pow_five, one_pow]
  rcases hk with hk | hk
  · have hr : conj (ζ ^ (3 * k) * β) = ζ ^ (3 * k) * β := by
      rw [map_mul, map_pow, conj_ζ, hω, hk]
      linear_combination β * hz1
    have hpow : (ζ ^ (3 * k) * β) ^ 5 = β ^ 5 := by rw [mul_pow, hz2, one_mul]
    refine ⟨ε, ζ ^ (3 * k) * β, hε, ?_, hr, by rw [hpow]; exact h⟩
    have hβ5 : β ^ 5 ≠ 0 := pow_ne_zero 5 hβ0
    apply mul_right_cancel₀ hβ5
    have e5 : conj β ^ 5 = β ^ 5 := by
      rw [hω, hk, mul_pow, ← pow_mul, mul_comm k 5, pow_mul, ζ_pow_five, one_pow, mul_one]
    rw [e5] at hc
    exact hc
  · exfalso
    have hr : ζ ^ (3 * k) * β = -ζ ^ 0 * conj (ζ ^ (3 * k) * β) := by
      rw [map_mul, map_pow, conj_ζ, hω, hk]
      linear_combination (-β) * hz1
    have h1 := lam_dvd_of_eq_neg hr
    have h2 : lam ∣ β :=
      (prime_lam.dvd_or_dvd h1).resolve_left (not_lam_dvd_of_isUnit (isUnit_ζ.pow _))
    exact hl (by rw [h]; exact Dvd.dvd.mul_left (dvd_pow h2 (by norm_num)) _)

end Z5

end Fermat.Zeta5
