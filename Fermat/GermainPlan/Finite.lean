import Fermat.GermainPlan.Basic

/-!
# Each exponent has only finitely many restrictive primes

Sophie Germain's larger plan needs infinitely many restrictive primes for one exponent
(`Fermat/GermainPlan/Basic.lean`). This file proves that there are never infinitely many: for an
odd exponent `p`, every restrictive prime is at most `schurBound p`, which is less than `3 · p!`.
So the plan cannot finish for any odd exponent, in particular for any odd prime.

The argument is Schur's (1916) and is counting only: no character sums, no estimates.

1. **Pigeonhole.** Colour the pairs `x < y` of a finite set `A` of numbers with `n` colours. If
   no three `x < y < z` have all three pairs of one colour, then `A` has at most `schurBound n`
   elements, where `schurBound 0 = 1` and `schurBound (n + 1) = (n + 1) · schurBound n + 1`.
   (Take the least element `x₀`; one colour joins it to more than `schurBound n` others; among
   those that colour cannot occur again, so one colour fewer is in use.)
2. **Schur's theorem.** Colour the numbers `1, …, N` with `n` colours, `N ≥ schurBound n`. Then
   some `a`, `b`, `a + b` have one colour. (Colour the pair `x < y` of `{0, …, N}` by the colour
   of `y - x`.)
3. **Modulo a prime.** The nonzero residues modulo a prime `q` are the powers of one residue
   `g`. Colour `a = g ^ k` by `k mod n`. If `q > schurBound n`, step 2 gives
   `g ^ r · s ^ n + g ^ r · t ^ n = g ^ r · w ^ n`, so `s ^ n + t ^ n = w ^ n` in nonzero
   residues.
4. For odd `p`, replace `w` by `-w`: `q` is not restrictive.

The result is classical (Dickson 1909 by counting solutions, Schur 1916 by this argument). The
bound grows like `p!` and is far from the truth except for small exponents: see
`experiments/path_k_schur.py`. For exponent 3 it is `16`, small enough to try every prime
below it, which gives the complete list `2, 7, 13` (`restrictive_three_iff`). The prime `2` is
restrictive for every exponent, for a trivial reason (`restrictive_two`). A bound of order
`p ^ 4`, by a different count, is in `Fermat/GermainPlan/Lines.lean`, and the complete lists
for the exponents 5 to 23 are in `Fermat/GermainPlan/Complete.lean`.

Step 4 uses that `p` is odd. For exponent `0` the statement is false (every prime except `3`
is restrictive, vacuously: `restrictive_zero`). For even exponents from `2` on it is true
(recalled) but is not proved here: this argument gives `u ^ p + v ^ p = w ^ p`, and moving
`w ^ p` across needs `-1` to be a `p`-th power.
-/

namespace Fermat

/-! ## The bound -/

/-- Schur's bound: `1, 2, 5, 16, 65, 326, …`. For `n ≥ 1` it is the integer part of `e · n!`
(recalled, not proved here; `schurBound_lt` proves `schurBound n < 3 · n!`). -/
def schurBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * schurBound n + 1

@[simp] theorem schurBound_zero : schurBound 0 = 1 := rfl

theorem schurBound_succ (n : ℕ) : schurBound (n + 1) = (n + 1) * schurBound n + 1 := rfl

theorem schurBound_pos (n : ℕ) : 0 < schurBound n := by
  cases n with
  | zero => simp
  | succ n => rw [schurBound_succ]; omega

/-- The step that carries the induction for the closed bound. -/
theorem schurBound_add_one_le {n : ℕ} (hn : 1 ≤ n) : schurBound n + 1 ≤ 3 * n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [schurBound_succ, Nat.factorial_succ]
    nlinarith

/-- A closed bound: `schurBound n < 3 · n!`. -/
theorem schurBound_lt (n : ℕ) : schurBound n < 3 * n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact schurBound_add_one_le hn

/-! ## The pigeonhole step -/

/-- Colour the pairs `x < y` of a finite set `A` of numbers with the colours in `C`, at most
`n` of them. If no triple `x < y < z` has its three pairs of one colour, then `A` has at most
`schurBound n` elements. (In later language: the Ramsey number for triangles in `n` colours
is at most `schurBound n + 1`.) -/
theorem card_le_schurBound_of_no_triangle {α : Type*} (c : ℕ → ℕ → α) :
    ∀ (n : ℕ) (C : Finset α) (A : Finset ℕ), C.card ≤ n →
      (∀ x ∈ A, ∀ y ∈ A, x < y → c x y ∈ C) →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → ¬(c x y = c y z ∧ c y z = c x z)) →
      A.card ≤ schurBound n := by
  classical
  intro n
  induction n with
  | zero =>
    intro C A hC hcol _
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    subst hC0
    rw [schurBound_zero, Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hcol x hx y hy h) (Finset.notMem_empty _)
    · exact absurd (hcol y hy x hx h) (Finset.notMem_empty _)
  | succ n ih =>
    intro C A hC hcol htri
    by_contra hlt
    rw [not_le, schurBound_succ] at hlt
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    -- the least element, and the rest
    obtain ⟨x₀, hx₀A, hmin⟩ : ∃ x₀ ∈ A, ∀ y ∈ A, x₀ ≤ y :=
      ⟨A.min' hA, Finset.min'_mem A hA, fun y hy => Finset.min'_le A y hy⟩
    have hrest : ∀ y ∈ A.erase x₀, y ∈ A ∧ x₀ < y := by
      intro y hy
      obtain ⟨hne, hyA⟩ := Finset.mem_erase.mp hy
      exact ⟨hyA, lt_of_le_of_ne (hmin y hyA) (Ne.symm hne)⟩
    -- one colour joins `x₀` to more than `schurBound n` of the others
    have hmaps : ∀ y ∈ A.erase x₀, c x₀ y ∈ C := fun y hy =>
      hcol x₀ hx₀A y (hrest y hy).1 (hrest y hy).2
    have hcard : C.card * schurBound n < (A.erase x₀).card := by
      rw [Finset.card_erase_of_mem hx₀A]
      have : C.card * schurBound n ≤ (n + 1) * schurBound n := Nat.mul_le_mul_right _ hC
      omega
    obtain ⟨k, hk, hkc⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
    have hB : ∀ y ∈ (A.erase x₀).filter (fun y => c x₀ y = k),
        y ∈ A ∧ x₀ < y ∧ c x₀ y = k := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact ⟨(hrest y hy1).1, (hrest y hy1).2, hy2⟩
    -- among those, the colour `k` cannot occur again
    have hle := ih (C.erase k) _ (by rw [Finset.card_erase_of_mem hk]; omega)
      (fun x hx y hy hxy => by
        obtain ⟨hxA, hx0, hxk⟩ := hB x hx
        obtain ⟨hyA, -, hyk⟩ := hB y hy
        refine Finset.mem_erase.mpr ⟨fun h => ?_, hcol x hxA y hyA hxy⟩
        exact htri x₀ hx₀A x hxA y hyA hx0 hxy ⟨hxk.trans h.symm, h.trans hyk.symm⟩)
      (fun x hx y hy z hz hxy hyz =>
        htri x (hB x hx).1 y (hB y hy).1 z (hB z hz).1 hxy hyz)
    omega

/-! ## Schur's theorem -/

/-- **Schur's theorem.** Colour `1, …, N` with the colours in `C`. If `N ≥ schurBound C.card`
then some `a`, `b` and `a + b` have the same colour (`a = b` is allowed). -/
theorem schur {α : Type*} (c : ℕ → α) (C : Finset α) {N : ℕ} (hN : schurBound C.card ≤ N)
    (hc : ∀ a, 1 ≤ a → a ≤ N → c a ∈ C) :
    ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ c a = c b ∧ c b = c (a + b) := by
  by_contra hno
  push Not at hno
  have h := card_le_schurBound_of_no_triangle (fun x y => c (y - x)) C.card C
    (Finset.range (N + 1)) le_rfl
    (fun x hx y hy hxy => by
      rw [Finset.mem_range] at hx hy
      exact hc _ (by omega) (by omega))
    (fun x hx y hy z hz hxy hyz ⟨h1, h2⟩ => by
      rw [Finset.mem_range] at hx hy hz
      refine hno (y - x) (z - y) (by omega) (by omega) (by omega) h1 ?_
      rw [h2]
      congr 1
      omega)
  rw [Finset.card_range] at h
  omega

/-- Schur's theorem for a colouring with `n` colours. -/
theorem schur_fin {n N : ℕ} (c : ℕ → Fin n) (hN : schurBound n ≤ N) :
    ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ c a = c b ∧ c b = c (a + b) :=
  schur c Finset.univ (by simpa using hN) (fun _ _ _ => Finset.mem_univ _)

/-! ## Modulo a prime -/

/-- **Fermat's equation has solutions in nonzero residues modulo every large prime.** For
`n ≥ 1` and a prime `q > schurBound n` there are nonzero `u`, `v`, `w` modulo `q` with
`u ^ n + v ^ n = w ^ n`. -/
theorem exists_fermat_mod_of_schurBound_lt {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (h : schurBound n < q) :
    ∃ u v w : ZMod q, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ^ n + v ^ n = w ^ n := by
  have : Fact q.Prime := ⟨hq⟩
  -- every nonzero residue is a power of `g`
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q)ˣ)
  have key : ∀ a : ℕ, 1 ≤ a → a < q →
      ∃ r : ℕ, r < n ∧ ∃ s : ZMod q, s ≠ 0 ∧ (a : ZMod q) = (g : ZMod q) ^ r * s ^ n := by
    intro a ha haq
    have ha0 : (a : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd ha hd) (by omega)
    obtain ⟨k, hk⟩ := hg (Units.mk0 _ ha0)
    refine ⟨k % n, Nat.mod_lt _ hn, ((g ^ (k / n) : (ZMod q)ˣ) : ZMod q), Units.ne_zero _, ?_⟩
    have hk' : ((g ^ k : (ZMod q)ˣ) : ZMod q) = (a : ZMod q) := by
      have : g ^ k = Units.mk0 _ ha0 := hk
      rw [this, Units.val_mk0]
    rw [← hk', Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add,
      Nat.mod_add_div']
  choose! r hr s hs using key
  -- colour `a` by the exponent of `g` modulo `n`
  obtain ⟨a, b, ha, hb, hab, h1, h2⟩ := schur r (Finset.range n) (N := q - 1)
    (by rw [Finset.card_range]; omega)
    (fun a ha haq => Finset.mem_range.mpr (hr a ha (by omega)))
  obtain ⟨hsa, ea⟩ := hs a ha (by omega)
  obtain ⟨hsb, eb⟩ := hs b hb (by omega)
  obtain ⟨hsc, ec⟩ := hs (a + b) (by omega) (by omega)
  refine ⟨s a, s b, s (a + b), hsa, hsb, hsc, ?_⟩
  have hg0 : (g : ZMod q) ^ r (a + b) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  apply mul_left_cancel₀ hg0
  rw [mul_add, ← ec, Nat.cast_add, ea, eb, h1, h2]

/-- The same in whole numbers: for `n ≥ 1` and a prime `q > schurBound n` there are `x`, `y`,
`z`, none divisible by `q`, with `q ∣ x ^ n + y ^ n - z ^ n`. -/
theorem exists_fermat_int_mod_of_schurBound_lt {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (h : schurBound n < q) :
    ∃ x y z : ℤ, ¬(q : ℤ) ∣ x ∧ ¬(q : ℤ) ∣ y ∧ ¬(q : ℤ) ∣ z ∧
      (q : ℤ) ∣ x ^ n + y ^ n - z ^ n := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, v, w, hu, hv, hw, e⟩ := exists_fermat_mod_of_schurBound_lt hn hq h
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective v
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective w
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hu hv hw
  refine ⟨x, y, z, hu, hv, hw, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [e, sub_self]

/-! ## Restrictive primes -/

/-- For an odd exponent `p`, no prime above `schurBound p` is restrictive. -/
theorem not_restrictive_of_schurBound_lt {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : schurBound p < q) : ¬Restrictive p q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, v, w, hu, hv, hw, e⟩ := exists_fermat_mod_of_schurBound_lt hp.pos hq h
  intro hr
  have h0 := hr u v (-w) (by rw [hp.neg_pow, e, add_neg_cancel])
  simp [hu, hv, hw] at h0

/-- For an odd exponent `p`, every restrictive prime is at most `schurBound p`. -/
theorem le_schurBound_of_restrictive {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : Restrictive p q) : q ≤ schurBound p :=
  not_lt.mp fun hlt => not_restrictive_of_schurBound_lt hp hq hlt h

/-- For an odd exponent `p`, every restrictive prime is below `3 · p!`. -/
theorem lt_three_mul_factorial_of_restrictive {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : Restrictive p q) : q < 3 * p.factorial :=
  (le_schurBound_of_restrictive hp hq h).trans_lt (schurBound_lt p)

/-- For an odd exponent `p`, no prime from `3 · p!` on is restrictive. -/
theorem not_restrictive_of_three_mul_factorial_le {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : 3 * p.factorial ≤ q) : ¬Restrictive p q :=
  not_restrictive_of_schurBound_lt hp hq ((schurBound_lt p).trans_le h)

/-- **Germain's larger plan cannot finish.** An odd exponent has only finitely many
restrictive primes. -/
theorem finite_restrictive {p : ℕ} (hp : Odd p) : {q : ℕ | q.Prime ∧ Restrictive p q}.Finite :=
  (Set.finite_Iic (schurBound p)).subset fun _ hq =>
    le_schurBound_of_restrictive hp hq.1 hq.2

/-- The explicit form: the restrictive primes for an odd exponent `p` all lie below
`3 · p!`. -/
theorem restrictive_subset_Iio {p : ℕ} (hp : Odd p) :
    {q : ℕ | q.Prime ∧ Restrictive p q} ⊆ Set.Iio (3 * p.factorial) :=
  fun _ hq => lt_three_mul_factorial_of_restrictive hp hq.1 hq.2

/-! ## Exponent 0: the hypothesis on the exponent cannot simply be dropped -/

/-- For exponent `0` every prime except `3` is restrictive, vacuously: finiteness fails. -/
theorem restrictive_zero {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3) : Restrictive 0 q := by
  intro u v w h
  exfalso
  have h' : ((3 : ℕ) : ZMod q) = 0 := by
    simp only [pow_zero] at h
    push_cast
    linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h')

/-! ## The prime 2, and the complete list for exponent 3 -/

/-- `2` is restrictive for every exponent: three odd numbers do not add up to an even one. -/
theorem restrictive_two (p : ℕ) : Restrictive p 2 := by
  intro u v w h
  by_contra hne
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hu : u = 1 := h1 u fun h0 => hne (by simp [h0])
  have hv : v = 1 := h1 v fun h0 => hne (by simp [h0])
  have hw : w = 1 := h1 w fun h0 => hne (by simp [h0])
  rw [hu, hv, hw] at h
  simp only [one_pow] at h
  exact absurd h (by decide)

/-- **The complete list for exponent 3.** The restrictive primes are `2`, `7` and `13`, and
no others: here `schurBound 3 = 16` leaves six primes to try. -/
theorem restrictive_three_iff {q : ℕ} (hq : q.Prime) :
    Restrictive 3 q ↔ q = 2 ∨ q = 7 ∨ q = 13 := by
  constructor
  · intro h
    have hle : q ≤ 16 := le_schurBound_of_restrictive (by decide) hq h
    have h2 : 2 ≤ q := hq.two_le
    interval_cases q <;> first
      | omega
      | exact absurd (h 1 1 1 (by decide)) (by decide)
      | exact absurd (h 1 1 2 (by decide)) (by decide)
      | exact absurd (h 1 1 4 (by decide)) (by decide)
      | exact absurd hq (by norm_num)
  · rintro (rfl | rfl | rfl)
    · exact restrictive_two 3
    · unfold Restrictive; decide +kernel
    · unfold Restrictive; decide +kernel

end Fermat
