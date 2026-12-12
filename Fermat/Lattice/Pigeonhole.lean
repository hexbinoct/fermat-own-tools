import Mathlib
import Fermat.Lattice.Principal

/-!
# Every ideal of bounded index is principal, from counting short numbers

`Fermat/Lattice/Principal.lean` reduces "every ideal is principal" to the maximal ideals of
index at most `M`, with `M` from Hermite's inequality.  This file gives a second reduction,
for ideals whose index is bounded, with a smaller `M`: it is the pigeonhole form of
Minkowski's argument for a ball.  The substance is classical (Dirichlet's pigeonhole
principle, Minkowski's first theorem for a ball, the finiteness of the class number); nothing
here is claimed as new.  Everything stays inside whole numbers: finite sets, sums of natural
numbers, ideals and their index (`Submodule.cardQuot`).  No real numbers, no volumes, no
number fields, no polynomials; `tools/Audit.lean` checks this on the compiled proofs.

## The argument

Let `T` be a function on the ring `R` with `0 ≤ T x` and `T (x − y) ≤ 2 T x + 2 T y` (a
positive quadratic form), and `Nm` the norm, with `Nm(x)² nⁿ ≤ T(x)ⁿ` (the inequality between
the arithmetic and the geometric mean).  Let `I` be an ideal of index `N`, and `X` a set of
more than `N` numbers with `T ≤ r`.  Two of them are congruent modulo `I`
(`exists_sub_mem_of_cardQuot_lt`); their difference `d` is in `I`, is not `0` and has
`T d ≤ 4 r`, so `Nm(d)² nⁿ ≤ (4 r)ⁿ`.  If `(4 r)ⁿ ≤ nⁿ (M L₀)²` and `L₀ ≤ N`, then
`|Nm d| ≤ M N`, and `I` is principal as soon as the maximal ideals of index at most `M` are
(`isPrincipal_of_small`).  This is `isPrincipal_of_many_short`.

A list of levels `(r₁, L₁), (r₂, L₂), …` ("at least `Lᵢ` numbers have `T ≤ rᵢ`") with
`(4 rᵢ)ⁿ ≤ nⁿ (M Lᵢ₋₁)²` for all `i` (`Chain`, a decidable condition on natural numbers)
covers every index `N` with `L₀ ≤ N < L_last`: take the first `i` with `N < Lᵢ`
(`isPrincipal_of_levels`).  With `L₀ ≤ M + 1` this gives all maximal ideals of index at most
`B < L_last` from those of index at most `M` (`isPrincipal_maximal_of_levels`).

## Counting

The second half of the file produces the sets `X` for the form
`Tf y = p Σ yᵢ² − 2 (Σ yᵢ)²` on `ℤⁿ`, `p = 2 n + 1` (the trace form of the real subring of
the `p`-th roots of unity in a suitable basis), and counts them by a computation that the
kernel can run.

* `theta V W w = Σ_{v = −V}^{V} 2 ^ (w (W v² + v + V))` is one natural number;
  its `n`-th power is `Σ_y 2 ^ (w (W sq(y) + sm(y) + n V))` over the box `|yᵢ| ≤ V`
  (`theta_pow`), where `sq y = Σ yᵢ²` and `sm y = Σ yᵢ`.  If `(2 V + 1) ^ n < 2 ^ w` and
  `2 n V < W`, no carries occur, and the digit of `theta ^ n` in base `2 ^ w` at the place
  `W a + s` is the number of `y` in the box with `sq y = a` and `sm y + n V = s`
  (`theta_pow_digit`, `rowDigit`).
* Every `x ∈ ℤⁿ` is `y + k (1, …, 1)` for exactly one `k` and `y` with `−h < sm y ≤ h`
  (`n = 2 h`), and `Tf x = Tf y + 2 k sm y + n k²` (`Tf_add_const`; it uses `p − 2 n = 1`).
  So the `x` with `Tf x ≤ r`, `y` in the box, `sq y ≤ amax` and `|k| ≤ K` are counted by
  `countLB`: a sum over `a ≤ amax`, `−h < s ≤ h` of the digit at `(a, s)` times the number of
  `k` with `p a − 2 s² + 2 k s + n k² ≤ r`.  `exists_short_finset` states this as: there is
  a finite set of that many vectors with `Tf ≤ r`.

`countLB` is written for evaluation by the kernel (`decide +kernel`): see its docstring.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Lattice

/-! ### Part 1: pigeonhole in an ideal -/

/-- Among more than `[R : I]` elements two are congruent modulo `I`. -/
theorem exists_sub_mem_of_cardQuot_lt {R : Type*} [CommRing R] (I : Ideal R) (X : Finset R)
    (h0 : I.cardQuot ≠ 0) (h : I.cardQuot < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x - y ∈ I := by
  classical
  rw [Submodule.cardQuot_apply] at h0 h
  have hfin : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero h0
  have := Fintype.ofFinite (R ⧸ I)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to h
    (f := Ideal.Quotient.mk I) (fun _ _ => Finset.mem_univ _)
  exact ⟨x, hx, y, hy, hxy, Ideal.Quotient.eq.1 heq⟩

/-! ### Part 2: one radius -/

/-- If more than `[R : I]` numbers have `T ≤ r`, and `(4 r)ⁿ ≤ nⁿ (M L₀)²` for some
`L₀ ≤ [R : I]`, then `I` is principal, provided the maximal ideals of index at most `M`
are. -/
theorem isPrincipal_of_many_short {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {n : ℕ} (hn : 0 < n) (T Nm : R → ℤ)
    (hT0 : ∀ x, 0 ≤ T x) (hTsub : ∀ x y, T (x - y) ≤ 2 * T x + 2 * T y)
    (hNm : ∀ x, (Ideal.span {x}).cardQuot = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ T x ^ n)
    (M : ℕ) (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (I : Ideal R) (hI : I ≠ ⊥) (r L₀ : ℕ) (X : Finset R) (hX : ∀ x ∈ X, T x ≤ r)
    (hL₀ : L₀ ≤ I.cardQuot) (hcard : I.cardQuot < X.card)
    (hineq : (4 * (r : ℤ)) ^ n ≤ (n : ℤ) ^ n * ((M : ℤ) * L₀) ^ 2) : I.IsPrincipal := by
  obtain ⟨x, hx, y, hy, hxy, hd⟩ :=
    exists_sub_mem_of_cardQuot_lt I X (cardQuot_pos hI).ne' hcard
  refine isPrincipal_of_small M hsmall I (x - y) hd (sub_ne_zero.2 hxy) ?_
  have hT : T (x - y) ≤ 4 * r := by
    have h1 := hTsub x y
    have h2 := hX x hx
    have h3 := hX y hy
    omega
  have h1 : Nm (x - y) ^ 2 * (n : ℤ) ^ n ≤ (n : ℤ) ^ n * ((M : ℤ) * L₀) ^ 2 :=
    (hmeans _).trans ((pow_le_pow_left₀ (hT0 _) hT n).trans hineq)
  have hnpos : (0 : ℤ) < (n : ℤ) ^ n := pow_pos (by exact_mod_cast hn) n
  have h2 : Nm (x - y) ^ 2 ≤ ((M : ℤ) * L₀) ^ 2 := by
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_left h1 hnpos
  have h3 : ((Nm (x - y)).natAbs : ℤ) ^ 2 ≤ ((M * L₀ : ℕ) : ℤ) ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast h2
  have h4 : (Nm (x - y)).natAbs ≤ M * L₀ := by
    have h5 : (Nm (x - y)).natAbs ^ 2 ≤ (M * L₀) ^ 2 := by exact_mod_cast h3
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h5
  rw [hNm]
  exact h4.trans (Nat.mul_le_mul_left M hL₀)

/-! ### Part 3: a chain of radii -/

/-- `Chain n M L₀ [(r₁, L₁), (r₂, L₂), …]` says `(4 rᵢ)ⁿ ≤ nⁿ (M Lᵢ₋₁)²` for all `i ≥ 1`:
the radius of each level is small enough for the indices from the previous level on.
A statement about natural numbers, decidable (`Chain.decidable`). -/
def Chain (n M : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | L₀, e :: t => (4 * e.1) ^ n ≤ n ^ n * (M * L₀) ^ 2 ∧ Chain n M e.2 t

instance Chain.decidable (n M : ℕ) : ∀ (L₀ : ℕ) (l : List (ℕ × ℕ)), Decidable (Chain n M L₀ l)
  | _, [] => isTrue trivial
  | L₀, e :: t =>
    have := Chain.decidable n M e.2 t
    inferInstanceAs (Decidable ((4 * e.1) ^ n ≤ n ^ n * (M * L₀) ^ 2 ∧ Chain n M e.2 t))

/-- A chain of levels: if for every level `(r, L)` at least `L` numbers have `T ≤ r`, the
levels form a `Chain` from `L₀`, and the maximal ideals of index at most `M` are principal,
then every ideal `I ≠ ⊥` with `L₀ ≤ [R : I]` and `[R : I] <` some `L` is principal. -/
theorem isPrincipal_of_levels {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {n : ℕ} (hn : 0 < n) (T Nm : R → ℤ)
    (hT0 : ∀ x, 0 ≤ T x) (hTsub : ∀ x y, T (x - y) ≤ 2 * T x + 2 * T y)
    (hNm : ∀ x, (Ideal.span {x}).cardQuot = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ T x ^ n)
    (M : ℕ) (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (L₀ : ℕ) (levels : List (ℕ × ℕ)) (hchain : Chain n M L₀ levels)
    (hcount : ∀ e ∈ levels, ∃ X : Finset R, e.2 ≤ X.card ∧ ∀ x ∈ X, T x ≤ e.1)
    (I : Ideal R) (hI : I ≠ ⊥) (h₀ : L₀ ≤ I.cardQuot)
    (hlast : ∃ e ∈ levels, I.cardQuot < e.2) : I.IsPrincipal := by
  induction levels generalizing L₀ with
  | nil =>
    obtain ⟨e, he, -⟩ := hlast
    exact absurd he List.not_mem_nil
  | cons e t ih =>
    obtain ⟨hhead, htail⟩ := hchain
    by_cases hlt : I.cardQuot < e.2
    · obtain ⟨X, hXc, hXT⟩ := hcount e List.mem_cons_self
      exact isPrincipal_of_many_short hn T Nm hT0 hTsub hNm hmeans M hsmall I hI e.1 L₀ X hXT
        h₀ (lt_of_lt_of_le hlt hXc) (by exact_mod_cast hhead)
    · refine ih e.2 htail (fun e' he' => hcount e' (List.mem_cons_of_mem _ he'))
        (not_lt.1 hlt) ?_
      obtain ⟨e', he', hlt'⟩ := hlast
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hlt' hlt
      · exact ⟨e', he', hlt'⟩

/-- The form used in the applications: with a chain of levels starting at `L₀ ≤ M + 1` and
reaching beyond `B`, the maximal ideals of index at most `B` are principal as soon as those
of index at most `M` are. -/
theorem isPrincipal_maximal_of_levels {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {n : ℕ} (hn : 0 < n) (T Nm : R → ℤ)
    (hT0 : ∀ x, 0 ≤ T x) (hTsub : ∀ x y, T (x - y) ≤ 2 * T x + 2 * T y)
    (hNm : ∀ x, (Ideal.span {x}).cardQuot = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ T x ^ n)
    (M : ℕ) (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (L₀ : ℕ) (levels : List (ℕ × ℕ)) (hchain : Chain n M L₀ levels)
    (hcount : ∀ e ∈ levels, ∃ X : Finset R, e.2 ≤ X.card ∧ ∀ x ∈ X, T x ≤ e.1)
    (hM : L₀ ≤ M + 1) (B : ℕ) (hB : ∃ e ∈ levels, B < e.2) :
    ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ B → P.IsPrincipal := by
  intro P hP hPB
  by_cases hPM : P.cardQuot ≤ M
  · exact hsmall P hP hPM
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨e, he, hBe⟩ := hB
  exact isPrincipal_of_levels hn T Nm hT0 hTsub hNm hmeans M hsmall L₀ levels hchain hcount P
    hP0 (by omega) ⟨e, he, lt_of_le_of_lt hPB hBe⟩

/-! ### Part 4: vectors with given sum of squares and sum, as digits of a power -/

/-- The vectors in `ℤⁿ` with all entries between `−V` and `V`. -/
def box (n V : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(V : ℤ)) V

/-- The sum of the squares of the entries. -/
def sq {n : ℕ} (y : Fin n → ℤ) : ℕ := ∑ i, (y i).natAbs ^ 2

/-- The sum of the entries. -/
def sm {n : ℕ} (y : Fin n → ℤ) : ℤ := ∑ i, y i

theorem mem_box {n V : ℕ} {y : Fin n → ℤ} : y ∈ box n V ↔ ∀ i, -(V : ℤ) ≤ y i ∧ y i ≤ V := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

theorem card_box (n V : ℕ) : (box n V).card = (2 * V + 1) ^ n := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

theorem sq_cast {n : ℕ} (y : Fin n → ℤ) : ((sq y : ℕ) : ℤ) = ∑ i, y i ^ 2 := by
  rw [sq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]

theorem sm_le {n V : ℕ} {y : Fin n → ℤ} (hy : y ∈ box n V) : sm y ≤ (n : ℤ) * V := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ((mem_box.1 hy) i).2
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h

theorem neg_le_sm {n V : ℕ} {y : Fin n → ℤ} (hy : y ∈ box n V) : -((n : ℤ) * V) ≤ sm y := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ((mem_box.1 hy) i).1
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg] at h

/-- `sumTo m f = f 0 + f 1 + … + f (m − 1)`, by recursion on `m` (for the kernel). -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => Nat.add (sumTo m f) (f m)

theorem sumTo_eq (m : ℕ) (f : ℕ → ℕ) : sumTo m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- `theta V W w = Σ_{v = −V}^{V} 2 ^ (w (W v² + (v + V)))`, written as a sum over
`j = v + V` from `0` to `2 V`; `|v| = (j − V) + (V − j)` with the subtraction of natural
numbers. -/
def theta (V W w : ℕ) : ℕ :=
  sumTo (2 * V + 1) fun j => Nat.pow 2 (w * (W * (j - V + (V - j)) ^ 2 + j))

theorem theta_eq_sum (V W w : ℕ) :
    theta V W w =
      ∑ v ∈ Finset.Icc (-(V : ℤ)) V, 2 ^ (w * (W * v.natAbs ^ 2 + (v + V).toNat)) := by
  rw [theta, sumTo_eq]
  symm
  refine Finset.sum_bij (fun v _ => (v + V).toNat) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_Icc] at hv
    rw [Finset.mem_range]
    omega
  · intro v hv v' hv' h
    rw [Finset.mem_Icc] at hv hv'
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨(j : ℤ) - V, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have h : v.natAbs = (v + V).toNat - V + (V - (v + V).toNat) := by omega
    rw [h]
    rfl

/-- The `n`-th power of `theta` is the sum over the box of `2 ^ (w (W sq + sm + n V))`. -/
theorem theta_pow (n V W w : ℕ) :
    theta V W w ^ n = ∑ y ∈ box n V, 2 ^ (w * (W * sq y + (sm y + n * V).toNat)) := by
  classical
  rw [theta_eq_sum, ← Fin.prod_const, box, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : ∀ i, -(V : ℤ) ≤ y i ∧ y i ≤ V := mem_box.1 hy
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : ((∑ i, (y i + V).toNat : ℕ) : ℤ) = sm y + n * V := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ =>
      Int.toNat_of_nonneg (by have := (hy' i).1; omega : 0 ≤ y i + V), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [← h, Int.toNat_natCast]
  rfl

/-- A sum of powers of `b` with fewer than `b` terms is a number written in base `b`: its
digit at the place `j` is the number of terms `b ^ j`. -/
theorem sum_pow_div_mod {ι : Type*} (S : Finset ι) (e : ι → ℕ) (b : ℕ) (hb : S.card < b)
    (j : ℕ) : (∑ y ∈ S, b ^ e y) / b ^ j % b = (S.filter fun y => e y = j).card := by
  classical
  have hb0 : 0 < b := by omega
  have hbj : 0 < b ^ j := pow_pos hb0 j
  have hlow : ∑ y ∈ S.filter (fun y => e y < j), b ^ e y < b ^ j := by
    have h1 : b * ∑ y ∈ S.filter (fun y => e y < j), b ^ e y ≤
        (S.filter (fun y => e y < j)).card * b ^ j := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hb0 (Finset.mem_filter.1 hy).2
    have h2 : (S.filter (fun y => e y < j)).card < b :=
      lt_of_le_of_lt (Finset.card_filter_le _ _) hb
    exact Nat.lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 hbj))
  have key : ∑ y ∈ S, b ^ e y = (∑ y ∈ S.filter (fun y => e y < j), b ^ e y) +
      b ^ j * ((S.filter fun y => e y = j).card +
        b * ∑ y ∈ S.filter (fun y => j < e y), b ^ (e y - j - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun y => e y < j)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun y => ¬ e y < j) (fun y => e y = j),
      Finset.filter_filter, Finset.filter_filter, mul_add]
    congr 1
    · have h1 : (S.filter fun y => ¬ e y < j ∧ e y = j) = S.filter fun y => e y = j :=
        Finset.filter_congr fun y _ => by omega
      rw [h1, Finset.sum_congr rfl (g := fun _ => b ^ j) fun y hy => by
        rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, smul_eq_mul, mul_comm]
    · have h1 : (S.filter fun y => ¬ e y < j ∧ ¬ e y = j) = S.filter fun y => j < e y :=
        Finset.filter_congr fun y _ => by omega
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have h2 := (Finset.mem_filter.1 hy).2
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
  rw [key, Nat.add_mul_div_left _ _ hbj, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.card_filter_le _ _) hb)]

/-- The digit of `N` in base `2 ^ w` at the place `pos`, as one shift and one mask. -/
def digitAt (N w pos : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight N (Nat.mul w pos)) (Nat.sub (Nat.pow 2 w) 1)

theorem digitAt_eq (N w pos : ℕ) : digitAt N w pos = N / (2 ^ w) ^ pos % 2 ^ w := by
  show (N >>> (w * pos)) &&& (2 ^ w - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

/-- The digits of `theta ^ n` in base `2 ^ w` count the vectors in the box by the value of
`W sq + (sm + n V)`. -/
theorem digitAt_theta_pow {n V w : ℕ} (W : ℕ) (hw : (2 * V + 1) ^ n < 2 ^ w) (pos : ℕ) :
    digitAt (theta V W w ^ n) w pos =
      ((box n V).filter fun y => W * sq y + (sm y + n * V).toNat = pos).card := by
  rw [digitAt_eq, theta_pow]
  simp only [pow_mul]
  exact sum_pow_div_mod _ _ _ (by rw [card_box]; exact hw) pos

theorem pos_eq_iff {n V W : ℕ} (hW : 2 * n * V < W) {y : Fin n → ℤ} (hy : y ∈ box n V)
    (a s : ℕ) (hs : s < W) :
    W * sq y + (sm y + n * V).toNat = W * a + s ↔ sq y = a ∧ sm y + n * V = (s : ℤ) := by
  have h1 := sm_le hy
  have h2 := neg_le_sm hy
  have hW' : 2 * (n : ℤ) * V < W := by exact_mod_cast hW
  have ht : ((sm y + n * V).toNat : ℤ) = sm y + n * V := Int.toNat_of_nonneg (by omega)
  have htW : (sm y + n * V).toNat < W := by
    have h3 : ((sm y + n * V).toNat : ℤ) < W := by
      rw [ht]
      linarith
    exact_mod_cast h3
  have hW0 : 0 < W := by omega
  constructor
  · intro h
    have ha : sq y = a := by
      have h3 := congrArg (· / W) h
      simp only [Nat.mul_add_div hW0, Nat.div_eq_of_lt htW, Nat.div_eq_of_lt hs] at h3
      exact h3
    rw [ha] at h
    have h4 : (sm y + n * V).toNat = s := Nat.add_left_cancel h
    exact ⟨ha, by rw [← ht, h4]⟩
  · rintro ⟨rfl, h⟩
    rw [h, Int.toNat_natCast]

/-- The digit of `theta ^ n` at the place `W a + s` is the number of vectors in the box with
sum of squares `a` and sum `s − n V`. -/
theorem theta_pow_digit {n V W w : ℕ} (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W)
    (a s : ℕ) (hs : s < W) :
    theta V W w ^ n / 2 ^ (w * (W * a + s)) % 2 ^ w =
      ((box n V).filter fun y => sq y = a ∧ sm y + n * V = (s : ℤ)).card := by
  rw [pow_mul, ← digitAt_eq, digitAt_theta_pow W hw]
  congr 1
  exact Finset.filter_congr fun y hy => pos_eq_iff hW hy a s hs

/-- The same number read in two steps, as the kernel does it in `countLB`: first the row
`a` (a digit in base `2 ^ (w W)`), then the digit `s` of the row.  For all `s`. -/
theorem rowDigit {n V W w : ℕ} (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W)
    (a s : ℕ) :
    digitAt (digitAt (theta V W w ^ n) (w * W) a) w s =
      ((box n V).filter fun y => sq y = a ∧ sm y + n * V = (s : ℤ)).card := by
  by_cases hs : s < W
  · rw [← theta_pow_digit hw hW a s hs, digitAt_eq, digitAt_eq]
    have e1 : (2 ^ (w * W)) ^ a = (2 ^ w) ^ (W * a) := by rw [← pow_mul, ← pow_mul, mul_assoc]
    have e2 : 2 ^ (w * W) = (2 ^ w) ^ s * (2 ^ w) ^ (W - s) := by
      rw [← pow_add, ← pow_mul]
      congr 2
      omega
    have e3 : 2 ^ (w * (W * a + s)) = (2 ^ w) ^ (W * a) * (2 ^ w) ^ s := by
      rw [← pow_add, ← pow_mul]
    rw [e1, e2, e3, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)), Nat.div_div_eq_div_mul]
  · have h0 : digitAt (digitAt (theta V W w ^ n) (w * W) a) w s = 0 := by
      rw [digitAt_eq, digitAt_eq (theta V W w ^ n)]
      have h1 : theta V W w ^ n / (2 ^ (w * W)) ^ a % 2 ^ (w * W) < (2 ^ w) ^ s :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (by rw [pow_mul]; exact Nat.pow_le_pow_right (by positivity) (not_lt.1 hs))
      rw [Nat.div_eq_of_lt h1, Nat.zero_mod]
    rw [h0, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y hy ⟨-, h⟩
    have h1 := sm_le hy
    have hW' : 2 * (n : ℤ) * V < W := by exact_mod_cast hW
    have hs' : (W : ℤ) ≤ s := by exact_mod_cast not_lt.1 hs
    linarith

/-! ### Part 5: many short vectors for the form `p Σ y² − 2 (Σ y)²` -/

/-- The form `p Σ yᵢ² − 2 (Σ yᵢ)²` on `ℤⁿ`, with `p = 2 n + 1`. -/
def Tf (n : ℕ) (y : Fin n → ℤ) : ℤ := (2 * (n : ℤ) + 1) * (sq y : ℤ) - 2 * sm y ^ 2

/-- Adding a constant `k` to all entries: `Tf (y + k) = Tf y + 2 k sm(y) + n k²`. -/
theorem Tf_add_const (n : ℕ) (y : Fin n → ℤ) (k : ℤ) :
    Tf n (fun i => y i + k) = Tf n y + 2 * k * sm y + n * k ^ 2 := by
  have h1 : ((sq (fun i => y i + k) : ℕ) : ℤ) = (sq y : ℤ) + 2 * k * sm y + n * k ^ 2 := by
    rw [sq_cast, sq_cast, sm, Finset.mul_sum]
    have h : ∀ i : Fin n, (y i + k) ^ 2 = y i ^ 2 + 2 * k * y i + k ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : sm (fun i => y i + k) = sm y + n * k := by
    rw [sm, sm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Tf, Tf, h1, h2]
  ring

/-- The condition `p a − 2 s² + 2 k s + n k² ≤ r` for `s = j + 1 − h` and `k = i − K`, in
natural numbers: all terms with a minus sign are moved to the other side, `|k|` is
`(i − K) + (K − i)` and `|s|` is `(j + 1 − h) + (h − (j + 1))` with the subtraction of
natural numbers. -/
def kCond (n h K a j r i : ℕ) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (Nat.add (Nat.mul (2 * n + 1) a) (Nat.mul (2 * K) h))
      (Nat.mul n (Nat.pow (Nat.add (i - K) (K - i)) 2))) (Nat.mul i (2 * (j + 1))))
    (Nat.add (Nat.add (Nat.add r (Nat.mul 2 (Nat.pow (Nat.add (j + 1 - h) (h - (j + 1))) 2)))
      (Nat.mul (2 * K) (j + 1))) (Nat.mul i (2 * h)))

theorem kCond_iff (n h K a j r i : ℕ) :
    kCond n h K a j r i = true ↔
      (2 * (n : ℤ) + 1) * a - 2 * ((j : ℤ) + 1 - h) ^ 2
        + 2 * ((i : ℤ) - K) * ((j : ℤ) + 1 - h) + n * ((i : ℤ) - K) ^ 2 ≤ r := by
  have e1 : (((i - K + (K - i) : ℕ) : ℤ)) ^ 2 = ((i : ℤ) - K) ^ 2 := by
    rcases le_total i K with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]
      ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]
  have e2 : (((j + 1 - h + (h - (j + 1)) : ℕ) : ℤ)) ^ 2 = ((j : ℤ) + 1 - h) ^ 2 := by
    rcases le_total (j + 1) h with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]
      push_cast
      ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]
      push_cast
      ring
  have e3 : kCond n h K a j r i = true ↔
      (2 * n + 1) * a + 2 * K * h + n * (i - K + (K - i)) ^ 2 + i * (2 * (j + 1)) ≤
        r + 2 * (j + 1 - h + (h - (j + 1))) ^ 2 + 2 * K * (j + 1) + i * (2 * h) :=
    iff_of_eq Nat.ble_eq
  rw [e3, ← Int.ofNat_le]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at e1 e2 ⊢
  rw [e1, e2]
  push_cast
  constructor <;> intro H <;> linarith

/-- The number of `i ≤ 2 K` for which `k = i − K` satisfies the condition `kCond`. -/
def kCount (n h K a j r : ℕ) : ℕ :=
  sumTo (2 * K + 1) fun i => bif kCond n h K a j r i then 1 else 0

theorem kCount_eq (n h K a j r : ℕ) :
    kCount n h K a j r =
      ((Finset.range (2 * K + 1)).filter fun i => kCond n h K a j r i = true).card := by
  rw [kCount, sumTo_eq, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases kCond n h K a j r i <;> rfl

/-- A lower bound for the number of `x ∈ ℤⁿ` (`n = 2 h`, `p = 2 n + 1`) with
`p Σ xᵢ² − 2 (Σ xᵢ)² ≤ r`: the exact number of those of the form `x = y + k (1, …, 1)` with
`|yᵢ| ≤ V`, `Σ yᵢ² ≤ amax`, `−h < Σ yᵢ ≤ h` and `|k| ≤ K`.

Definition, with `N = theta V W w ^ n`, `row a` = the digit `a` of `N` in base `2 ^ (w W)`,
and `d a j` = the digit `n V − h + (j + 1)` of `row a` in base `2 ^ w`:

    countLB = Σ_{a = 0}^{amax} Σ_{j = 0}^{2 h − 1} d a j · kCount n h K a j r,

where `kCount n h K a j r` is the number of `i ≤ 2 K` such that `s = j + 1 − h` and
`k = i − K` satisfy `p a − 2 s² + 2 k s + n k² ≤ r` (`kCond`).  If `d a j = 0` the factor
`kCount` is not evaluated.

Cost of one evaluation in the kernel: one power of a large number (`theta ^ n`, of about
`w W n V²` bits), `amax + 1` shifts and masks of that number (the rows; each is evaluated
once, the kernel remembers the value of a closed term), `2 h (amax + 1)` shifts and masks of
a row (`w W` bits), and for each nonzero digit `2 K + 1` evaluations of `kCond` (about
twenty operations on small numbers each).  Measured with `decide +kernel` for `n = 18`,
`h = 9`, `V = 5`, `K = 8`, `W = 181`, `w = 64` (a number of 5.2 million bits): 0.2 s for
`amax = 27`, `r = 400` (value 1039707097) and for `r = 800` (value 534937961807), 0.1 s for
`amax = 16`, `r = 400` (the same value: no vector with `Tf ≤ 400` has `Σ yᵢ² > 16`). -/
def countLB (n h V K W w amax r : ℕ) : ℕ :=
  sumTo (amax + 1) fun a =>
    (fun row => sumTo (2 * h) fun j =>
      (fun d => bif Nat.beq d 0 then 0 else Nat.mul d (kCount n h K a j r))
        (digitAt row w (n * V - h + (j + 1))))
      (digitAt (Nat.pow (theta V W w) n) (Nat.mul w W) a)

theorem countLB_eq (n h V K W w amax r : ℕ) :
    countLB n h V K W w amax r =
      ∑ a ∈ Finset.range (amax + 1), ∑ j ∈ Finset.range (2 * h),
        digitAt (digitAt (theta V W w ^ n) (w * W) a) w (n * V - h + (j + 1)) *
          kCount n h K a j r := by
  rw [countLB, sumTo_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  show sumTo _ _ = _
  rw [sumTo_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (bif Nat.beq (digitAt (digitAt (theta V W w ^ n) (w * W) a) w (n * V - h + (j + 1))) 0
    then 0 else _ * _) = _
  cases digitAt (digitAt (theta V W w ^ n) (w * W) a) w (n * V - h + (j + 1)) with
  | zero => exact (Nat.zero_mul _).symm
  | succ d => rfl

/-- There are exactly `countLB n h V K W w amax r` vectors `x = y + k (1, …, 1)` with
`|yᵢ| ≤ V`, `Σ yᵢ² ≤ amax`, `−h < Σ yᵢ ≤ h`, `|k| ≤ K` and `Tf x ≤ r`. -/
theorem exists_short_finset_eq (n h V K W w amax r : ℕ) (hn : n = 2 * h)
    (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W) :
    ∃ X : Finset (Fin n → ℤ), X.card = countLB n h V K W w amax r ∧ ∀ x ∈ X, Tf n x ≤ r := by
  classical
  let F : ℕ × ℕ → Finset (Fin n → ℤ) := fun p =>
    (box n V).filter fun y => sq y = p.1 ∧ sm y + n * V = ((n * V - h + (p.2 + 1) : ℕ) : ℤ)
  let G : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.range (2 * K + 1)).filter fun i => kCond n h K p.1 p.2 r i = true
  let S : Finset (Σ _ : ℕ × ℕ, (Fin n → ℤ) × ℕ) :=
    (Finset.range (amax + 1) ×ˢ Finset.range (2 * h)).sigma fun p => F p ×ˢ G p
  let g : (Σ _ : ℕ × ℕ, (Fin n → ℤ) × ℕ) → Fin n → ℤ := fun z i => z.2.1 i + ((z.2.2 : ℤ) - K)
  -- in the fibre `(a, j)` the sum of squares is `a` and the sum is `j + 1 − h`
  have hF : ∀ (a j : ℕ) (y : Fin n → ℤ), j < 2 * h → y ∈ F (a, j) →
      sq y = a ∧ sm y = (j : ℤ) + 1 - h := by
    intro a j y hj hy
    obtain ⟨hyb, hsq, hsm⟩ := Finset.mem_filter.1 hy
    refine ⟨hsq, ?_⟩
    have h1 := sm_le hyb
    have h2 := neg_le_sm hyb
    change sm y + n * V = ((n * V - h + (j + 1) : ℕ) : ℤ) at hsm
    by_cases hV : h ≤ n * V
    · rw [Nat.cast_add, Nat.cast_sub hV] at hsm
      push_cast at hsm
      omega
    · have hV0 : V = 0 := by
        rcases Nat.eq_zero_or_pos V with h0 | h0
        · exact h0
        · have := Nat.le_mul_of_pos_right n h0
          omega
      subst hV0
      rw [Nat.mul_zero, Nat.zero_sub] at hsm
      push_cast at hsm h1 h2
      omega
  have hmem : ∀ (a j : ℕ) (y : Fin n → ℤ) (i : ℕ), (⟨(a, j), y, i⟩ : Σ _ : ℕ × ℕ, _) ∈ S →
      j < 2 * h ∧ y ∈ F (a, j) ∧ kCond n h K a j r i = true := by
    intro a j y i hz
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hz
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
    exact ⟨Finset.mem_range.1 (Finset.mem_product.1 h1).2, h3, (Finset.mem_filter.1 h4).2⟩
  have hinj : Set.InjOn g S := by
    rintro ⟨⟨a, j⟩, y, i⟩ hz ⟨⟨a', j'⟩, y', i'⟩ hz' heq
    obtain ⟨hj, hy, -⟩ := hmem _ _ _ _ hz
    obtain ⟨hj', hy', -⟩ := hmem _ _ _ _ hz'
    obtain ⟨hsq, hsm⟩ := hF a j y hj hy
    obtain ⟨hsq', hsm'⟩ := hF a' j' y' hj' hy'
    have hpt : ∀ t, y t + ((i : ℤ) - K) = y' t + ((i' : ℤ) - K) := fun t => congrFun heq t
    have hsum : sm y + n * ((i : ℤ) - K) = sm y' + n * ((i' : ℤ) - K) := by
      have h1 : sm (fun t => y t + ((i : ℤ) - K)) = sm (fun t => y' t + ((i' : ℤ) - K)) :=
        congrArg sm (funext hpt)
      simp only [sm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hdvd : (n : ℤ) ∣ (j : ℤ) - j' := ⟨(i' : ℤ) - i, by rw [mul_sub]; linarith⟩
    have habs : |(j : ℤ) - j'| < n := by
      rw [abs_lt]
      omega
    have hjj : (j : ℤ) - j' = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    have hjeq : j = j' := by omega
    subst hjeq
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hii : (i : ℤ) - K = (i' : ℤ) - K := by
      rw [hsm, hsm'] at hsum
      exact mul_left_cancel₀ hn0 (add_left_cancel hsum)
    have hieq : i = i' := by omega
    subst hieq
    have hyy : y = y' := funext fun t => add_right_cancel (hpt t)
    subst hyy
    have haa : a = a' := hsq.symm.trans hsq'
    subst haa
    rfl
  refine ⟨S.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_sigma, Finset.sum_product, countLB_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_product, rowDigit hw hW, kCount_eq]
  · intro x hx
    obtain ⟨⟨⟨a, j⟩, y, i⟩, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hj, hy, hc⟩ := hmem _ _ _ _ hz
    obtain ⟨hsq, hsm⟩ := hF a j y hj hy
    have h1 := (kCond_iff n h K a j r i).1 hc
    change Tf n (fun t => y t + ((i : ℤ) - K)) ≤ r
    rw [Tf_add_const, Tf, hsq, hsm]
    linarith

/-- There is a finite set of at least `countLB n h V K W w amax r` vectors with `Tf ≤ r`. -/
theorem exists_short_finset (n h V K W w amax r : ℕ) (hn : n = 2 * h)
    (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W) :
    ∃ X : Finset (Fin n → ℤ), countLB n h V K W w amax r ≤ X.card ∧ ∀ x ∈ X, Tf n x ≤ r := by
  obtain ⟨X, hc, hT⟩ := exists_short_finset_eq n h V K W w amax r hn hw hW
  exact ⟨X, hc.ge, hT⟩

/-- The same for a list of levels `(r, L)` with `L ≤ countLB … r`, in the form of the
hypothesis `hcount` of `isPrincipal_of_levels`. -/
theorem exists_short_finset_of_levels (n h V K W w amax : ℕ) (hn : n = 2 * h)
    (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W) (levels : List (ℕ × ℕ))
    (hl : ∀ e ∈ levels, e.2 ≤ countLB n h V K W w amax e.1) :
    ∀ e ∈ levels, ∃ X : Finset (Fin n → ℤ), e.2 ≤ X.card ∧ ∀ x ∈ X, Tf n x ≤ e.1 := by
  intro e he
  obtain ⟨X, hc, hT⟩ := exists_short_finset n h V K W w amax e.1 hn hw hW
  exact ⟨X, (hl e he).trans hc, hT⟩

end Fermat.Lattice

#print axioms Fermat.Lattice.exists_sub_mem_of_cardQuot_lt
#print axioms Fermat.Lattice.isPrincipal_of_many_short
#print axioms Fermat.Lattice.isPrincipal_of_levels
#print axioms Fermat.Lattice.isPrincipal_maximal_of_levels
#print axioms Fermat.Lattice.theta_pow_digit
#print axioms Fermat.Lattice.exists_short_finset_eq
#print axioms Fermat.Lattice.exists_short_finset
#print axioms Fermat.Lattice.exists_short_finset_of_levels
