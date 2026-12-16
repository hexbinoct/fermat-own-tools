import Mathlib
import Fermat.Lattice.Pigeonhole

/-!
# Every ideal of bounded index is principal, from a weighted count of short numbers

The sequel of `Fermat/Lattice/Pigeonhole.lean`.  There, more than `[R : I]` numbers with
`T ≤ r` give two of them in one residue class of the ideal `I`, and their difference `d` has
`T d ≤ 4 r`.  Here the numbers carry weights `ρ − T x`; a residue class of total weight more
than `ρ` contains two numbers whose difference has `T d < 2 ρ`.  The substance is classical:
it is Blichfeldt's averaging argument (the one behind his bound for the density of sphere
packings), in the form of a pigeonhole principle with weights; nothing here is claimed as new.
Everything stays inside whole numbers: finite sets, finite sums of whole numbers, a bilinear
form with values in `ℤ`, ideals and their index.  No real numbers, no volumes, no number
fields, no polynomials; `tools/Audit.lean` checks this on the compiled proofs.

## The argument

Let `B` be a bilinear form on `R` with values in `ℤ` and `0 ≤ B z z` for all `z`; write
`T x = B x x`.

* A residue class of large weight (`exists_class_of_weight`).  Let `I` be an ideal of index
  `N`, `X` a finite set and `g` a weight on it.  If `ρ N < Σ_{x ∈ X} g x`, one residue class
  of `I` has weight more than `ρ`: the `N` classes cut `X` into `N` parts, and if each had
  weight at most `ρ`, the total would be at most `ρ N`.
* The averaging identity (`sum_sum_sub_self`).  For a finite set `S` of `m` elements,
  `Σ_{x, y ∈ S} T (x − y) = 2 m Σ_{x ∈ S} T x − 2 T (Σ_{x ∈ S} x)`.
* Two close points (`exists_pair_of_weight`).  If `ρ < Σ_{x ∈ S} (ρ − T x)` and `0 ≤ ρ`, two
  different points of `S` have `T (x − y) < 2 ρ`.  For if all pairs of different points had
  `T (x − y) ≥ 2 ρ`, the double sum would be at least `m (m − 1) · 2 ρ`; but by the identity
  it is at most `2 m Σ T x = 2 m (m ρ − Σ (ρ − T x)) < 2 m (m − 1) ρ`.  (No condition
  `T x < ρ` on the points is needed: a point with `T x ≥ ρ` only lowers the weight.)
* One radius (`isPrincipal_of_weighted_short`).  Let `Nm` be the norm, with
  `Nm(x)² nⁿ ≤ T(x)ⁿ`.  If `ρ [R : I] < Σ_{x ∈ X} (ρ − T x)`, the ideal `I` contains
  `d ≠ 0` with `T d ≤ 2 ρ − 1`, so `Nm(d)² nⁿ ≤ (2 ρ − 1)ⁿ`.  If `(2 ρ − 1)ⁿ ≤ nⁿ (M L₀)²`
  and `L₀ ≤ [R : I]`, then `|Nm d| ≤ M [R : I]`, and `I` is principal as soon as the maximal
  ideals of index at most `M` are (`isPrincipal_of_small`).
* A chain of radii.  A level `(ρ, L)` says `ρ L < W(ρ) + ρ`, where `W(ρ)` is the weight of
  some finite set at the radius `ρ`; then every `N < L` has `ρ N < W(ρ)`.  A list of levels
  with `(2 ρᵢ − 1)ⁿ ≤ nⁿ (M Lᵢ₋₁)²` for all `i` (`ChainW`, a decidable condition on natural
  numbers, which can be checked in pieces: `chainW_append`) covers every index `N` with
  `L₀ ≤ N < L_last` (`isPrincipal_of_wlevels`); with `L₀ ≤ M + 1` this gives all maximal
  ideals of index at most `Bd < L_last` from those of index at most `M`
  (`isPrincipal_maximal_of_wlevels`).

Compared with `Pigeonhole.lean` the radius of the difference is `2 ρ` instead of `4 r`, at
the price of a factor in the count (the average of `1 − T x / ρ` over the ball of radius
`ρ`).

## Counting

The second half produces the sets `X` for the form `Tf n` of `Pigeonhole.lean` on `ℤⁿ`, for
every `n` (even or odd), and computes their weight by a function the kernel can run.  Every
`x ∈ ℤⁿ` is `y + k (1, …, 1)` for exactly one `k` and one `y` with `−lo ≤ sm y ≤ hi`, where
`lo + hi + 1 = n` (the window of `n` consecutive sums; the sum of `y + k` is `sm y + n k`),
and `Tf x = Tf y + 2 k sm y + n k²` (`Tf_add_const`).  The `x` with `y` in the box
`|yᵢ| ≤ V`, `sq y ≤ amax`, `|k| ≤ K` and `Tf x < ρ` have total weight

    weightLB = Σ_{a ≤ amax} Σ_{j < n} #{y : sq y = a, sm y = j − lo} · Σ_{i ≤ 2 K} (ρ − t)⁺,
    t = (2 n + 1) a − 2 s² + 2 k s + n k²,  s = j − lo,  k = i − K,

(`(·)⁺` the positive part), and the numbers of `y` are digits of `theta V W w ^ n`
(`rowDigit`).  `exists_weighted_finset_eq` states this as: there is a finite set of vectors
with `Tf < ρ` and weight exactly `weightLB`.

`weightLB` is written for evaluation by the kernel (`decide +kernel`): see its docstring.
-/

attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Lattice

/-! ### Part A: a residue class of large weight -/

/-- Pigeonhole with weights: if the weights `g` on `X` add up to more than `ρ · [R : I]`,
the elements of `X` in one residue class modulo `I` have total weight more than `ρ`.  (The
weights may have any sign.) -/
theorem exists_class_of_weight {R : Type*} [CommRing R] (I : Ideal R) (X : Finset R)
    (g : R → ℤ) (ρ : ℤ) (h0 : I.cardQuot ≠ 0) (h : ρ * I.cardQuot < ∑ x ∈ X, g x) :
    ∃ S : Finset R, S ⊆ X ∧ (∀ x ∈ S, ∀ y ∈ S, x - y ∈ I) ∧ ρ < ∑ x ∈ S, g x := by
  classical
  rw [Submodule.cardQuot_apply] at h0 h
  have hfin : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero h0
  have := Fintype.ofFinite (R ⧸ I)
  rw [Nat.card_eq_fintype_card] at h
  by_contra hcon
  push Not at hcon
  have hsum := Finset.sum_fiberwise X (Ideal.Quotient.mk I) g
  have hle : ∑ q : R ⧸ I, ∑ x ∈ X with Ideal.Quotient.mk I x = q, g x ≤ ∑ _q : R ⧸ I, ρ :=
    Finset.sum_le_sum fun q _ => hcon _ (Finset.filter_subset _ _) fun x hx y hy =>
      Ideal.Quotient.eq.1 (by rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2])
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  linarith [mul_comm ρ (Fintype.card (R ⧸ I) : ℤ)]

/-! ### Part B: the averaging identity -/

/-- The averaging identity: the sum of `B (x − y) (x − y)` over all pairs of a finite set `S`
is `2 |S| Σ B x x − 2 B (Σ x) (Σ x)`.  No symmetry of `B` is needed. -/
theorem sum_sum_sub_self {R : Type*} [AddCommGroup R] (B : LinearMap.BilinForm ℤ R)
    (S : Finset R) :
    ∑ x ∈ S, ∑ y ∈ S, B (x - y) (x - y) =
      2 * (S.card : ℤ) * ∑ x ∈ S, B x x - 2 * B (∑ x ∈ S, x) (∑ x ∈ S, x) := by
  have h : ∀ x y : R, B (x - y) (x - y) = B x x - B x y - B y x + B y y := fun x y => by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have hxy : ∑ x ∈ S, ∑ y ∈ S, B x y = B (∑ x ∈ S, x) (∑ x ∈ S, x) := by
    rw [map_sum B (fun x => x) S, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun x _ => (map_sum (B x) _ S).symm
  have hyx : ∑ x ∈ S, ∑ y ∈ S, B y x = B (∑ x ∈ S, x) (∑ x ∈ S, x) := by
    rw [Finset.sum_comm]
    exact hxy
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    hxy, hyx, ← Finset.mul_sum]
  ring

/-- Two close points in a set of large weight: if the weights `ρ − B x x` of the points of
`S` add up to more than `ρ` (with `0 ≤ ρ` and `0 ≤ B z z` for all `z`), two different points
of `S` have `B (x − y) (x − y) < 2 ρ`.  Blichfeldt's averaging argument.  (A point with
`ρ ≤ B x x` has a weight `≤ 0` and does no harm, so no bound on the points is asked for.) -/
theorem exists_pair_of_weight {R : Type*} [AddCommGroup R] (B : LinearMap.BilinForm ℤ R)
    (hpos : ∀ z, 0 ≤ B z z) (S : Finset R) (ρ : ℤ) (hρ : 0 ≤ ρ)
    (hw : ρ < ∑ x ∈ S, (ρ - B x x)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ B (x - y) (x - y) < 2 * ρ := by
  classical
  by_contra hcon
  push Not at hcon
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hw
  -- the number of points is not zero
  have hm : 0 < (S.card : ℤ) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [Finset.card_eq_zero.1 h0] at hw
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, sub_zero] at hw
      exact absurd hw (not_lt.2 hρ)
    · exact_mod_cast h0
  -- from below: every pair of different points gives at least `2 ρ`
  have hx : ∀ x ∈ S, 2 * ρ * S.card ≤ ∑ y ∈ S, B (x - y) (x - y) + 2 * ρ := by
    intro x hx
    have h1 : ∑ _y ∈ S, 2 * ρ ≤
        ∑ y ∈ S, (B (x - y) (x - y) + if y = x then 2 * ρ else 0) := by
      refine Finset.sum_le_sum fun y hy => ?_
      split_ifs with hyx
      · have := hpos (x - y)
        linarith
      · have := hcon x hx y hy (Ne.symm hyx)
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul] at h1
    simp only [hx, ↓reduceIte] at h1
    linarith
  have hlow := Finset.sum_le_sum hx
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    sum_sum_sub_self] at hlow
  -- from above: the identity and the weight
  have hB := hpos (∑ x ∈ S, x)
  have h2 : (S.card : ℤ) * ∑ x ∈ S, B x x < S.card * (S.card * ρ - ρ) :=
    mul_lt_mul_of_pos_left (by linarith) hm
  nlinarith

/-! ### Part C: one radius -/

/-- If the weights `ρ − B x x` of a finite set `X` add up to more than `ρ [R : I]`, and
`(2 ρ − 1)ⁿ ≤ nⁿ (M L₀)²` for some `L₀ ≤ [R : I]`, then `I` is principal, provided the
maximal ideals of index at most `M` are.  (The subtraction in `2 * ρ - 1` is the one of
natural numbers.) -/
theorem isPrincipal_of_weighted_short {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {n : ℕ} (hn : 0 < n) (B : LinearMap.BilinForm ℤ R) (Nm : R → ℤ)
    (hpos : ∀ x, 0 ≤ B x x)
    (hNm : ∀ x, (Ideal.span {x}).cardQuot = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ B x x ^ n)
    (M : ℕ) (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (I : Ideal R) (hI : I ≠ ⊥) (ρ L₀ : ℕ) (X : Finset R)
    (hL₀ : L₀ ≤ I.cardQuot)
    (hW : (ρ : ℤ) * I.cardQuot < ∑ x ∈ X, ((ρ : ℤ) - B x x))
    (hineq : (2 * ρ - 1) ^ n ≤ n ^ n * (M * L₀) ^ 2) : I.IsPrincipal := by
  obtain ⟨S, -, hcls, hwt⟩ :=
    exists_class_of_weight I X (fun x => (ρ : ℤ) - B x x) ρ (cardQuot_pos hI).ne' hW
  obtain ⟨x, hx, y, hy, hxy, hlt⟩ :=
    exists_pair_of_weight B hpos S ρ (Nat.cast_nonneg ρ) hwt
  refine isPrincipal_of_small M hsmall I (x - y) (hcls x hx y hy) (sub_ne_zero.2 hxy) ?_
  have hT : B (x - y) (x - y) ≤ ((2 * ρ - 1 : ℕ) : ℤ) := by
    have := hpos (x - y)
    omega
  have hineq' : (((2 * ρ - 1 : ℕ) : ℤ)) ^ n ≤ (n : ℤ) ^ n * ((M : ℤ) * L₀) ^ 2 := by
    exact_mod_cast hineq
  have h1 : Nm (x - y) ^ 2 * (n : ℤ) ^ n ≤ (n : ℤ) ^ n * ((M : ℤ) * L₀) ^ 2 :=
    (hmeans _).trans ((pow_le_pow_left₀ (hpos _) hT n).trans hineq')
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

/-! ### Part D: a chain of radii -/

/-- `ChainW n M L₀ [(ρ₁, L₁), (ρ₂, L₂), …]` says `(2 ρᵢ − 1)ⁿ ≤ nⁿ (M Lᵢ₋₁)²` for all
`i ≥ 1`: the radius of each level is small enough for the indices from the previous level on.
A statement about natural numbers, decidable (`ChainW.decidable`). -/
def ChainW (n M : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | L₀, e :: t => (2 * e.1 - 1) ^ n ≤ n ^ n * (M * L₀) ^ 2 ∧ ChainW n M e.2 t

instance ChainW.decidable (n M : ℕ) :
    ∀ (L₀ : ℕ) (l : List (ℕ × ℕ)), Decidable (ChainW n M L₀ l)
  | _, [] => isTrue trivial
  | L₀, e :: t =>
    have := ChainW.decidable n M e.2 t
    inferInstanceAs (Decidable ((2 * e.1 - 1) ^ n ≤ n ^ n * (M * L₀) ^ 2 ∧ ChainW n M e.2 t))

/-- The second component of the last level of the list, or `L₀` if the list is empty: where a
chain that starts at `L₀` has arrived. -/
def lastLevel : ℕ → List (ℕ × ℕ) → ℕ
  | L₀, [] => L₀
  | _, e :: t => lastLevel e.2 t

theorem lastLevel_append (L₀ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    lastLevel L₀ (l₁ ++ l₂) = lastLevel (lastLevel L₀ l₁) l₂ := by
  induction l₁ generalizing L₀ with
  | nil => rfl
  | cons e t ih => exact ih e.2

/-- A chain can be checked in pieces: the second piece starts where the first has arrived. -/
theorem chainW_append (n M L₀ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    ChainW n M L₀ (l₁ ++ l₂) ↔ ChainW n M L₀ l₁ ∧ ChainW n M (lastLevel L₀ l₁) l₂ := by
  induction l₁ generalizing L₀ with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e t ih =>
    show _ ∧ ChainW n M e.2 (t ++ l₂) ↔ (_ ∧ ChainW n M e.2 t) ∧ ChainW n M (lastLevel e.2 t) l₂
    rw [ih e.2, and_assoc]

/-- A chain of levels: if for every level `(ρ, L)` some finite set `X` has
`ρ L < Σ_{x ∈ X} (ρ − B x x) + ρ` (so that `ρ N < Σ (ρ − B x x)` for all `N < L`), the levels
form a `ChainW` from `L₀`, and the maximal ideals of index at most `M` are principal, then
every ideal `I ≠ ⊥` with `L₀ ≤ [R : I]` and `[R : I] <` some `L` is principal. -/
theorem isPrincipal_of_wlevels {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {n : ℕ} (hn : 0 < n) (B : LinearMap.BilinForm ℤ R) (Nm : R → ℤ)
    (hpos : ∀ x, 0 ≤ B x x)
    (hNm : ∀ x, (Ideal.span {x}).cardQuot = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ B x x ^ n)
    (M : ℕ) (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (L₀ : ℕ) (levels : List (ℕ × ℕ)) (hchain : ChainW n M L₀ levels)
    (hcount : ∀ e ∈ levels, ∃ X : Finset R,
      (e.1 : ℤ) * e.2 < ∑ x ∈ X, ((e.1 : ℤ) - B x x) + e.1)
    (I : Ideal R) (hI : I ≠ ⊥) (h₀ : L₀ ≤ I.cardQuot)
    (hlast : ∃ e ∈ levels, I.cardQuot < e.2) : I.IsPrincipal := by
  induction levels generalizing L₀ with
  | nil =>
    obtain ⟨e, he, -⟩ := hlast
    exact absurd he List.not_mem_nil
  | cons e t ih =>
    obtain ⟨hhead, htail⟩ := hchain
    by_cases hlt : I.cardQuot < e.2
    · obtain ⟨X, hXW⟩ := hcount e List.mem_cons_self
      refine isPrincipal_of_weighted_short hn B Nm hpos hNm hmeans M hsmall I hI e.1 L₀ X h₀
        ?_ hhead
      have h1 : (e.1 : ℤ) * I.cardQuot ≤ e.1 * ((e.2 : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      linarith
    · refine ih e.2 htail (fun e' he' => hcount e' (List.mem_cons_of_mem _ he'))
        (not_lt.1 hlt) ?_
      obtain ⟨e', he', hlt'⟩ := hlast
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hlt' hlt
      · exact ⟨e', he', hlt'⟩

/-- The form used in the applications: with a chain of levels starting at `L₀ ≤ M + 1` and
reaching beyond `Bd`, the maximal ideals of index at most `Bd` are principal as soon as those
of index at most `M` are. -/
theorem isPrincipal_maximal_of_wlevels {R : Type*} [CommRing R] [IsDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {n : ℕ} (hn : 0 < n)
    (B : LinearMap.BilinForm ℤ R) (Nm : R → ℤ) (hpos : ∀ x, 0 ≤ B x x)
    (hNm : ∀ x, (Ideal.span {x}).cardQuot = (Nm x).natAbs)
    (hmeans : ∀ x, Nm x ^ 2 * (n : ℤ) ^ n ≤ B x x ^ n)
    (M : ℕ) (hsmall : ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ M → P.IsPrincipal)
    (L₀ : ℕ) (levels : List (ℕ × ℕ)) (hchain : ChainW n M L₀ levels)
    (hcount : ∀ e ∈ levels, ∃ X : Finset R,
      (e.1 : ℤ) * e.2 < ∑ x ∈ X, ((e.1 : ℤ) - B x x) + e.1)
    (hM : L₀ ≤ M + 1) (Bd : ℕ) (hB : ∃ e ∈ levels, Bd < e.2) :
    ∀ P : Ideal R, P.IsMaximal → P.cardQuot ≤ Bd → P.IsPrincipal := by
  intro P hP hPB
  by_cases hPM : P.cardQuot ≤ M
  · exact hsmall P hP hPM
  by_cases hP0 : P = ⊥
  · rw [hP0]
    exact bot_isPrincipal
  obtain ⟨e, he, hBe⟩ := hB
  exact isPrincipal_of_wlevels hn B Nm hpos hNm hmeans M hsmall L₀ levels hchain hcount P
    hP0 (by omega) ⟨e, he, lt_of_le_of_lt hPB hBe⟩

/-! ### Part E: the weight of the short vectors for the form `Tf n`, for every `n` -/

/-- The value of `Tf` at `y + k (1, …, 1)` when `sq y = a`, `sm y = s`, with `s = j − lo` and
`k = i − K`: `t = (2 n + 1) a − 2 s² + 2 k s + n k²`. -/
def tval (n lo K a j i : ℕ) : ℤ :=
  (2 * (n : ℤ) + 1) * a - 2 * ((j : ℤ) - lo) ^ 2 + 2 * ((i : ℤ) - K) * ((j : ℤ) - lo)
    + n * ((i : ℤ) - K) ^ 2

/-- `sumRec m f = f 0 + f 1 + … + f (m − 1)`, written with the recursor of the natural
numbers itself.  The same function as `sumTo`; the kernel runs it about three times faster
(one step of the recursor and one application for each term; measured: 6 µs a term against
19 µs for `sumTo`).  Only the kernel evaluates it. -/
noncomputable def sumRec (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) m

theorem sumRec_eq (m : ℕ) (f : ℕ → ℕ) : sumRec m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- The weight `(ρ − t)⁺` (the positive part) for `t = tval n lo K a j i`, in natural numbers:
the terms of `ρ − t` with a plus sign are collected in the first argument of the subtraction,
those with a minus sign in the second, `|k|` is `(i − K) + (K − i)` and `|s|` is
`(j − lo) + (lo − j)` with the subtraction of natural numbers; the subtraction of natural
numbers gives `0` when `t ≥ ρ`.  All operations are written as `Nat.add`, `Nat.mul`, …: the
kernel needs about ten times longer for `+`, `*`, `-` (it has to unfold the instances). -/
def wTerm (n lo K a j ρ i : ℕ) : ℕ :=
  Nat.sub
    (Nat.add
      (Nat.add (Nat.add ρ (Nat.mul 2 (Nat.pow (Nat.add (Nat.sub j lo) (Nat.sub lo j)) 2)))
        (Nat.mul (Nat.mul 2 K) j))
      (Nat.mul i (Nat.mul 2 lo)))
    (Nat.add
      (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 2 n) 1) a) (Nat.mul (Nat.mul 2 K) lo))
        (Nat.mul n (Nat.pow (Nat.add (Nat.sub i K) (Nat.sub K i)) 2)))
      (Nat.mul i (Nat.mul 2 j)))

theorem natSub_cast (A B : ℕ) (ρ t : ℤ) (h : (A : ℤ) - B = ρ - t) :
    ((A - B : ℕ) : ℤ) = if t < ρ then ρ - t else 0 := by
  split_ifs <;> omega

theorem natAbsSub_sq (i K : ℕ) : (((i - K + (K - i) : ℕ) : ℤ)) ^ 2 = ((i : ℤ) - K) ^ 2 := by
  rcases le_total i K with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]
    ring
  · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]

theorem wTerm_cast (n lo K a j ρ i : ℕ) :
    ((wTerm n lo K a j ρ i : ℕ) : ℤ) =
      if tval n lo K a j i < ρ then (ρ : ℤ) - tval n lo K a j i else 0 := by
  have e1 := natAbsSub_sq i K
  have e2 := natAbsSub_sq j lo
  have e3 : wTerm n lo K a j ρ i =
      (ρ + 2 * (j - lo + (lo - j)) ^ 2 + 2 * K * j + i * (2 * lo)) -
        ((2 * n + 1) * a + 2 * K * lo + n * (i - K + (K - i)) ^ 2 + i * (2 * j)) := rfl
  rw [e3]
  refine natSub_cast _ _ _ _ ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at e1 e2 ⊢
  rw [e1, e2, tval]
  push_cast
  ring

/-- The sum of the weights `(ρ − t)⁺` over `k = i − K`, `i ≤ 2 K`: the sum of `wTerm` over
`i`, with the two parts of `wTerm` that do not depend on `i` taken out of the sum (the kernel
evaluates a closed term once and remembers its value). -/
noncomputable def kWeight (n lo K a j ρ : ℕ) : ℕ :=
  (fun P Q => sumRec (Nat.add (Nat.mul 2 K) 1) fun i =>
      Nat.sub (Nat.add P (Nat.mul i (Nat.mul 2 lo)))
        (Nat.add (Nat.add Q (Nat.mul n (Nat.pow (Nat.add (Nat.sub i K) (Nat.sub K i)) 2)))
          (Nat.mul i (Nat.mul 2 j))))
    (Nat.add (Nat.add ρ (Nat.mul 2 (Nat.pow (Nat.add (Nat.sub j lo) (Nat.sub lo j)) 2)))
      (Nat.mul (Nat.mul 2 K) j))
    (Nat.add (Nat.mul (Nat.add (Nat.mul 2 n) 1) a) (Nat.mul (Nat.mul 2 K) lo))

theorem kWeight_eq (n lo K a j ρ : ℕ) :
    kWeight n lo K a j ρ = ∑ i ∈ Finset.range (2 * K + 1), wTerm n lo K a j ρ i :=
  sumRec_eq (2 * K + 1) fun i => wTerm n lo K a j ρ i

theorem kWeight_cast (n lo K a j ρ : ℕ) :
    ((kWeight n lo K a j ρ : ℕ) : ℤ) =
      ∑ i ∈ (Finset.range (2 * K + 1)).filter (fun i => tval n lo K a j i < ρ),
        ((ρ : ℤ) - tval n lo K a j i) := by
  rw [kWeight_eq, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => wTerm_cast n lo K a j ρ i

/-- A test that costs a few operations: if `ρ + 3 s² ≤ (2 n + 1) a` (`s = j − lo`), then
`t ≥ ρ` for all `k`, since `t = (2 n + 1) a − 2 s² + 2 k s + n k²` and
`s² + 2 k s + n k² ≥ (s + k)² ≥ 0`; so `kWeight` is `0` and need not be evaluated. -/
def wSkip (n lo a j ρ : ℕ) : Bool :=
  Nat.ble (Nat.add ρ (Nat.mul 3 (Nat.pow (Nat.add (Nat.sub j lo) (Nat.sub lo j)) 2)))
    (Nat.mul (Nat.add (Nat.mul 2 n) 1) a)

theorem kWeight_eq_zero_of_wSkip {n lo a j ρ : ℕ} (K : ℕ) (hn : 0 < n)
    (hs : wSkip n lo a j ρ = true) : kWeight n lo K a j ρ = 0 := by
  have h1 : ρ + 3 * (j - lo + (lo - j)) ^ 2 ≤ (2 * n + 1) * a := Nat.le_of_ble_eq_true hs
  have h2 : (ρ : ℤ) + 3 * ((j : ℤ) - lo) ^ 2 ≤ (2 * n + 1) * a := by
    rw [← natAbsSub_sq j lo]
    exact_mod_cast h1
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  rw [kWeight_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h3 : ¬ tval n lo K a j i < ρ := by
    rw [not_lt, tval]
    nlinarith [sq_nonneg ((j : ℤ) - lo + ((i : ℤ) - K)),
      mul_nonneg (sub_nonneg.2 hn') (sq_nonneg ((i : ℤ) - K))]
  have h4 := wTerm_cast n lo K a j ρ i
  simp only [h3, ↓reduceIte] at h4
  exact_mod_cast h4

/-- The digit of the row `row` that counts the vectors with sum `j − lo`: the digit at the
place `n V + j − lo`, and `0` if `lo > n V + j` (no vector of the box has a sum below
`−n V`). -/
def fibreDigit (row n lo V w j : ℕ) : ℕ :=
  bif Nat.ble lo (Nat.add (Nat.mul n V) j) then
    digitAt row w (Nat.sub (Nat.add (Nat.mul n V) j) lo)
  else 0

/-- `fibreDigit` of the row `a` of `theta ^ n` is the number of vectors in the box with sum
of squares `a` and sum `j − lo`. -/
theorem fibreDigit_eq {n V W w : ℕ} (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W)
    (lo a j : ℕ) :
    fibreDigit (digitAt (theta V W w ^ n) (w * W) a) n lo V w j =
      ((box n V).filter fun y => sq y = a ∧ sm y = (j : ℤ) - lo).card := by
  by_cases h : lo ≤ n * V + j
  · have hb : Nat.ble lo (n * V + j) = true := Nat.ble_eq_true_of_le h
    show (bif Nat.ble lo (n * V + j) then
      digitAt (digitAt (theta V W w ^ n) (w * W) a) w (n * V + j - lo) else 0) = _
    rw [hb, Bool.cond_true, rowDigit hw hW]
    congr 1
    refine Finset.filter_congr fun y _ => and_congr_right fun _ => ?_
    rw [Nat.cast_sub h]
    push_cast
    constructor <;> intro H <;> linarith
  · have hb : Nat.ble lo (n * V + j) = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]
      exact h
    show (bif Nat.ble lo (n * V + j) then
      digitAt (digitAt (theta V W w ^ n) (w * W) a) w (n * V + j - lo) else 0) = _
    rw [hb, Bool.cond_false, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y hy ⟨-, hsm⟩
    have h1 := neg_le_sm hy
    have h2 : ((n * V + j : ℕ) : ℤ) < lo := by exact_mod_cast not_le.1 h
    push_cast at h2
    linarith

/-- The total weight `Σ (ρ − Tf x)` of the `x ∈ ℤⁿ` of the form `x = y + k (1, …, 1)` with
`|yᵢ| ≤ V`, `Σ yᵢ² ≤ amax`, `−lo ≤ Σ yᵢ < n − lo`, `|k| ≤ K` and `Tf x < ρ`
(`exists_weighted_finset_eq`); a lower bound for the weight of all `x` with `Tf x < ρ`.

Definition, with `N = theta V W w ^ n`, `row a` = the digit `a` of `N` in base `2 ^ (w W)`,
and `d a j` = the digit `n V + j − lo` of `row a` in base `2 ^ w` (`fibreDigit`):

    weightLB = Σ_{a = 0}^{amax} Σ_{j = 0}^{n − 1} d a j · kWeight n lo K a j ρ,

where `kWeight n lo K a j ρ` is the sum over `i ≤ 2 K` of the positive part of `ρ − t`,
`t = (2 n + 1) a − 2 s² + 2 k s + n k²` with `s = j − lo` and `k = i − K` (`wTerm`).  This is
`weightLB_eq`.  The function below gives the same number with less work: if `wSkip` says that
`t ≥ ρ` for all `k`, nothing is evaluated for that `(a, j)`, not even the digit (so a row `a`
in which this holds for all `j` is never cut out of `N`); if `d a j = 0`, `kWeight` is not
evaluated.

Cost of one evaluation in the kernel: one power of a large number (`theta ^ n`), a shift and
a mask of that number for each row that is used, a shift and a mask of the row for each
`(a, j)` that is not skipped, and for each nonzero digit `2 K + 1` terms of `kWeight` (about
ten operations on small numbers each).  Within one declaration the kernel computes the power
and the rows once, whatever the number of values of `ρ` (it remembers the value of a closed
term), so a list of levels should be checked in few declarations.  Measured with
`decide +kernel`:

* `n = 20`, `lo = 9`, `V = 6`, `K = 10`, `W = 241`, `w = 80`, `amax = 44` (a number of
  14 million binary digits; the power alone takes 0.06 s): 0.12 s for `ρ = 392` (value
  38569160472), 0.27 s for `ρ = 1637` (value 253041666710404459); a list of 469 levels with
  `392 ≤ ρ ≤ 1637` in five declarations: 56 s (0.07 s a level at the lower end, 0.19 s at
  the upper end);
* `n = 21`, `lo = 10`, `V = 7`, `K = 10`, `W = 295`, `w = 96`, `amax = 52` (30 million binary
  digits; the power alone takes 0.2 s): 0.29 s for `ρ = 445` (value 160537565245), 0.54 s
  for `ρ = 2075` (value 7846527567171208289); a list of 545 levels with `445 ≤ ρ ≤ 2075` in
  six declarations: 75 s.

The four values are the exact weights `Σ_{Tf x < ρ} (ρ − Tf x)` over all `x ∈ ℤⁿ` (computed
independently by `experiments/path_ac_blichfeldt.py`): with these arguments nothing is cut
off. -/
noncomputable def weightLB (n lo V K W w amax ρ : ℕ) : ℕ :=
  sumRec (Nat.add amax 1) fun a =>
    (fun row => sumRec n fun j =>
      bif wSkip n lo a j ρ then 0 else
        (fun d => bif Nat.beq d 0 then 0 else Nat.mul d (kWeight n lo K a j ρ))
          (fibreDigit row n lo V w j))
      (digitAt (Nat.pow (theta V W w) n) (Nat.mul w W) a)

theorem weightLB_eq (n lo V K W w amax ρ : ℕ) :
    weightLB n lo V K W w amax ρ =
      ∑ a ∈ Finset.range (amax + 1), ∑ j ∈ Finset.range n,
        fibreDigit (digitAt (theta V W w ^ n) (w * W) a) n lo V w j *
          kWeight n lo K a j ρ := by
  rw [weightLB, sumRec_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  show sumRec _ _ = _
  rw [sumRec_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  show (bif wSkip n lo a j ρ then 0 else
    bif Nat.beq (fibreDigit (digitAt (theta V W w ^ n) (w * W) a) n lo V w j) 0
      then 0 else _ * _) = _
  cases hs : wSkip n lo a j ρ
  · show (bif Nat.beq (fibreDigit (digitAt (theta V W w ^ n) (w * W) a) n lo V w j) 0
      then 0 else _ * _) = _
    cases fibreDigit (digitAt (theta V W w ^ n) (w * W) a) n lo V w j with
    | zero => exact (Nat.zero_mul _).symm
    | succ d => rfl
  · rw [kWeight_eq_zero_of_wSkip K (Nat.zero_lt_of_lt (Finset.mem_range.1 hj)) hs,
      Nat.mul_zero]
    rfl

/-- The vectors `x = y + k (1, …, 1)` with `|yᵢ| ≤ V`, `Σ yᵢ² ≤ amax`,
`−lo ≤ Σ yᵢ < n − lo`, `|k| ≤ K` and `Tf x < ρ` form a finite set whose weight
`Σ (ρ − Tf x)` is exactly `weightLB n lo V K W w amax ρ`.  For every `n` and every `lo`: the
sums of the `y` lie in a window of `n` consecutive whole numbers, so `y` and `k` are
determined by `y + k`. -/
theorem exists_weighted_finset_eq (n lo V K W w amax ρ : ℕ)
    (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W) :
    ∃ X : Finset (Fin n → ℤ), (∀ x ∈ X, Tf n x < ρ) ∧
      ∑ x ∈ X, ((ρ : ℤ) - Tf n x) = (weightLB n lo V K W w amax ρ : ℕ) := by
  classical
  let F : ℕ × ℕ → Finset (Fin n → ℤ) := fun p =>
    (box n V).filter fun y => sq y = p.1 ∧ sm y = (p.2 : ℤ) - lo
  let G : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.range (2 * K + 1)).filter fun i => tval n lo K p.1 p.2 i < ρ
  let S : Finset (Σ _ : ℕ × ℕ, (Fin n → ℤ) × ℕ) :=
    (Finset.range (amax + 1) ×ˢ Finset.range n).sigma fun p => F p ×ˢ G p
  let g : (Σ _ : ℕ × ℕ, (Fin n → ℤ) × ℕ) → Fin n → ℤ := fun z i => z.2.1 i + ((z.2.2 : ℤ) - K)
  have hmem : ∀ (a j : ℕ) (y : Fin n → ℤ) (i : ℕ), (⟨(a, j), y, i⟩ : Σ _ : ℕ × ℕ, _) ∈ S →
      j < n ∧ sq y = a ∧ sm y = (j : ℤ) - lo ∧ tval n lo K a j i < ρ := by
    intro a j y i hz
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hz
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
    obtain ⟨-, h5, h6⟩ := Finset.mem_filter.1 h3
    exact ⟨Finset.mem_range.1 (Finset.mem_product.1 h1).2, h5, h6, (Finset.mem_filter.1 h4).2⟩
  -- the value of `Tf` on the fibre `(a, j)`
  have hT : ∀ (a j : ℕ) (y : Fin n → ℤ) (i : ℕ), sq y = a → sm y = (j : ℤ) - lo →
      Tf n (fun t => y t + ((i : ℤ) - K)) = tval n lo K a j i := by
    intro a j y i hsq hsm
    rw [Tf_add_const, Tf, hsq, hsm, tval]
  have hinj : Set.InjOn g S := by
    rintro ⟨⟨a, j⟩, y, i⟩ hz ⟨⟨a', j'⟩, y', i'⟩ hz' heq
    obtain ⟨hj, hsq, hsm, -⟩ := hmem _ _ _ _ hz
    obtain ⟨hj', hsq', hsm', -⟩ := hmem _ _ _ _ hz'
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
  · intro x hx
    obtain ⟨⟨⟨a, j⟩, y, i⟩, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨-, hsq, hsm, hlt⟩ := hmem _ _ _ _ hz
    change Tf n (fun t => y t + ((i : ℤ) - K)) < ρ
    rw [hT a j y i hsq hsm]
    exact hlt
  · rw [Finset.sum_image hinj, Finset.sum_sigma, Finset.sum_product, weightLB_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product, Nat.cast_mul, fibreDigit_eq hw hW, kWeight_cast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨-, hsq, hsm⟩ := Finset.mem_filter.1 hy
    show (ρ : ℤ) - Tf n (fun t => y t + ((i : ℤ) - K)) = _
    rw [hT a j y i hsq hsm]

/-- There is a finite set of vectors with `Tf < ρ` and weight at least
`weightLB n lo V K W w amax ρ`.  The window of the sums of `y` is `−lo ≤ Σ yᵢ ≤ hi`; the
hypothesis `lo + hi + 1 = n` is there to say so, the proof does not use it. -/
theorem exists_weighted_finset (n lo hi V K W w amax ρ : ℕ) (_hn : lo + hi + 1 = n)
    (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W) :
    ∃ X : Finset (Fin n → ℤ), (∀ x ∈ X, Tf n x < ρ) ∧
      (weightLB n lo V K W w amax ρ : ℤ) ≤ ∑ x ∈ X, ((ρ : ℤ) - Tf n x) := by
  obtain ⟨X, hX, hsum⟩ := exists_weighted_finset_eq n lo V K W w amax ρ hw hW
  exact ⟨X, hX, hsum.ge⟩

/-- The same for a list of levels `(ρ, L)` with `ρ L < weightLB … ρ + ρ`, in the form of the
hypothesis `hcount` of `isPrincipal_of_wlevels` (with the bound `Tf x < ρ` in addition). -/
theorem exists_weighted_finset_of_levels (n lo hi V K W w amax : ℕ) (_hn : lo + hi + 1 = n)
    (hw : (2 * V + 1) ^ n < 2 ^ w) (hW : 2 * n * V < W) (levels : List (ℕ × ℕ))
    (hl : ∀ e ∈ levels, e.1 * e.2 < weightLB n lo V K W w amax e.1 + e.1) :
    ∀ e ∈ levels, ∃ X : Finset (Fin n → ℤ), (∀ x ∈ X, Tf n x < e.1) ∧
      (e.1 : ℤ) * e.2 < ∑ x ∈ X, ((e.1 : ℤ) - Tf n x) + e.1 := by
  intro e he
  obtain ⟨X, hX, hsum⟩ := exists_weighted_finset_eq n lo V K W w amax e.1 hw hW
  refine ⟨X, hX, ?_⟩
  rw [hsum]
  exact_mod_cast hl e he

end Fermat.Lattice

#print axioms Fermat.Lattice.exists_class_of_weight
#print axioms Fermat.Lattice.sum_sum_sub_self
#print axioms Fermat.Lattice.exists_pair_of_weight
#print axioms Fermat.Lattice.isPrincipal_of_weighted_short
#print axioms Fermat.Lattice.chainW_append
#print axioms Fermat.Lattice.isPrincipal_of_wlevels
#print axioms Fermat.Lattice.isPrincipal_maximal_of_wlevels
#print axioms Fermat.Lattice.exists_weighted_finset_eq
#print axioms Fermat.Lattice.exists_weighted_finset
#print axioms Fermat.Lattice.exists_weighted_finset_of_levels
