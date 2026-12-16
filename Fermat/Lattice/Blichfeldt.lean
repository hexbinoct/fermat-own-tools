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
with `Tf < ρ` and weight exactly `weightLB`.  `weightTab` is the same function for a table
of the digits computed beforehand (`fibreTable`), for use with many values of `ρ`.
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
  push_neg at hcon
  have hf : ∀ q : R ⧸ I, ∑ x ∈ X.filter (fun x => Ideal.Quotient.mk I x = q), g x ≤ ρ :=
    fun q => hcon _ (Finset.filter_subset _ _) fun x hx y hy =>
      Ideal.Quotient.eq.1 (by rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2])
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hf q
  rw [Finset.sum_fiberwise, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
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
    rw [map_sum, LinearMap.sum_apply]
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
  push_neg at hcon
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
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hx, Finset.sum_const,
      nsmul_eq_mul] at h1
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
  | nil => exact (true_and _).symm
  | cons e t ih =>
    show _ ∧ ChainW n M e.2 (t ++ l₂) ↔ (_ ∧ ChainW n M e.2 t) ∧ ChainW n M (lastLevel e.2 t) l₂
    rw [ih e.2, and_assoc]

/-- The same for any number of pieces: `ChainWs n M L₀ [l₁, l₂, …]` says that `l₁` is a chain
from `L₀`, `l₂` a chain from where `l₁` has arrived, and so on. -/
def ChainWs (n M : ℕ) : ℕ → List (List (ℕ × ℕ)) → Prop
  | _, [] => True
  | L₀, l :: ls => ChainW n M L₀ l ∧ ChainWs n M (lastLevel L₀ l) ls

theorem chainW_flatten (n M L₀ : ℕ) (ls : List (List (ℕ × ℕ))) :
    ChainW n M L₀ ls.flatten ↔ ChainWs n M L₀ ls := by
  induction ls generalizing L₀ with
  | nil => exact Iff.rfl
  | cons l ls ih =>
    rw [List.flatten_cons, chainW_append, ih]
    exact Iff.rfl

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

end Fermat.Lattice

#print axioms Fermat.Lattice.exists_class_of_weight
#print axioms Fermat.Lattice.sum_sum_sub_self
#print axioms Fermat.Lattice.exists_pair_of_weight
#print axioms Fermat.Lattice.isPrincipal_of_weighted_short
#print axioms Fermat.Lattice.chainW_append
#print axioms Fermat.Lattice.isPrincipal_of_wlevels
#print axioms Fermat.Lattice.isPrincipal_maximal_of_wlevels
