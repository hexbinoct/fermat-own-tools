import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cumulants of every order

`Fermat/Kummer/Cumulants.lean` writes out the cumulants `κ₁, κ₂, κ₄, κ₆, κ₈` as explicit
polynomials in the moments and proves by expansion that they are additive. That was enough for
exponent 11. For 13 one needs `κ₁₀`, for 17 `κ₁₄`, and the formulas grow fast. Here the same
fact is proved once for all orders, without formulas.

Sequences `a 0, a 1, a 2, …` in a commutative ring are multiplied by the rule of Leibniz,

  `(a ⋆ b) n = Σ_j C(n, j)·a j·b (n − j)`      (`conv`),

which is how the moments of a product behave. This product is commutative and associative, and
shifting a sequence by one place acts on it like a derivative: `conv_succ`.

For a sequence `μ` with `μ 0 = 1` the cumulants are the sequence `k = cum μ` determined by

  `μ (n + 1) = Σ_j C(n, j)·k j·μ (n − j)`      (`cum_spec`),

so `cum μ n` is the cumulant of order `n + 1`. (In the language of generating functions `k` is
the logarithmic derivative of `μ`; no generating functions and no division are used here.)

**Result** (`cum_conv`, and `cum_add_of_leibniz` for sequences known only up to some index):
`cum (a ⋆ b) = cum a + cum b`.

Proof: `k = cum a + cum b` satisfies the defining relation for `a ⋆ b`, by the derivative rule
and associativity, and the relation determines `k`.

This is classical (the cumulants of Thiele, 1889; in this use, Kummer's logarithmic
derivatives, 1847–1852). The arrangement without generating functions was made here.
-/

open Finset

namespace Fermat.Kummer

section Conv

variable {R : Type*} [CommRing R]

/-- The product of two sequences by the rule of Leibniz. -/
def conv (a b : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n + 1), (n.choose j : R) * a j * b (n - j)

theorem conv_comm (a b : ℕ → R) : conv a b = conv b a := by
  funext n
  unfold conv
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by have := mem_range.mp hj; omega
  have e : n + 1 - 1 - j = n - j := by omega
  rw [e, Nat.choose_symm hj', Nat.sub_sub_self hj']
  ring

theorem conv_add_left (a a' b : ℕ → R) : conv (a + a') b = conv a b + conv a' b := by
  funext n
  simp only [conv, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem conv_assoc (a b c : ℕ → R) : conv (conv a b) c = conv a (conv b c) := by
  funext n
  let F : ℕ → ℕ → R := fun i j =>
    ((n.choose (i + j) : R) * ((i + j).choose i : R)) * a i * b j * c (n - (i + j))
  have h1 : conv (conv a b) c n = ∑ m ∈ range (n + 1), ∑ i ∈ range (m + 1), F i (m - i) := by
    unfold conv
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have e : i + (m - i) = m := by have := mem_range.mp hi; omega
    simp only [F, e]
    ring
  rw [h1, sum_range_diag_flip (n + 1) F]
  simp only [F]
  unfold conv
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by have := mem_range.mp hi; omega
  have e : n + 1 - i = n - i + 1 := by omega
  rw [mul_sum, e]
  refine sum_congr rfl fun j _ => ?_
  have hc : (n.choose (i + j) : R) * ((i + j).choose i : R) =
      (n.choose i : R) * ((n - i).choose j : R) := by
    have h := Nat.choose_mul (n := n) (k := i + j) (s := i) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    rw [← Nat.cast_mul, ← Nat.cast_mul, h]
  rw [hc, Nat.sub_sub]
  ring

/-- Shifting by one place is a derivative for the product. -/
theorem conv_succ (a b : ℕ → R) (n : ℕ) :
    conv a b (n + 1) = conv (fun i => a (i + 1)) b n + conv a (fun i => b (i + 1)) n := by
  have h := Finset.sum_antidiagonal_choose_succ_mul (fun i j => a i * b j) n
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((n + 1).choose i : R) * (a i * b j)),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.choose i : R) * (a i * b (j + 1))),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.choose j : R) * (a (i + 1) * b j))]
    at h
  have e1 : conv a b (n + 1) =
      ∑ k ∈ range (n + 1).succ, ((n + 1).choose k : R) * (a k * b (n + 1 - k)) :=
    sum_congr rfl fun _ _ => by ring
  have e2 : conv a (fun i => b (i + 1)) n =
      ∑ k ∈ range n.succ, (n.choose k : R) * (a k * b (n - k + 1)) :=
    sum_congr rfl fun _ _ => by ring
  have e3 : conv (fun i => a (i + 1)) b n =
      ∑ k ∈ range n.succ, (n.choose (n - k) : R) * (a (k + 1) * b (n - k)) :=
    sum_congr rfl fun k hk => by
      have hk' : k ≤ n := by have := mem_range.mp hk; omega
      rw [Nat.choose_symm hk']
      ring
  rw [e1, e2, e3, h, add_comm]

end Conv

section Cum

variable {R : Type*} [CommRing R]

/-- The cumulants of a sequence of moments: `cum μ n` is the cumulant of order `n + 1`. -/
def cum (μ : ℕ → R) (n : ℕ) : R :=
  μ (n + 1) - ∑ j : Fin n, (n.choose j : R) * cum μ j * μ (n - j)

theorem cum_eq (μ : ℕ → R) (n : ℕ) :
    cum μ n = μ (n + 1) - ∑ j ∈ range n, (n.choose j : R) * cum μ j * μ (n - j) := by
  rw [cum, Fin.sum_univ_eq_sum_range (fun j => (n.choose j : R) * cum μ j * μ (n - j)) n]

/-- The relation that defines the cumulants. -/
theorem cum_spec (μ : ℕ → R) (h0 : μ 0 = 1) (n : ℕ) : μ (n + 1) = conv (cum μ) μ n := by
  unfold conv
  rw [sum_range_succ, cum_eq μ n, Nat.choose_self, Nat.sub_self, h0]
  push_cast
  ring

/-- The defining relation has only one solution. -/
theorem conv_unique {k k' c : ℕ → R} (h0 : c 0 = 1) (N : ℕ)
    (h : ∀ n ≤ N, conv k c n = conv k' c n) : ∀ n ≤ N, k n = k' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h' := h n hn
    unfold conv at h'
    rw [sum_range_succ, sum_range_succ, Nat.choose_self, Nat.sub_self, h0] at h'
    have hs : ∑ j ∈ range n, (n.choose j : R) * k j * c (n - j) =
        ∑ j ∈ range n, (n.choose j : R) * k' j * c (n - j) :=
      sum_congr rfl fun j hj => by
        have hj' := mem_range.mp hj
        rw [ih j hj' (by omega)]
    rw [hs] at h'
    push_cast at h'
    linear_combination h'

/-- The cumulant of order `n + 1` depends only on the moments up to order `n + 1`. -/
theorem cum_congr {μ μ' : ℕ → R} (N : ℕ) (h : ∀ i ≤ N + 1, μ i = μ' i) :
    ∀ n ≤ N, cum μ n = cum μ' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [cum_eq μ n, cum_eq μ' n, h (n + 1) (by omega)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [ih j hj' (by omega), h (n - j) (by omega)]

/-- **Cumulants are additive**: the cumulants of a product of two sequences are the sums of
their cumulants. -/
theorem cum_conv (a b : ℕ → R) (ha : a 0 = 1) (hb : b 0 = 1) (n : ℕ) :
    cum (conv a b) n = cum a n + cum b n := by
  have hc0 : conv a b 0 = 1 := by simp [conv, ha, hb]
  refine conv_unique (k := cum (conv a b)) (k' := cum a + cum b) hc0 n (fun m _ => ?_) n le_rfl
  rw [← cum_spec _ hc0 m, conv_succ]
  have ea : (fun i => a (i + 1)) = conv (cum a) a := funext (cum_spec a ha)
  have eb : (fun i => b (i + 1)) = conv (cum b) b := funext (cum_spec b hb)
  rw [ea, eb, conv_add_left, conv_assoc, conv_comm a (conv (cum b) b), conv_assoc,
    conv_comm b a, Pi.add_apply]

/-- Additivity when the rule of Leibniz is known only up to index `N + 1`. -/
theorem cum_add_of_leibniz {a b c : ℕ → R} (ha : a 0 = 1) (hb : b 0 = 1) (N : ℕ)
    (hc : ∀ k ≤ N + 1, c k = ∑ j ∈ range (k + 1), (k.choose j : R) * a j * b (k - j)) :
    ∀ n ≤ N, cum c n = cum a n + cum b n := fun n hn => by
  rw [cum_congr (μ' := conv a b) N hc n hn, cum_conv a b ha hb]

/-- If the moments of orders `1, …, N + 1` vanish, so do the cumulants. -/
theorem cum_eq_zero {μ : ℕ → R} (N : ℕ) (h : ∀ i, 1 ≤ i → i ≤ N + 1 → μ i = 0) :
    ∀ n ≤ N, cum μ n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [cum_eq μ n, h (n + 1) (by omega) (by omega), zero_sub, neg_eq_zero]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [ih j hj' (by omega), mul_zero, zero_mul]

/-- Cumulants can be checked instead of computed: a sequence `v` that satisfies the defining
relation up to `N` is the sequence of cumulants up to `N`. -/
theorem cum_eq_of_cert {μ v : ℕ → R} (h0 : μ 0 = 1) (N : ℕ)
    (h : ∀ n ≤ N, μ (n + 1) = ∑ j ∈ range (n + 1), (n.choose j : R) * v j * μ (n - j)) :
    ∀ n ≤ N, cum μ n = v n :=
  conv_unique h0 N fun n hn => by
    rw [← cum_spec μ h0 n, h n hn]
    rfl

end Cum

end Fermat.Kummer

#print axioms Fermat.Kummer.cum_conv
