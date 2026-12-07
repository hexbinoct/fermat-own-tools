import Fermat.Zeta11.KnownUnits
import Fermat.Zeta11.RealUnits

/-!
# The real numbers inside the ten-component numbers

A ten-component number is *real* if `ζ ↦ ζ⁻¹` does not change it. The real numbers are exactly
the whole-number combinations of `t_k = ζ^k + ζ^(-k)`, `k = 1, …, 5`, that is, the quintuples of
`Fermat/Zeta11/RealUnits.lean`. This file writes the passage from quintuples to ten components
as a ring homomorphism `ofR5`, shows that it is one-to-one and reaches every real number, and
carries the theorem on units across: **a real unit of the ten-component numbers is
`± η₂^a η₃^b η₄^c η₅^d`** (`real_unit_form`).
-/

namespace Fermat.Zeta11

namespace Z11

/-- A quintuple `x₁t₁ + … + x₅t₅` as a ten-component number (`t_k = ζ^k + ζ^(11−k)`, and
`ζ¹⁰ = −1 − ζ − … − ζ⁹`). -/
def ofR5 : R5 →+* Z11 where
  toFun x := ⟨-x.x1, 0, x.x2 - x.x1, x.x3 - x.x1, x.x4 - x.x1, x.x5 - x.x1, x.x5 - x.x1, x.x4 - x.x1, x.x3 - x.x1, x.x2 - x.x1⟩
  map_one' := by decide +kernel
  map_zero' := by decide +kernel
  map_add' x y := by
    ext <;> simp only [add_a0, add_a1, add_a2, add_a3, add_a4, add_a5, add_a6, add_a7, add_a8, add_a9, R5.add_x1, R5.add_x2, R5.add_x3, R5.add_x4, R5.add_x5] <;> ring
  map_mul' x y := by
    ext <;> simp only [mul_a0, mul_a1, mul_a2, mul_a3, mul_a4, mul_a5, mul_a6, mul_a7, mul_a8, mul_a9, R5.mul_x1, R5.mul_x2, R5.mul_x3, R5.mul_x4, R5.mul_x5] <;> ring

theorem ofR5_a0 (x : R5) : (ofR5 x).a0 = -x.x1 := rfl
theorem ofR5_a1 (x : R5) : (ofR5 x).a1 = 0 := rfl
theorem ofR5_a2 (x : R5) : (ofR5 x).a2 = x.x2 - x.x1 := rfl
theorem ofR5_a3 (x : R5) : (ofR5 x).a3 = x.x3 - x.x1 := rfl
theorem ofR5_a4 (x : R5) : (ofR5 x).a4 = x.x4 - x.x1 := rfl
theorem ofR5_a5 (x : R5) : (ofR5 x).a5 = x.x5 - x.x1 := rfl
theorem ofR5_a6 (x : R5) : (ofR5 x).a6 = x.x5 - x.x1 := rfl
theorem ofR5_a7 (x : R5) : (ofR5 x).a7 = x.x4 - x.x1 := rfl
theorem ofR5_a8 (x : R5) : (ofR5 x).a8 = x.x3 - x.x1 := rfl
theorem ofR5_a9 (x : R5) : (ofR5 x).a9 = x.x2 - x.x1 := rfl

/-- The image of a quintuple is real. -/
theorem conj_ofR5 (x : R5) : conj (ofR5 x) = ofR5 x := by
  ext <;> simp only [conj_a0, conj_a1, conj_a2, conj_a3, conj_a4, conj_a5, conj_a6, conj_a7, conj_a8, conj_a9, ofR5_a0, ofR5_a1, ofR5_a2, ofR5_a3, ofR5_a4, ofR5_a5, ofR5_a6, ofR5_a7, ofR5_a8, ofR5_a9] <;> ring

/-- Every real number comes from a quintuple. -/
theorem exists_ofR5 {y : Z11} (h : conj y = y) : ∃ x : R5, ofR5 x = y := by
  have h0 := congrArg Z11.a0 h
  have h1 := congrArg Z11.a1 h
  have h2 := congrArg Z11.a2 h
  have h3 := congrArg Z11.a3 h
  have h4 := congrArg Z11.a4 h
  have h5 := congrArg Z11.a5 h
  have h6 := congrArg Z11.a6 h
  have h7 := congrArg Z11.a7 h
  have h8 := congrArg Z11.a8 h
  have h9 := congrArg Z11.a9 h
  simp only [conj_a0, conj_a1, conj_a2, conj_a3, conj_a4, conj_a5, conj_a6, conj_a7, conj_a8, conj_a9] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨⟨-y.a0, y.a2 - y.a0, y.a3 - y.a0, y.a4 - y.a0, y.a5 - y.a0⟩, ?_⟩
  ext <;> simp only [ofR5_a0, ofR5_a1, ofR5_a2, ofR5_a3, ofR5_a4, ofR5_a5, ofR5_a6, ofR5_a7, ofR5_a8, ofR5_a9] <;> omega

theorem ofR5_injective : Function.Injective ofR5 := by
  intro x y h
  have h0 := congrArg Z11.a0 h
  have h2 := congrArg Z11.a2 h
  have h3 := congrArg Z11.a3 h
  have h4 := congrArg Z11.a4 h
  have h5 := congrArg Z11.a5 h
  simp only [ofR5_a0, ofR5_a2, ofR5_a3, ofR5_a4, ofR5_a5] at h0 h2 h3 h4 h5
  ext <;> omega

/-- The same map on units. -/
def ofR5U : R5ˣ →* Z11ˣ := Units.map ofR5.toMonoidHom

theorem ofR5U_val (w : R5ˣ) : ((ofR5U w : Z11ˣ) : Z11) = ofR5 (w : R5) := rfl

theorem ofR5U_e2 : ofR5U R5.e2 = eta2 := Units.ext (by decide +kernel)
theorem ofR5U_e3 : ofR5U R5.e3 = eta3 := Units.ext (by decide +kernel)
theorem ofR5U_e4 : ofR5U R5.e4 = eta4 := Units.ext (by decide +kernel)
theorem ofR5U_e5 : ofR5U R5.e5 = eta5 := Units.ext (by decide +kernel)
theorem ofR5U_neg_one : ofR5U (-1) = -1 := Units.ext (by decide +kernel)

/-- The inverse of a real unit is real. -/
theorem conj_inv_of_real (r : Z11ˣ) (hr : conj (r : Z11) = r) :
    conj ((r⁻¹ : Z11ˣ) : Z11) = (r⁻¹ : Z11ˣ) := by
  have h1 : conj ((r⁻¹ : Z11ˣ) : Z11) * (r : Z11) = 1 := by
    rw [← hr, ← map_mul, Units.inv_mul, map_one]
  calc conj ((r⁻¹ : Z11ˣ) : Z11) = conj ((r⁻¹ : Z11ˣ) : Z11) * ((r : Z11) * ((r⁻¹ : Z11ˣ) : Z11)) := by
        rw [Units.mul_inv, mul_one]
    _ = (r⁻¹ : Z11ˣ) := by rw [← mul_assoc, h1, one_mul]

/-- **A real unit of the ten-component numbers is `± η₂^a η₃^b η₄^c η₅^d`.** -/
theorem real_unit_form (r : Z11ˣ) (hr : conj (r : Z11) = r) :
    ∃ (s : Z11ˣ) (a b c d : ℤ), (s = 1 ∨ s = -1) ∧
      r = s * eta2 ^ a * eta3 ^ b * eta4 ^ c * eta5 ^ d := by
  obtain ⟨x, hx⟩ := exists_ofR5 hr
  obtain ⟨x', hx'⟩ := exists_ofR5 (conj_inv_of_real r hr)
  have hxx : x * x' = 1 := by
    apply ofR5_injective
    rw [map_mul, hx, hx', Units.mul_inv, map_one]
  let w : R5ˣ := ⟨x, x', hxx, by rw [mul_comm]; exact hxx⟩
  have hw : ofR5U w = r := Units.ext hx
  obtain ⟨s, a, b, c, d, hs, e⟩ := R5.real_unit_eq w
  refine ⟨ofR5U s, a, b, c, d, ?_, ?_⟩
  · rcases hs with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr ofR5U_neg_one
  · rw [← hw, e, map_mul, map_mul, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow,
      ofR5U_e2, ofR5U_e3, ofR5U_e4, ofR5U_e5]

end Z11

end Fermat.Zeta11

#print axioms Fermat.Zeta11.Z11.real_unit_form
