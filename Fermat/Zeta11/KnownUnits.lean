import Fermat.Zeta11.Lambda

/-!
# The known units of the ten-component numbers

`ζ` and the four numbers `η_a = (ζ^a − ζ^(-a))/(ζ − ζ⁻¹)`, `a = 2, 3, 4, 5`, each with its
inverse written out. In terms of `t_k = ζ^k + ζ^(-k)`:
`η₂ = t₁`, `η₃ = 1 + t₂`, `η₄ = t₁ + t₃`, `η₅ = 1 + t₂ + t₄`.

That these, with `−1`, generate all units is proved in `Fermat/Zeta11/Units.lean`.
The inverses were computed with PARI/GP; Lean checks each product.
-/

namespace Fermat.Zeta11

namespace Z11

/-- `ζ` as a unit; its inverse is `ζ¹⁰`. -/
def zetaU : Z11ˣ :=
  ⟨ζ, ⟨-1, -1, -1, -1, -1, -1, -1, -1, -1, -1⟩, by decide +kernel, by decide +kernel⟩

/-- `η₂ = ζ + ζ⁻¹`. -/
def eta2 : Z11ˣ :=
  ⟨⟨-1, 0, -1, -1, -1, -1, -1, -1, -1, -1⟩, ⟨-1, 0, 0, -1, -1, 0, 0, -1, -1, 0⟩,
    by decide +kernel, by decide +kernel⟩

/-- `η₃ = 1 + ζ² + ζ⁻²`. -/
def eta3 : Z11ˣ :=
  ⟨⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 1, 0, 0, 0, 0, 1, 1⟩,
    by decide +kernel, by decide +kernel⟩

/-- `η₄ = ζ + ζ⁻¹ + ζ³ + ζ⁻³`. -/
def eta4 : Z11ˣ :=
  ⟨⟨-1, 0, -1, 0, -1, -1, -1, -1, 0, -1⟩, ⟨1, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩,
    by decide +kernel, by decide +kernel⟩

/-- `η₅ = 1 + ζ² + ζ⁻² + ζ⁴ + ζ⁻⁴`. -/
def eta5 : Z11ˣ :=
  ⟨⟨1, 0, 1, 0, 1, 0, 0, 1, 0, 1⟩, ⟨0, 0, 0, 0, 0, -1, -1, 0, 0, 0⟩,
    by decide +kernel, by decide +kernel⟩

theorem zetaU_val : (zetaU : Z11) = ζ := rfl

end Z11

end Fermat.Zeta11
