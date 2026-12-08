import Fermat.Seven.Triple.Euclid
import Fermat.Seven.Triple.Units
import Fermat.Kummer.RealDescent
import Fermat.Kummer.Conjugations

/-!
# Exponent 7, by the descent on triples of whole numbers

> **Theorem** (`caseII_seven_triples`, `fermatLastTheoremSeven_triples`). Case II of Fermat's
> Last Theorem holds for the exponent 7, and so does the theorem itself.

The number system is the one of `Fermat/Seven/Triple/Basic.lean`: triples of integers
`(a, b, c) = a·t₁ + b·t₂ + c·t₃` with an explicit rule of multiplication. It is built from whole
numbers only. In this file, and in the three files on triples that it rests on, there are no
real numbers, no number fields and no polynomials. The descent itself is the general one of
`Fermat/Kummer/RealDescent.lean` (`RealSetting.caseII`), which asks of a number system a list of
facts; this file proves each of them for the triples:

* unique factorisation: division with remainder, `Fermat/Seven/Triple/Euclid.lean`;
* the lemma on units: `Fermat/Seven/Triple/Units.lean` (`kummer`);
* the prime above 7: `μ = 2 − t₁ = (−3, −2, −2)`, of norm 7 (`mu_prime`), with
  `μ³ = 7·(−5, −2, −3)` and `(−5, −2, −3)` a unit (`mu_pow_three`);
* the three numbers `cⱼ = 2 − tⱼ`, each `μ` times a unit, and so is each difference
  (`c_assoc`, `c_sub`), and the factorisation
  `x⁷ + y⁷ = (x + y)·∏ⱼ ((x + y)² − cⱼ·xy)` (`factor`), which is
  `x⁷ + y⁷ = (x + y)(A³ − 7A²B + 14AB² − 7B³)`, `A = (x + y)²`, `B = xy`, together with
  `c₁ + c₂ + c₃ = 7`, `c₁c₂ + c₁c₃ + c₂c₃ = 14`, `c₁c₂c₃ = 7`;
* every number is a whole number modulo `μ` (`int_mod`), and `μ` divides a whole number only
  if 7 does (`int_dvd`);
* the size `|Nm|` and the one inequality between sizes, from the three conjugations
  `id, sh, sh²` and the trace form `T ≥ 0` (`conj3`, through
  `Fermat/Kummer/Conjugations.lean`).

Case I for 7 comes from Sophie Germain's method, as for the other exponents below 100.

All of this is classical: it is Kummer's proof for the regular prime 7 run in the real cubic
field of conductor 7, whose integers are these triples. What was worked out for this project is
the route that stays inside whole numbers. The explicit units and quotients below were computed
with `experiments/path_u_three.py` (item 8) and are checked here by `decide`.
-/

namespace Fermat.Seven.Triple

open Fermat.Kummer

/-! ### The three conjugations -/

/-- The triples with their three conjugations `id`, `sh`, `sh²`, the norm `Nm` and the trace
form `T`. -/
def conj3 : Conjugations R3 3 where
  σ := ![RingHom.id R3, sh, sh.comp sh]
  N := Nm
  norm_eq a := by
    rw [Fin.prod_univ_three]
    exact (mul_sh_sh a).symm
  tr_sq_nonneg x := ⟨T x, T_nonneg x, by
    rw [Fin.sum_univ_three]
    exact tr_sq x⟩

/-! ### The prime above 7 -/

/-- The prime above 7: `2 − t₁ = (−3, −2, −2)`. -/
def μ : R3 := 2 - t1

/-- The numbers `cⱼ = 2 − tⱼ`. -/
def c : Fin 3 → R3 := ![2 - t1, 2 - t2, 2 - t3]

theorem μ_eq : μ = ⟨-3, -2, -2⟩ := by decide

theorem Nm_μ : Nm μ = 7 := by decide

theorem Nm_two : Nm (2 : R3) = 8 := by decide

/-- A number times a number of norm `±1` is associated to it. -/
theorem associated_of_mul {x y e : R3} (he : Nm e = 1 ∨ Nm e = -1) (h : x * e = y) :
    Associated x y := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_Nm e).mpr he
  exact ⟨u, h⟩

/-- `μ` is prime: its norm is the prime 7, so it is irreducible, and every ideal is
principal. -/
theorem mu_prime : Prime μ := by
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  refine Irreducible.prime (irreducible_iff.mpr ⟨?_, ?_⟩)
  · intro h
    have := (isUnit_iff_Nm μ).mp h
    rw [Nm_μ] at this
    omega
  · intro x y hxy
    have hN : (7 : ℤ) = Nm x * Nm y := by rw [← Nm_mul, ← hxy, Nm_μ]
    rcases h7.irreducible.isUnit_or_isUnit hN with h | h
    · exact Or.inl ((isUnit_iff_Nm x).mpr (Int.isUnit_iff.mp h))
    · exact Or.inr ((isUnit_iff_Nm y).mpr (Int.isUnit_iff.mp h))

/-- `μ³ = 7·(−5, −2, −3)`, and `(−5, −2, −3)` has norm 1. -/
theorem mu_pow_three : Associated (μ ^ 3) (7 : R3) :=
  (associated_of_mul (e := ⟨-5, -2, -3⟩) (Or.inl (by decide)) (by decide)).symm

theorem c_assoc : ∀ j, Associated μ (c j) := by
  intro j
  fin_cases j
  · exact associated_of_mul (e := 1) (Or.inl (by decide)) (by decide)
  · exact associated_of_mul (e := ⟨-1, -2, -2⟩) (Or.inl (by decide)) (by decide)
  · exact associated_of_mul (e := ⟨-1, -2, -3⟩) (Or.inl (by decide)) (by decide)

theorem c_sub : ∀ i j, i ≠ j → Associated μ (c i - c j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact associated_of_mul (e := ⟨0, 1, 1⟩) (Or.inl (by decide)) (by decide)
  · exact associated_of_mul (e := ⟨0, 1, 2⟩) (Or.inr (by decide)) (by decide)
  · exact associated_of_mul (e := ⟨0, -1, -1⟩) (Or.inr (by decide)) (by decide)
  · exact absurd rfl hij
  · exact associated_of_mul (e := ⟨0, 0, 1⟩) (Or.inl (by decide)) (by decide)
  · exact associated_of_mul (e := ⟨0, -1, -2⟩) (Or.inl (by decide)) (by decide)
  · exact associated_of_mul (e := ⟨0, 0, -1⟩) (Or.inr (by decide)) (by decide)
  · exact absurd rfl hij

/-! ### The factorisation of `x⁷ + y⁷` -/

theorem c_sum : (2 - t1) + (2 - t2) + (2 - t3) = (7 : R3) := by decide

theorem c_pairs :
    (2 - t1) * (2 - t2) + (2 - t1) * (2 - t3) + (2 - t2) * (2 - t3) = (14 : R3) := by decide

theorem c_prod : (2 - t1) * (2 - t2) * (2 - t3) = (7 : R3) := by decide

/-- `x⁷ + y⁷ = (x + y)·∏ⱼ ((x + y)² − cⱼ·xy)`. -/
theorem factor (x y : R3) :
    x ^ 7 + y ^ 7 = (x + y) * ∏ j, ((x + y) ^ 2 - c j * (x * y)) := by
  rw [Fin.prod_univ_three]
  have e0 : c 0 = 2 - t1 := rfl
  have e1 : c 1 = 2 - t2 := rfl
  have e2 : c 2 = 2 - t3 := rfl
  rw [e0, e1, e2]
  linear_combination (x + y) * ((x + y) ^ 2) ^ 2 * (x * y) * c_sum -
    (x + y) * (x + y) ^ 2 * (x * y) ^ 2 * c_pairs + (x + y) * (x * y) ^ 3 * c_prod

/-! ### Whole numbers modulo `μ` -/

/-- Every number is a whole number modulo `μ`: `t_i ≡ 2`, so `x ≡ 2(a + b + c)`. -/
theorem int_mod (x : R3) : ∃ k : ℤ, μ ∣ x - k := by
  refine ⟨2 * (x.a + x.b + x.c),
    -((x.a : R3) + (x.b : R3) * ⟨-1, -2, -2⟩ + (x.c : R3) * ⟨-1, -2, -3⟩), ?_⟩
  rw [μ_eq]
  ext <;>
    simp only [sub_a, sub_b, sub_c, intCast_a, intCast_b, intCast_c, mul_a, mul_b, mul_c, neg_a,
      neg_b, neg_c, add_a, add_b, add_c] <;> ring

/-- `μ` divides a whole number only if 7 does: take norms. -/
theorem int_dvd (k : ℤ) (h : μ ∣ (k : R3)) : (7 : ℤ) ∣ k := by
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h1 := Nm_dvd h
  rw [Nm_μ, Nm_intCast] at h1
  exact h7.dvd_of_dvd_pow h1

/-! ### The descent -/

/-- The triples satisfy what the real descent asks, with `p = 7`, three components, the prime
`μ = 2 − t₁` and the size `|Nm|`. -/
theorem realSetting : RealSetting 7 3 μ c (fun x => (Nm x).natAbs) where
  prime := by norm_num
  hn := by norm_num
  two_le := by norm_num
  mu_prime := mu_prime
  assoc := by
    rw [Nat.cast_ofNat]
    exact mu_pow_three
  c_assoc := c_assoc
  c_sub := c_sub
  factor := factor
  int_mod := int_mod
  int_dvd k h := by
    rw [Nat.cast_ofNat]
    exact int_dvd k h
  kummer u h := by
    rw [Nat.cast_ofNat] at h
    exact kummer u h
  N_mul a b := by
    simp only [Nm_mul, Int.natAbs_mul]
  N_ne_zero a ha := Int.natAbs_ne_zero.mpr (Nm_ne_zero ha)
  N_add x y := conj3.natAbs_N_add_pow_le (by norm_num) (by decide : Odd 7) x y
  N_two := by
    simp only [Nm_two, Nm_μ]
    norm_num

/-- **Case II for the exponent 7**, by the descent on triples of whole numbers. -/
theorem caseII_seven_triples : CaseII 7 := realSetting.caseII

/-- **Fermat's Last Theorem for the exponent 7**, a second time: Case I by Sophie Germain's
method, Case II by the descent on triples of whole numbers. -/
theorem fermatLastTheoremSeven_triples : FermatLastTheoremFor 7 :=
  fermatLastTheoremFor_of_lt_100 (by norm_num) (by decide) (by norm_num) caseII_seven_triples

end Fermat.Seven.Triple

#print axioms Fermat.Seven.Triple.caseII_seven_triples
#print axioms Fermat.Seven.Triple.fermatLastTheoremSeven_triples
