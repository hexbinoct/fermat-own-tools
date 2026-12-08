import Fermat.Kummer.RealPrincipalPrime

/-!
# A principal prime of the real numbers above `q`: odd order, any degree

`Fermat/Kummer/RealPrincipalPrime.lean` has two certificates for a principal prime of `𝓞 K⁺`
above `q`: type 1 for `q` of even order modulo `p`, type 2 for `q ≡ 1`. This file is type 2 for
any odd order `f` (type 3 in the generated files). It is needed at exponent 31, where 2 has
order 5 and 5 has order 3.

`g` is a monic factor of degree `f` of the cyclotomic polynomial modulo `q`, with coefficient
list `L`. The conjugate of `g(ζ)` is `g(1/ζ)`, which is a unit times the value at `ζ` of the
polynomial with the reversed list (`aeval_ofCoeffs_reverse`). So the conjugate of the prime
`(q, g(ζ))` is `(q, g̃(ζ))`, `g̃` the reversed polynomial, and the argument of type 2 applies
with `g̃` in place of `X^(p−1) − r`: the real number `A(ζ)` generates the trace of `(q, g(ζ))`
as soon as it lies in it, divides `q` and `g(ζ)·g̃(ζ)`, and `1` is a combination of `q`, `g`,
`g̃`.

Classical. Every hypothesis is an identity between polynomials with whole coefficients.
-/

namespace Fermat.Kummer

open NumberField Polynomial Ideal

theorem ofCoeffs_append_singleton (l : List ℤ) (a : ℤ) :
    ofCoeffs (l ++ [a]) = ofCoeffs l + C a * X ^ l.length := by
  induction l with
  | nil => simp [ofCoeffs]
  | cons b l ih =>
    simp only [List.cons_append, ofCoeffs, ih, List.length_cons]
    ring

/-- The polynomial with the reversed coefficient list, at `z`, is `z^(n−1)` times the
polynomial at `1/z` (written without division). -/
theorem aeval_ofCoeffs_reverse {S : Type*} [CommRing S] {z w : S} (hzw : z * w = 1)
    (L : List ℤ) :
    aeval z (ofCoeffs L.reverse) * z = aeval w (ofCoeffs L) * z ^ L.length := by
  induction L with
  | nil => simp [ofCoeffs]
  | cons a l ih =>
    rw [List.reverse_cons, ofCoeffs_append_singleton, List.length_reverse]
    simp only [ofCoeffs, map_add, map_mul, aeval_C, map_pow, aeval_X, List.length_cons]
    linear_combination ih - aeval w (ofCoeffs l) * z ^ l.length * hzw

section CM

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation "K⁺" => maximalRealSubfield K
local notation "ι" => algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
local notation "σ" => IsCMField.ringOfIntegersComplexConj K

/-- `comap_eq_span_of_coprime` with the conjugate of `γ` known only up to a factor. -/
theorem comap_eq_span_of_coprime' {q' γ γ' : 𝓞 K} (hq' : σ q' = q') (n : 𝓞 K)
    (hγ : σ γ = n * γ') {a : 𝓞 K⁺} (hmem : ι a ∈ span {q', γ}) (hdq : ι a ∣ q')
    (hdg : ι a ∣ γ * γ') (u v w : 𝓞 K) (h1 : u * q' + v * γ + w * γ' = 1) :
    (span {q', γ}).comap ι = span {a} := by
  ext y
  rw [Ideal.mem_comap, mem_span_singleton]
  constructor
  · intro hy
    obtain ⟨x, z, hxz⟩ := mem_span_pair.mp hy
    have hc : σ x * q' + σ z * (n * γ') = ι y := by
      have := congrArg σ hxz
      rwa [map_add, map_mul, map_mul, hq', hγ, conj_realIncl] at this
    obtain ⟨e, he⟩ := hdq
    obtain ⟨e', he'⟩ := hdg
    rw [← realIncl_dvd_iff]
    refine ⟨e * (u * ι y + v * γ * σ x + w * γ' * x) + e' * (v * σ z * n + w * z), ?_⟩
    linear_combination (-(ι y)) * h1 - v * γ * hc - w * γ' * hxz
      + (u * ι y + v * γ * σ x + w * γ' * x) * he + (v * σ z * n + w * z) * he'
  · rintro ⟨c, rfl⟩
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ hmem

end CM

section Cyclotomic

variable {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

local notation "K⁺" => maximalRealSubfield K
local notation "ι" => algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
local notation "ζ'" => IsPrimitiveRoot.toInteger (IsCyclotomicExtension.zeta_spec p ℚ K)

variable (hp3 : 3 ≤ p)
include hp3

/-- **A principal prime of the real numbers above `q`, for `q` of odd order `f` modulo `p`.**
`g` (coefficient list `L`) is a monic factor of degree `f` of the cyclotomic polynomial
modulo `q`, `Lr` the reversed list. The real number `A(ζ)` with coordinates `l` divides `q` and
`g(ζ)·g̃(ζ)` and lies in `(q, g(ζ))`; and `1` is a combination of `q`, `g`, `g̃`. Then `(A)` is
a prime of the real numbers above `q`. -/
theorem exists_isPrincipal_mem_primesOver_real_conj (q : ℕ) [Fact q.Prime] (hqp : q ≠ p)
    (g h k B G Q1 Q2 s t U V W : ℤ[X]) (L Lr l : List ℤ) (hl : l.length ≤ p + 1) (hg : g.Monic)
    (f : ℕ) (hf : g.natDegree = f) (hf0 : 0 < f)
    (hord : ∀ m < f, 0 < m → (q : ZMod p) ^ m ≠ 1)
    (hL : g = ofCoeffs L) (hLr : Lr = L.reverse)
    (h1 : cyclotomic p ℤ = g * h + C (q : ℤ) * k)
    (h2 : symPoly p l * B = C (q : ℤ) + Q1 * cyclotomic p ℤ)
    (h3 : symPoly p l * G = g * ofCoeffs Lr + Q2 * cyclotomic p ℤ)
    (h4 : symPoly p l = C (q : ℤ) * s + g * t)
    (h5 : C (q : ℤ) * U + g * V + ofCoeffs Lr * W = 1) :
    ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K⁺), Submodule.IsPrincipal P := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨a, ha⟩ := exists_real_symPoly K hp3 l hl
  have h𝔓 := span_pair_mem_primesOver K q g h k hg
    (irreducible_map_of_orderOf hqp g h k hg h1 f hf hf0 hord) h1
  have hζ0 := aeval_zeta_cyclotomic (p := p) K
  have hqc : aeval ζ' (C (q : ℤ)) = (q : 𝓞 K) := by simp
  have hdq : ι a ∣ (q : 𝓞 K) := by
    refine ⟨aeval ζ' B, ?_⟩
    have := congrArg (aeval ζ') h2
    rw [map_add, map_mul, map_mul, hζ0, mul_zero, add_zero, hqc] at this
    rw [ha, this]
  have hdg : ι a ∣ aeval ζ' g * aeval ζ' (ofCoeffs Lr) := by
    refine ⟨aeval ζ' G, ?_⟩
    have := congrArg (aeval ζ') h3
    rw [map_add, map_mul, map_mul, map_mul, hζ0, mul_zero, add_zero] at this
    rw [ha, this]
  have hmem : ι a ∈ span {(q : 𝓞 K), aeval ζ' g} := by
    rw [ha, mem_span_pair]
    refine ⟨aeval ζ' s, aeval ζ' t, ?_⟩
    conv_rhs => rw [h4]
    rw [map_add, map_mul, map_mul, hqc]
    ring
  have hzw : ζ' * IsCMField.ringOfIntegersComplexConj K ζ' = 1 := by
    rw [mul_comm]
    exact conj_zeta_mul hζ
  have hconj : IsCMField.ringOfIntegersComplexConj K (aeval ζ' g) =
      (ζ' * IsCMField.ringOfIntegersComplexConj K ζ' ^ L.length) * aeval ζ' (ofCoeffs Lr) := by
    rw [map_aeval_int, hL, hLr]
    have key := aeval_ofCoeffs_reverse hzw L
    have hpw : ζ' ^ L.length * IsCMField.ringOfIntegersComplexConj K ζ' ^ L.length = 1 := by
      rw [← mul_pow, hzw, one_pow]
    linear_combination (-(IsCMField.ringOfIntegersComplexConj K ζ' ^ L.length)) * key
      - aeval (IsCMField.ringOfIntegersComplexConj K ζ') (ofCoeffs L) * hpw
  have h5' : aeval ζ' U * (q : 𝓞 K) + aeval ζ' V * aeval ζ' g
      + aeval ζ' W * aeval ζ' (ofCoeffs Lr) = 1 := by
    have := congrArg (aeval ζ') h5
    rw [map_add, map_add, map_mul, map_mul, map_mul, hqc, map_one] at this
    linear_combination this
  have hcomap := comap_eq_span_of_coprime' (K := K) (q' := (q : 𝓞 K)) (γ := aeval ζ' g)
    (γ' := aeval ζ' (ofCoeffs Lr)) (a := a) (map_natCast _ q) _ hconj hmem hdq hdg _ _ _ h5'
  refine ⟨span {a}, ?_, ⟨a, rfl⟩⟩
  rw [← hcomap]
  exact comap_mem_primesOver h𝔓

end Cyclotomic

end Fermat.Kummer

#print axioms Fermat.Kummer.exists_isPrincipal_mem_primesOver_real_conj
