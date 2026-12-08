import Fermat.Kummer.RealCyclotomic
import Fermat.Kummer.PrincipalPrime

/-!
# A principal prime of the real numbers above `q`, from polynomial identities

`Fermat/Kummer/PrincipalPrime.lean` certifies a principal prime above `q` in `𝓞 K = ℤ[ζ]`. The
real descent needs the same for `𝓞 K⁺`, the numbers built from `ζ + ζ⁻¹`. Nothing in Mathlib
describes `𝓞 K⁺` by a power basis, so the certificate goes through `𝓞 K`:

* the prime `𝔓 = (q, g(ζ))` of `𝓞 K` is known from a factor `g` of the cyclotomic polynomial
  modulo `q` (`span_pair_mem_primesOver`); its trace `𝔓 ∩ 𝓞 K⁺` is a prime of `𝓞 K⁺` above `q`;
* a real number is given by its coordinates `a₁, …, aₙ` on `ζ^k + ζ^(p−k)` (`symPoly`); it is
  real by construction (`exists_real_symPoly`);
* **type 1** (`exists_isPrincipal_mem_primesOver_real`): `A(ζ)` generates `𝔓` itself, by the
  identities of the old certificate. Then it generates the trace, because divisibility between
  real numbers is the same in `𝓞 K` and in `𝓞 K⁺`. This is the case when `q` has even order
  modulo `p` (then `𝔓` is its own conjugate);
* **type 2** (`exists_isPrincipal_mem_primesOver_real_split`), for `q ≡ 1` modulo `p`,
  `g = X − r`: `𝔓` and its conjugate `(q, ζ⁻¹ − r)` are different, and need not be principal
  (at 23 they are not). But a real number in `𝔓` is in both, hence in their product, and the
  product is `(A(ζ))` as soon as `A(ζ)` divides `q` and `(ζ − r)(ζ⁻¹ − r)`.

Classical (Kummer–Dedekind for a real subfield). Every hypothesis is an identity between
polynomials with whole coefficients, or between whole numbers.
-/

namespace Fermat.Kummer

open NumberField Polynomial Ideal

/-! ### Polynomials that are real by construction -/

/-- `Σ a_j (X^(k+j) + X^(p−k−j))` over the list `a_0, a_1, …`. -/
noncomputable def symPolyAux (p : ℕ) : ℕ → List ℤ → ℤ[X]
  | _, [] => 0
  | k, a :: l => C a * (X ^ k + X ^ (p - k)) + symPolyAux p (k + 1) l

/-- The polynomial `Σ a_k (X^k + X^(p−k))`: at a `p`-th root of unity `ζ` its value is the real
number with coordinates `a_k` on `ζ^k + ζ^(−k)`. -/
noncomputable def symPoly (p : ℕ) (l : List ℤ) : ℤ[X] := symPolyAux p 0 l

/-- Ring homomorphisms commute with evaluating a polynomial with whole coefficients. -/
theorem map_aeval_int {S T F : Type*} [CommRing S] [CommRing T] [FunLike F S T]
    [RingHomClass F S T] (φ : F) (x : S) (f : ℤ[X]) : φ (aeval x f) = aeval (φ x) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial n a => simp only [aeval_monomial, map_mul, map_pow, eq_intCast, map_intCast]

/-- The value of a symmetric polynomial at `z` and at `1/z` is the same, when `z^p = 1`. -/
theorem aeval_symPolyAux_inv {S : Type*} [CommRing S] {p : ℕ} {z w : S} (hzw : z * w = 1)
    (hz : z ^ p = 1) : ∀ (l : List ℤ) (k : ℕ), k + l.length ≤ p + 1 →
      aeval w (symPolyAux p k l) = aeval z (symPolyAux p k l)
  | [], _, _ => by simp [symPolyAux]
  | a :: l, k, h => by
    have hk : k ≤ p := by
      simp only [List.length_cons] at h
      omega
    have key : ∀ j, j ≤ p → w ^ j = z ^ (p - j) := by
      intro j hj
      have h1 : z ^ p = z ^ j * z ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
      calc w ^ j = w ^ j * z ^ p := by rw [hz, mul_one]
        _ = (z * w) ^ j * z ^ (p - j) := by rw [h1, mul_pow]; ring
        _ = z ^ (p - j) := by rw [hzw, one_pow, one_mul]
    have ih := aeval_symPolyAux_inv hzw hz l (k + 1) (by
      simp only [List.length_cons] at h
      omega)
    simp only [symPolyAux, map_add, map_mul, aeval_C, map_pow, aeval_X]
    rw [ih, key k hk, key (p - k) (Nat.sub_le p k), Nat.sub_sub_self hk]
    ring

/-! ### A CM field: the trace of an ideal on the real numbers -/

section CM

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation "K⁺" => maximalRealSubfield K
local notation "ι" => algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
local notation "σ" => IsCMField.ringOfIntegersComplexConj K

/-- The real numbers in a prime of `𝓞 K` above `I` form a prime of `𝓞 K⁺` above `I`. -/
theorem comap_mem_primesOver {𝔓 : Ideal (𝓞 K)} {I : Ideal ℤ} (h : 𝔓 ∈ primesOver I (𝓞 K)) :
    𝔓.comap ι ∈ primesOver I (𝓞 K⁺) := by
  have hprime : 𝔓.IsPrime := h.1
  refine ⟨Ideal.comap_isPrime ι 𝔓, ⟨?_⟩⟩
  have hcomp : (ι).comp (algebraMap ℤ (𝓞 K⁺)) = algebraMap ℤ (𝓞 K) := RingHom.ext_int _ _
  rw [Ideal.under_def, Ideal.comap_comap, hcomp]
  exact h.2.over

/-- If a real number generates an ideal of `𝓞 K`, it generates the real numbers in it. -/
theorem comap_eq_span_of_generator {𝔓 : Ideal (𝓞 K)} {a : 𝓞 K⁺} (h : 𝔓 = span {ι a}) :
    𝔓.comap ι = span {a} := by
  ext y
  rw [Ideal.mem_comap, h, mem_span_singleton, mem_span_singleton, realIncl_dvd_iff]

/-- **The trace of a prime that differs from its conjugate.** `𝔓 = (q, γ)` with `q` real, its
conjugate is `(q, γ')`, and the two together contain 1. If a real `a` in `𝔓` divides `q` and
`γ·γ'`, the real numbers in `𝔓` are the multiples of `a`. -/
theorem comap_eq_span_of_coprime {q' γ γ' : 𝓞 K} (hq' : σ q' = q') (hγ : σ γ = γ') {a : 𝓞 K⁺}
    (hmem : ι a ∈ span {q', γ}) (hdq : ι a ∣ q') (hdg : ι a ∣ γ * γ') (u v w : 𝓞 K)
    (h1 : u * q' + v * γ + w * γ' = 1) :
    (span {q', γ}).comap ι = span {a} := by
  ext y
  rw [Ideal.mem_comap, mem_span_singleton]
  constructor
  · intro hy
    obtain ⟨x, z, hxz⟩ := mem_span_pair.mp hy
    have hc : σ x * q' + σ z * γ' = ι y := by
      have := congrArg σ hxz
      rwa [map_add, map_mul, map_mul, hq', hγ, conj_realIncl] at this
    obtain ⟨e, he⟩ := hdq
    obtain ⟨e', he'⟩ := hdg
    rw [← realIncl_dvd_iff]
    refine ⟨e * (u * ι y + v * γ * σ x + w * γ' * x) + e' * (v * σ z + w * z), ?_⟩
    linear_combination (-(ι y)) * h1 - v * γ * hc - w * γ' * hxz
      + (u * ι y + v * γ * σ x + w * γ' * x) * he + (v * σ z + w * z) * he'
  · rintro ⟨c, rfl⟩
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ hmem

end CM

/-! ### The cyclotomic field -/

section Cyclotomic

variable {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

local notation "K⁺" => maximalRealSubfield K
local notation "ι" => algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)
local notation "ζ'" => IsPrimitiveRoot.toInteger (IsCyclotomicExtension.zeta_spec p ℚ K)

theorem aeval_zeta_cyclotomic : aeval ζ' (cyclotomic p ℤ) = 0 := by
  have h := aeval_gen_cyclotomic (p := p) K
  rwa [IsPrimitiveRoot.integralPowerBasis_gen] at h

/-- **The prime `(q, g(ζ))` of `ℤ[ζ]`**, for a monic `g` that divides the cyclotomic polynomial
modulo `q` and is irreducible modulo `q`. Classical (Kummer–Dedekind); the first half of
`exists_isPrincipal_mem_primesOver`, without a generator. -/
theorem span_pair_mem_primesOver (q : ℕ) [Fact q.Prime] (g h k : ℤ[X]) (hg : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod q))))
    (h1 : cyclotomic p ℤ = g * h + C (q : ℤ) * k) :
    span {(q : 𝓞 K), aeval ζ' g} ∈ primesOver (span {(q : ℤ)}) (𝓞 K) := by
  have : Fact (Irreducible (g.map (Int.castRingHom (ZMod q)))) := ⟨hirr⟩
  rw [← IsPrimitiveRoot.integralPowerBasis_gen]
  set pb := (IsCyclotomicExtension.zeta_spec p ℚ K).integralPowerBasis with hpb
  set r := AdjoinRoot.root (g.map (Int.castRingHom (ZMod q))) with hr
  have hcyc : aeval r (minpoly ℤ pb.gen) = 0 := by
    rw [hpb, minpoly_integralPowerBasis_gen K, h1, map_add, map_mul, aeval_root_self,
      aeval_root_C_mul, zero_mul, add_zero]
  set φ : 𝓞 K →+* AdjoinRoot (g.map (Int.castRingHom (ZMod q))) := (pb.lift r hcyc).toRingHom
    with hφ
  have hφ_aeval : ∀ f : ℤ[X], φ (aeval pb.gen f) = aeval r f := fun f => pb.lift_aeval r hcyc f
  have hφ_q : φ (q : 𝓞 K) = 0 := by
    have := hφ_aeval (C (q : ℤ) * 1)
    rw [aeval_root_C_mul, mul_one, aeval_C] at this
    simpa using this
  have hker : RingHom.ker φ = span {(q : 𝓞 K), aeval pb.gen g} := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' x
      have hf : f %ₘ g + g * (f /ₘ g) = f := modByMonic_add_div f g
      have hρ : aeval r (f %ₘ g) = 0 := by
        rw [hφ_aeval, ← hf, map_add, map_mul, aeval_root_self, zero_mul, add_zero] at hx
        exact hx
      obtain ⟨ρ', hρ'⟩ := C_dvd_of_aeval_root_eq_zero g hg (degree_modByMonic_lt f hg) hρ
      rw [mem_span_pair]
      refine ⟨aeval pb.gen ρ', aeval pb.gen (f /ₘ g), ?_⟩
      conv_rhs => rw [← hf, hρ']
      rw [map_add, map_mul, map_mul, aeval_C, eq_intCast, Int.cast_natCast]
      ring
    · rw [span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact (RingHom.mem_ker).mpr hφ_q
      · rw [SetLike.mem_coe, RingHom.mem_ker, hφ_aeval, aeval_root_self]
  have hover : (RingHom.ker φ).LiesOver (span {(q : ℤ)}) := by
    constructor
    have hmax : (span {(q : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)).irreducible
    refine hmax.eq_of_le (fun h => ?_) ?_
    · have h1 : (1 : ℤ) ∈ (RingHom.ker φ).under ℤ := by rw [h]; trivial
      rw [Ideal.mem_comap, RingHom.mem_ker] at h1
      simp at h1
    · rw [span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.mem_ker, algebraMap_int_eq,
        eq_intCast, Int.cast_natCast]
      exact hφ_q
  rw [← hker]
  exact ⟨RingHom.ker_isPrime φ, hover⟩

variable (hp3 : 3 ≤ p)
include hp3

/-- The value at `ζ` of a symmetric polynomial is a real number. -/
theorem exists_real_symPoly (l : List ℤ) (hl : l.length ≤ p + 1) :
    ∃ a : 𝓞 K⁺, ι a = aeval ζ' (symPoly p l) := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  refine (mem_range_realIncl_iff _).mpr ?_
  rw [map_aeval_int]
  exact aeval_symPolyAux_inv (by rw [mul_comm]; exact conj_zeta_mul hζ)
    hζ.toInteger_isPrimitiveRoot.pow_eq_one l 0 (by omega)

/-- **A principal prime of the real numbers above `q`, type 1.** `g` is a monic factor of the
cyclotomic polynomial modulo `q` whose degree `f` is the order of `q` modulo `p`; the real
number `A(ζ)` with coordinates `l` divides `q` and `g(ζ)` and lies in `(q, g(ζ))`. Then `(A)`
is a prime of the real numbers above `q`. -/
theorem exists_isPrincipal_mem_primesOver_real (q : ℕ) [Fact q.Prime] (hqp : q ≠ p)
    (g h k B G Q1 Q2 s t : ℤ[X]) (l : List ℤ) (hl : l.length ≤ p + 1) (hg : g.Monic) (f : ℕ)
    (hf : g.natDegree = f) (hf0 : 0 < f) (hord : ∀ m < f, 0 < m → (q : ZMod p) ^ m ≠ 1)
    (h1 : cyclotomic p ℤ = g * h + C (q : ℤ) * k)
    (h2 : symPoly p l * B = C (q : ℤ) + Q1 * cyclotomic p ℤ)
    (h3 : symPoly p l * G = g + Q2 * cyclotomic p ℤ)
    (h4 : symPoly p l = C (q : ℤ) * s + g * t) :
    ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K⁺), Submodule.IsPrincipal P := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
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
  have hdg : ι a ∣ aeval ζ' g := by
    refine ⟨aeval ζ' G, ?_⟩
    have := congrArg (aeval ζ') h3
    rw [map_add, map_mul, map_mul, hζ0, mul_zero, add_zero] at this
    rw [ha, this]
  have hmem : ι a ∈ span {(q : 𝓞 K), aeval ζ' g} := by
    rw [ha, mem_span_pair]
    refine ⟨aeval ζ' s, aeval ζ' t, ?_⟩
    conv_rhs => rw [h4]
    rw [map_add, map_mul, map_mul, hqc]
    ring
  have heq : span {(q : 𝓞 K), aeval ζ' g} = span {ι a} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨c, d, rfl⟩ := mem_span_pair.mp hx
      exact mem_span_singleton.mpr (dvd_add (hdq.mul_left c) (hdg.mul_left d))
    · exact (span_singleton_le_iff_mem _).mpr hmem
  refine ⟨span {a}, ?_, ⟨a, rfl⟩⟩
  rw [← comap_eq_span_of_generator heq]
  exact comap_mem_primesOver h𝔓

/-- **A principal prime of the real numbers above `q`, type 2** (`q ≡ 1` modulo `p`). `r` is
a root of the cyclotomic polynomial modulo `q`; the real number `A(ζ)` with coordinates `l`
divides `q` and `(ζ − r)(ζ^(p−1) − r)` and lies in `(q, ζ − r)`; and `q` is prime to
`1 − r²`. Then `(A)` is a prime of the real numbers above `q`. The primes `(q, ζ − r)` and
`(q, ζ^(p−1) − r)` of the full system need not be principal. -/
theorem exists_isPrincipal_mem_primesOver_real_split (q : ℕ) [Fact q.Prime] (r : ℤ)
    (h k B G Q1 Q2 s t : ℤ[X]) (l : List ℤ) (hl : l.length ≤ p + 1) (u w : ℤ)
    (h1 : cyclotomic p ℤ = (X - C r) * h + C (q : ℤ) * k)
    (h2 : symPoly p l * B = C (q : ℤ) + Q1 * cyclotomic p ℤ)
    (h3 : symPoly p l * G = (X - C r) * (X ^ (p - 1) - C r) + Q2 * cyclotomic p ℤ)
    (h4 : symPoly p l = C (q : ℤ) * s + (X - C r) * t)
    (h5 : u * q + w * (1 - r ^ 2) = 1) :
    ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K⁺), Submodule.IsPrincipal P := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨a, ha⟩ := exists_real_symPoly K hp3 l hl
  have hirr : Irreducible ((X - C r : ℤ[X]).map (Int.castRingHom (ZMod q))) := by
    rw [Polynomial.map_sub, map_X, map_C]
    exact irreducible_X_sub_C _
  have h𝔓 := span_pair_mem_primesOver K q (X - C r) h k (monic_X_sub_C r) hirr h1
  have hζ0 := aeval_zeta_cyclotomic (p := p) K
  have hqc : aeval ζ' (C (q : ℤ)) = (q : 𝓞 K) := by simp
  have hγ : aeval ζ' (X - C r : ℤ[X]) = ζ' - (r : 𝓞 K) := by simp
  have hγ' : aeval ζ' (X ^ (p - 1) - C r : ℤ[X]) = ζ' ^ (p - 1) - (r : 𝓞 K) := by simp
  have hpow : ζ' * ζ' ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, hζ.toInteger_isPrimitiveRoot.pow_eq_one]
  have hdq : ι a ∣ (q : 𝓞 K) := by
    refine ⟨aeval ζ' B, ?_⟩
    have := congrArg (aeval ζ') h2
    rw [map_add, map_mul, map_mul, hζ0, mul_zero, add_zero, hqc] at this
    rw [ha, this]
  have hdg : ι a ∣ (ζ' - (r : 𝓞 K)) * (ζ' ^ (p - 1) - (r : 𝓞 K)) := by
    refine ⟨aeval ζ' G, ?_⟩
    have := congrArg (aeval ζ') h3
    rw [map_add, map_mul, map_mul, map_mul, hζ0, mul_zero, add_zero, hγ, hγ'] at this
    rw [ha, this]
  have hmem : ι a ∈ span {(q : 𝓞 K), ζ' - (r : 𝓞 K)} := by
    rw [ha, mem_span_pair]
    refine ⟨aeval ζ' s, aeval ζ' t, ?_⟩
    conv_rhs => rw [h4]
    rw [map_add, map_mul, map_mul, hqc, hγ]
    ring
  have h5' : (u : 𝓞 K) * q + w * (1 - (r : 𝓞 K) ^ 2) = 1 := by exact_mod_cast h5
  have hcomap := comap_eq_span_of_coprime (K := K) (q' := (q : 𝓞 K)) (γ := ζ' - (r : 𝓞 K))
    (γ' := ζ' ^ (p - 1) - (r : 𝓞 K)) (a := a) (map_natCast _ q)
    (by rw [map_sub, map_intCast, conj_zeta hζ]) hmem hdq hdg (u : 𝓞 K) (w * r) (w * ζ')
    (by linear_combination h5' + (w : 𝓞 K) * hpow)
  refine ⟨span {a}, ?_, ⟨a, rfl⟩⟩
  rw [← hcomap]
  rw [hγ] at h𝔓
  exact comap_mem_primesOver h𝔓

end Cyclotomic

end Fermat.Kummer

#print axioms Fermat.Kummer.exists_isPrincipal_mem_primesOver_real
#print axioms Fermat.Kummer.exists_isPrincipal_mem_primesOver_real_split
