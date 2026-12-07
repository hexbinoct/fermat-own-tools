import Mathlib

/-!
# A principal prime above `q` from a certificate of polynomial identities

Let `ζ` be a primitive `p`-th root of unity (`p` prime) and `𝓞 K = ℤ[ζ]` the ring of integers
of the `p`-th cyclotomic field. This file proves one direction of the Kummer–Dedekind
correspondence in miniature, in a form whose hypotheses are identities in `ℤ[X]` that a machine
can produce and Lean can re-check with `ring`.

Given a rational prime `q` and a monic `g : ℤ[X]` that is irreducible modulo `q` and divides the
cyclotomic polynomial `Φ_p` modulo `q` (`h1`), the kernel `P` of
`𝓞 K → (ℤ/q)[X]/(ḡ)`, `ζ ↦ X`, is a prime ideal above `q`, and `P = (q, g(ζ))`. If moreover a
polynomial `A` is given with

* `A·B ≡ q  (mod Φ_p)` (`h2`), so `A(ζ) ∣ q`,
* `A·G ≡ g  (mod Φ_p)` (`h3`), so `A(ζ) ∣ g(ζ)`,
* `A = q·s + g·t` (`h4`), so `A(ζ) ∈ P`,

then `P = (A(ζ))` is principal.

That `g` is irreducible modulo `q` need not be searched for: every irreducible factor of
`Φ_p` modulo `q` has degree equal to the order of `q` modulo `p` (from Mathlib), so it is
enough that no power `q, …, q^(deg g − 1)` is 1 modulo `p` (`irreducible_map_of_orderOf`).

The statement and the proof are classical (Kummer, Dedekind). The conclusion has the shape that
Mathlib's criterion for a principal ideal ring (via Minkowski's bound) asks for.
-/

namespace Fermat.Kummer

open NumberField Polynomial Ideal

section Reduction

variable {q : ℕ} (g : ℤ[X])

/-- Evaluating an integer polynomial at the root of `ḡ` in `(ℤ/q)[X]/(ḡ)` is reducing it
modulo `q` and modulo `ḡ`. -/
theorem aeval_root_eq (f : ℤ[X]) :
    aeval (AdjoinRoot.root (g.map (Int.castRingHom (ZMod q)))) f =
      AdjoinRoot.mk (g.map (Int.castRingHom (ZMod q))) (f.map (Int.castRingHom (ZMod q))) := by
  rw [← AdjoinRoot.aeval_eq, ← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_root_self :
    aeval (AdjoinRoot.root (g.map (Int.castRingHom (ZMod q)))) g = 0 := by
  rw [aeval_root_eq, AdjoinRoot.mk_self]

theorem aeval_root_C_mul (f : ℤ[X]) :
    aeval (AdjoinRoot.root (g.map (Int.castRingHom (ZMod q)))) (C (q : ℤ) * f) = 0 := by
  rw [aeval_root_eq]
  simp

/-- If an integer polynomial of degree below that of the monic `g` vanishes at the root of `ḡ`,
then all its coefficients are divisible by `q`. -/
theorem C_dvd_of_aeval_root_eq_zero [Fact q.Prime] (hg : g.Monic) {ρ : ℤ[X]}
    (hdeg : ρ.degree < g.degree)
    (h0 : aeval (AdjoinRoot.root (g.map (Int.castRingHom (ZMod q)))) ρ = 0) :
    C (q : ℤ) ∣ ρ := by
  rw [aeval_root_eq, AdjoinRoot.mk_eq_zero] at h0
  have hmap : ρ.map (Int.castRingHom (ZMod q)) = 0 := by
    refine eq_zero_of_dvd_of_degree_lt h0 ?_
    rw [hg.degree_map]
    exact degree_map_le.trans_lt hdeg
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have := congrArg (fun f => f.coeff i) hmap
  simp only [coeff_map, eq_intCast, coeff_zero] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp this

end Reduction

section Irreducible

/-- A lower bound for the order of a residue: check the small powers. -/
theorem le_orderOf_of_forall {p : ℕ} [hp : Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) (k : ℕ)
    (h : ∀ m < k, 0 < m → x ^ m ≠ 1) : k ≤ orderOf x := by
  by_contra hlt
  rw [not_le] at hlt
  have h2 := hp.out.two_le
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hx⟩)
  exact h _ hlt hpos (pow_orderOf_eq_one x)

/-- **Irreducibility modulo `q` without a search.** A monic `g` of degree `f` that divides the
`p`-th cyclotomic polynomial modulo `q` is irreducible modulo `q`, as soon as no power
`q, q², …, q^(f−1)` is 1 modulo `p`. Reason: every irreducible factor of the cyclotomic
polynomial modulo `q` has degree equal to the order of `q` modulo `p` (from Mathlib). -/
theorem irreducible_map_of_orderOf {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hqp : q ≠ p) (g h k : ℤ[X]) (hg : g.Monic)
    (h1 : cyclotomic p ℤ = g * h + C (q : ℤ) * k) (f : ℕ) (hf : g.natDegree = f) (hf0 : 0 < f)
    (hord : ∀ m < f, 0 < m → (q : ZMod p) ^ m ≠ 1) :
    Irreducible (g.map (Int.castRingHom (ZMod q))) := by
  set gb := g.map (Int.castRingHom (ZMod q)) with hgb
  have hmonic : gb.Monic := hg.map _
  have hdeg : gb.natDegree = f := by rw [hgb, hg.natDegree_map, hf]
  have hdvd : gb ∣ cyclotomic p (ZMod q) := by
    refine ⟨h.map (Int.castRingHom (ZMod q)), ?_⟩
    rw [← map_cyclotomic_int, h1]
    simp [hgb]
  have hunit : ¬ IsUnit gb := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨P, hPirr, hPdvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hmonic.ne_zero
  have hcop : q.Coprime p := (Nat.coprime_primes hq.out hp.out).mpr hqp
  have hPdeg : P.natDegree = orderOf (q : ZMod p) := by
    rw [natDegree_of_dvd_cyclotomic_of_irreducible (K := ZMod q) (p := q) (f := 1) (by simp) hcop
      (hPdvd.trans hdvd) hPirr]
    simpa using (orderOf_injective _ Units.coeHom_injective (ZMod.unitOfCoprime q hcop)).symm
  have hx : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h).symm
  have hle : f ≤ P.natDegree := hPdeg ▸ le_orderOf_of_forall hx f hord
  have hassoc : Associated P gb :=
    associated_of_dvd_of_natDegree_le hPdvd hmonic.ne_zero (by omega)
  exact hassoc.irreducible hPirr

end Irreducible

section Cyclotomic

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

/-- The minimal polynomial over `ℤ` of the generator of the power basis `1, ζ, ζ², …` is the
`p`-th cyclotomic polynomial. -/
theorem minpoly_integralPowerBasis_gen :
    minpoly ℤ (IsCyclotomicExtension.zeta_spec p ℚ K).integralPowerBasis.gen =
      cyclotomic p ℤ := by
  rw [IsPrimitiveRoot.integralPowerBasis_gen,
    cyclotomic_eq_minpoly (IsCyclotomicExtension.zeta_spec p ℚ K) (Fact.out : p.Prime).pos]
  exact (RingOfIntegers.minpoly_coe _).symm

/-- `Φ_p(ζ) = 0`. -/
theorem aeval_gen_cyclotomic :
    aeval (IsCyclotomicExtension.zeta_spec p ℚ K).integralPowerBasis.gen (cyclotomic p ℤ) = 0 := by
  rw [← minpoly_integralPowerBasis_gen K]
  exact minpoly.aeval _ _

/-- **A principal prime above `q` from a certificate.** `g` is a monic integer polynomial,
irreducible modulo `q`, dividing `Φ_p` modulo `q`; `A(ζ)` divides `q` and `g(ζ)` and lies in
`(q, g(ζ))`. Then `(A(ζ))` is a prime ideal of `ℤ[ζ]` above `q`. Classical (Kummer–Dedekind). -/
theorem exists_isPrincipal_mem_primesOver (q : ℕ) [Fact q.Prime]
    (g h k A B G Q1 Q2 s t : ℤ[X]) (hg : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod q))))
    (h1 : cyclotomic p ℤ = g * h + C (q : ℤ) * k)
    (h2 : A * B = C (q : ℤ) + Q1 * cyclotomic p ℤ)
    (h3 : A * G = g + Q2 * cyclotomic p ℤ)
    (h4 : A = C (q : ℤ) * s + g * t) :
    ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have : Fact (Irreducible (g.map (Int.castRingHom (ZMod q)))) := ⟨hirr⟩
  set pb := (IsCyclotomicExtension.zeta_spec p ℚ K).integralPowerBasis with hpb
  set r := AdjoinRoot.root (g.map (Int.castRingHom (ZMod q))) with hr
  -- the root of `ḡ` is a root of `Φ_p`
  have hcyc : aeval r (minpoly ℤ pb.gen) = 0 := by
    rw [hpb, minpoly_integralPowerBasis_gen K, h1, map_add, map_mul, aeval_root_self,
      aeval_root_C_mul, zero_mul, add_zero]
  -- reduction modulo the prime
  set φ : 𝓞 K →+* AdjoinRoot (g.map (Int.castRingHom (ZMod q))) := (pb.lift r hcyc).toRingHom
    with hφ
  have hφ_aeval : ∀ f : ℤ[X], φ (aeval pb.gen f) = aeval r f := fun f => pb.lift_aeval r hcyc f
  have hφ_q : φ (q : 𝓞 K) = 0 := by
    have := hφ_aeval (C (q : ℤ) * 1)
    rw [aeval_root_C_mul, mul_one, aeval_C] at this
    simpa using this
  have hζ : aeval pb.gen (cyclotomic p ℤ) = 0 := aeval_gen_cyclotomic K
  -- `A(ζ)` divides `q` and `g(ζ)`
  have hdvd_q : aeval pb.gen A ∣ (q : 𝓞 K) := by
    refine ⟨aeval pb.gen B, ?_⟩
    have := congrArg (aeval pb.gen) h2
    rw [map_add, map_mul, map_mul, hζ, mul_zero, add_zero, aeval_C] at this
    rw [this]
    simp
  have hdvd_g : aeval pb.gen A ∣ aeval pb.gen g := by
    refine ⟨aeval pb.gen G, ?_⟩
    have := congrArg (aeval pb.gen) h3
    rw [map_add, map_mul, map_mul, hζ, mul_zero, add_zero] at this
    exact this.symm
  -- the kernel is generated by `A(ζ)`
  have hker : RingHom.ker φ = span {aeval pb.gen A} := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      rw [mem_span_singleton]
      obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' x
      have hf : f %ₘ g + g * (f /ₘ g) = f := modByMonic_add_div f g
      have hρ : aeval r (f %ₘ g) = 0 := by
        rw [hφ_aeval, ← hf, map_add, map_mul, aeval_root_self, zero_mul, add_zero] at hx
        exact hx
      obtain ⟨ρ', hρ'⟩ := C_dvd_of_aeval_root_eq_zero g hg (degree_modByMonic_lt f hg) hρ
      rw [← hf, hρ', map_add, map_mul, map_mul, aeval_C]
      refine dvd_add (Dvd.dvd.mul_right ?_ _) (Dvd.dvd.mul_right hdvd_g _)
      simpa using hdvd_q
    · rw [span_singleton_le_iff_mem, RingHom.mem_ker, hφ_aeval, h4, map_add,
        aeval_root_C_mul, map_mul, aeval_root_self, zero_mul, add_zero]
  -- the kernel lies over `q`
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
  exact ⟨RingHom.ker φ, ⟨RingHom.ker_isPrime φ, hover⟩, ⟨_, hker⟩⟩

/-- The same with irreducibility replaced by a check on the powers of `q` modulo `p`. -/
theorem exists_isPrincipal_mem_primesOver_of_orderOf (q : ℕ) [Fact q.Prime] (hqp : q ≠ p)
    (g h k A B G Q1 Q2 s t : ℤ[X]) (hg : g.Monic) (f : ℕ) (hf : g.natDegree = f) (hf0 : 0 < f)
    (hord : ∀ m < f, 0 < m → (q : ZMod p) ^ m ≠ 1)
    (h1 : cyclotomic p ℤ = g * h + C (q : ℤ) * k)
    (h2 : A * B = C (q : ℤ) + Q1 * cyclotomic p ℤ)
    (h3 : A * G = g + Q2 * cyclotomic p ℤ)
    (h4 : A = C (q : ℤ) * s + g * t) :
    ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K), Submodule.IsPrincipal P :=
  exists_isPrincipal_mem_primesOver K q g h k A B G Q1 Q2 s t hg
    (irreducible_map_of_orderOf hqp g h k hg h1 f hf hf0 hord) h1 h2 h3 h4

end Cyclotomic

/-! ## The certificate in use

The prime above 23 in the 11th cyclotomic field generated by `1 + ζ + ζ³` (the data of
`Fermat/Eleven/PID.lean`; cofactors found with PARI/GP, re-checked here by `ring`).

The polynomials are given as coefficient lists through `ofCoeffs`. Written out with `X ^ n`
the same certificate takes Lean several seconds, almost all of it spent resolving the types of
the numerals, and the time grows quadratically with the number of terms. -/

/-- The integer polynomial with the given coefficients, constant term first. -/
noncomputable def ofCoeffs : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * ofCoeffs l

example (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K]
    [Fact (Nat.Prime 11)] [Fact (Nat.Prime 23)] :
    ∃ P ∈ primesOver (span {((23 : ℕ) : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  refine exists_isPrincipal_mem_primesOver (p := 11) K 23
    (X - C 4)                                                -- g
    (ofCoeffs [17, 4, 18, 10, 8, 19, 16, 21, 5, 1])          -- h
    (ofCoeffs [3, 0, 3, 1, 1, 3, 2, 3])                      -- k
    (ofCoeffs [1, 1, 0, 1])                                  -- A
    (ofCoeffs [-2, -14, -17, -12, -5, -9, -10, -16, -6, -15]) -- B
    (ofCoeffs [1, 3, 3, 2, 1, 2, 2, 3, 1, 3])                -- G
    (ofCoeffs [-25, 9, -15])                                 -- Q1
    (ofCoeffs [5, -2, 3])                                    -- Q2
    (ofCoeffs [3])                                           -- s
    (ofCoeffs [17, 4, 1])                                    -- t
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact monic_X_sub_C 4
  · rw [Polynomial.map_sub, map_X, map_C]
    exact irreducible_X_sub_C _
  all_goals
    simp only [ofCoeffs, cyclotomic_prime, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.cast_ofNat, map_neg, map_ofNat, map_one, map_zero]
    ring

/-! ## Irreducibility modulo `q` in degree two or three

A polynomial of degree at most three over a field is irreducible when it has no root. The roots
are excluded by `decide`, stated before the `Fact` instance enters the context (`decide` refuses
a goal that mentions a local hypothesis). -/

example : (X ^ 3 + X ^ 2 + X + C 2 : ℤ[X]).Monic := by monicity!

example : Irreducible ((X ^ 3 + X ^ 2 + X + C 2 : ℤ[X]).map (Int.castRingHom (ZMod 3))) := by
  have hroots : ∀ x : ZMod 3, x ^ 3 + x ^ 2 + x + 2 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C,
    Int.coe_castRingHom, Int.cast_ofNat]
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x => ?_
  · have hdeg : (X ^ 3 + X ^ 2 + X + C 2 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
    rw [hdeg]
    decide
  · simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C]
    exact hroots x

/-- The same with a coefficient in the middle (`map_mul` and `eval_mul` join the `simp` sets),
through `Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three`. -/
example : Irreducible ((X ^ 3 + C 2 * X + C 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))) := by
  have hroots : ∀ x : ZMod 3, x ^ 3 + 2 * x + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_C,
    Int.coe_castRingHom, Int.cast_ofNat, Int.cast_one]
  have hdeg : (X ^ 3 + C 2 * X + C 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
  have hmonic : (X ^ 3 + C 2 * X + C 1 : (ZMod 3)[X]).Monic := by monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]; norm_num) hdeg.le,
    roots_eq_zero_iff_not_isRoot hmonic.ne_zero]
  intro x
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  exact hroots x

end Fermat.Kummer

#print axioms Fermat.Kummer.exists_isPrincipal_mem_primesOver
