import Fermat.Kummer.PrincipalPrime

/-!
# Unique factorisation for the numbers built from a `p`-th root of unity, from certificates

For exponent 11 `Fermat/Eleven/PID.lean` proved that every ideal is principal by Minkowski's
bound and a look at the primes up to 58. This file is the same argument with 11 replaced by
`p`, arranged so that for each `p` only finite checks remain:

* `hbound`: Minkowski's bound for the field is below `M + 1` (an inequality between real
  numbers, with `π` and a square root);
* a list `L` of primes, each with a principal prime factor
  (`Fermat/Kummer/PrincipalPrime.lean` supplies those from polynomial identities);
* every other prime `q ≤ M`, `q ≠ p`, has prime factors of norm `q^f > M`, where `f` is the
  order of `q` modulo `p` (`other_primes` reduces this to two decidable statements).

Classical: Minkowski (1891) for the bound; the splitting of primes is Kummer's. All of it is
taken from Mathlib. Not a tool Fermat had.
-/

namespace Fermat.Kummer

open NumberField Ideal

/-- What is checked for each small number `q`: it is on the list `L`, or its powers below some
`k` differ from 1 modulo `p` while `q ^ k > M`, or it has a proper divisor, or it is below 2. -/
def SmallGood (p M : ℕ) (L : List ℕ) (q : ℕ) : Prop :=
  q ∈ L ∨ (∃ k < p, (∀ m < k, 0 < m → (q : ZMod p) ^ m ≠ 1) ∧ M < q ^ k) ∨
    (∃ d < q, 1 < d ∧ d ∣ q) ∨ q < 2

instance (p M : ℕ) (L : List ℕ) : DecidablePred (SmallGood p M L) := fun q => by
  unfold SmallGood
  infer_instance

/-- What is checked for the number `1 + p·j` against its table entry `d`: if `d = 0` the number
is on the list `L` (or `j = 0`), otherwise `d` is a proper divisor of it. -/
def facOK (p : ℕ) (L : List ℕ) (j d : ℕ) : Bool :=
  if d = 0 then decide (j = 0 ∨ 1 + p * j ∈ L)
  else decide (1 < d ∧ d < 1 + p * j ∧ d ∣ 1 + p * j)

/-- The table `l` is checked entry by entry, starting at `j`. Written as a recursion on the
list so that the kernel can evaluate it for thousands of entries. -/
def checkFrom (p : ℕ) (L : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, d :: l => facOK p L j d && checkFrom p L (j + 1) l

theorem checkFrom_spec (p : ℕ) (L : List ℕ) : ∀ (l : List ℕ) (j : ℕ),
    checkFrom p L j l = true → ∀ i < l.length, facOK p L (j + i) (l.getD i 0) = true
  | [], _, _, i, hi => absurd hi (by simp)
  | d :: l, j, h, i, hi => by
    rw [checkFrom, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := checkFrom_spec p L l (j + 1) h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- **The primes that need no generator.** Every prime `q ≤ M` other than `p` is on the list
`L` or has `q ^ f > M`, `f` the order of `q` modulo `p`. Two finite checks are asked for:
the numbers `1 + p·j ≤ M` not on the list are composite (`fac` gives a divisor of each), and
each `q ≤ B`, where `(B + 1)² > M`, is on the list, or has small powers different from 1, or
is not a prime. -/
theorem other_primes (p M : ℕ) [hp : Fact p.Prime] (L : List ℕ) (B : ℕ) (hB : M < (B + 1) ^ 2)
    (fac : List ℕ) (hlen : M / p + 1 ≤ fac.length) (h1 : checkFrom p L 0 fac = true)
    (h2 : ∀ q < B + 1, q ≠ p → SmallGood p M L q) :
    ∀ q ≤ M, q.Prime → q ≠ p → q ∈ L ∨ M < q ^ orderOf (q : ZMod p) := by
  intro q hqM hq hqp
  have hp2 := hp.out.two_le
  have hx : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h).symm
  by_cases hqB : q < B + 1
  · rcases h2 q hqB hqp with h | ⟨k, -, hk, hMk⟩ | ⟨d, hd1, hd2, hd3⟩ | h
    · exact Or.inl h
    · exact Or.inr (hMk.trans_le (Nat.pow_le_pow_right hq.pos (le_orderOf_of_forall hx k hk)))
    · rcases (Nat.dvd_prime hq).mp hd3 with h | h <;> omega
    · exact absurd hq.two_le (by omega)
  · by_cases hone : (q : ZMod p) = 1
    · left
      have hmod : q % p = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff' q 1 p).mp (by simpa using hone)
        rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at h
      have hq' : q = 1 + p * (q / p) := by
        have := Nat.div_add_mod q p
        omega
      have hj : q / p < M / p + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hqM)
      have hj0 : 0 < q / p := by
        rcases Nat.eq_zero_or_pos (q / p) with h | h
        · rw [h] at hq'; exact absurd hq (by rw [hq']; norm_num)
        · exact h
      have hchk := checkFrom_spec p L fac 0 h1 (q / p) (lt_of_lt_of_le hj hlen)
      rw [Nat.zero_add, facOK] at hchk
      split_ifs at hchk with hd0
      · rcases of_decide_eq_true hchk with h | h
        · omega
        · rwa [← hq'] at h
      · obtain ⟨hd1, hd2, hd3⟩ := of_decide_eq_true hchk
        rw [← hq'] at hd2 hd3
        rcases (Nat.dvd_prime hq).mp hd3 with h | h <;> omega
    · right
      have h2' : 2 ≤ orderOf (q : ZMod p) := by
        have hpos : 0 < orderOf (q : ZMod p) := orderOf_pos_iff.mpr
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hx⟩)
        have hne : orderOf (q : ZMod p) ≠ 1 := fun h => hone (orderOf_eq_one_iff.mp h)
        omega
      calc M < (B + 1) ^ 2 := hB
        _ ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ q ^ orderOf (q : ZMod p) := Nat.pow_le_pow_right hq.pos h2'

/-- **Every ideal is principal**, for the numbers built from a `p`-th root of unity, given:
Minkowski's bound below `M + 1`; a principal prime factor for each prime on the list `L`;
and that every other prime up to `M` has prime factors of norm above `M`. -/
theorem pid_of_certificates (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (M : ℕ)
    (hbound : (4 / Real.pi) ^ ((p - 1) / 2) *
      (((p - 1).factorial : ℝ) / ((p - 1 : ℕ) : ℝ) ^ (p - 1) * √((p : ℝ) ^ (p - 2))) < M + 1)
    (L : List ℕ)
    (hL : ∀ q ∈ L, ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 K), Submodule.IsPrincipal P)
    (hother : ∀ q ≤ M, q.Prime → q ≠ p → q ∈ L ∨ M < q ^ orderOf (q : ZMod p)) :
    IsPrincipalIdealRing (𝓞 K) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hM : ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        √|(discr K : ℝ)|)⌋₊ ≤ M := by
    refine Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr ?_)
    rw [IsCyclotomicExtension.Rat.discr_prime p K, IsCyclotomicExtension.finrank (n := p) K
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two p,
      Nat.totient_prime hp.out]
    have habs : |(((-1) ^ ((p - 1) / 2) * (p : ℕ) ^ (p - 2) : ℤ) : ℝ)| = (p : ℝ) ^ (p - 2) := by
      push_cast
      rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    rw [habs]
    exact_mod_cast hbound
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro q hq hprime
  have hqM : q ≤ M := (Finset.mem_Icc.mp hq).2.trans hM
  by_cases hqp : q = p
  · subst hqp
    have : IsCyclotomicExtension {q ^ (0 + 1)} ℚ K := by simpa using ‹IsCyclotomicExtension {q} ℚ K›
    have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta q ℚ K) (q ^ (0 + 1)) := by
      simp
    exact ⟨span {hζ.toInteger - 1},
      ⟨IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one q 0 hζ,
        IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one q 0 hζ⟩, Or.inr ⟨_, rfl⟩⟩
  rcases hother q hqM hprime hqp with hmem | hlt
  · obtain ⟨P, hP, hprin⟩ := hL q hmem
    exact ⟨P, hP, Or.inr hprin⟩
  · have : Fact q.Prime := ⟨hprime⟩
    obtain ⟨⟨P, hP1, hP2⟩⟩ := (span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
    refine ⟨P, ⟨hP1, hP2⟩, Or.inl ?_⟩
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q K P
      (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hprime hp.out).mp h))]
    exact hM.trans_lt hlt

end Fermat.Kummer

#print axioms Fermat.Kummer.pid_of_certificates
