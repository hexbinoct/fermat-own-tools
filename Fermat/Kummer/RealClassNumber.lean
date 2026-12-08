import Fermat.Kummer.ClassNumber
import Fermat.Kummer.RealCyclotomic

/-!
# Unique factorisation for the *real* numbers built from a `p`-th root of unity, from certificates

`Fermat/Kummer/ClassNumber.lean` reduces "every ideal of `ℤ[ζ]` is principal" to finite checks.
This file does the same for the real subring `ℤ[ζ + ζ⁻¹]`, the ring of integers of the maximal
real subfield `K⁺` of the `p`-th cyclotomic field `K` (`p ≥ 5`). The field `K⁺` has
`n = (p − 1)/2` components, all real, so Minkowski's bound has no factor `(4/π)^…`, and the
discriminant is at most `p^(n−1)`: the bound is far smaller than the one for `K`.

The finite checks that remain for each `p`:

* `hbound`: `n!/nⁿ · √(p^(n−1)) < M + 1` (an inequality between real numbers);
* a list `L` of primes, each with a principal prime factor in `𝓞 K⁺`;
* every other prime `q ≤ M`, `q ≠ p`, has prime factors of norm `q^f > M` in `K⁺`, where
  `f ≥ realOrd o` and `o` is the order of `q` modulo `p`: `f = o` when `o` is odd and
  `f = o/2` when `o` is even (`other_primes_real` reduces this to three decidable statements).

Classical: Minkowski (1891) for the bound; the splitting of primes in `K` is Kummer's and the
passage to the real subfield is the multiplicativity of residue degrees in a tower. All of it is
taken from Mathlib. Not a tool Fermat had.
-/

namespace Fermat.Kummer

open NumberField Ideal

/-! ### The residue degree in the real subfield -/

/-- The residue degree in the real subfield of a prime whose order modulo `p` is `o`. -/
def realOrd (o : ℕ) : ℕ := if o % 2 = 0 then o / 2 else o

/-- If `o = a · b` with `b` equal to 1 or 2, then `realOrd o ≤ a`. -/
theorem realOrd_mul_le {a b : ℕ} (h1 : 0 < b) (h2 : b ≤ 2) : realOrd (a * b) ≤ a := by
  unfold realOrd
  interval_cases b <;> split_ifs <;> omega

/-- A lower bound for `realOrd` of the order of a residue: check that the small powers are
neither 1 nor −1. -/
theorem le_realOrd_of_forall {p : ℕ} [hp : Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) (k : ℕ)
    (h : ∀ m < k, 0 < m → x ^ m ≠ 1 ∧ x ^ m ≠ -1) : k ≤ realOrd (orderOf x) := by
  have h2 := hp.out.two_le
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hx⟩)
  unfold realOrd
  split_ifs with he
  · by_contra hlt
    rw [not_le] at hlt
    have hh : 0 < orderOf x / 2 := by omega
    have hsq : x ^ (orderOf x / 2) * x ^ (orderOf x / 2) = 1 := by
      rw [← pow_add, show orderOf x / 2 + orderOf x / 2 = orderOf x by omega, pow_orderOf_eq_one]
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact pow_ne_one_of_lt_orderOf hh.ne' (by omega) h1
    · exact (h _ hlt hh).2 h1
  · exact le_orderOf_of_forall hx k fun m hm h0 => (h m hm h0).1

/-! ### The finite checks -/

/-- What is checked for each small number `q`: it is on the list `L`, or its powers below some
`k` differ from 1 and from −1 modulo `p` while `q ^ k > M`, or it has a proper divisor, or it is
below 2. -/
def SmallGoodReal (p M : ℕ) (L : List ℕ) (q : ℕ) : Prop :=
  q ∈ L ∨ (∃ k < p, (∀ m < k, 0 < m → (q : ZMod p) ^ m ≠ 1 ∧ (q : ZMod p) ^ m ≠ -1) ∧ M < q ^ k) ∨
    (∃ d < q, 1 < d ∧ d ∣ q) ∨ q < 2

instance (p M : ℕ) (L : List ℕ) : DecidablePred (SmallGoodReal p M L) := fun q => by
  unfold SmallGoodReal
  infer_instance

/-- What is checked for the number `c + p·j` against its table entry `d`: if `d = 0` the number
is below 2 or on the list `L`, otherwise `d` is a proper divisor of it. -/
def facOKC (p c : ℕ) (L : List ℕ) (j d : ℕ) : Bool :=
  if d = 0 then decide (c + p * j < 2 ∨ c + p * j ∈ L)
  else decide (1 < d ∧ d < c + p * j ∧ d ∣ c + p * j)

/-- The table `l` is checked entry by entry, starting at `j`. Written as a recursion on the
list so that the kernel can evaluate it for thousands of entries. -/
def checkFromC (p c : ℕ) (L : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, d :: l => facOKC p c L j d && checkFromC p c L (j + 1) l

theorem checkFromC_spec (p c : ℕ) (L : List ℕ) : ∀ (l : List ℕ) (j : ℕ),
    checkFromC p c L j l = true → ∀ i < l.length, facOKC p c L (j + i) (l.getD i 0) = true
  | [], _, _, i, hi => absurd hi (by simp)
  | d :: l, j, h, i, hi => by
    rw [checkFromC, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := checkFromC_spec p c L l (j + 1) h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- A prime `q` of the form `c + p·j`, with `j` inside the table, is on the list, when the
table for `c` is checked. -/
theorem mem_of_checkFromC {p c : ℕ} {L fac : List ℕ}
    (hchk : checkFromC p c L 0 fac = true) {q : ℕ} (hq : q.Prime)
    (hq' : q = c + p * (q / p)) (hj : q / p < fac.length) : q ∈ L := by
  have hc := checkFromC_spec p c L fac 0 hchk (q / p) hj
  rw [Nat.zero_add, facOKC] at hc
  have h2 := hq.two_le
  split_ifs at hc with hd0
  · rcases of_decide_eq_true hc with h | h
    · rw [← hq'] at h
      omega
    · rwa [← hq'] at h
  · obtain ⟨hd1, hd2, hd3⟩ := of_decide_eq_true hc
    rw [← hq'] at hd2 hd3
    rcases (Nat.dvd_prime hq).mp hd3 with h | h <;> omega

/-- **The primes that need no generator, in the real subfield.** Every prime `q ≤ M` other than
`p` is on the list `L` or has `q ^ f > M`, `f = realOrd` of the order of `q` modulo `p`. Three
finite checks are asked for: the numbers `1 + p·j ≤ M` and `(p − 1) + p·j ≤ M` not on the list
are composite (`fac1`, `fac2` give a divisor of each; the tables need only reach the last such
number, hence the two lengths), and each `q ≤ B`, where `(B + 1)² > M`, is on the list, or has
small powers different from `±1`, or is not a prime. -/
theorem other_primes_real (p M : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) (L : List ℕ) (B : ℕ)
    (hB : M < (B + 1) ^ 2)
    (fac1 fac2 : List ℕ) (hlen1 : (M + p - 1) / p ≤ fac1.length)
    (hlen2 : (M + 1) / p ≤ fac2.length)
    (h1 : checkFromC p 1 L 0 fac1 = true) (h2 : checkFromC p (p - 1) L 0 fac2 = true)
    (h3 : ∀ q < B + 1, q ≠ p → SmallGoodReal p M L q) :
    ∀ q ≤ M, q.Prime → q ≠ p → q ∈ L ∨ M < q ^ realOrd (orderOf (q : ZMod p)) := by
  intro q hqM hq hqp
  have hp2 : 2 ≤ p := by omega
  have hx : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h).symm
  by_cases hqB : q < B + 1
  · rcases h3 q hqB hqp with h | ⟨k, -, hk, hMk⟩ | ⟨d, hd1, hd2, hd3⟩ | h
    · exact Or.inl h
    · exact Or.inr (hMk.trans_le (Nat.pow_le_pow_right hq.pos (le_realOrd_of_forall hx k hk)))
    · rcases (Nat.dvd_prime hq).mp hd3 with h | h <;> omega
    · exact absurd hq.two_le (by omega)
  · by_cases hone : (q : ZMod p) = 1
    · left
      have hmod : q % p = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff' q 1 p).mp (by simpa using hone)
        rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at h
      have hdm := Nat.div_add_mod q p
      have hmul : (q / p + 1) * p = p * (q / p) + p := by ring
      refine mem_of_checkFromC h1 hq (by omega) (lt_of_lt_of_le ?_ hlen1)
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      omega
    · by_cases hneg : (q : ZMod p) = -1
      · left
        have hmod : q % p = p - 1 := by
          have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
          have h := (ZMod.natCast_eq_natCast_iff' q (p - 1) p).mp (by rw [hc]; exact hneg)
          rwa [Nat.mod_eq_of_lt (by omega : p - 1 < p)] at h
        have hdm := Nat.div_add_mod q p
        have hmul : (q / p + 1) * p = p * (q / p) + p := by ring
        refine mem_of_checkFromC h2 hq (by omega) (lt_of_lt_of_le ?_ hlen2)
        rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
        omega
      · right
        have h2' : 2 ≤ realOrd (orderOf (q : ZMod p)) :=
          le_realOrd_of_forall hx 2 fun m hm h0 => by
            obtain rfl : m = 1 := by omega
            simpa using ⟨hone, hneg⟩
        calc M < (B + 1) ^ 2 := hB
          _ ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ q ^ realOrd (orderOf (q : ZMod p)) := Nat.pow_le_pow_right hq.pos h2'

/-! ### A prime element dividing `q` -/

/-- A prime element dividing the rational prime `q` generates a prime ideal over `q`. -/
theorem span_mem_primesOver_of_prime_dvd {R : Type*} [CommRing R]
    {q : ℕ} (hq : q.Prime) {π : R} (hπ : Prime π) (hdvd : π ∣ (q : R)) :
    span {π} ∈ primesOver (span {(q : ℤ)}) R := by
  refine ⟨(span_singleton_prime hπ.ne_zero).mpr hπ, ⟨?_⟩⟩
  have hmax : (span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine hmax.eq_of_le (fun h => ?_) ?_
  · have h1 : (1 : ℤ) ∈ (span {π}).under ℤ := by rw [h]; trivial
    rw [Ideal.mem_comap, map_one, ← Ideal.eq_top_iff_one, span_singleton_eq_top] at h1
    exact hπ.not_isUnit h1
  · rw [span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, eq_intCast,
      Int.cast_natCast, mem_span_singleton]
    exact hdvd

/-! ### The real subfield of the `p`-th cyclotomic field -/

section Real

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

/-- The discriminant of the real subfield is at most `p^(n−1)`, `n = (p − 1)/2`: its square
divides the discriminant `± p^(p−2)` of the cyclotomic field. (It is equal to `p^(n−1)`; only
the bound is needed.) -/
theorem natAbs_discr_maximalRealSubfield_le :
    (discr (maximalRealSubfield K)).natAbs ≤ p ^ ((p - 1) / 2 - 1) := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow (maximalRealSubfield K)
    (𝓞 (maximalRealSubfield K)) K (𝓞 K)
  have habs : ((-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ (p - 2)).natAbs = p ^ (p - 2) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
      one_mul, Int.natAbs_natCast]
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K,
    IsCyclotomicExtension.Rat.discr_prime p K, habs] at h
  obtain ⟨b, hb, hbe⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro_left _ h.symm)
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show (discr (maximalRealSubfield K)).natAbs ∣ p ^ b by
      rw [← hbe]; exact dvd_pow_self _ two_ne_zero)
  rw [hc, ← pow_mul] at hbe
  have hcb := Nat.pow_right_injective hp.out.two_le hbe
  rw [hc]
  refine Nat.pow_le_pow_right hp.out.pos ?_
  have := hp.out.eq_two_or_odd
  omega

end Real

/-- **Every ideal is principal**, for the real numbers built from a `p`-th root of unity
(`p ≥ 5`), given: Minkowski's bound below `M + 1`; a principal prime factor for each prime on
the list `L`; and that every other prime up to `M` has prime factors of norm above `M`. -/
theorem pid_real_of_certificates (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] (M : ℕ)
    (hbound : ((((p - 1) / 2).factorial : ℕ) : ℝ) / (((p - 1) / 2 : ℕ) : ℝ) ^ ((p - 1) / 2) *
      √((p : ℝ) ^ ((p - 1) / 2 - 1)) < M + 1)
    (L : List ℕ)
    (hL : ∀ q ∈ L, ∃ P ∈ primesOver (span {(q : ℤ)}) (𝓞 (maximalRealSubfield K)),
      Submodule.IsPrincipal P)
    (hother : ∀ q ≤ M, q.Prime → q ≠ p → q ∈ L ∨ M < q ^ realOrd (orderOf (q : ZMod p))) :
    IsPrincipalIdealRing (𝓞 (maximalRealSubfield K)) := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  have : IsAbelianGalois ℚ (maximalRealSubfield K) :=
    IsAbelianGalois.tower_bot ℚ (maximalRealSubfield K) K
  have hn : p = 2 * ((p - 1) / 2) + 1 := by
    have := hp.out.eq_two_or_odd
    omega
  have hM : ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces (maximalRealSubfield K) *
      ((Module.finrank ℚ (maximalRealSubfield K)).factorial /
        (Module.finrank ℚ (maximalRealSubfield K)) ^ (Module.finrank ℚ (maximalRealSubfield K)) *
        √|(discr (maximalRealSubfield K) : ℝ)|)⌋₊ ≤ M := by
    refine Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr ?_)
    rw [IsTotallyReal.nrComplexPlaces_eq_zero, finrank_maximalRealSubfield p K, pow_zero, one_mul]
    have hb' : ((((p - 1) / 2).factorial : ℕ) : ℝ) / (((p - 1) / 2 : ℕ) : ℝ) ^ ((p - 1) / 2) *
        √((p : ℝ) ^ ((p - 1) / 2 - 1)) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hbound
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)) hb'
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast natAbs_discr_maximalRealSubfield_le p K
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro q hq hprime
  have hqM : q ≤ M := (Finset.mem_Icc.mp hq).2.trans hM
  by_cases hqp : q = p
  · subst hqp
    have hζ := IsCyclotomicExtension.zeta_spec q ℚ K
    have hdvd : realMu hζ ∣ (q : 𝓞 (maximalRealSubfield K)) :=
      (dvd_pow_self _ (by omega : (q - 1) / 2 ≠ 0)).trans (realMu_pow_associated hζ hn).dvd
    exact ⟨span {realMu hζ},
      span_mem_primesOver_of_prime_dvd hprime (realMu_prime hζ (by omega)) hdvd, Or.inr ⟨_, rfl⟩⟩
  rcases hother q hqM hprime hqp with hmem | hlt
  · obtain ⟨P, hP, hprin⟩ := hL q hmem
    exact ⟨P, hP, Or.inr hprin⟩
  · have : Fact q.Prime := ⟨hprime⟩
    obtain ⟨⟨P, hP1, hP2⟩⟩ :=
      (span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 (maximalRealSubfield K))
    obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := P.nonempty_primesOver (S := 𝓞 K)
    have hQ3 : Q.LiesOver (span {(q : ℤ)}) := LiesOver.trans Q P _
    refine ⟨P, ⟨hP1, hP2⟩,
      Or.inl (hM.trans_lt (hlt.trans_le (Nat.pow_le_pow_right hprime.pos ?_)))⟩
    -- residue degrees multiply in the tower `ℤ ⊆ 𝓞 K⁺ ⊆ 𝓞 K`
    have htower := inertiaDeg_tower (R := ℤ) P Q
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q K Q
      (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hprime hp.out).mp h))] at htower
    -- the upper step has degree 2, so its residue degree is 1 or 2
    have hpos : 0 < Q.inertiaDeg (𝓞 (maximalRealSubfield K)) := Q.inertiaDeg_pos _
    have hle : Q.inertiaDeg (𝓞 (maximalRealSubfield K)) ≤ 2 := by
      have : IsGalois (maximalRealSubfield K) K := IsGalois.tower_top_of_isGalois ℚ _ K
      have hcard := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K)
        (K ≃ₐ[maximalRealSubfield K] K)
      rw [inertiaDegIn_eq_inertiaDeg P Q (K ≃ₐ[maximalRealSubfield K] K),
        IsGalois.card_aut_eq_finrank,
        Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K] at hcard
      exact Nat.le_of_dvd two_pos (Dvd.intro_left _ ((mul_assoc _ _ _).trans hcard))
    rw [htower]
    exact realOrd_mul_le hpos hle

/-! ### The checks in use

For `p = 13`, `M = 9`, empty list: every prime `q ≤ 9` has `q ^ realOrd (order of q) > 9`
(the orders of 2, 3, 5, 7 modulo 13 are 12, 3, 4, 12). -/

example : ∀ q < 3 + 1, q ≠ 13 → SmallGoodReal 13 9 [] q := by decide

example : checkFromC 13 1 [] 0 [0] = true ∧ checkFromC 13 (13 - 1) [] 0 [] = true := by decide

/-- The tables for `p = 5` up to 14: `1, 6` and `4, 9, 14`. -/
example : checkFromC 5 1 [] 0 [0, 2] = true ∧ checkFromC 5 (5 - 1) [] 0 [2, 3, 2] = true := by
  decide

example : ∀ q ≤ 9, q.Prime → q ≠ 13 →
    q ∈ ([] : List ℕ) ∨ 9 < q ^ realOrd (orderOf (q : ZMod 13)) :=
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  other_primes_real 13 9 (by norm_num) [] 3 (by norm_num) [0] [] (by decide) (by decide)
    (by decide) (by decide) (by decide)

end Fermat.Kummer

#print axioms Fermat.Kummer.pid_real_of_certificates
#print axioms Fermat.Kummer.other_primes_real
