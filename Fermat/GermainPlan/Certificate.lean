import Fermat.GermainPlan.Finite

/-!
# Certificates for a complete list of restrictive primes

`Fermat/GermainPlan/Finite.lean` bounds the restrictive primes for an odd exponent `p` by
`schurBound p`, and `Fermat/GermainPlan/Lines.lean` by a number of order `p ^ 4`. To turn a
bound into a complete list one has to show that every other prime below it is *not*
restrictive. This file has the tools; the lists themselves are generated
(`Fermat/GermainPlan/Complete.lean`).

* A prime `q > 2` with `p` prime to `q - 1` is never restrictive: every residue is a `p`-th
  power, and `1 + 1 + (-2) = 0` (`not_restrictive_of_coprime`). For a prime exponent this
  disposes of every `q` that is not `1 (mod p)`.
* For the remaining primes `q = 1 (mod 2p)` a witness is enough: numbers `a`, `b`, not
  divisible by `q`, with `q ∣ a ^ p + 1 + b ^ p` (`not_restrictive_of_witness`).
* To cover a whole range without asking Lean which numbers are prime, the certificate has one
  line for every number `q = lo, lo + 2p, lo + 4p, …`: a proper divisor of `q`, or a witness,
  or nothing if `q` is on the list of exceptions. `checkFrom` checks such a table by plain
  arithmetic on natural numbers, so the kernel can run it, and `coveredOn_of_checkFrom` says
  what a successful check means.
-/

namespace Fermat

/-! ## Primes that are not `1` modulo the exponent -/

/-- If `p` is prime to `q - 1`, every residue modulo the prime `q` is a `p`-th power; then
`1 + 1 + (-2) = 0` shows that `q` is not restrictive, unless `q = 2`. -/
theorem not_restrictive_of_coprime {p q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (h : Nat.Coprime p (q - 1)) : ¬Restrictive p q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm h2)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime h (by omega)
  have h2' : (-2 : ZMod q) ≠ 0 := by
    have h2n : ((2 : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)
    rw [neg_ne_zero]
    exact_mod_cast h2n
  -- `(-2) ^ m` is a `p`-th root of `-2`
  have hw : ((-2 : ZMod q) ^ m) ^ p = -2 := by
    rw [← pow_mul, mul_comm, ← Nat.div_add_mod (p * m) (q - 1), hm, pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one h2', one_pow, one_mul, pow_one]
  intro hr
  have h0 := hr 1 1 ((-2) ^ m) (by rw [hw, one_pow]; ring)
  rw [one_mul, one_mul] at h0
  exact pow_ne_zero m h2' h0

/-! ## Witnesses -/

/-- A witness that the prime `q` is not restrictive: `q ∣ a ^ p + 1 + b ^ p` with `a`, `b` not
divisible by `q`. Stated with remainders, so that it can be checked by arithmetic. -/
theorem not_restrictive_of_witness {p q : ℕ} (a b : ℕ) (hq : q.Prime)
    (h : (a ^ p + 1 + b ^ p) % q = 0) (ha : a % q ≠ 0) (hb : b % q ≠ 0) :
    ¬Restrictive p q := by
  have : Fact q.Prime := ⟨hq⟩
  intro hr
  have e : (a : ZMod q) ^ p + 1 ^ p + (b : ZMod q) ^ p = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mod_eq_zero h)
    push_cast at this
    rw [one_pow]
    exact this
  have h0 := hr a 1 b e
  rw [mul_one, mul_eq_zero, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact ha (Nat.mod_eq_zero_of_dvd h0)
  · exact hb (Nat.mod_eq_zero_of_dvd h0)

/-! ## Tables -/

/-- One line `(d, a, b)` of a table, for the number `q`: either `d` is a proper divisor of `q`,
or `a`, `b` is a witness. -/
def certOK (p q : ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  (c.1 != 1 && c.1 != q && q % c.1 == 0) ||
    ((c.2.1 ^ p + 1 + c.2.2 ^ p) % q == 0 && c.2.1 % q != 0 && c.2.2 % q != 0)

theorem not_restrictive_of_certOK {p q : ℕ} {c : ℕ × ℕ × ℕ} (h : certOK p q c = true)
    (hq : q.Prime) : ¬Restrictive p q := by
  obtain ⟨d, a, b⟩ := c
  simp only [certOK, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h3)) (by tauto)
  · exact not_restrictive_of_witness a b hq h1 h2 h3

/-- Check a table: its lines are for the numbers `q, q + 2p, q + 4p, …` in turn. A number on
the list `exc` of exceptions needs no line that passes. -/
def checkFrom (p : ℕ) (exc : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | q, c :: l => (exc.contains q || certOK p q c) && checkFrom p exc (q + 2 * p) l

/-- Between `lo` and `hi`, every restrictive prime `q = 1 (mod 2p)` is on the list `exc`. -/
def CoveredOn (p : ℕ) (exc : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q % (2 * p) = 1 → q.Prime → Restrictive p q → q ∈ exc

/-- What a successful check of a table means. -/
theorem coveredOn_of_checkFrom {p : ℕ} {exc : List ℕ} :
    ∀ (l : List (ℕ × ℕ × ℕ)) (lo : ℕ) {hi : ℕ}, checkFrom p exc lo l = true →
      lo % (2 * p) = 1 → lo + 2 * p * l.length = hi → CoveredOn p exc lo hi := by
  intro l
  induction l with
  | nil =>
    intro lo hi _ _ hhi q h1 h2 _ _ _
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hhi
    omega
  | cons c l ih =>
    intro lo hi h hlo hhi q h1 h2 hmod hq hr
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with hc | hc
      · exact List.contains_iff_mem.mp hc
      · exact absurd hr (not_restrictive_of_certOK hc hq)
    · have hstep : lo + 2 * p ≤ q := by
        have hd : 2 * p ∣ q - lo := (Nat.modEq_iff_dvd' h1).mp (hlo.trans hmod.symm)
        have := Nat.le_of_dvd (by omega) hd
        omega
      refine ih (lo + 2 * p) h.2 (by rw [Nat.add_mod_right]; exact hlo) ?_ q hstep h2 hmod hq hr
      rw [← hhi, List.length_cons, Nat.mul_succ]
      omega

theorem CoveredOn.append {p : ℕ} {exc : List ℕ} {a b c : ℕ} (h1 : CoveredOn p exc a b)
    (h2 : CoveredOn p exc b c) : CoveredOn p exc a c := fun q hq1 hq2 hm hp hr =>
  (lt_or_ge q b).elim (fun h => h1 q hq1 h hm hp hr) (fun h => h2 q h hq2 hm hp hr)

/-! ## From a table to a complete list -/

/-- For an odd prime exponent `p`: if the tables cover everything from `2p + 1` up to `hi`,
then a restrictive prime below `hi` is `2` or on the list `exc`. -/
theorem eq_two_or_mem_of_restrictive_of_lt {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {exc : List ℕ} {hi : ℕ} (hc : CoveredOn p exc (2 * p + 1) hi) {q : ℕ} (hq : q.Prime)
    (hr : Restrictive p q) (hlt : q < hi) : q = 2 ∨ q ∈ exc := by
  by_cases h2 : q = 2
  · exact Or.inl h2
  right
  have hq1 : 1 < q := hq.one_lt
  have hoddq : q % 2 = 1 := hq.eq_two_or_odd.resolve_left h2
  -- `p` divides `q - 1`, or else every residue is a `p`-th power
  have hpd : p ∣ q - 1 := by
    by_contra hnd
    exact not_restrictive_of_coprime hq h2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd) hr
  have h2d : 2 ∣ q - 1 := by omega
  obtain ⟨t, ht⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hodd) h2d hpd
  have hqt : q = 2 * p * t + 1 := by omega
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · omega
    · exact h
  have hmod : q % (2 * p) = 1 := by
    rw [hqt, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by have := hp.two_le; omega)
  have hge : 2 * p + 1 ≤ q := by
    have := Nat.le_mul_of_pos_right (2 * p) ht0
    omega
  exact hc q hge hlt hmod hq hr

/-- For an odd prime exponent `p`: if the tables cover everything from `2p + 1` to beyond
`schurBound p`, then the restrictive primes are `2` and those on the list `exc`, at most. -/
theorem eq_two_or_mem_of_restrictive {p : ℕ} (hp : p.Prime) (hodd : Odd p) {exc : List ℕ}
    {hi : ℕ} (hc : CoveredOn p exc (2 * p + 1) hi) (hhi : schurBound p < hi) {q : ℕ}
    (hq : q.Prime) (hr : Restrictive p q) : q = 2 ∨ q ∈ exc :=
  eq_two_or_mem_of_restrictive_of_lt hp hodd hc hq hr
    (lt_of_le_of_lt (le_schurBound_of_restrictive hodd hq hr) hhi)

end Fermat
