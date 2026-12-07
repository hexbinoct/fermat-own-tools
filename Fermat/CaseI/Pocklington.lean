import Fermat.CaseI.Certificate

/-!
# A cheap primality proof for the auxiliary prime, and whole blocks of exponents in one check

`auxPrime_of_root` (in `Certificate.lean`) needs a proof that `q = 2kp + 1` is prime. Trial
division is too slow once `q` passes a few million. But `q - 1 = 2k · p` with `p` prime, and
`2k` is tiny compared with `p`. Then **one** residue `a` settles it:

  if `a ^ (q - 1) = 1` modulo `q` and `gcd (a ^ (2k) - 1, q) = 1`, every prime factor `r` of `q`
  is `1` modulo `p`; and if moreover `2k < p + 2`, then `q` is prime.

**This is classical**: Pocklington's criterion (1914), a refinement of Lucas' converse of
Fermat's little theorem. The proof (`dvd_sub_one_of_pocklington`, `prime_of_pocklington`) uses
only the little theorem and the notion of the order of a residue: modulo a prime factor `r`
the order of `a` divides `2kp` but not `2k`, so it is divisible by `p`; it also divides `r - 1`.
Hence `r ≥ p + 1`, and two such factors would give `q ≥ (p + 1)² > 2kp + 1`.

`auxCheck p k a` is one boolean function that the kernel evaluates by plain arithmetic. It takes
a primitive root `a` modulo `q` and checks Pocklington's two conditions together with the
conditions of `auxPrime_of_root` for `g = a ^ p` (which has exact order `2k`). The primality of
the exponent `p` itself is a hypothesis, never proved here.

`rangeCheck` does this for a whole block of consecutive numbers: every number in the block is
either on the list (with its `k` and `a`), or it is even, or it fails Fermat's little theorem
for a given base (`a ^ (n - 1) ≠ 1` modulo `n` with `0 < a < n`), so it is not prime. One kernel
evaluation then gives an auxiliary prime for every prime exponent in the block
(`exists_auxPrime_of_rangeCheck`).

The helper functions live in the namespace `Fermat.Pock`, so that they do not collide with the
functions of `Fermat/CaseI/Families.lean` (whose `powMod` goes one binary digit at a time).
Generated certificates in this format: `tools/gen_case1_v2.py`.
-/

namespace Fermat

/-! ### Pocklington's criterion -/

/-- If `a ^ (2kp) = 1` modulo `q = 2kp + 1` and `a ^ (2k) - 1` is prime to `q`, with `p` prime,
then every prime factor of `q` is `1` modulo `p`. -/
theorem dvd_sub_one_of_pocklington {p k a : ℕ} (hp : p.Prime)
    (h1 : a ^ (2 * k * p) % (2 * k * p + 1) = 1)
    (h2 : Nat.gcd (a ^ (2 * k) % (2 * k * p + 1) - 1) (2 * k * p + 1) = 1)
    {r : ℕ} (hr : r.Prime) (hrq : r ∣ 2 * k * p + 1) : p ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hq1 : 2 * k * p + 1 ≠ 1 := by
    intro h
    rw [h, Nat.mod_one] at h1
    exact absurd h1 (by decide)
  -- the hypotheses, modulo `r`
  have ha : (a : ZMod r) ^ (2 * k * p) = 1 := by
    have h : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hrq)
    simpa using h'
  have hne : (a : ZMod r) ^ (2 * k) ≠ 1 := by
    intro h
    have hB : ((a ^ (2 * k) % (2 * k * p + 1) : ℕ) : ZMod r) = 1 := by
      have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((Nat.mod_modEq (a ^ (2 * k)) (2 * k * p + 1)).of_dvd hrq)
      rw [h', Nat.cast_pow, h]
    have hpos : 1 ≤ a ^ (2 * k) % (2 * k * p + 1) := by
      by_contra h0
      have h0' : a ^ (2 * k) % (2 * k * p + 1) = 0 := by omega
      rw [h0', Nat.cast_zero] at hB
      exact zero_ne_one hB
    have hdvd : r ∣ a ^ (2 * k) % (2 * k * p + 1) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, hB, Nat.cast_one, sub_self]
    have hr1 : r ∣ 1 := h2 ▸ Nat.dvd_gcd hdvd hrq
    exact hr.one_lt.ne' (Nat.dvd_one.mp hr1)
  -- the order of `a` divides `2kp`, not `2k`, hence is divisible by `p`; and it divides `r - 1`
  have hord : orderOf (a : ZMod r) ∣ 2 * k * p := orderOf_dvd_of_pow_eq_one ha
  have hpd : p ∣ orderOf (a : ZMod r) := by
    by_contra hnd
    have hcop : Nat.Coprime (orderOf (a : ZMod r)) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
    exact hne (orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right hord))
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    have hpos : 2 * k * p ≠ 0 := by omega
    rw [h0, zero_pow hpos] at ha
    exact zero_ne_one ha
  exact hpd.trans (ZMod.orderOf_dvd_card_sub_one ha0)

/-- **Pocklington's criterion** for `q = 2kp + 1` with `p` prime and `2k < p + 2`: one residue
`a` with `a ^ (q - 1) = 1` modulo `q` and `gcd (a ^ (2k) - 1, q) = 1` proves that `q` is prime.
Classical (Pocklington 1914). -/
theorem prime_of_pocklington {p k a : ℕ} (hp : p.Prime) (hk : 2 * k < p + 2)
    (h1 : a ^ (2 * k * p) % (2 * k * p + 1) = 1)
    (h2 : Nat.gcd (a ^ (2 * k) % (2 * k * p + 1) - 1) (2 * k * p + 1) = 1) :
    (2 * k * p + 1).Prime := by
  have hq1 : 2 * k * p + 1 ≠ 1 := by
    intro h
    rw [h, Nat.mod_one] at h1
    exact absurd h1 (by decide)
  by_contra hnp
  have hr := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (Nat.succ_pos _) hnp
  have hd := dvd_sub_one_of_pocklington hp h1 h2 hr (Nat.minFac_dvd _)
  have h2le := hr.two_le
  have hle : p ≤ (2 * k * p + 1).minFac - 1 := Nat.le_of_dvd (by omega) hd
  have hp0 := hp.pos
  -- `(p + 1)² ≤ r² ≤ 2kp + 1 ≤ (p + 1) p + 1`
  have hr' : p + 1 ≤ (2 * k * p + 1).minFac := by omega
  have h3 : (p + 1) ^ 2 ≤ 2 * k * p + 1 := (Nat.pow_le_pow_left hr' 2).trans hsq
  have h4 : 2 * k * p ≤ (p + 1) * p := Nat.mul_le_mul_right p (by omega)
  nlinarith

namespace Pock

/-! ### Arithmetic that the kernel runs fast

The kernel computes `+`, `*`, `%`, `^`, `gcd` on numerals with big-number arithmetic, but it
substitutes arguments unevaluated. `force` makes it evaluate a number once before it is used
many times. -/

/-- `force n f = f n`, written so that the kernel evaluates `n` before going on. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | Nat.succ m => f (Nat.succ m)

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

/-- `a ^ e % m`, ten binary digits of the exponent at a time, so that no intermediate number
has more than about a thousand times the digits of `m`. (`(t ^ 32) ^ 32` is `t ^ 1024`.) The
first argument is fuel; when it runs out the plain power is used, so the value does not depend
on it. -/
def powModAux (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % m
  | f + 1, e =>
    bif Nat.blt e 1024 then a ^ e % m
    else ((powModAux m a f (e / 1024)) ^ 32) ^ 32 % m * (a ^ (e % 1024) % m) % m

/-- `a ^ e % m`. -/
def powMod (m a e : ℕ) : ℕ := powModAux m a 8 e

theorem powModAux_step (m a e s t : ℕ) :
    ((a ^ (e / (s * t)) % m) ^ s) ^ t % m * (a ^ (e % (s * t)) % m) % m = a ^ e % m :=
  calc ((a ^ (e / (s * t)) % m) ^ s) ^ t % m * (a ^ (e % (s * t)) % m) % m
      = (a ^ (e / (s * t)) % m) ^ (s * t) % m * (a ^ (e % (s * t)) % m) % m := by
        rw [← pow_mul]
    _ = (a ^ (e / (s * t))) ^ (s * t) % m * (a ^ (e % (s * t)) % m) % m := by
        rw [← Nat.pow_mod]
    _ = (a ^ (e / (s * t))) ^ (s * t) * a ^ (e % (s * t)) % m := (Nat.mul_mod _ _ _).symm
    _ = a ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powModAux_eq (m a : ℕ) : ∀ f e, powModAux m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e; rfl
  | succ f ih =>
    intro e
    rw [powModAux]
    cases Nat.blt e 1024
    · rw [Bool.cond_false, ih]
      exact powModAux_step m a e 32 32
    · rfl

theorem powMod_eq (m a e : ℕ) : powMod m a e = a ^ e % m := powModAux_eq m a 8 e

/-! ### The check for one exponent -/

/-- With `h = g ^ i` modulo `q` and `j = n - i` steps to go: `(g ^ l + 1) ^ n ≠ 1` for
`i ≤ l < n`, `g ^ l ≠ 1` for `i < l < n`, and `g ^ n = 1`. -/
def rootsCheck (q n g : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | j + 1, h =>
    !Nat.beq ((h + 1) ^ n % q) 1 &&
      force (h * g % q) fun h' =>
        (match j with
          | 0 => Nat.beq h' 1
          | _ + 1 => !Nat.beq h' 1) && rootsCheck q n g j h'

theorem rootsCheck_spec (q n g : ℕ) : ∀ j i h, i + j = n → h = g ^ i % q →
    rootsCheck q n g j h = true →
    (∀ l, i ≤ l → l < n → (g ^ l % q + 1) ^ n % q ≠ 1) ∧
      (∀ l, i < l → l < n → g ^ l % q ≠ 1) ∧ (0 < j → g ^ n % q = 1) := by
  intro j
  induction j with
  | zero =>
    intro i h hij _ _
    exact ⟨fun l h1 h2 => by omega, fun l h1 h2 => by omega, fun h0 => absurd h0 (lt_irrefl _)⟩
  | succ j ih =>
    intro i h hij hh hc
    rw [rootsCheck, force_eq, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨hA, hB, hC⟩ := hc
    have hA' : (g ^ i % q + 1) ^ n % q ≠ 1 := by
      rw [← hh]
      intro h1
      rw [h1] at hA
      exact absurd hA (by decide)
    have hh' : h * g % q = g ^ (i + 1) % q := by
      rw [hh, Nat.mod_mul_mod, pow_succ]
    obtain ⟨ih1, ih2, ih3⟩ := ih (i + 1) (h * g % q) (by omega) hh' hC
    refine ⟨fun l h1 h2 => ?_, fun l h1 h2 => ?_, fun _ => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact hA'
      · exact ih1 l h1' h2
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h1'
      · cases j with
        | zero => omega
        | succ j =>
          have hB' : (!Nat.beq (h * g % q) 1) = true := hB
          rw [← hh']
          intro h1
          rw [h1] at hB'
          exact absurd hB' (by decide)
      · exact ih2 l h1' h2
    · cases j with
      | zero =>
        have : n = i + 1 := by omega
        have hB' : Nat.beq (h * g % q) 1 = true := hB
        rw [this, ← hh']
        exact Nat.eq_of_beq_eq_true hB'
      | succ j => exact ih3 (Nat.succ_pos _)

/-- The whole certificate for the exponent `p`: `q = 2kp + 1` and a primitive root `a` modulo
`q`. Checked: `0 < 2k < p + 2`; Pocklington's two conditions for `a`; `g = a ^ p` has exact
order `2k`; no `2k`-th root of unity `h` has `(h + 1) ^ (2k) = 1`; and `p ^ (2k) ≠ 1`. -/
def auxCheck (p k a : ℕ) : Bool :=
  Nat.blt 0 k && Nat.blt (2 * k) (p + 2) &&
    force (2 * k) fun n => force (n * p + 1) fun q =>
      Nat.beq (Nat.gcd (a ^ n % q - 1) q) 1 && !Nat.beq (p ^ n % q) 1 &&
        force (powMod q a p) fun g => rootsCheck q n g n 1

end Pock

open Pock in
/-- **The certificate for one exponent.** If `p` is prime and `auxCheck p k a` evaluates to
`true`, then `2kp + 1` is prime and is a Germain auxiliary prime for `p`. -/
theorem auxPrime_of_auxCheck {p k a : ℕ} (hp : p.Prime) (h : auxCheck p k a = true) :
    AuxPrime p (2 * k * p + 1) := by
  simp only [auxCheck, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
    Bool.not_eq_true', powMod_eq] at h
  obtain ⟨⟨hk0, hk⟩, ⟨hgcd, hpn⟩, hroots⟩ := h
  have hq1 : 1 < 2 * k * p + 1 := by
    have := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hk0) hp.pos
    exact Nat.succ_lt_succ this
  obtain ⟨hA, hB, hC⟩ := rootsCheck_spec _ _ _ (2 * k) 0 1 (by omega)
    (by rw [pow_zero, Nat.mod_eq_of_lt hq1]) hroots
  have hg1 := hC (by omega)
  have hfermat : a ^ (2 * k * p) % (2 * k * p + 1) = 1 := by
    rw [← Nat.pow_mod, ← pow_mul, Nat.mul_comm p (2 * k)] at hg1
    exact hg1
  have hq := prime_of_pocklington hp hk hfermat hgcd
  exact auxPrime_of_root (a ^ p % (2 * k * p + 1)) hp hq hg1 (fun i hi h0 => hB i h0 hi)
    (fun i hi => hA i (Nat.zero_le _) hi) (Nat.ne_of_beq_eq_false hpn)

/-! ### Composite numbers, by Fermat's little theorem read backwards -/

/-- If `0 < a < n` and `a ^ (n - 1) ≠ 1` modulo `n`, then `n` is not prime. -/
theorem not_prime_of_pow_ne_one {n a : ℕ} (h0 : 0 < a) (h1 : a < n)
    (h : a ^ (n - 1) % n ≠ 1) : ¬ n.Prime := by
  intro hn
  have : Fact n.Prime := ⟨hn⟩
  have ha : (a : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 h1
  have h' := ZMod.pow_card_sub_one_eq_one ha
  rw [← Nat.cast_pow] at h'
  have key := ZMod.natCast_eq_natCast_iff' (a ^ (n - 1)) 1 n
  rw [Nat.cast_one, Nat.mod_eq_of_lt hn.one_lt] at key
  exact h (key.mp h')

namespace Pock

/-! ### A whole block of consecutive numbers -/

/-- `n` is not prime: it is even and more than 2, or some `a` on the list with `0 < a < n` has
`a ^ (n - 1) ≠ 1` modulo `n`. -/
def notPrime (bases : List ℕ) (n : ℕ) : Bool :=
  bif Nat.beq (n % 2) 0 then Nat.blt 2 n
  else bases.any fun a => Nat.blt 0 a && Nat.blt a n && !Nat.beq (powMod n a (n - 1)) 1

theorem not_prime_of_notPrime {bases : List ℕ} {n : ℕ} (h : notPrime bases n = true) :
    ¬ n.Prime := by
  rw [notPrime] at h
  cases h2 : Nat.beq (n % 2) 0
  · rw [h2, Bool.cond_false, List.any_eq_true] at h
    obtain ⟨a, _, ha⟩ := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, powMod_eq] at ha
    refine not_prime_of_pow_ne_one ha.1.1 ha.1.2 fun h1 => ?_
    rw [h1] at ha
    exact absurd ha.2 (by decide)
  · rw [h2, Bool.cond_true, Nat.blt_eq] at h
    intro hn
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp
      (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2))
    omega

/-- Every number in `n, n + 1, …` (as many as the fuel says) either heads the list, with a
valid certificate `(p, k, a)`, or is not prime by `notPrime`. The list must be in increasing
order. (The second argument is matched as a successor to make the kernel evaluate it.) -/
def rangeCheck (bases : List ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => true
  | _ + 1, 0, _ => false
  | f + 1, n + 1, [] => notPrime bases (n + 1) && rangeCheck bases f (n + 2) []
  | f + 1, n + 1, c :: L =>
    bif Nat.beq c.1 (n + 1) then auxCheck c.1 c.2.1 c.2.2 && rangeCheck bases f (n + 2) L
    else notPrime bases (n + 1) && rangeCheck bases f (n + 2) (c :: L)

theorem rangeCheck_spec (bases : List ℕ) : ∀ (f n : ℕ) (L : List (ℕ × ℕ × ℕ)),
    rangeCheck bases f n L = true → ∀ p, p.Prime → n ≤ p → p < n + f → ∃ q, AuxPrime p q := by
  intro f
  induction f with
  | zero => intro n L _ p _ h1 h2; omega
  | succ f ih =>
    intro n L h p hp h1 h2
    cases n with
    | zero => simp [rangeCheck] at h
    | succ n =>
      cases L with
      | nil =>
        rw [rangeCheck, Bool.and_eq_true] at h
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
        · exact absurd hp (not_prime_of_notPrime h.1)
        · exact ih (n + 2) [] h.2 p hp h1' (by omega)
      | cons c L =>
        rw [rangeCheck] at h
        cases hc : Nat.beq c.1 (n + 1)
        · rw [hc, Bool.cond_false, Bool.and_eq_true] at h
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
          · exact absurd hp (not_prime_of_notPrime h.1)
          · exact ih (n + 2) (c :: L) h.2 p hp h1' (by omega)
        · rw [hc, Bool.cond_true, Bool.and_eq_true] at h
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
          · have hc' : c.1 = n + 1 := Nat.eq_of_beq_eq_true hc
            rw [← hc'] at hp ⊢
            exact ⟨_, auxPrime_of_auxCheck hp h.1⟩
          · exact ih (n + 2) L h.2 p hp h1' (by omega)

end Pock

/-- **The certificate for a block of exponents.** If `rangeCheck bases (hi - lo) lo L` evaluates
to `true`, every prime `p` with `lo ≤ p < hi` has a Germain auxiliary prime. No primality proof
of any particular number is needed: for the exponents on the list `p.Prime` is the hypothesis,
and the numbers off the list fail Fermat's little theorem for one of the `bases`. -/
theorem exists_auxPrime_of_rangeCheck (bases : List ℕ) (lo hi : ℕ) (L : List (ℕ × ℕ × ℕ))
    (h : Pock.rangeCheck bases (hi - lo) lo L = true) {p : ℕ} (hp : p.Prime)
    (hlo : lo ≤ p) (hhi : p < hi) : ∃ q, AuxPrime p q :=
  Pock.rangeCheck_spec bases _ _ _ h p hp hlo (by omega)

end Fermat
