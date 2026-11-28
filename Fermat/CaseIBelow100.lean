import Fermat.Germain

/-!
# Case I of Fermat's Last Theorem for every prime exponent below 100

Each exponent gets an auxiliary prime `q = 2 k p + 1`; Lean's kernel checks Germain's two
conditions by direct computation. No tool later than Fermat's little theorem is involved.
-/

namespace Fermat

set_option maxRecDepth 100000

theorem aux_3 : AuxPrime 3 7 :=
  auxPrime_of_check (p := 3) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_5 : AuxPrime 5 11 :=
  auxPrime_of_check (p := 5) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_7 : AuxPrime 7 29 :=
  auxPrime_of_check (p := 7) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_11 : AuxPrime 11 23 :=
  auxPrime_of_check (p := 11) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_13 : AuxPrime 13 53 :=
  auxPrime_of_check (p := 13) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_17 : AuxPrime 17 137 :=
  auxPrime_of_check (p := 17) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_19 : AuxPrime 19 191 :=
  auxPrime_of_check (p := 19) (k := 5) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_23 : AuxPrime 23 47 :=
  auxPrime_of_check (p := 23) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_29 : AuxPrime 29 59 :=
  auxPrime_of_check (p := 29) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_31 : AuxPrime 31 311 :=
  auxPrime_of_check (p := 31) (k := 5) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_37 : AuxPrime 37 149 :=
  auxPrime_of_check (p := 37) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_41 : AuxPrime 41 83 :=
  auxPrime_of_check (p := 41) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_43 : AuxPrime 43 173 :=
  auxPrime_of_check (p := 43) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_47 : AuxPrime 47 659 :=
  auxPrime_of_check (p := 47) (k := 7) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_53 : AuxPrime 53 107 :=
  auxPrime_of_check (p := 53) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_59 : AuxPrime 59 827 :=
  auxPrime_of_check (p := 59) (k := 7) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_61 : AuxPrime 61 977 :=
  auxPrime_of_check (p := 61) (k := 8) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_67 : AuxPrime 67 269 :=
  auxPrime_of_check (p := 67) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_71 : AuxPrime 71 569 :=
  auxPrime_of_check (p := 71) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_73 : AuxPrime 73 293 :=
  auxPrime_of_check (p := 73) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_79 : AuxPrime 79 317 :=
  auxPrime_of_check (p := 79) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_83 : AuxPrime 83 167 :=
  auxPrime_of_check (p := 83) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_89 : AuxPrime 89 179 :=
  auxPrime_of_check (p := 89) (k := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem aux_97 : AuxPrime 97 389 :=
  auxPrime_of_check (p := 97) (k := 2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- Every odd prime below 100 has a Germain auxiliary prime. -/
theorem exists_auxPrime_of_lt_100 {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : p < 100) :
    ∃ q, AuxPrime p q := by
  interval_cases p
  all_goals first
    | (norm_num at hp; done)
    | (have h2 : ¬ Odd 2 := by decide
       exact absurd hodd h2)
    | exact ⟨_, aux_3⟩
    | exact ⟨_, aux_5⟩
    | exact ⟨_, aux_7⟩
    | exact ⟨_, aux_11⟩
    | exact ⟨_, aux_13⟩
    | exact ⟨_, aux_17⟩
    | exact ⟨_, aux_19⟩
    | exact ⟨_, aux_23⟩
    | exact ⟨_, aux_29⟩
    | exact ⟨_, aux_31⟩
    | exact ⟨_, aux_37⟩
    | exact ⟨_, aux_41⟩
    | exact ⟨_, aux_43⟩
    | exact ⟨_, aux_47⟩
    | exact ⟨_, aux_53⟩
    | exact ⟨_, aux_59⟩
    | exact ⟨_, aux_61⟩
    | exact ⟨_, aux_67⟩
    | exact ⟨_, aux_71⟩
    | exact ⟨_, aux_73⟩
    | exact ⟨_, aux_79⟩
    | exact ⟨_, aux_83⟩
    | exact ⟨_, aux_89⟩
    | exact ⟨_, aux_97⟩

/-- **Case I for all prime exponents below 100**, integer form. -/
theorem caseI_lt_100 {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : p < 100) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z := by
  obtain ⟨q, aux⟩ := exists_auxPrime_of_lt_100 hp hodd hlt
  exact caseI hp hodd aux h hxy hyz hzx

/-- The same in Fermat's own formulation: if `x ^ p + y ^ p = z ^ p` in coprime natural numbers
and `p < 100` is an odd prime, then `p` divides one of `x`, `y`, `z`. -/
theorem caseI_nat_lt_100 {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : p < 100) {x y z : ℕ}
    (h : x ^ p + y ^ p = z ^ p) (hxy : Nat.Coprime x y) : p ∣ x * y * z := by
  have hZ : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast h
  have h0 : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    rw [hodd.neg_pow, hZ]; ring
  have cxy : IsCoprime (x : ℤ) y := Nat.isCoprime_iff_coprime.mpr hxy
  have cyz : IsCoprime (y : ℤ) z := by
    have : IsCoprime (y : ℤ) ((x : ℤ) ^ p + (y : ℤ) * (y : ℤ) ^ (p - 1)) :=
      (cxy.symm.pow_right).add_mul_left_right _
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hZ] at this
    exact (IsCoprime.pow_right_iff hp.pos).mp this
  have czx : IsCoprime (z : ℤ) x := by
    have : IsCoprime (x : ℤ) ((y : ℤ) ^ p + (x : ℤ) * (x : ℤ) ^ (p - 1)) :=
      (cxy.pow_right).add_mul_left_right _
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, add_comm, hZ] at this
    exact ((IsCoprime.pow_right_iff hp.pos).mp this).symm
  have := caseI_lt_100 hp hodd hlt h0 cxy cyz.neg_right czx.neg_left
  rw [mul_neg, dvd_neg] at this
  exact_mod_cast this

end Fermat

#print axioms Fermat.caseI_nat_lt_100
