import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Jauser42

/-! Exclusion of `A^4 + B^4 = C^p` for coprime `A, B` when `C ≢ 1 (mod 16)`. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro A B C p _ _ _ hp hpp hcop hc16 heq
  have hc_odd : C % 2 = 1 := by
    by_contra hnot
    have h2c : 2 ∣ C := by omega
    have h8c : 8 ∣ C ^ p :=
      (show 2 ^ 3 = 8 by decide) ▸ (pow_dvd_pow_of_dvd h2c 3).trans (pow_dvd_pow C (by omega : 3 ≤ p))
    have h8 : (A : ZMod 8) ^ 4 + (B : ZMod 8) ^ 4 = 0 := by
      have h' := congrArg (fun n : ℕ => (n : ZMod 8)) heq
      have hcp0 : ((C ^ p : ℕ) : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h8c
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hcp0] at h'
      exact h'
    have htab : ∀ x y : ZMod 8, x ^ 4 + y ^ 4 = 0 → x.val % 2 = 0 ∧ y.val % 2 = 0 := by decide
    obtain ⟨hA0, hB0⟩ := htab (A : ZMod 8) (B : ZMod 8) h8
    simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] at hA0 hB0
    exact Nat.prime_two.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hA0) (Nat.dvd_of_mod_eq_zero hB0))
  have hcp4 : (C : ZMod 16) ^ 4 = 1 := by
    have htab : ∀ c : ZMod 16, c.val % 2 = 1 → c ^ 4 = 1 := by decide
    apply htab
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using hc_odd
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hcp : (C : ZMod 16) ^ p = (C : ZMod 16) ^ (p % 4) := by
    conv_lhs => rw [← Nat.div_add_mod p 4, pow_add, pow_mul, hcp4, one_pow, one_mul]
  have h16 : (A : ZMod 16) ^ 4 + (B : ZMod 16) ^ 4 = (C : ZMod 16) ∨
      (A : ZMod 16) ^ 4 + (B : ZMod 16) ^ 4 = (C : ZMod 16) ^ 3 := by
    have h' := congrArg (fun n : ℕ => (n : ZMod 16)) heq
    push_cast at h'
    rw [hcp] at h'
    rcases hp4 with hp1 | hp3
    · left; rwa [hp1, pow_one] at h'
    · right; rwa [hp3] at h'
  have hab : (A : ZMod 16) ^ 4 + (B : ZMod 16) ^ 4 = 0 ∨
      (A : ZMod 16) ^ 4 + (B : ZMod 16) ^ 4 = 1 ∨
      (A : ZMod 16) ^ 4 + (B : ZMod 16) ^ 4 = 2 :=
    (by decide : ∀ x y : ZMod 16, x ^ 4 + y ^ 4 = 0 ∨ x ^ 4 + y ^ 4 = 1 ∨ x ^ 4 + y ^ 4 = 2)
      (A : ZMod 16) (B : ZMod 16)
  have hcmod1 : (C : ZMod 16) = 1 := by
    have htab : ∀ c s : ZMod 16, c.val % 2 = 1 → (s = 0 ∨ s = 1 ∨ s = 2) →
        (s = c ∨ s = c ^ 3) → c = 1 := by decide
    apply htab (C : ZMod 16) ((A : ZMod 16) ^ 4 + (B : ZMod 16) ^ 4) _ hab h16
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using hc_odd
  have hval := congrArg ZMod.val hcmod1
  rw [ZMod.val_natCast, show (1 : ZMod 16).val = 1 by decide] at hval
  exact hc16 hval
