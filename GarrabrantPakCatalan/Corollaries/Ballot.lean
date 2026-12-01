import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Infinite
import GarrabrantPakCatalan.Obstruction.MainTheorem

/-!
# Ballot Numbers Are Not `ℕ`-Rational Diagonals

For every fixed integer `k ≥ 1`, we prove that the ballot sequence
`B_k(n) = Nat.choose (2 * n) n - Nat.choose (2 * n) (n + k)` is not eventually equal to
the complete main diagonal of any `ℕ`-rational formal power series.
-/

namespace GarrabrantPakCatalan

/-- The `k`-th ballot sequence `B_k(n) = Nat.choose (2 * n) n - Nat.choose (2 * n) (n + k)`. -/
def ballot (k n : ℕ) : ℕ :=
  Nat.choose (2 * n) n - Nat.choose (2 * n) (n + k)

private lemma choose_two_mul_antitone (m : ℕ) :
    ∀ j : ℕ, Nat.choose (2 * m) (m + j + 1) ≤ Nat.choose (2 * m) (m + j) := by
  intro j
  have h1 := Nat.choose_succ_right_eq (2 * m) (m + j)
  by_cases hle : m + j ≤ 2 * m
  · have hmul : Nat.choose (2 * m) (m + j + 1) * (m + j + 1) ≤
        Nat.choose (2 * m) (m + j) * (m + j + 1) := by
      calc Nat.choose (2 * m) (m + j + 1) * (m + j + 1)
          = Nat.choose (2 * m) (m + j) * (2 * m - (m + j)) := h1
        _ ≤ Nat.choose (2 * m) (m + j) * (m + j + 1) :=
            Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)
  · have hzero : Nat.choose (2 * m) (m + j + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]
    exact Nat.zero_le _

private lemma choose_two_mul_le_central (m : ℕ) :
    ∀ j : ℕ, Nat.choose (2 * m) (m + j) ≤ Nat.choose (2 * m) m := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : Nat.choose (2 * m) (m + (j + 1)) ≤ Nat.choose (2 * m) (m + j) := by
      simpa [Nat.add_assoc] using choose_two_mul_antitone m j
    exact hstep.trans ih

lemma ballot_pos (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : 1 ≤ ballot k n := by
  unfold ballot
  have hlt : Nat.choose (2 * n) (n + 1) < Nat.choose (2 * n) n := by
    have h1 := Nat.choose_succ_right_eq (2 * n) n
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h1
    have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
    nlinarith
  have hle : Nat.choose (2 * n) (n + k) ≤ Nat.choose (2 * n) (n + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := choose_two_mul_antitone n (1 + d)
      have hstep' : Nat.choose (2 * n) (n + (1 + (d + 1))) ≤
          Nat.choose (2 * n) (n + (1 + d)) := by
        simpa [Nat.add_assoc] using hstep
      exact hstep'.trans ih
  omega

lemma ballot_le_pow (k n : ℕ) : ballot k n ≤ 4 ^ n := by
  calc ballot k n
      ≤ Nat.choose (2 * n) n := Nat.sub_le _ _
    _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
    _ = 4 ^ n := by rw [pow_mul]; norm_num

lemma ballot_step_bound (m j : ℕ) :
    (m + 1) * (Nat.choose (2 * m) (m + j) - Nat.choose (2 * m) (m + j + 1)) ≤
      (2 * j + 1) * Nat.choose (2 * m) m := by
  have hanti := choose_two_mul_antitone m j
  have hcent := choose_two_mul_le_central m j
  have h1 := Nat.choose_succ_right_eq (2 * m) (m + j)
  by_cases hle : m + j ≤ 2 * m
  · have hmul : (m + j + 1) * (Nat.choose (2 * m) (m + j) - Nat.choose (2 * m) (m + j + 1)) =
        (2 * j + 1) * Nat.choose (2 * m) (m + j) := by
      have hsub : (m + j + 1) - (2 * m - (m + j)) = 2 * j + 1 := by omega
      zify [hanti]
      have h1z : (Nat.choose (2 * m) (m + j + 1) : ℤ) * ((m + j + 1 : ℕ) : ℤ) =
          (Nat.choose (2 * m) (m + j) : ℤ) * ((2 * m - (m + j) : ℕ) : ℤ) := by
        exact_mod_cast h1
      have h2z : ((2 * m - (m + j) : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by omega
      rw [h2z] at h1z
      push_cast at h1z ⊢
      linarith
    calc (m + 1) * (Nat.choose (2 * m) (m + j) - Nat.choose (2 * m) (m + j + 1))
        ≤ (m + j + 1) * (Nat.choose (2 * m) (m + j) - Nat.choose (2 * m) (m + j + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 * j + 1) * Nat.choose (2 * m) (m + j) := hmul
      _ ≤ (2 * j + 1) * Nat.choose (2 * m) m := Nat.mul_le_mul_left _ hcent
  · have hzero : Nat.choose (2 * m) (m + j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

lemma ballot_ratio_bound (k m : ℕ) :
    (m + 1) * ballot k m ≤ k ^ 2 * Nat.choose (2 * m) m := by
  induction k with
  | zero => simp [ballot]
  | succ k ih =>
    have hsplit : ballot (k + 1) m =
        ballot k m + (Nat.choose (2 * m) (m + k) - Nat.choose (2 * m) (m + k + 1)) := by
      unfold ballot
      have h1 := choose_two_mul_le_central m k
      have h2 := choose_two_mul_antitone m k
      have h3 : m + (k + 1) = m + k + 1 := by omega
      rw [h3]
      omega
    rw [hsplit, Nat.mul_add]
    have hstep := ballot_step_bound m k
    nlinarith

lemma ballot_prime_mul_congr (k p m : ℕ) (hk : 1 ≤ k) (hp : Nat.Prime p) (hkp : k < p) :
    ((ballot k (p * m) : ℤ) : ZMod p) = ((Nat.choose (2 * m) m : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : Nat.choose (2 * (p * m)) (p * m + k) ≤ Nat.choose (2 * (p * m)) (p * m) :=
    choose_two_mul_le_central (p * m) k
  have hcent : Nat.choose (2 * (p * m)) (p * m) ≡ Nat.choose (2 * m) m [MOD p] := by
    have hmul : 2 * (p * m) = p * (2 * m) := by ring
    rw [hmul]
    exact Choose.choose_mul_mul_modEq_choose_nat
  have hshift : Nat.choose (2 * (p * m)) (p * m + k) ≡ 0 [MOD p] := by
    have h1 : Nat.choose (2 * (p * m)) (p * m + k) ≡
        Nat.choose (2 * (p * m) % p) ((p * m + k) % p) *
          Nat.choose (2 * (p * m) / p) ((p * m + k) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hmod1 : 2 * (p * m) % p = 0 := by
      have : 2 * (p * m) = p * (2 * m) := by ring
      rw [this, Nat.mul_mod_right]
    have hmod2 : (p * m + k) % p = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkp]
    rw [hmod1, hmod2, Nat.choose_eq_zero_of_lt hk, zero_mul] at h1
    exact h1
  have hcentZ : (Nat.choose (2 * (p * m)) (p * m) : ZMod p) = (Nat.choose (2 * m) m : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr hcent
  have hshiftZ : (Nat.choose (2 * (p * m)) (p * m + k) : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hshift
    simpa using h
  unfold ballot
  rw [Nat.cast_sub hle, Int.cast_sub]
  simp only [Int.cast_natCast, hcentZ, hshiftZ, sub_zero]

/-- **Ballot Numbers Corollary.** For every fixed integer `k ≥ 1`, the ballot sequence
`B_k(n) = Nat.choose (2 * n) n - Nat.choose (2 * n) (n + k)` is not eventually equal to
the complete main diagonal of any `ℕ`-rational formal power series. -/
theorem ballot_not_eventually_nrational_diagonal (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsEventuallyNRationalDiagonal (ballot k) := by
  refine not_eventually_nrational_diagonal (ballot k)
    (fun m => (Nat.choose (2 * m) m : ℤ)) 4 1 (by omega)
    (fun n hn => ballot_pos k n hk hn)
    (fun n _ => ballot_le_pow k n)
    (fun M => ?_)
    (fun M => ?_)
  · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (max M (k + 1))
    refine ⟨p, le_trans (le_max_left _ _) hpM, hp, fun m _ => ?_⟩
    have hkp : k < p := by
      have h1 := le_trans (le_max_right M (k + 1)) hpM
      omega
    exact ballot_prime_mul_congr k p m hk hp hkp
  · refine ⟨M * k ^ 2, fun m hm => ?_⟩
    have hratio := ballot_ratio_bound k m
    have hk2 : 0 < k ^ 2 := pow_pos hk 2
    have hmul : (M * k ^ 2) * ballot k m ≤ (m + 1) * ballot k m :=
      Nat.mul_le_mul_right _ (by omega)
    have hle : M * k ^ 2 * ballot k m ≤ k ^ 2 * Nat.choose (2 * m) m :=
      hmul.trans hratio
    have hnat : M * ballot k m ≤ Nat.choose (2 * m) m := by
      have hcomm : k ^ 2 * (M * ballot k m) ≤ k ^ 2 * Nat.choose (2 * m) m := by
        linarith
      exact Nat.le_of_mul_le_mul_left hcomm hk2
    exact_mod_cast hnat

end GarrabrantPakCatalan
