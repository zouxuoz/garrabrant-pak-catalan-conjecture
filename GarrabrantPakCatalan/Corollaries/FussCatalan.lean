import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Infinite
import GarrabrantPakCatalan.Obstruction.MainTheorem

/-!
# Fuss–Catalan and Catalan Numbers Are Not `ℕ`-Rational Diagonals

Using the general cross-prime obstruction (`not_eventually_nrational_diagonal`) and
Lucas's theorem, we prove that for every integer `r ≥ 2`, the Fuss–Catalan numbers
`C_r(n) = (1 / ((r - 1) * n + 1)) * Nat.choose (r * n) n` are not eventually equal to
the complete main diagonal of any `ℕ`-rational formal power series.

Taking `r = 2` yields `catalan_not_eventually_nrational_diagonal` and
`catalan_not_nrational_diagonal` for Mathlib's `catalan`, establishing
`(C_n) ∉ D` (and resolving Garrabrant–Pak Conjecture 4.6 via their Main Theorem 3.4).
-/

namespace GarrabrantPakCatalan

/-- The `n`-th Fuss–Catalan number of order `r`:
`C_r(n) = Nat.choose (r * n) n / ((r - 1) * n + 1)`. -/
def fussCatalan (r n : ℕ) : ℕ :=
  Nat.choose (r * n) n / ((r - 1) * n + 1)

lemma fussCatalan_two_eq_catalan (n : ℕ) : fussCatalan 2 n = catalan n := by
  rw [fussCatalan, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  simp

lemma fussCatalan_dvd (r n : ℕ) (hr : 1 ≤ r) :
    ((r - 1) * n + 1) ∣ Nat.choose (r * n) n := by
  cases n with
  | zero => simp
  | succ m =>
    have hmul : ((r - 1) * (m + 1) + 1) * Nat.choose (r * (m + 1)) m =
        (m + 1) * Nat.choose (r * (m + 1)) (m + 1) := by
      have h1 := Nat.choose_succ_right_eq (r * (m + 1)) m
      have hsub : r * (m + 1) - m = (r - 1) * (m + 1) + 1 := by
        have hle : 1 * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right _ hr
        rw [Nat.sub_mul, one_mul]
        omega
      rw [hsub] at h1
      linarith
    have hcop : Nat.Coprime ((r - 1) * (m + 1) + 1) (m + 1) := by
      simp [Nat.Coprime]
    exact hcop.dvd_of_dvd_mul_left ⟨Nat.choose (r * (m + 1)) m, hmul.symm⟩

lemma fussCatalan_mul_eq_choose (r n : ℕ) (hr : 1 ≤ r) :
    ((r - 1) * n + 1) * fussCatalan r n = Nat.choose (r * n) n :=
  Nat.mul_div_cancel' (fussCatalan_dvd r n hr)

lemma fussCatalan_pos (r n : ℕ) (hr : 1 ≤ r) : 1 ≤ fussCatalan r n := by
  have hmul := fussCatalan_mul_eq_choose r n hr
  have hchoose_pos : 0 < Nat.choose (r * n) n :=
    Nat.choose_pos (Nat.le_mul_of_pos_left n (by omega))
  by_contra h
  have hzero : fussCatalan r n = 0 := by omega
  rw [hzero, mul_zero] at hmul
  omega

lemma fussCatalan_le_pow (r n : ℕ) : fussCatalan r n ≤ (2 ^ r) ^ n := by
  calc fussCatalan r n
      ≤ Nat.choose (r * n) n := Nat.div_le_self _ _
    _ ≤ 2 ^ (r * n) := Nat.choose_le_two_pow _ _
    _ = (2 ^ r) ^ n := by rw [pow_mul]

lemma fussCatalan_prime_mul_congr (r p m : ℕ) (hr : 1 ≤ r) (hp : Nat.Prime p) :
    ((fussCatalan r (p * m) : ℤ) : ZMod p) = ((Nat.choose (r * m) m : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul := fussCatalan_mul_eq_choose r (p * m) hr
  have hluc : Nat.choose (p * (r * m)) (p * m) ≡ Nat.choose (r * m) m [MOD p] :=
    Choose.choose_mul_mul_modEq_choose_nat
  have hlucZ : ((Nat.choose (r * (p * m)) (p * m) : ℤ) : ZMod p) =
      ((Nat.choose (r * m) m : ℤ) : ZMod p) := by
    have hmul_comm : r * (p * m) = p * (r * m) := by ring
    rw [hmul_comm]
    have hnat : (Nat.choose (p * (r * m)) (p * m) : ZMod p) = (Nat.choose (r * m) m : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
    exact_mod_cast hnat
  have hcast : (((((r - 1) * (p * m) + 1) * fussCatalan r (p * m) : ℕ) : ℤ) : ZMod p) =
      ((Nat.choose (r * (p * m)) (p * m) : ℤ) : ZMod p) := by
    rw [hmul]
  have hcoef : ((((r - 1) * (p * m) + 1 : ℕ) : ℤ) : ZMod p) = 1 := by
    push_cast
    simp
  rw [Nat.cast_mul, Int.cast_mul, hcoef, one_mul] at hcast
  exact hcast.trans hlucZ

/-- **Fuss–Catalan Corollary.** For every integer `r ≥ 2`, the Fuss–Catalan sequence
`C_r(n) = (1 / ((r - 1) * n + 1)) * Nat.choose (r * n) n` is not eventually equal to
the complete main diagonal of any `ℕ`-rational formal power series. -/
theorem fussCatalan_not_eventually_nrational_diagonal (r : ℕ) (hr : 2 ≤ r) :
    ¬ IsEventuallyNRationalDiagonal (fussCatalan r) := by
  have hr1 : 1 ≤ r := by omega
  refine not_eventually_nrational_diagonal (fussCatalan r)
    (fun m => (Nat.choose (r * m) m : ℤ)) (2 ^ r) 0
    (Nat.one_le_pow r 2 (by omega))
    (fun n _ => fussCatalan_pos r n hr1)
    (fun n _ => fussCatalan_le_pow r n)
    (fun M => ?_)
    (fun M => ?_)
  · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
    exact ⟨p, hpM, hp, fun m _ => fussCatalan_prime_mul_congr r p m hr1 hp⟩
  · refine ⟨M, fun m hm => ?_⟩
    have hmul := fussCatalan_mul_eq_choose r m hr1
    have hle : M ≤ (r - 1) * m + 1 := by
      have h1 : m ≤ (r - 1) * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have hnat : M * fussCatalan r m ≤ Nat.choose (r * m) m := by
      rw [← hmul]
      exact Nat.mul_le_mul_right _ hle
    exact_mod_cast hnat

/-- **Catalan Numbers (Eventual Diagonal Exclusion).** The Catalan sequence `catalan`
is not eventually equal to the complete main diagonal of any `ℕ`-rational formal power
series in any finite number of variables. -/
theorem catalan_not_eventually_nrational_diagonal :
    ¬ IsEventuallyNRationalDiagonal catalan := by
  have heq : fussCatalan 2 = catalan := funext fussCatalan_two_eq_catalan
  rw [← heq]
  exact fussCatalan_not_eventually_nrational_diagonal 2 le_rfl

/-- **Catalan Numbers (`C_n ∉ D`, resolving Garrabrant–Pak Conjecture 4.6 via Main Theorem 3.4).**
The Catalan sequence `catalan` is not the complete main diagonal of any `ℕ`-rational
formal power series in any finite number of variables. -/
theorem catalan_not_nrational_diagonal :
    ¬ IsNRationalDiagonal catalan :=
  fun h => catalan_not_eventually_nrational_diagonal h.toEventually

end GarrabrantPakCatalan
