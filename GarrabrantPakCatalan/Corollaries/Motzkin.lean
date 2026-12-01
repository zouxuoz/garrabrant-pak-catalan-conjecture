import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Infinite
import GarrabrantPakCatalan.Corollaries.FussCatalan
import GarrabrantPakCatalan.Obstruction.MainTheorem

/-!
# Motzkin Numbers Are Not `ℕ`-Rational Diagonals

We prove that the Motzkin sequence
`M_n = ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * catalan j`
is not eventually equal to the complete main diagonal of any `ℕ`-rational formal power
series, via the odd-prime congruence `M_{pm} ≡ T_m (mod p)` to the central trinomial
coefficients `T_m` and the elementary inequality `(m + 1) * M_m ≤ 3 * T_m`.
-/

namespace GarrabrantPakCatalan

/-- The `n`-th Motzkin number `M_n = ∑_{j=0}^{⌊n/2⌋} C(n, 2j) * Cat(j)`. -/
def motzkin (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * catalan j

/-- The `n`-th central trinomial coefficient `T_n = ∑_{j=0}^{⌊n/2⌋} C(n, 2j) * C(2j, j)`. -/
def centralTrinomial (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * Nat.choose (2 * j) j

/-- Trinomial coefficient `T(n, r) = [t^r] (t⁻¹ + 1 + t)^n` defined recursively on `n`. -/
def trinomialCoeff : ℕ → ℤ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | n + 1, r =>
      trinomialCoeff n (r - 1) + trinomialCoeff n r + trinomialCoeff n (r + 1)

private lemma trinomialCoeff_neg (n : ℕ) : ∀ r : ℤ, trinomialCoeff n (-r) = trinomialCoeff n r := by
  induction n with
  | zero =>
    intro r
    simp [trinomialCoeff]
  | succ n ih =>
    intro r
    simp only [trinomialCoeff]
    have h1 : -r - 1 = -(r + 1) := by ring
    have h2 : -r + 1 = -(r - 1) := by ring
    rw [h1, h2, ih (r + 1), ih r, ih (r - 1)]
    omega

private lemma trinomialCoeff_antitone (n : ℕ) :
    ∀ r : ℕ, trinomialCoeff n ((r + 1 : ℕ) : ℤ) ≤ trinomialCoeff n (r : ℤ) := by
  induction n with
  | zero =>
    intro r
    simp only [trinomialCoeff]
    split_ifs <;> omega
  | succ n ih =>
    intro r
    cases r with
    | zero =>
      simp only [trinomialCoeff, Nat.cast_zero, zero_sub, zero_add, Nat.cast_one]
      rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = ((1 + 1 : ℕ) : ℤ) by norm_num,
        trinomialCoeff_neg n 1]
      have h12 := ih 1
      simp only [Nat.cast_one] at h12
      omega
    | succ r =>
      simp only [trinomialCoeff]
      have ha : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
      have hb : ((r + 1 : ℕ) : ℤ) + 1 = ((r + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      have hc : ((r + 1 + 1 : ℕ) : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      have hd : ((r + 1 + 1 : ℕ) : ℤ) + 1 = ((r + 1 + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha, hb, hc, hd]
      have h0 := ih r
      have h1 := ih (r + 1)
      have h2 := ih (r + 1 + 1)
      omega

private lemma trinomialCoeff_eq_sum (n : ℕ) (r : ℕ) :
    trinomialCoeff n r =
      ∑ j ∈ Finset.range ((n - r) / 2 + 1),
        Nat.choose n (2 * j + r) * Nat.choose (2 * j + r) j := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [trinomialCoeff]
    | succ r =>
      simp only [trinomialCoeff]
      split_ifs with h
      · omega
      · simp
  | succ n ih =>
    have hsum_ext : ∀ (m s : ℕ) (B : ℕ), (m - s) / 2 + 1 ≤ B →
        (∑ j ∈ Finset.range ((m - s) / 2 + 1),
          Nat.choose m (2 * j + s) * Nat.choose (2 * j + s) j) =
        ∑ j ∈ Finset.range B, Nat.choose m (2 * j + s) * Nat.choose (2 * j + s) j := by
      intro m s B hB
      refine Finset.sum_subset (Finset.range_mono hB) fun j _ hj => ?_
      have hj' : m < 2 * j + s := by
        simp only [Finset.mem_range] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt hj', zero_mul]
    rw [trinomialCoeff]
    have hstep (j : ℕ) :
        Nat.choose (n + 1) (2 * j + r) * Nat.choose (2 * j + r) j =
          (if r = 0 then
              (if j = 0 then 0 else
                Nat.choose n (2 * (j - 1) + 1) * Nat.choose (2 * (j - 1) + 1) (j - 1))
            else
              Nat.choose n (2 * j + (r - 1)) * Nat.choose (2 * j + (r - 1)) j) +
          Nat.choose n (2 * j + r) * Nat.choose (2 * j + r) j +
          (if j = 0 then 0 else
            Nat.choose n (2 * (j - 1) + (r + 1)) *
              Nat.choose (2 * (j - 1) + (r + 1)) (j - 1)) := by
      cases r with
      | zero =>
        simp only [↓reduceIte, add_zero]
        cases j with
        | zero => simp
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [h1, Nat.choose_succ_succ n (2 * j + 1)]
          have h2 : Nat.choose ((2 * j + 1) + 1) (j + 1) =
              Nat.choose (2 * j + 1) j + Nat.choose (2 * j + 1) (j + 1) :=
            Nat.choose_succ_succ (2 * j + 1) j
          have hsym : Nat.choose (2 * j + 1) (j + 1) = Nat.choose (2 * j + 1) j := by
            have := Nat.choose_symm (show j ≤ 2 * j + 1 by omega)
            rw [show 2 * j + 1 - j = j + 1 by omega] at this
            exact this
          rw [h2, hsym]
          ring
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        cases j with
        | zero =>
          simp only [↓reduceIte, mul_zero, zero_add, add_zero, Nat.choose_zero_right, mul_one]
          rw [Nat.choose_succ_succ n r]
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have h3 : 2 * j + (r + 1 + 1) = 2 * j + r + 2 := by omega
          have h4 : 2 * (j + 1) + (r + 1) = (2 * (j + 1) + r) + 1 := by omega
          have h5 : 2 * (j + 1) + r = 2 * j + r + 2 := by omega
          rw [h4, Nat.choose_succ_succ n (2 * (j + 1) + r),
            Nat.choose_succ_succ (2 * (j + 1) + r) j, h3, h5]
          ring
    have hRHS := hsum_ext (n + 1) r (n + 2) (by omega)
    rw [hRHS]
    have hsum_split :
        (∑ j ∈ Finset.range (n + 2),
          Nat.choose (n + 1) (2 * j + r) * Nat.choose (2 * j + r) j) =
        (∑ j ∈ Finset.range (n + 2),
          if r = 0 then
            (if j = 0 then 0 else
              Nat.choose n (2 * (j - 1) + 1) * Nat.choose (2 * (j - 1) + 1) (j - 1))
          else Nat.choose n (2 * j + (r - 1)) * Nat.choose (2 * j + (r - 1)) j) +
        (∑ j ∈ Finset.range (n + 2), Nat.choose n (2 * j + r) * Nat.choose (2 * j + r) j) +
        (∑ j ∈ Finset.range (n + 2),
          if j = 0 then 0 else
            Nat.choose n (2 * (j - 1) + (r + 1)) * Nat.choose (2 * (j - 1) + (r + 1)) (j - 1)) := by
      simp_rw [hstep, Finset.sum_add_distrib]
    rw [hsum_split]
    have hshift (s : ℕ) :
        (∑ j ∈ Finset.range (n + 2),
          if j = 0 then 0 else
            Nat.choose n (2 * (j - 1) + s) * Nat.choose (2 * (j - 1) + s) (j - 1)) =
        ∑ j ∈ Finset.range (n + 1), Nat.choose n (2 * j + s) * Nat.choose (2 * j + s) j := by
      rw [Finset.sum_range_succ']
      simp
    have hmid : trinomialCoeff n r =
        ∑ j ∈ Finset.range (n + 2), Nat.choose n (2 * j + r) * Nat.choose (2 * j + r) j := by
      rw [ih r, hsum_ext n r (n + 2) (by omega)]
    have hhi : trinomialCoeff n ((r : ℤ) + 1) =
        ∑ j ∈ Finset.range (n + 2),
          if j = 0 then 0 else
            Nat.choose n (2 * (j - 1) + (r + 1)) * Nat.choose (2 * (j - 1) + (r + 1)) (j - 1) := by
      rw [hshift (r + 1)]
      have hcast : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, ih (r + 1), hsum_ext n (r + 1) (n + 1) (by omega)]
    have hlo : trinomialCoeff n ((r : ℤ) - 1) =
        ∑ j ∈ Finset.range (n + 2),
          if r = 0 then
            (if j = 0 then 0 else
              Nat.choose n (2 * (j - 1) + 1) * Nat.choose (2 * (j - 1) + 1) (j - 1))
          else Nat.choose n (2 * j + (r - 1)) * Nat.choose (2 * j + (r - 1)) j := by
      cases r with
      | zero =>
        simp only [Nat.cast_zero, zero_sub, ↓reduceIte, hshift 1]
        rw [trinomialCoeff_neg n 1, show (1 : ℤ) = (1 : ℕ) by rfl, ih 1,
          hsum_ext n 1 (n + 1) (by omega)]
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℕ) := by push_cast; ring
        rw [hcast, ih r, hsum_ext n r (n + 2) (by omega)]
    rw [hlo, hmid, hhi]

lemma centralTrinomial_eq_trinomialCoeff (n : ℕ) :
    centralTrinomial n = trinomialCoeff n 0 := by
  rw [show (0 : ℤ) = (0 : ℕ) by rfl, trinomialCoeff_eq_sum n 0]
  simp [centralTrinomial]

lemma motzkin_mul_eq_trinomialCoeff_one (m : ℕ) :
    (m + 1) * motzkin m = trinomialCoeff (m + 1) 1 := by
  rw [show (1 : ℤ) = (1 : ℕ) by rfl, trinomialCoeff_eq_sum (m + 1) 1]
  have hsub : (m + 1 - 1) / 2 + 1 = m / 2 + 1 := by omega
  rw [hsub, motzkin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcat := fussCatalan_mul_eq_choose 2 j (by omega)
  rw [fussCatalan_two_eq_catalan] at hcat
  simp only [Nat.reduceSub, one_mul] at hcat
  -- Need `(m + 1) * (C(m, 2j) * Cat(j)) = C(m + 1, 2j + 1) * C(2j + 1, j)`.
  have h1 : (j + 1) * (Nat.choose (m + 1) (2 * j + 1) * Nat.choose (2 * j + 1) j) =
      (j + 1) * ((m + 1) * (Nat.choose m (2 * j) * catalan j)) := by
    have ha : (2 * j + 1) * Nat.choose (m + 1) (2 * j + 1) = (m + 1) * Nat.choose m (2 * j) := by
      have := Nat.add_one_mul_choose_eq m (2 * j)
      linarith
    have hb : (j + 1) * Nat.choose (2 * j + 1) j = (2 * j + 1) * Nat.choose (2 * j) j := by
      have hsym : Nat.choose (2 * j + 1) (j + 1) = Nat.choose (2 * j + 1) j := by
        have := Nat.choose_symm (show j ≤ 2 * j + 1 by omega)
        rw [show 2 * j + 1 - j = j + 1 by omega] at this
        exact this
      have hsucc := Nat.add_one_mul_choose_eq (2 * j) j
      rw [hsym] at hsucc
      linarith
    calc (j + 1) * (Nat.choose (m + 1) (2 * j + 1) * Nat.choose (2 * j + 1) j)
        = Nat.choose (m + 1) (2 * j + 1) * ((j + 1) * Nat.choose (2 * j + 1) j) := by ring
      _ = Nat.choose (m + 1) (2 * j + 1) * ((2 * j + 1) * Nat.choose (2 * j) j) := by rw [hb]
      _ = ((2 * j + 1) * Nat.choose (m + 1) (2 * j + 1)) * Nat.choose (2 * j) j := by ring
      _ = ((m + 1) * Nat.choose m (2 * j)) * Nat.choose (2 * j) j := by rw [ha]
      _ = ((m + 1) * Nat.choose m (2 * j)) * ((j + 1) * catalan j) := by rw [← hcat]
      _ = (j + 1) * ((m + 1) * (Nat.choose m (2 * j) * catalan j)) := by ring
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h1).symm

lemma motzkin_ratio_bound (m : ℕ) :
    (m + 1) * motzkin m ≤ 3 * centralTrinomial m := by
  rw [motzkin_mul_eq_trinomialCoeff_one, centralTrinomial_eq_trinomialCoeff]
  simp only [trinomialCoeff, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = (2 : ℕ) by rfl]
  have h01 : trinomialCoeff m (1 : ℕ) ≤ trinomialCoeff m (0 : ℕ) := trinomialCoeff_antitone m 0
  have h12 : trinomialCoeff m (2 : ℕ) ≤ trinomialCoeff m (1 : ℕ) := trinomialCoeff_antitone m 1
  simp only [Nat.cast_zero, Nat.cast_one] at h01 h12
  omega

lemma motzkin_pos (n : ℕ) : 1 ≤ motzkin n := by
  unfold motzkin
  have h0 : 0 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hle : Nat.choose n (2 * 0) * catalan 0 ≤
      ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * catalan j :=
    Finset.single_le_sum (f := fun j => Nat.choose n (2 * j) * catalan j)
      (fun _ _ => Nat.zero_le _) h0
  simpa using hle

private lemma trinomialCoeff_sum_le_three_pow (n : ℕ) :
    ∀ r : ℤ, trinomialCoeff n r ≤ 3 ^ n := by
  induction n with
  | zero =>
    intro r
    simp only [trinomialCoeff, pow_zero]
    split_ifs <;> omega
  | succ n ih =>
    intro r
    rw [trinomialCoeff, pow_succ]
    have h1 := ih (r - 1)
    have h2 := ih r
    have h3 := ih (r + 1)
    omega

lemma motzkin_le_three_pow (n : ℕ) : motzkin n ≤ 3 ^ n := by
  have hle : motzkin n ≤ centralTrinomial n := by
    unfold motzkin centralTrinomial
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    rw [← fussCatalan_two_eq_catalan]
    exact Nat.div_le_self _ _
  rw [centralTrinomial_eq_trinomialCoeff] at hle
  exact hle.trans (trinomialCoeff_sum_le_three_pow n 0)

lemma motzkin_odd_prime_mul_congr (p m : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ((motzkin (p * m) : ℤ) : ZMod p) = ((centralTrinomial m : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold motzkin centralTrinomial
  push_cast
  have hzero : ∀ j ∈ Finset.range (p * m / 2 + 1), ¬ p ∣ j →
      (Nat.choose (p * m) (2 * j) : ZMod p) * (catalan j : ZMod p) = 0 := by
    intro j _ hndvd
    have hndvd2 : ¬ p ∣ 2 * j := by
      intro hd
      rcases hp.dvd_mul.mp hd with h2 | hj
      · have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2
        have hge := hp.two_le
        omega
      · exact hndvd hj
    have hmod : (2 * j) % p ≠ 0 := fun h => hndvd2 (Nat.dvd_of_mod_eq_zero h)
    have hluc : Nat.choose (p * m) (2 * j) ≡
        Nat.choose ((p * m) % p) ((2 * j) % p) * Nat.choose ((p * m) / p) ((2 * j) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hmod), zero_mul] at hluc
    have hZ : (Nat.choose (p * m) (2 * j) : ZMod p) = 0 := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
      simpa using h
    rw [hZ, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun j => p ∣ j) (fun j hj hne => by
    by_contra hnot
    exact hne (hzero j hj hnot))]
  symm
  refine Finset.sum_bij (fun k _ => p * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_range] at hk
    refine ⟨?_, dvd_mul_right p k⟩
    have h2k : 2 * k ≤ m := by omega
    have h2pk : 2 * (p * k) ≤ p * m := by nlinarith
    omega
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨k, rfl⟩ := hj.2
    refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    have h2pk : 2 * (p * k) ≤ p * m := by omega
    have h2k : 2 * k ≤ m := by nlinarith [hp.pos]
    omega
  · intro k _
    have hch : (Nat.choose (p * m) (2 * (p * k)) : ZMod p) = (Nat.choose m (2 * k) : ZMod p) := by
      rw [show 2 * (p * k) = p * (2 * k) by ring]
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr Choose.choose_mul_mul_modEq_choose_nat
    have hcat : (catalan (p * k) : ZMod p) = (Nat.choose (2 * k) k : ZMod p) := by
      rw [← fussCatalan_two_eq_catalan]
      have hfc := fussCatalan_prime_mul_congr 2 p k (by omega) hp
      exact_mod_cast hfc
    rw [hch, hcat]

/-- **Motzkin Numbers Corollary.** The Motzkin sequence `M_n` is not eventually equal to
the complete main diagonal of any `ℕ`-rational formal power series. -/
theorem motzkin_not_eventually_nrational_diagonal :
    ¬ IsEventuallyNRationalDiagonal motzkin := by
  refine not_eventually_nrational_diagonal motzkin
    (fun m => (centralTrinomial m : ℤ)) 3 0 (by omega)
    (fun n _ => motzkin_pos n)
    (fun n _ => motzkin_le_three_pow n)
    (fun M => ?_)
    (fun M => ?_)
  · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (max M 3)
    refine ⟨p, le_trans (le_max_left _ _) hpM, hp, fun m _ => ?_⟩
    have hp2 : p ≠ 2 := by
      have h1 := le_trans (le_max_right M 3) hpM
      omega
    exact motzkin_odd_prime_mul_congr p m hp hp2
  · refine ⟨3 * M, fun m hm => ?_⟩
    have hratio := motzkin_ratio_bound m
    have hnat : M * motzkin m ≤ centralTrinomial m := by
      have h3 : 3 * (M * motzkin m) ≤ 3 * centralTrinomial m := by
        calc 3 * (M * motzkin m)
            = (3 * M) * motzkin m := by ring
          _ ≤ (m + 1) * motzkin m := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 3 * centralTrinomial m := hratio
      omega
    exact_mod_cast hnat

end GarrabrantPakCatalan
