import GarrabrantPakCatalan.Core.Defs
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Order.WellQuasiOrder
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Cartier extraction and numerator lifting

Cartier extraction preserves a rational series' denominator in prime characteristic.
For all sufficiently large primes, the extracted numerator is supported on the lattice
points of the denominator's Newton polytope.
-/

namespace GarrabrantPakCatalan

open MvPowerSeries

/-- Extract the coefficients whose multi-indices are multiples of `p`. -/
noncomputable def cartier0 {k : ℕ} {R : Type*} (p : ℕ)
    (F : MvPowerSeries (Fin k) R) : MvPowerSeries (Fin k) R :=
  fun s => F (p • s)

@[simp]
theorem coeff_cartier0 {k : ℕ} {R : Type*} [Semiring R] (p : ℕ)
    (F : MvPowerSeries (Fin k) R) (s : Fin k →₀ ℕ) :
    coeff s (cartier0 p F) = coeff (p • s) F := rfl

theorem coeff_diag_cartier0 {k : ℕ} {R : Type*} [Semiring R] (p m : ℕ)
    (F : MvPowerSeries (Fin k) R) :
    coeff (diagIndex k m) (cartier0 p F) = coeff (diagIndex k (p * m)) F := by
  rw [coeff_cartier0, diagIndex_mul]

theorem pow_eq_expand {k p : ℕ} [hp : Fact p.Prime] (F : MvPowerSeries (Fin k) (ZMod p)) :
    F ^ p = expand p hp.out.ne_zero F := by
  simpa using (FiniteField.MvPowerSeries.expand_card F).symm

theorem cartier0_mul_expand {k p : ℕ} {R : Type*} [CommRing R] (hp : p ≠ 0)
    (A B : MvPowerSeries (Fin k) R) :
    cartier0 p (A * expand p hp B) = cartier0 p A * B := by
  classical
  ext s
  rw [coeff_cartier0, coeff_mul, coeff_mul]
  symm
  let f (x : (Fin k →₀ ℕ) × (Fin k →₀ ℕ)) := (p • x.1, p • x.2)
  apply Finset.sum_of_injOn f
  · intro x _ y _ h
    exact Prod.ext ((nsmul_right_inj hp).mp (congrArg Prod.fst h))
      ((nsmul_right_inj hp).mp (congrArg Prod.snd h))
  · intro x hx
    simpa [f, Finset.mem_antidiagonal, ← smul_add] using
      congrArg (p • ·) (Finset.mem_antidiagonal.mp hx)
  · intro y hy hout
    by_contra hn
    obtain ⟨d, _, hd⟩ := support_expand_subset p hp B (right_ne_zero_of_mul hn)
    change p • d = y.2 at hd
    have hle : d ≤ s := by
      intro i
      have h := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hy) i
      rw [← hd] at h
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
      exact Nat.le_of_mul_le_mul_left (by omega : p * d i ≤ p * s i) (Nat.pos_of_ne_zero hp)
    apply hout
    refine ⟨(s - d, d), Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le hle), ?_⟩
    apply Prod.ext _ hd
    apply add_right_cancel (b := p • d)
    change p • (s - d) + p • d = y.1 + p • d
    rw [← smul_add, tsub_add_cancel_of_le hle, hd, Finset.mem_antidiagonal.mp hy]
  · intro x _
    simp [f]

theorem cartier0_div {k p : ℕ} [hp : Fact p.Prime] (P Q I : MvPowerSeries (Fin k) (ZMod p))
    (h : Q * I = 1) :
    cartier0 p (P * I) = cartier0 p (P * Q ^ (p - 1)) * I := by
  rw [← cartier0_mul_expand hp.out.ne_zero, ← pow_eq_expand]
  congr 1
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  calc
    P * I = P * I * (Q * I) ^ (p - 1) := by simp [h]
    _ = P * Q ^ (p - 1) * I ^ (p - 1 + 1) := by rw [pow_succ, mul_pow]; ring
    _ = _ := by rw [he]

/-- Cartier extraction for the reductions of integral polynomials and their quotient. -/
theorem cartier0_reduced_fraction {k p : ℕ} [Fact p.Prime] (P Q : MvPolynomial (Fin k) ℤ)
    (hQ : Q.coeff 0 = 1) :
    let f := Int.castRingHom (ZMod p)
    let I := MvPowerSeries.map f (invOfUnit (Q : MvPowerSeries (Fin k) ℤ) 1)
    let Pp := P.map f
    let Qp := Q.map f
    cartier0 p ((Pp : MvPowerSeries (Fin k) (ZMod p)) * I) =
      cartier0 p ((Pp * Qp ^ (p - 1) : MvPolynomial (Fin k) (ZMod p)) :
        MvPowerSeries (Fin k) (ZMod p)) * I := by
  dsimp only
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow]
  apply cartier0_div
  have hmap : ((Q.map (Int.castRingHom (ZMod p))) : MvPowerSeries (Fin k) (ZMod p)) =
      MvPowerSeries.map (Int.castRingHom (ZMod p)) (Q : MvPowerSeries (Fin k) ℤ) := by
    ext s
    simp [MvPolynomial.coeff_map]
  rw [hmap, ← map_mul, mul_invOfUnit, map_one]
  simpa only [← coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe, Units.val_one] using hQ

/-- Column sequence of a translated reciprocal denominator. -/
noncomputable def invShiftCol {k : ℕ} (Q : MvPolynomial (Fin k) ℤ)
    (b : Fin k →₀ ℕ) (m : ℕ) : ℤ :=
  if b ≤ diagIndex k m then
    coeff (diagIndex k m - b) (invOfUnit (Q : MvPowerSeries (Fin k) ℤ) 1)
  else 0

private theorem newton_of_weights {k : ℕ} {ι : Type*} [Fintype ι] (Q : MvPolynomial (Fin k) ℤ)
    (b : Fin k →₀ ℕ) (z : ι → Fin k →₀ ℕ) (hz : ∀ i, z i ∈ Q.support) (w : ι → ℕ)
    (hpos : 0 < ∑ t, w t)
    (hs : (∑ t, w t) • b = ∑ t, w t • z t) : InNewtonPolytope Q b := by
  classical
  let T := (t : ι) × Fin (w t)
  have hc : Fintype.card T = ∑ t, w t := by simp [T, Fintype.card_sigma]
  let g (x : T) := z x.1
  refine ⟨Fintype.card T, g ∘ (Fintype.equivFin T).symm, hc ▸ hpos, ?_, ?_⟩
  · intro r
    exact MvPolynomial.mem_support_iff.mp (hz ((Fintype.equivFin T).symm r).1)
  · change _ = ∑ r, g ((Fintype.equivFin T).symm r)
    rw [Equiv.sum_comp, hc, hs]
    simp [g, T, Fintype.sum_sigma]

theorem finite_inNewtonPolytope {k : ℕ} (Q : MvPolynomial (Fin k) ℤ) :
    {b : Fin k →₀ ℕ | InNewtonPolytope Q b}.Finite := by
  classical
  refine (Set.finite_Iic (Q.support.sup id)).subset ?_
  rintro b ⟨D, f, hD, hf, he⟩ i
  apply Nat.le_of_mul_le_mul_left _ hD
  have h := DFunLike.congr_fun he i
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply] at h
  rw [h]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    (Finset.le_sup (f := id) (MvPolynomial.mem_support_iff.mpr (hf r))) i)

private theorem support_pow_weights {k : ℕ} (Q : MvPolynomial (Fin k) ℤ) (n : ℕ)
    {s : Fin k →₀ ℕ} (hs : s ∈ (Q ^ n).support) :
    ∃ w : Q.support → ℕ, ∑ t, w t = n ∧ ∑ t, w t • t.val = s := by
  classical
  induction n generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    exact ⟨0, by simp, by simp [this]⟩
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    obtain ⟨w, hw, he⟩ := ih ha
    let u : Q.support := ⟨t, ht⟩
    refine ⟨fun v => w v + if u = v then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hw]
      simp
    · simp only [add_smul, Finset.sum_add_distrib, he]
      simp [ite_smul, u]

/-- Dickson's lemma yields two comparable multiplicity vectors for the same pair
`a, b`. Their difference witnesses Newton polytope membership. -/
private theorem bound_exception {k : ℕ} (Q : MvPolynomial (Fin k) ℤ)
    (a b : Fin k →₀ ℕ) (hb : ¬ InNewtonPolytope Q b) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w : Q.support → ℕ, ∑ t, w t = n →
      (n + 1) • b ≠ a + ∑ t, w t • t.val := by
  classical
  by_contra! h
  obtain ⟨n, hn, hw⟩ := Nat.exists_strictMono_subsequence
    (P := fun j => ∃ w : Q.support → ℕ, ∑ t, w t = j ∧
      (j + 1) • b = a + ∑ t, w t • t.val) (fun N => by
    obtain ⟨j, hj, w, h₁, h₂⟩ := h (N + 1)
    exact ⟨j, hj, w, h₁, h₂⟩)
  choose w hc he using hw
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le w
  let v (t : Q.support) := w j t - w i t
  have hv (t) : w j t = v t + w i t := (Nat.sub_add_cancel (hle t)).symm
  have hc' : n j = (∑ t, v t) + n i := by
    simp only [← hc, hv, Finset.sum_add_distrib]
  apply hb
  apply newton_of_weights Q b Subtype.val Subtype.property v
  · have hh := hn hij
    rw [hc'] at hh
    exact Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_add] at hh; exact hh.false)
  · apply add_right_cancel (b := (n i + 1) • b)
    calc
      _ = (n j + 1) • b := by rw [hc', add_assoc, add_smul (∑ t, v t)]
      _ = _ := by
        conv_lhs => rw [he, funext hv]
        simp only [add_smul, Finset.sum_add_distrib, he]
        ac_rfl

theorem newton_support_trapping {k : ℕ} (P Q : MvPolynomial (Fin k) ℤ)
    (_hQ0 : Q.coeff 0 = 1) :
    ∃ N : ℕ, ∀ p ≥ N, 0 < p → ∀ b : Fin k →₀ ℕ,
      (P * Q ^ (p - 1)).coeff (p • b) ≠ 0 → InNewtonPolytope Q b := by
  classical
  let U := P.support.sup id + Q.support.sup id
  let threshold (a b : Fin k →₀ ℕ) :=
    if h : InNewtonPolytope Q b then 0 else (bound_exception Q a b h).choose
  refine ⟨(P.support.sup fun a => (Finset.Iic U).sup (threshold a)) + 1, ?_⟩
  rintro (_ | n) hp hpos b hb
  · omega
  · simp only [Nat.add_one_sub_one] at hb
    obtain ⟨a, ha, s, hs, he⟩ := Finset.mem_add.mp
      (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hb))
    obtain ⟨w, hc, rfl⟩ := support_pow_weights Q n hs
    have hbox : b ≤ U := by
      intro i
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
      have hi := DFunLike.congr_fun he i
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul] at hi
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
        Nat.mul_le_mul_left (w t) ((Finset.le_sup (f := id) t.property) i))
      rw [← Finset.sum_mul, hc] at hsum
      have hai := (Finset.le_sup (f := id) ha) i
      change _ ≤ (n + 1) * (P.support.sup id i + Q.support.sup id i)
      simp only [id_eq] at hsum hai
      change (n + 1) * b i ≤ _
      nlinarith
    by_contra hbad
    have ht : threshold a b ≤ n := by
      have h₁ := Finset.le_sup (f := threshold a) (Finset.mem_Iic.mpr hbox)
      have h₂ := Finset.le_sup (f := fun t => (Finset.Iic U).sup (threshold t)) ha
      omega
    simp only [threshold, dite_eq_right hbad] at ht
    exact (bound_exception Q a b hbad).choose_spec n ht w hc he.symm

/-- Eliminate a nonzero column at an integral pivot. Cross multiplication preserves
all modular relations, and division by the pivot recovers its rational coefficient. -/
private theorem lift_columns {ι μ : Type*} (S : Finset ι) (c : ι → μ → ℤ) (e : μ → ℤ)
    (h : ∀ M : ℕ, ∃ p ≥ M, p.Prime ∧ ∃ u : ι → ZMod p,
      ∀ m, (e m : ZMod p) = ∑ i ∈ S, u i * (c i m : ZMod p)) :
    ∃ u : ι → ℚ, ∀ m, (e m : ℚ) = ∑ i ∈ S, u i * (c i m : ℚ) := by
  classical
  induction S using Finset.induction_on generalizing c e with
  | empty =>
    refine ⟨0, fun m => ?_⟩
    obtain ⟨p, hp, _, u, hu⟩ := h ((e m).natAbs + 1)
    have hz : (e m : ZMod p) = 0 := by simpa using hu m
    have hd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    have he : e m = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
      omega
    simp [he]
  | insert z S hz ih =>
    by_cases hc : ∀ m, c z m = 0
    · obtain ⟨u, hu⟩ := ih c e (fun M => by
        obtain ⟨p, hp, hpr, u, hu⟩ := h M
        exact ⟨p, hp, hpr, u, fun m => by simpa [Finset.sum_insert hz, hc] using hu m⟩)
      exact ⟨u, fun m => by simpa [Finset.sum_insert hz, hc] using hu m⟩
    · push Not at hc
      obtain ⟨r, hr⟩ := hc
      let d (v : μ → ℤ) (m : μ) := c z r * v m - v r * c z m
      obtain ⟨u, hu⟩ := ih (fun i => d (c i)) (d e) (fun M => by
        obtain ⟨p, hp, hpr, u, hu⟩ := h M
        refine ⟨p, hp, hpr, u, fun m => ?_⟩
        simp only [d, Int.cast_sub, Int.cast_mul, hu, Finset.sum_insert hz]
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_sub,
          Finset.sum_sub_distrib]
        ring_nf)
      let v := ((e r : ℚ) - ∑ i ∈ S, u i * (c i r : ℚ)) / (c z r : ℚ)
      refine ⟨Function.update u z v, fun m => ?_⟩
      rw [Finset.sum_insert hz, Function.update_self]
      have hsum : ∑ i ∈ S, Function.update u z v i * (c i m : ℚ) =
          ∑ i ∈ S, u i * (c i m : ℚ) :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hz)]
      rw [hsum]
      have h₁ := hu m
      simp only [d, Int.cast_sub, Int.cast_mul, mul_sub, Finset.sum_sub_distrib] at h₁
      have h₂ : (c z r : ℚ) ≠ 0 := by exact_mod_cast hr
      dsimp [v]
      field_simp
      linear_combination (norm := (simp only [Finset.mul_sum]; ring_nf)) h₁
      rw [Finset.mul_sum]
      ring_nf

private noncomputable def newtonIndices {k : ℕ} (Q : MvPolynomial (Fin k) ℤ) :
    Finset (Fin k →₀ ℕ) := (finite_inNewtonPolytope Q).toFinset

private theorem cartier_column_sum {k p : ℕ} [hp : Fact p.Prime]
    (P Q : MvPolynomial (Fin k) ℤ) (hQ : Q.coeff 0 = 1)
    (ht : ∀ b, (P * Q ^ (p - 1)).coeff (p • b) ≠ 0 → InNewtonPolytope Q b)
    (m : ℕ) :
    ((coeff (diagIndex k (p * m))
        ((P : MvPowerSeries (Fin k) ℤ) * invOfUnit (Q : MvPowerSeries (Fin k) ℤ) 1) : ℤ) :
      ZMod p) = ∑ b ∈ newtonIndices Q,
        ((P * Q ^ (p - 1)).coeff (p • b) : ZMod p) * (invShiftCol Q b m : ZMod p) := by
  classical
  let f := Int.castRingHom (ZMod p)
  let red := MvPowerSeries.map (σ := Fin k) f
  let I := invOfUnit (Q : MvPowerSeries (Fin k) ℤ) 1
  let H := P * Q ^ (p - 1)
  have hi : (Q : MvPowerSeries (Fin k) ℤ) * I = 1 :=
    mul_invOfUnit _ _ (by simpa only [← coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      Units.val_one] using hQ)
  have hc : cartier0 p (red (H : MvPowerSeries (Fin k) ℤ)) =
      ∑ b ∈ newtonIndices Q, monomial b (f (H.coeff (p • b))) := by
    ext b
    simp only [coeff_cartier0, red, coeff_map, MvPolynomial.coeff_coe, map_sum,
      coeff_monomial, Finset.sum_ite_eq]
    split_ifs with hb
    · rfl
    · have hzero : H.coeff (p • b) = 0 := by
        contrapose! hb
        exact (finite_inNewtonPolytope Q).mem_toFinset.mpr (ht b hb)
      rw [hzero, map_zero]
  change f (coeff _ ((P : MvPowerSeries (Fin k) ℤ) * I)) = _
  rw [← coeff_map, ← coeff_diag_cartier0]
  change coeff _ (cartier0 p (red (_ * _))) = _
  rw [map_mul, cartier0_div (red P) (red Q) (red I) (by rw [← map_mul, hi, map_one])]
  have hmap : red P * red Q ^ (p - 1) = red (H : MvPowerSeries (Fin k) ℤ) := by
    simp [H]
  rw [hmap, hc, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [coeff_monomial_mul, invShiftCol, red, coeff_map, I, f, Int.coe_castRingHom]
  split_ifs <;> simp [H]

/-- Congruences at arbitrarily large primes lift to one rational combination of the
translated denominator columns on all positive indices. -/
theorem numerator_lifting_lemma {k : ℕ} {ι : Type*} [Fintype ι]
    (P Q : ι → MvPolynomial (Fin k) ℤ)
    (hQ0 : ∀ i, (Q i).coeff 0 = 1)
    (a e : ℕ → ℤ) (N₀ : ℕ)
    (ha : ∀ n, N₀ ≤ n →
      a n = ∑ i : ι, coeff (diagIndex k n)
        ((P i : MvPowerSeries (Fin k) ℤ) * invOfUnit (Q i : MvPowerSeries (Fin k) ℤ) 1))
    (hcong : ∀ M : ℕ, ∃ p, M ≤ p ∧ Nat.Prime p ∧
      ∀ m : ℕ, 1 ≤ m → (a (p * m) : ZMod p) = (e m : ZMod p)) :
    ∃ (S : Finset (ι × (Fin k →₀ ℕ))) (u : ι × (Fin k →₀ ℕ) → ℚ),
      (∀ x ∈ S, InNewtonPolytope (Q x.1) x.2) ∧
      ∀ m : ℕ, 1 ≤ m → (e m : ℚ) = ∑ x ∈ S, u x * (invShiftCol (Q x.1) x.2 m : ℚ) := by
  classical
  let T := Finset.univ.sigma fun i => newtonIndices (Q i)
  let E := Equiv.sigmaEquivProd ι (Fin k →₀ ℕ)
  let S := T.map E.toEmbedding
  choose N hN using fun i => newton_support_trapping (P i) (Q i) (hQ0 i)
  let c (x : ι × (Fin k →₀ ℕ)) (m : {m : ℕ // 1 ≤ m}) := invShiftCol (Q x.1) x.2 m
  obtain ⟨u, hu⟩ := lift_columns S c (fun m => e m.val) (fun M => by
    obtain ⟨p, hp, hpr, he⟩ := hcong (max (max M N₀) (Finset.univ.sup N))
    have : Fact p.Prime := ⟨hpr⟩
    refine ⟨p, le_trans (le_max_left ..) ((le_max_left ..).trans hp), hpr,
      fun x => ((P x.1 * Q x.1 ^ (p - 1)).coeff (p • x.2) : ZMod p), fun m => ?_⟩
    have hn : N₀ ≤ p := (le_max_right ..).trans ((le_max_left ..).trans hp)
    rw [← he m m.property, ha _ (hn.trans (Nat.le_mul_of_pos_right _ m.property)),
      Int.cast_sum, Finset.sum_map]
    change _ = ∑ x ∈ T, ((P x.1 * Q x.1 ^ (p - 1)).coeff (p • x.2) : ZMod p) *
      (invShiftCol (Q x.1) x.2 m : ZMod p)
    rw [Finset.sum_sigma (s := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => cartier_column_sum _ _ (hQ0 i) ?_ _
    exact hN i p ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right ..).trans hp))
      hpr.pos)
  refine ⟨S, u, ?_, fun m hm => hu ⟨m, hm⟩⟩
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact (finite_inNewtonPolytope (Q y.1)).mem_toFinset.mp (Finset.mem_sigma.mp hy).2

/-! ## Real convex hull characterization

Rounding a scaled real combination down leaves a bounded integral remainder in
each coordinate. Two scales have the same remainder, and their difference gives
an exact integral combination. An extra coordinate records the sum of the weights.
-/

private theorem integral_combination_of_real {ι τ : Type*} [Fintype ι] [Finite τ]
    (z : ι → τ → ℕ) (b : τ → ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ j, ∑ i, w i * (z i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : ι → ℕ, ∀ j, D * b j = ∑ i, c i * z i j := by
  classical
  let v (n : ℕ) (i : ι) := ⌊(n : ℝ) * w i⌋₊
  let A (n : ℕ) (j : τ) := ∑ i, v n i * z i j
  let B (j : τ) := ∑ i, z i j
  have bounds (n : ℕ) (j : τ) : A n j ≤ n * b j ∧ n * b j ≤ A n j + B j := by
    have h (i) : (v n i : ℝ) ≤ n * w i := Nat.floor_le (mul_nonneg (by positivity) (hw i))
    have h' (i) : (n : ℝ) * w i ≤ v n i + 1 := (Nat.lt_floor_add_one _).le
    have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg (α := ℝ) (z i j))
    have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (h' i) (Nat.cast_nonneg (α := ℝ) (z i j))
    simp only [mul_assoc, ← Finset.mul_sum, he] at h₁ h₂
    simp only [add_mul, one_mul, Finset.sum_add_distrib] at h₂
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  let rem (n : ℕ) (j : τ) : Fin (B j + 1) :=
    ⟨n * b j - A n j, by have := (bounds n j).2; omega⟩
  have step {n m : ℕ} (hlt : n < m) (heq : rem n = rem m) :
      ∃ D : ℕ, 0 < D ∧ ∃ c : ι → ℕ, ∀ j, D * b j = ∑ i, c i * z i j := by
    let c (i : ι) := v m i - v n i
    have hc (i) : c i + v n i = v m i := Nat.sub_add_cancel
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (hw i)))
    refine ⟨m - n, Nat.sub_pos_of_lt hlt, c, fun j => ?_⟩
    have hrem := congrArg Fin.val (congrFun heq j)
    change n * b j - A n j = m * b j - A m j at hrem
    have hA : A m j = (∑ i, c i * z i j) + A n j := by
      simp only [A, ← hc, add_mul, Finset.sum_add_distrib]
    have hn := (bounds n j).1
    have hm := (bounds m j).1
    rw [Nat.sub_mul]
    omega
  obtain ⟨n, m, hne, hnm⟩ := Finite.exists_ne_map_eq_of_infinite rem
  rcases lt_or_gt_of_ne hne with h | h
  · exact step h hnm
  · exact step h hnm.symm

/-- The cleared-denominator definition picks out precisely the lattice points of the
ordinary real convex hull of the denominator support. -/
theorem inNewtonPolytope_iff_mem_convexHull {k : ℕ} (Q : MvPolynomial (Fin k) ℤ)
    (b : Fin k →₀ ℕ) :
    InNewtonPolytope Q b ↔ (fun j => (b j : ℝ)) ∈ convexHull ℝ
      ((fun s : Fin k →₀ ℕ => fun j => (s j : ℝ)) '' (Q.support : Set (Fin k →₀ ℕ))) := by
  classical
  constructor
  · rintro ⟨D, f, hpos, hf, he⟩
    have hD : (D : ℝ) ≠ 0 := by positivity
    apply mem_convexHull_of_exists_fintype (fun _ : Fin D => (D : ℝ)⁻¹)
      (fun i j => (f i j : ℝ)) (fun _ => by positivity)
    · simp [hD]
    · exact fun i => ⟨f i, MvPolynomial.mem_support_iff.mpr (hf i), rfl⟩
    · funext j
      have h := DFunLike.congr_fun he j
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply] at h
      have h' : (D : ℝ) * b j = ∑ i, (f i j : ℝ) := by exact_mod_cast h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← h']
      field_simp
  · intro h
    obtain ⟨ι, inst, w, z, hw, hw₁, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose s hs hsz using hz
    let aug (t : Fin k →₀ ℕ) : Option (Fin k) → ℕ := fun j => j.elim 1 t
    obtain ⟨D, hD, c, hc⟩ := integral_combination_of_real (fun i => aug (s i)) (aug b) w hw
      (fun j => by
        cases j with
        | none => simpa [aug] using hw₁
        | some j =>
          have h' := congrFun he j
          simpa [aug, Finset.sum_apply, ← hsz] using h')
    have hsum : ∑ i, c i = D := by simpa [aug] using (hc none).symm
    apply newton_of_weights Q b s hs c (hsum ▸ hD)
    ext j
    simpa [aug, Finsupp.finsetSum_apply, hsum] using
      hc (some j)

end GarrabrantPakCatalan
