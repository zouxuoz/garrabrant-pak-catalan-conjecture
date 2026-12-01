import Mathlib.Algebra.Order.Archimedean.Basic
import GarrabrantPakCatalan.Core.Automaton
import GarrabrantPakCatalan.Obstruction.CartierLift
import GarrabrantPakCatalan.Obstruction.MacMahon
import GarrabrantPakCatalan.Obstruction.QueueInjection

/-!
# General Cross-Prime `ℕ`-Rational Diagonal Obstruction Theorem

This module assembles the four pillars of the proof—the single-variable automaton
normal form (`Core.Automaton`), the multi-denominator Cartier numerator-lifting lemma
(`Obstruction.CartierLift`), exact-support inclusion-exclusion together with MacMahon's
Master Theorem (`Obstruction.MacMahon`), and the BEST / last-exit Euler-tour queue
injection and exponential-growth contradiction (`Obstruction.QueueInjection`)—into the
main obstruction theorems `not_eventually_nrational_diagonal` and
`not_nrational_diagonal`.
-/

namespace GarrabrantPakCatalan

section Assembly

private abbrev ActiveIdx {k : ℕ} (A : UnitAutomaton k) :=
  { t : Fin A.numStates × Fin A.numStates ×
        Finset (Fin A.numEdges) × Finset (Fin A.numEdges) //
    0 < A.init t.1 ∧ 0 < A.final t.2.1 ∧ t.2.2.2 ⊆ t.2.2.1 ∧
    ∃ d : ℕ, 1 ≤ d ∧ 0 < exactWalkCount A t.2.2.1 t.1 t.2.1 (diagIndex k d) }

private noncomputable instance {k : ℕ} (A : UnitAutomaton k) : Fintype (ActiveIdx A) := by
  classical
  exact Subtype.fintype _

private noncomputable def activeP {k : ℕ} (A : UnitAutomaton k) (i : ActiveIdx A) :
    MvPolynomial (Fin k) ℤ :=
  MvPolynomial.C
      ((-1 : ℤ) ^ (i.1.2.2.1.card - i.1.2.2.2.card) *
        (A.init i.1.1 : ℤ) * (A.final i.1.2.1 : ℤ)) *
    Matrix.adjugate (1 - adjMatrix A i.1.2.2.2) i.1.1 i.1.2.1

private noncomputable def activeQ {k : ℕ} (A : UnitAutomaton k) (i : ActiveIdx A) :
    MvPolynomial (Fin k) ℤ :=
  Matrix.det (1 - adjMatrix A i.1.2.2.2)

private lemma activeQ_coeff_zero {k : ℕ} (A : UnitAutomaton k) (i : ActiveIdx A) :
    (activeQ A i).coeff 0 = 1 :=
  det_one_sub_adjMatrix_coeff_zero A i.1.2.2.2

private lemma activeTerm_eq {k : ℕ} (A : UnitAutomaton k) (i : ActiveIdx A) (s : Fin k →₀ ℕ) :
    (-1 : ℤ) ^ (i.1.2.2.1.card - i.1.2.2.2.card) *
      (A.init i.1.1 : ℤ) * (A.final i.1.2.1 : ℤ) *
      (walkCount A i.1.2.2.2 i.1.1 i.1.2.1 s : ℤ) =
    MvPowerSeries.coeff s
      ((activeP A i : MvPowerSeries (Fin k) ℤ) *
        MvPowerSeries.invOfUnit (activeQ A i : MvPowerSeries (Fin k) ℤ) 1) := by
  unfold activeP activeQ
  rw [walkCount_eq_coeff_adjugate_mul_inv, MvPolynomial.coe_mul, MvPolynomial.coe_C,
    mul_assoc (MvPowerSeries.C _), MvPowerSeries.coeff_C_mul]

private lemma mainDiagonal_eq_sum_active {k : ℕ} (A : UnitAutomaton k) {n : ℕ} (hn : 1 ≤ n) :
    (mainDiagonal A.series n : ℤ) =
      ∑ i : ActiveIdx A, MvPowerSeries.coeff (diagIndex k n)
        ((activeP A i : MvPowerSeries (Fin k) ℤ) *
          MvPowerSeries.invOfUnit (activeQ A i : MvPowerSeries (Fin k) ℤ) 1) := by
  classical
  let s := diagIndex k n
  have h1 : (mainDiagonal A.series n : ℤ) =
      ∑ u : Fin A.numStates, ∑ v : Fin A.numStates, ∑ U : Finset (Fin A.numEdges),
        (A.init u : ℤ) * (A.final v : ℤ) * (exactWalkCount A U u v s : ℤ) := by
    have hcoeff : mainDiagonal A.series n =
        ∑ u : Fin A.numStates, ∑ v : Fin A.numStates,
          A.init u * A.final v * walkCount A Finset.univ u v s := rfl
    rw [hcoeff]
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [walkCount_univ_eq_sum_exactWalkCount]
    push_cast
    rw [Finset.mul_sum]
  let P_act (u v : Fin A.numStates) (U : Finset (Fin A.numEdges)) : Prop :=
    0 < A.init u ∧ 0 < A.final v ∧ ∃ d : ℕ, 1 ≤ d ∧ 0 < exactWalkCount A U u v (diagIndex k d)
  have h2 : (mainDiagonal A.series n : ℤ) =
      ∑ t : Fin A.numStates × Fin A.numStates × Finset (Fin A.numEdges) × Finset (Fin A.numEdges),
        if P_act t.1 t.2.1 t.2.2.1 ∧ t.2.2.2 ⊆ t.2.2.1 then
          (-1 : ℤ) ^ (t.2.2.1.card - t.2.2.2.card) *
            (A.init t.1 : ℤ) * (A.final t.2.1 : ℤ) *
            (walkCount A t.2.2.2 t.1 t.2.1 s : ℤ)
        else 0 := by
    rw [h1]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun U _ => ?_
    by_cases hact : P_act u v U
    · simp only [hact, true_and]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun V : Finset (Fin A.numEdges) => V ⊆ U) = U.powerset := by
        ext V
        simp
      rw [hfilt, exactWalkCount_eq_alternating_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      ring
    · simp only [hact, false_and, ↓reduceIte, Finset.sum_const_zero]
      by_cases hi : A.init u = 0
      · simp [hi]
      · by_cases hf : A.final v = 0
        · simp [hf]
        · have he : exactWalkCount A U u v s = 0 := by
            by_contra hne
            exact hact ⟨Nat.pos_of_ne_zero hi, Nat.pos_of_ne_zero hf,
              ⟨n, hn, Nat.pos_of_ne_zero hne⟩⟩
          simp [he]
  rw [h2, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun t ht => ⟨t, by
      have h := (Finset.mem_filter.mp ht).2
      exact ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun i _ => ⟨i.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨⟨i.2.1, i.2.2.1, i.2.2.2.2⟩, i.2.2.2.1⟩⟩, rfl⟩)
    (fun t ht => activeTerm_eq A ⟨t, by
      have h := (Finset.mem_filter.mp ht).2
      exact ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩⟩ s)

private lemma invShiftCol_nonneg {k : ℕ} (A : UnitAutomaton k) (i : ActiveIdx A)
    (b : Fin k →₀ ℕ) (m : ℕ) :
    0 ≤ invShiftCol (activeQ A i) b m := by
  unfold invShiftCol activeQ
  split_ifs
  · rw [macMahon_balancedQueue]
    exact Int.natCast_nonneg _
  · exact le_rfl

private lemma exists_shift_bound_of_active {k : ℕ} (A : UnitAutomaton k) (i : ActiveIdx A)
    {b : Fin k →₀ ℕ} (hb : InNewtonPolytope (activeQ A i) b) :
    ∃ t : ℕ, ∀ m : ℕ, 1 ≤ m →
      invShiftCol (activeQ A i) b m ≤ (mainDiagonal A.series (m + t) : ℤ) := by
  classical
  by_cases hzero : ∀ m : ℕ, 1 ≤ m → invShiftCol (activeQ A i) b m = 0
  · refine ⟨0, fun m hm => ?_⟩
    rw [hzero m hm]
    exact Int.natCast_nonneg _
  · push Not at hzero
    obtain ⟨n₀, _, hne⟩ := hzero
    have hbn₀ : b ≤ diagIndex k n₀ := by
      by_contra hnot
      simp [invShiftCol, hnot] at hne
    have hpos : 0 < balancedQueueCount A i.1.2.2.2 (diagIndex k n₀ - b) := by
      have hcol : invShiftCol (activeQ A i) b n₀ =
          (balancedQueueCount A i.1.2.2.2 (diagIndex k n₀ - b) : ℤ) := by
        simp [invShiftCol, hbn₀, activeQ, macMahon_balancedQueue]
      rw [hcol] at hne
      exact Nat.pos_of_ne_zero (Int.natCast_ne_zero.mp hne)
    obtain ⟨tJ, J, hJw⟩ := exists_balancedQueue_filler A i.1.2.2.2 (activeQ A i)
      (det_one_sub_adjMatrix_support_balanced A i.1.2.2.2) hb hbn₀ hpos
    obtain ⟨d, _, hd_pos⟩ := i.2.2.2.2
    obtain ⟨⟨T, hTw, hTsupp⟩⟩ := Fintype.card_pos_iff.mp hd_pos
    refine ⟨tJ + d, fun m _ => ?_⟩
    unfold invShiftCol
    split_ifs with hbm
    · dsimp only [activeQ]
      rw [macMahon_balancedQueue]
      have hinj := last_exit_queue_injection A i.2.2.2.1 T hTw hTsupp J hJw m hbm
      have hwalk_le : walkCount A Finset.univ i.1.1 i.1.2.1 (diagIndex k (m + (tJ + d))) ≤
          mainDiagonal A.series (m + (tJ + d)) := by
        have hmul : 1 ≤ A.init i.1.1 * A.final i.1.2.1 :=
          Nat.mul_pos i.2.1 i.2.2.1
        have hstep1 : walkCount A Finset.univ i.1.1 i.1.2.1 (diagIndex k (m + (tJ + d))) ≤
            A.init i.1.1 * A.final i.1.2.1 *
              walkCount A Finset.univ i.1.1 i.1.2.1 (diagIndex k (m + (tJ + d))) :=
          Nat.le_mul_of_pos_left _ hmul
        have hstep2 :
            A.init i.1.1 * A.final i.1.2.1 *
                walkCount A Finset.univ i.1.1 i.1.2.1 (diagIndex k (m + (tJ + d))) ≤
              ∑ v : Fin A.numStates,
                A.init i.1.1 * A.final v *
                  walkCount A Finset.univ i.1.1 v (diagIndex k (m + (tJ + d))) :=
          Finset.single_le_sum
            (f := fun v => A.init i.1.1 * A.final v *
              walkCount A Finset.univ i.1.1 v (diagIndex k (m + (tJ + d))))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1.2.1)
        have hstep3 :
            (∑ v : Fin A.numStates,
              A.init i.1.1 * A.final v *
                walkCount A Finset.univ i.1.1 v (diagIndex k (m + (tJ + d)))) ≤
              mainDiagonal A.series (m + (tJ + d)) :=
          Finset.single_le_sum
            (f := fun u => ∑ v : Fin A.numStates,
              A.init u * A.final v *
                walkCount A Finset.univ u v (diagIndex k (m + (tJ + d))))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1.1)
        exact hstep1.trans (hstep2.trans hstep3)
      rw [add_assoc] at hinj
      exact Int.ofNat_le.mpr (hinj.trans hwalk_le)
    · exact Int.natCast_nonneg _

end Assembly

/-- **General Cross-Prime `ℕ`-Rational Diagonal Obstruction Theorem.**
Suppose `a : ℕ → ℕ` satisfies `1 ≤ a n ≤ C ^ n` for all sufficiently large `n`,
and there exists an integer sequence `e : ℕ → ℤ` such that:
- `a (p * m) ≡ e m [MOD p]` for all `m ≥ 1` and infinitely many primes `p`, and
- `e m / a m → ∞` (i.e., for every `M : ℕ`, eventually `M * a m ≤ e m`).
Then `a` is not eventually equal to the complete main diagonal of any `ℕ`-rational
formal power series in any finite number of variables. -/
theorem not_eventually_nrational_diagonal
    (a : ℕ → ℕ) (e : ℕ → ℤ)
    (C N₁ : ℕ) (hC : 1 ≤ C)
    (ha_pos : ∀ n, N₁ ≤ n → 1 ≤ a n)
    (ha_exp : ∀ n, N₁ ≤ n → a n ≤ C ^ n)
    (hcong : ∀ M : ℕ, ∃ p, M ≤ p ∧ Nat.Prime p ∧
      ∀ m : ℕ, 1 ≤ m → ((a (p * m) : ℤ) : ZMod p) = (e m : ZMod p))
    (hratio : ∀ M : ℕ, ∃ N₂ : ℕ, ∀ m, N₂ ≤ m → (M : ℤ) * (a m : ℤ) ≤ e m) :
    ¬ IsEventuallyNRationalDiagonal a := by
  classical
  rintro ⟨k, F, N₀, hF, hdiag⟩
  obtain ⟨A, hA⟩ := exists_unitAutomaton_of_isNRational hF
  have ha_eq : ∀ n, max N₀ 1 ≤ n →
      (a n : ℤ) = ∑ i : ActiveIdx A, MvPowerSeries.coeff (diagIndex k n)
        ((activeP A i : MvPowerSeries (Fin k) ℤ) *
          MvPowerSeries.invOfUnit (activeQ A i : MvPowerSeries (Fin k) ℤ) 1) := by
    intro n hn
    have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) hn
    rw [← hdiag n hn₀, ← hA]
    exact mainDiagonal_eq_sum_active A hn₁
  obtain ⟨S, u, hS_newt, he_eq⟩ :=
    numerator_lifting_lemma (activeP A) (activeQ A) (activeQ_coeff_zero A)
      (fun n => (a n : ℤ)) e (max N₀ 1) ha_eq hcong
  have hshift_ex : ∀ x : ActiveIdx A × (Fin k →₀ ℕ),
      ∃ t : ℕ, x ∈ S → ∀ m : ℕ, 1 ≤ m →
        invShiftCol (activeQ A x.1) x.2 m ≤ (mainDiagonal A.series (m + t) : ℤ) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨t, ht⟩ := exists_shift_bound_of_active A x.1 (hS_newt x hx)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose shift hshift using hshift_ex
  let T₀ : ℕ := S.sup shift
  let K : ℕ := ⌈∑ x ∈ S, |u x|⌉₊
  have hbound : ∀ m, max N₀ 1 ≤ m →
      e m ≤ (K : ℤ) * ((Finset.range (T₀ + 1)).sup (fun t => a (m + t)) : ℕ) := by
    intro m hm
    have hm₀ : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm₁ : 1 ≤ m := le_trans (le_max_right _ _) hm
    let Msup : ℕ := (Finset.range (T₀ + 1)).sup fun t => a (m + t)
    have hq : (e m : ℚ) ≤ (K : ℚ) * (Msup : ℚ) := by
      rw [he_eq m hm₁]
      have hterm : ∀ x ∈ S,
          u x * (invShiftCol (activeQ A x.1) x.2 m : ℚ) ≤ |u x| * (Msup : ℚ) := by
        intro x hx
        have hcol_nonneg : (0 : ℚ) ≤ (invShiftCol (activeQ A x.1) x.2 m : ℚ) := by
          exact_mod_cast invShiftCol_nonneg A x.1 x.2 m
        have hcol_le_series :
            invShiftCol (activeQ A x.1) x.2 m ≤ (mainDiagonal A.series (m + shift x) : ℤ) :=
          hshift x hx m hm₁
        have hseries_eq : mainDiagonal A.series (m + shift x) = a (m + shift x) := by
          rw [hA]
          exact hdiag (m + shift x) (le_trans hm₀ (Nat.le_add_right m _))
        have hshift_le : shift x ≤ T₀ := Finset.le_sup (f := shift) hx
        have ha_le_sup : a (m + shift x) ≤ Msup :=
          Finset.le_sup (f := fun t => a (m + t))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hshift_le))
        have hcol_le_M : (invShiftCol (activeQ A x.1) x.2 m : ℚ) ≤ (Msup : ℚ) := by
          have hint : invShiftCol (activeQ A x.1) x.2 m ≤ (Msup : ℤ) := by
            calc invShiftCol (activeQ A x.1) x.2 m
                ≤ (mainDiagonal A.series (m + shift x) : ℤ) := hcol_le_series
              _ = (a (m + shift x) : ℤ) := by rw [hseries_eq]
              _ ≤ (Msup : ℤ) := Int.ofNat_le.mpr ha_le_sup
          exact_mod_cast hint
        calc u x * (invShiftCol (activeQ A x.1) x.2 m : ℚ)
            ≤ |u x| * (invShiftCol (activeQ A x.1) x.2 m : ℚ) :=
              mul_le_mul_of_nonneg_right (le_abs_self (u x)) hcol_nonneg
          _ ≤ |u x| * (Msup : ℚ) :=
              mul_le_mul_of_nonneg_left hcol_le_M (abs_nonneg (u x))
      calc ∑ x ∈ S, u x * (invShiftCol (activeQ A x.1) x.2 m : ℚ)
          ≤ ∑ x ∈ S, |u x| * (Msup : ℚ) := Finset.sum_le_sum hterm
        _ = (∑ x ∈ S, |u x|) * (Msup : ℚ) := (Finset.sum_mul S (fun x => |u x|) (Msup : ℚ)).symm
        _ ≤ (K : ℚ) * (Msup : ℚ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg Msup)
    have hq' : (e m : ℚ) ≤ (((K : ℤ) * (Msup : ℤ)) : ℚ) := by
      simpa using hq
    exact_mod_cast hq'
  exact exponential_shift_contradiction a e C N₁ hC ha_pos ha_exp K T₀ (max N₀ 1) hbound hratio

/-- Exact-agreement specialization of `not_eventually_nrational_diagonal`:
a sequence satisfying the cross-prime obstruction hypotheses does not belong to
Garrabrant and Pak's class `D` of complete main diagonals of `ℕ`-rational series. -/
theorem not_nrational_diagonal
    (a : ℕ → ℕ) (e : ℕ → ℤ)
    (C N₁ : ℕ) (hC : 1 ≤ C)
    (ha_pos : ∀ n, N₁ ≤ n → 1 ≤ a n)
    (ha_exp : ∀ n, N₁ ≤ n → a n ≤ C ^ n)
    (hcong : ∀ M : ℕ, ∃ p, M ≤ p ∧ Nat.Prime p ∧
      ∀ m : ℕ, 1 ≤ m → ((a (p * m) : ℤ) : ZMod p) = (e m : ZMod p))
    (hratio : ∀ M : ℕ, ∃ N₂ : ℕ, ∀ m, N₂ ≤ m → (M : ℤ) * (a m : ℤ) ≤ e m) :
    ¬ IsNRationalDiagonal a :=
  fun h =>
    not_eventually_nrational_diagonal a e C N₁ hC ha_pos ha_exp hcong hratio h.toEventually

end GarrabrantPakCatalan
