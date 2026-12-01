import GarrabrantPakCatalan.Core.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Walk and balanced queue generating functions

Removing the first edge of a walk gives the matrix recurrence for its generating function.
For queues, we allow one extra outgoing edge at the initial vertex and one extra incoming
edge at the terminal vertex. Removing a head edge moves the initial vertex to its destination.
When the initial row is empty, the two endpoints coincide and the remaining queue uses no
edges leaving that vertex. Its determinant is the corresponding diagonal cofactor. This gives
an induction on the allowed edges proving MacMahon's identity.
-/

namespace GarrabrantPakCatalan

/-- The determinant denominator has constant coefficient one. -/
theorem det_one_sub_adjMatrix_coeff_zero {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) :
    (Matrix.det (1 - adjMatrix A V)).coeff 0 = 1 := by
  classical
  change MvPolynomial.constantCoeff _ = _
  rw [RingHom.map_det]
  have h : (1 - adjMatrix A V).map MvPolynomial.constantCoeff =
      (1 : Matrix (Fin A.numStates) _ ℤ) := by
    ext i j
    simp [Matrix.map_apply, Matrix.sub_apply, adjMatrix, Matrix.one_apply]
  exact (congrArg Matrix.det h).trans Matrix.det_one

private def changeEdges {k : ℕ} {A : UnitAutomaton k} {U V : Finset (Fin A.numEdges)}
    {u v : Fin A.numStates} {L : ℕ} (w : Walk A U u v L)
    (h : ∀ i, w.edges i ∈ V) : Walk A V u v L :=
  { w with mem_V := h }

private theorem walk_partition {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates) (s : Fin k →₀ ℕ) :
    walkCount A V u v s = ∑ U ∈ V.powerset, exactWalkCount A U u v s := by
  classical
  let T (U : Finset (Fin A.numEdges)) :=
    { w : Walk A U u v (totalDegree s) // w.weight = s ∧ w.edgeSupport = U }
  let equiv : { w : Walk A V u v (totalDegree s) // w.weight = s } ≃
      (Σ U : ↥V.powerset, T U.val) :=
    { toFun := fun ⟨w, hw⟩ =>
        ⟨⟨w.edgeSupport, Finset.mem_powerset.mpr (by
          rintro _ he
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
          exact w.mem_V i)⟩,
          changeEdges w (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)), hw, rfl⟩
      invFun := fun ⟨U, w⟩ =>
        ⟨changeEdges w.val (fun i => Finset.mem_powerset.mp U.property (w.val.mem_V i)), w.2.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨U, hU⟩, ⟨w, hw, hs⟩⟩
        obtain ⟨es, hm, he, hf, hl, hc⟩ := w
        change Finset.univ.image es = U at hs
        subst U
        rfl }
  rw [walkCount, Fintype.card_congr equiv, Fintype.card_sigma]
  exact Finset.sum_coe_sort V.powerset (fun U => exactWalkCount A U u v s)

/-- Partition walks by the exact set of edges they traverse. -/
theorem walkCount_univ_eq_sum_exactWalkCount {k : ℕ} (A : UnitAutomaton k)
    (u v : Fin A.numStates) (s : Fin k →₀ ℕ) :
    walkCount A Finset.univ u v s =
      ∑ U : Finset (Fin A.numEdges), exactWalkCount A U u v s := by
  simpa using walk_partition A Finset.univ u v s

private theorem invert_subset_sum {α : Type*} (U : Finset α)
    (f : Finset α → ℤ) :
    (∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card) * ∑ W ∈ V.powerset, f W) = f U := by
  classical
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    rw [← Finset.sum_add_distrib]
    convert ih (fun W => f (insert a W)) using 1
    apply Finset.sum_congr rfl
    intro V hV
    have h := Finset.mem_powerset.mp hV
    have hcard := Finset.card_le_card h
    have hav : a ∉ V := fun hm => ha (h hm)
    rw [Finset.card_insert_of_notMem hav, Finset.sum_powerset_insert hav]
    rw [show U.card + 1 - V.card = (U.card - V.card) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_add_right]
    ring

/-- Recover the exact-support count by inclusion-exclusion over allowed edge sets. -/
theorem exactWalkCount_eq_alternating_sum {k : ℕ} (A : UnitAutomaton k)
    (U : Finset (Fin A.numEdges)) (u v : Fin A.numStates) (s : Fin k →₀ ℕ) :
    (exactWalkCount A U u v s : ℤ) =
      ∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card) * (walkCount A V u v s : ℤ) := by
  simp_rw [walk_partition, Nat.cast_sum]
  exact (invert_subset_sum U (fun W => (exactWalkCount A W u v s : ℤ))).symm

section WalkSeries

variable {k : ℕ} {A : UnitAutomaton k} {V : Finset (Fin A.numEdges)}
  {u v : Fin A.numStates} {L : ℕ}

private def tailWalk (w : Walk A V u v (L + 1)) : Walk A V (A.dst (w.edges 0)) v L where
  edges i := w.edges i.succ
  mem_V i := w.mem_V _
  empty_eq h := by subst L; exact w.dst_last (by decide)
  src_first h := (w.chain 0 (by omega)).symm
  dst_last h := by
    convert w.dst_last (Nat.zero_lt_succ L) using 2
    congr 1
    apply Fin.ext
    simp
    omega
  chain i h := w.chain (i + 1) (by omega)

private abbrev Out (A : UnitAutomaton k) (V : Finset (Fin A.numEdges))
    (u : Fin A.numStates) := ↥(V.filter fun e => A.src e = u)

private def consWalk (e : Out A V u) (w : Walk A V (A.dst e) v L) : Walk A V u v (L + 1) where
  edges := Fin.cons ↑e w.edges
  mem_V := Fin.cases (by simpa using (Finset.mem_filter.mp e.2).1)
    (fun i => by simpa using w.mem_V i)
  empty_eq := by omega
  src_first _ := by simpa using (Finset.mem_filter.mp e.2).2
  dst_last _ := by
    cases L with
    | zero => simpa using w.empty_eq rfl
    | succ n => simpa [Fin.cons] using w.dst_last (Nat.zero_lt_succ n)
  chain i h := by
    cases i with
    | zero => simpa [Fin.cons] using (w.src_first (by omega)).symm
    | succ j => simpa [Fin.cons] using w.chain j (by omega)

private def splitWalk : Walk A V u v (L + 1) ≃ Σ e : Out A V u, Walk A V (A.dst e) v L where
  toFun w :=
    ⟨⟨w.edges 0, Finset.mem_filter.mpr ⟨w.mem_V 0, w.src_first (by omega)⟩⟩, tailWalk w⟩
  invFun p := consWalk p.1 p.2
  left_inv w := by
    apply Walk.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [consWalk, tailWalk]
  right_inv := by
    rintro ⟨e, w⟩
    rfl

private theorem consWalk_weight (e : Out A V u) (w : Walk A V (A.dst e) v L) :
    (consWalk e w).weight = Finsupp.single (A.var e) 1 + w.weight := by
  simp [Walk.weight, Fin.sum_univ_succ, consWalk]

private noncomputable def layer (A : UnitAutomaton k) (V : Finset (Fin A.numEdges))
    (u v : Fin A.numStates) (L : ℕ) : MvPowerSeries (Fin k) ℤ :=
  ∑ w : Walk A V u v L, MvPowerSeries.monomial w.weight 1

private theorem layer_coeff (s : Fin k →₀ ℕ) :
    MvPowerSeries.coeff s (layer A V u v (totalDegree s)) = (walkCount A V u v s : ℤ) := by
  classical
  simp [layer, MvPowerSeries.coeff_monomial, walkCount, Fintype.card_subtype, eq_comm]

private theorem layer_succ :
    layer A V u v (L + 1) =
      ∑ e : Out A V u, MvPowerSeries.X (A.var e) * layer A V (A.dst e) v L := by
  classical
  unfold layer
  rw [← Equiv.sum_comp splitWalk.symm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change MvPowerSeries.monomial (consWalk e w).weight 1 = _
  rw [consWalk_weight, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]

private def nilWalk (A : UnitAutomaton k) (V : Finset (Fin A.numEdges)) (u : Fin A.numStates) :
    Walk A V u u 0 where
  edges := Fin.elim0
  mem_V i := i.elim0
  empty_eq _ := rfl
  src_first := by omega
  dst_last := by omega
  chain := by omega

private theorem layer_zero :
    layer A V u v 0 = if u = v then 1 else 0 := by
  classical
  by_cases h : u = v
  · subst v
    let _ : Unique (Walk A V u u 0) :=
      ⟨⟨nilWalk A V u⟩, fun w => Walk.ext (funext fun i => i.elim0)⟩
    simp [layer, Walk.weight, MvPowerSeries.monomial_zero_eq_C]
  · have : IsEmpty (Walk A V u v 0) := ⟨fun w => h (w.empty_eq rfl)⟩
    simp [layer, h]

private noncomputable def walkMatrix (A : UnitAutomaton k) (V : Finset (Fin A.numEdges)) :
    Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries (Fin k) ℤ) :=
  fun u v s => (walkCount A V u v s : ℤ)

private abbrev polyHom (k : ℕ) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom :
    MvPolynomial (Fin k) ℤ →+* MvPowerSeries (Fin k) ℤ)

private theorem adjacency_mul (W : Matrix (Fin A.numStates) (Fin A.numStates)
    (MvPowerSeries (Fin k) ℤ)) :
    ((polyHom k).mapMatrix (adjMatrix A V) * W) u v =
      ∑ e : Out A V u, MvPowerSeries.X (A.var e) * W (A.dst e) v := by
  classical
  rw [Matrix.mul_apply, Finset.sum_coe_sort (V.filter fun e => A.src e = u)
    (fun e => MvPowerSeries.X (A.var e) * W (A.dst e) v)]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, adjMatrix, map_sum,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, Finset.sum_mul,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : A.src e = u <;> simp [h, apply_ite, ite_mul]

private theorem walkMatrix_eq :
    walkMatrix A V = 1 + (polyHom k).mapMatrix (adjMatrix A V) * walkMatrix A V := by
  classical
  ext u v s
  rw [Matrix.add_apply, adjacency_mul, map_add, map_sum]
  change (walkCount A V u v s : ℤ) = _
  rw [← layer_coeff]
  cases hd : totalDegree s with
  | zero =>
    obtain rfl := totalDegree_eq_zero_iff.mp hd
    simp [layer_zero, Matrix.one_apply]
  | succ n =>
    have hs : s ≠ 0 := by rintro rfl; simp at hd
    rw [layer_succ, map_sum]
    have hone : MvPowerSeries.coeff s
        ((1 : Matrix (Fin A.numStates) _ (MvPowerSeries (Fin k) ℤ)) u v) = 0 := by
      by_cases huv : u = v <;> simp [Matrix.one_apply, huv, MvPowerSeries.coeff_one, hs]
    rw [hone, zero_add]
    apply Finset.sum_congr rfl
    intro e _
    let d := Finsupp.single (A.var e.val) 1
    simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
    split
    next h =>
      have he := congrArg totalDegree (tsub_add_cancel_of_le h)
      rw [totalDegree_add, totalDegree_single, hd] at he
      have hn : totalDegree (s - d) = n := Nat.succ.inj he
      rw [← hn, layer_coeff]
      rfl
    next => rfl

/-- Cramer's rule expresses the walk count as a coefficient of a rational series. -/
theorem walkCount_eq_coeff_adjugate_mul_inv {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates) (s : Fin k →₀ ℕ) :
    (walkCount A V u v s : ℤ) =
      MvPowerSeries.coeff s
        (((1 - adjMatrix A V).adjugate u v).toMvPowerSeries *
          MvPowerSeries.invOfUnit
            (1 - adjMatrix A V).det.toMvPowerSeries 1) := by
  classical
  let P := 1 - adjMatrix A V
  let f := polyHom k
  let W := walkMatrix A V
  have hw : f.mapMatrix P * W = 1 := by
    change f.mapMatrix (1 - adjMatrix A V) * W = 1
    rw [map_sub, map_one, sub_mul, one_mul, sub_eq_iff_eq_add]
    exact walkMatrix_eq
  have hc : MvPowerSeries.constantCoeff (f P.det) = ↑(1 : ℤˣ) :=
    det_one_sub_adjMatrix_coeff_zero A V
  have hi := MvPowerSeries.mul_invOfUnit (f P.det) 1 hc
  have hadj := congrArg (fun M => (f.mapMatrix P).adjugate * M) hw
  change (f.mapMatrix P).adjugate * (f.mapMatrix P * W) = _ at hadj
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, ← RingHom.map_det, ← RingHom.map_adjugate] at hadj
  have huv := congrArg (fun M => M u v) hadj
  change f P.det * W u v = f (P.adjugate u v) at huv
  change MvPowerSeries.coeff s (W u v) = MvPowerSeries.coeff s (_ * _)
  congr 1
  change W u v = f (P.adjugate u v) * (f P.det).invOfUnit 1
  rw [← huv, mul_comm (f P.det), mul_assoc, hi, mul_one]

end WalkSeries

section QueueSeries

variable {k : ℕ} (A : UnitAutomaton k)

private abbrev Rows := Fin A.numStates → List (Fin A.numEdges)

private noncomputable def rowWeight (q : Rows A) : Fin k →₀ ℕ :=
  ∑ i, ((q i).map fun e => Finsupp.single (A.var e) 1).sum

private def incoming (q : Rows A) (i : Fin A.numStates) : ℕ :=
  ∑ j, (q j).countP (fun e => decide (A.dst e = i))

private def bump (i j : Fin A.numStates) : ℕ := if i = j then 1 else 0

private structure QueueSpec (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates)
    (s : Fin k →₀ ℕ) (q : Rows A) : Prop where
  valid : ∀ i, ∀ e ∈ q i, e ∈ V ∧ A.src e = i
  flow : ∀ i, incoming A q i + bump A u i = (q i).length + bump A v i
  weight : rowWeight A q = s

private abbrev Queues (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates)
    (s : Fin k →₀ ℕ) :=
  { q : Rows A // QueueSpec A V u v s q }

private theorem rowWeight_degree (q : Rows A) :
    totalDegree (rowWeight A q) = ∑ i, (q i).length := by
  let deg : (Fin k →₀ ℕ) →+ ℕ := 
    { toFun := totalDegree, map_zero' := totalDegree_zero, map_add' := totalDegree_add }
  change deg (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  induction q i with
  | nil => exact totalDegree_zero (k := k)
  | cons e l ih =>
    change totalDegree (Finsupp.single (A.var e) 1 + _) = l.length + 1
    rw [totalDegree_add, totalDegree_single]
    exact (congrArg (1 + ·) ih).trans (Nat.add_comm ..)

private noncomputable instance queueFintype (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates)
    (s : Fin k →₀ ℕ) : Fintype (Queues A V u v s) := by
  classical
  let B := {l : List (Fin A.numEdges) // l.length ≤ totalDegree s}
  let _ : Fintype B := (List.finite_length_le (α := Fin A.numEdges) (n := totalDegree s)).fintype
  apply Fintype.ofInjective (β := Fin A.numStates → B) (fun q i => ⟨q.val i, ?_⟩)
  · intro q r h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  · obtain ⟨q, h⟩ := q
    change (q i).length ≤ totalDegree s
    rw [← h.weight, rowWeight_degree]
    exact Finset.single_le_sum (f := fun j => (q j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)

private def pushRow (u : Fin A.numStates) (e : Fin A.numEdges) (q : Rows A) : Rows A :=
  Function.update q u (e :: q u)

private theorem pushWeight (u : Fin A.numStates) (e : Fin A.numEdges) (q : Rows A) :
    rowWeight A (pushRow A u e q) = Finsupp.single (A.var e) 1 + rowWeight A q := by
  classical
  unfold rowWeight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
    ← Finset.sum_erase_add _ (fun i => ((q i).map _).sum) (Finset.mem_univ u)]
  simp only [pushRow, Function.update_self, List.map_cons, List.sum_cons]
  rw [add_left_comm]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem pushIncoming (u : Fin A.numStates) (e : Fin A.numEdges) (q : Rows A)
    (i : Fin A.numStates) :
    incoming A (pushRow A u e q) i = incoming A q i + bump A (A.dst e) i := by
  classical
  unfold incoming
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
    ← Finset.sum_erase_add _ (fun j => (q j).countP _) (Finset.mem_univ u)]
  simp only [pushRow, Function.update_self, List.countP_cons, decide_eq_true_eq, bump, add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem pushLength (u : Fin A.numStates) (e : Fin A.numEdges) (q : Rows A)
    (i : Fin A.numStates) :
    ((pushRow A u e q) i).length = (q i).length + bump A u i := by
  by_cases h : i = u <;> simp [pushRow, bump, h, Ne.symm]

private theorem pushSpec {V : Finset (Fin A.numEdges)} {u v : Fin A.numStates}
    {s : Fin k →₀ ℕ} (e : Out A V u) (q : Rows A) :
    QueueSpec A V u v (Finsupp.single (A.var e) 1 + s) (pushRow A u e q) ↔
      QueueSpec A V (A.dst e) v s q := by
  have he := Finset.mem_filter.mp e.2
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i a ha
      apply h.valid
      by_cases hi : i = u <;> simp_all [pushRow]
    · intro i
      have hf := h.flow i
      rw [pushIncoming, pushLength] at hf
      omega
    · exact add_left_cancel ((pushWeight A u e q).symm.trans h.weight)
  · intro h
    refine ⟨?_, ?_, (pushWeight A u e q).trans (congrArg _ h.weight)⟩
    · intro i a ha
      by_cases hi : i = u
      · subst i
        simp only [pushRow, Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact he
        · exact h.valid _ _ ha
      · exact h.valid _ _ (by simpa [pushRow, hi] using ha)
    · intro i
      rw [pushIncoming, pushLength]
      have hf := h.flow i
      omega

private abbrev sans (V : Finset (Fin A.numEdges)) (u : Fin A.numStates) :=
  V.filter fun e => A.src e ≠ u

private abbrev Fiber (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates)
    (s : Fin k →₀ ℕ) (o : Option (Fin A.numEdges)) :=
  { q : Queues A V u v s // (q.val u).head? = o }

private def emptyEquiv (V : Finset (Fin A.numEdges)) (v : Fin A.numStates) (s : Fin k →₀ ℕ) :
    Fiber A V v v s none ≃ { q : BalancedQueue A (sans A V v) // q.weight = s } where
  toFun x := by
    obtain ⟨⟨q, h⟩, hq⟩ := x
    change (q v).head? = none at hq
    have hv := List.head?_eq_none_iff.mp hq
    refine ⟨⟨q, ?_, fun i e he => (h.valid i e he).2, ?_⟩, h.weight⟩
    · intro i e he
      obtain ⟨hm, hs⟩ := h.valid i e he
      apply Finset.mem_filter.mpr ⟨hm, ?_⟩
      intro hh
      have : i = v := hs.symm.trans hh
      simp [this, hv] at he
    · intro i
      exact Nat.add_right_cancel (h.flow i)
  invFun x := by
    obtain ⟨q, hw⟩ := x
    refine ⟨⟨q.queues, ⟨?_, fun i => congrArg (· + _) (q.balanced i), hw⟩⟩, ?_⟩
    · intro i e he
      exact ⟨(Finset.mem_filter.mp (q.mem_V i e he)).1, q.src_eq i e he⟩
    · apply List.head?_eq_none_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      exact (Finset.mem_filter.mp (q.mem_V v e he)).2 (q.src_eq v e he)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem empty_card (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates)
    (s : Fin k →₀ ℕ) :
    Fintype.card (Fiber A V u v s none) =
      if u = v then balancedQueueCount A (sans A V v) s else 0 := by
  classical
  split
  next h => subst u; exact Fintype.card_congr (emptyEquiv A V v s)
  next h =>
    have : IsEmpty (Fiber A V u v s none) := ⟨by
      rintro ⟨⟨q, hq⟩, he⟩
      change (q u).head? = none at he
      have hf := hq.flow u
      simp [List.head?_eq_none_iff.mp he, bump, Ne.symm h] at hf⟩
    exact Fintype.card_eq_zero

private def popRow (u : Fin A.numStates) (q : Rows A) : Rows A :=
  Function.update q u (q u).tail

private theorem push_pop {u : Fin A.numStates} {q : Rows A} {e : Fin A.numEdges}
    (he : (q u).head? = some e) : pushRow A u e (popRow A u q) = q := by
  funext i
  by_cases hi : i = u
  · subst i
    simp only [pushRow, popRow, Function.update_self]
    cases h : q u with
    | nil => simp [h] at he
    | cons a l =>
      have : a = e := by simpa [h] using he
      simp [this]
  · simp [pushRow, popRow, hi]

private theorem pop_push (u : Fin A.numStates) (q : Rows A) (e : Fin A.numEdges) :
    popRow A u (pushRow A u e q) = q := by
  funext i
  by_cases hi : i = u <;> simp [pushRow, popRow, hi]

private def headEquiv {V : Finset (Fin A.numEdges)} {u v : Fin A.numStates}
    (e : Out A V u) (s : Fin k →₀ ℕ) :
    Fiber A V u v (Finsupp.single (A.var e) 1 + s) (some ↑e) ≃ Queues A V (A.dst e) v s where
  toFun x := ⟨popRow A u x.val.val,
    (pushSpec A e _).mp (by rw [push_pop A x.2]; exact x.val.2)⟩
  invFun y := ⟨⟨pushRow A u e y.val, (pushSpec A e _).mpr y.2⟩,
    by simp [pushRow]⟩
  left_inv x := Subtype.ext (Subtype.ext (push_pop A x.2))
  right_inv y := Subtype.ext (pop_push A _ _ _)

private theorem head_valid {V : Finset (Fin A.numEdges)} {u v : Fin A.numStates}
    {s : Fin k →₀ ℕ} {e : Fin A.numEdges} (x : Fiber A V u v s (some e)) :
    (e ∈ V ∧ A.src e = u) ∧ Finsupp.single (A.var e) 1 ≤ s := by
  obtain ⟨⟨q, hq⟩, he⟩ := x
  change (q u).head? = some e at he
  refine ⟨hq.valid _ _ (List.mem_of_mem_head? he), ?_⟩
  rw [← hq.weight, ← push_pop A he, pushWeight]
  exact le_self_add

private noncomputable def queueSeries (V : Finset (Fin A.numEdges))
    (u v : Fin A.numStates) : MvPowerSeries (Fin k) ℤ :=
  fun s => (Fintype.card (Queues A V u v s) : ℤ)

private noncomputable def balSeries (V : Finset (Fin A.numEdges)) : MvPowerSeries (Fin k) ℤ :=
  fun s => (balancedQueueCount A V s : ℤ)

private theorem some_card (V : Finset (Fin A.numEdges)) (u v : Fin A.numStates)
    (s : Fin k →₀ ℕ) (e : Fin A.numEdges) :
    (Fintype.card (Fiber A V u v s (some e)) : ℤ) = if e ∈ V ∧ A.src e = u then
      MvPowerSeries.coeff s (MvPowerSeries.X (A.var e) * queueSeries A V (A.dst e) v) else 0 := by
  classical
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  by_cases h : e ∈ V ∧ A.src e = u
  · rw [ite_eq_left h]
    split
    next hs =>
      rw [one_mul]
      let ee : Out A V u := ⟨e, Finset.mem_filter.mpr h⟩
      have eqn := Fintype.card_congr (headEquiv (v := v) A ee (s - Finsupp.single (A.var e) 1))
      change Fintype.card (Fiber A V u v (Finsupp.single (A.var e) 1 + _) _) = _ at eqn
      rw [add_tsub_cancel_of_le hs] at eqn
      exact congrArg (Nat.cast : ℕ → ℤ) eqn
    next hs =>
      have : IsEmpty (Fiber A V u v s (some e)) := ⟨fun x => hs (head_valid A x).2⟩
      simp
  · have : IsEmpty (Fiber A V u v s (some e)) := ⟨fun x => h (head_valid A x).1⟩
    simp [h]

private noncomputable def queueMatrix (V : Finset (Fin A.numEdges)) :
    Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries (Fin k) ℤ) :=
  queueSeries A V

private theorem queue_recurrence (V : Finset (Fin A.numEdges)) :
    queueMatrix A V = Matrix.diagonal (fun v => balSeries A (sans A V v)) +
      (polyHom k).mapMatrix (adjMatrix A V) * queueMatrix A V := by
  classical
  ext u v s
  rw [Matrix.add_apply, adjacency_mul, map_add, map_sum]
  change (Fintype.card (Queues A V u v s) : ℤ) = _
  let eqv := Equiv.sigmaFiberEquiv (fun q : Queues A V u v s => (q.val u).head?)
  rw [← Fintype.card_congr eqv, Fintype.card_sigma, Nat.cast_sum, Fintype.sum_option]
  change (Fintype.card (Fiber A V u v s none) : ℤ) +
    ∑ e, (Fintype.card (Fiber A V u v s (some e)) : ℤ) = _
  rw [empty_card]
  congr 1
  · by_cases h : u = v
    · subst u
      simp [balSeries, MvPowerSeries.coeff_apply]
    · simp [h]
  · unfold queueMatrix
    simp_rw [some_card]
    rw [Finset.sum_coe_sort (V.filter fun e => A.src e = u)
      (fun e => MvPowerSeries.coeff s (MvPowerSeries.X (A.var e) * queueSeries A V (A.dst e) v))]
    simp [Finset.sum_filter, ite_and]

private def balancedEquiv (V : Finset (Fin A.numEdges)) (u : Fin A.numStates)
    (s : Fin k →₀ ℕ) : Queues A V u u s ≃ {q : BalancedQueue A V // q.weight = s} where
  toFun x := ⟨⟨x.val, fun i e he => (x.2.valid i e he).1, fun i e he => (x.2.valid i e he).2,
    fun i => Nat.add_right_cancel (x.2.flow i)⟩, x.2.weight⟩
  invFun y := ⟨y.val.queues, fun i e he => ⟨y.val.mem_V i e he, y.val.src_eq i e he⟩,
    fun i => congrArg (· + _) (y.val.balanced i), y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem adjugate_sans (V : Finset (Fin A.numEdges)) (u : Fin A.numStates) :
    (1 - adjMatrix A V).adjugate u u = (1 - adjMatrix A (sans A V u)).det := by
  classical
  rw [Matrix.adjugate_apply]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hi : i = u
  · subst i
    simp [Matrix.updateRow_self, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply,
      adjMatrix, sans, Finset.filter_filter, eq_comm, and_left_comm, ← and_assoc]
  · simp only [Matrix.updateRow_ne hi, Matrix.sub_apply, adjMatrix, sans, Finset.filter_filter]
    congr 2
    ext e
    simp only [Finset.mem_filter]
    grind

private theorem det_queue_remove (V : Finset (Fin A.numEdges)) (u : Fin A.numStates) :
    (polyHom k) (1 - adjMatrix A V).det * balSeries A V =
      (polyHom k) (1 - adjMatrix A (sans A V u)).det * balSeries A (sans A V u) := by
  classical
  let P := 1 - adjMatrix A V
  let f := polyHom k
  let B := queueMatrix A V
  let D := Matrix.diagonal (fun v => balSeries A (sans A V v))
  have hw : f.mapMatrix P * B = D := by
    change f.mapMatrix (1 - adjMatrix A V) * B = D
    rw [map_sub, map_one, sub_mul, one_mul, sub_eq_iff_eq_add]
    exact queue_recurrence A V
  have hadj := congrArg (fun M => (f.mapMatrix P).adjugate * M) hw
  change (f.mapMatrix P).adjugate * (f.mapMatrix P * B) = _ at hadj
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    ← RingHom.map_det, ← RingHom.map_adjugate] at hadj
  have h := congrArg (fun M => M u u) hadj
  change f P.det * B u u = (f.mapMatrix P.adjugate * D) u u at h
  rw [Matrix.mul_diagonal] at h
  have hb : B u u = balSeries A V := by
    ext s
    exact congrArg (Nat.cast : ℕ → ℤ) (Fintype.card_congr (balancedEquiv A V u s))
  rw [hb] at h
  change _ = f ((1 - adjMatrix A V).adjugate u u) * _ at h
  rwa [adjugate_sans] at h

private def emptyQueue (V : Finset (Fin A.numEdges)) : BalancedQueue A V where
  queues _ := []
  mem_V := by simp
  src_eq := by simp
  balanced := by simp

private theorem emptyQueue_weight (V : Finset (Fin A.numEdges)) :
    (emptyQueue A V).weight = 0 := by simp [BalancedQueue.weight, emptyQueue]

private theorem bal_empty : balSeries A ∅ = 1 := by
  classical
  have hq (q : BalancedQueue A ∅) : q = emptyQueue A ∅ := by
    apply BalancedQueue.ext
    funext i
    exact List.eq_nil_iff_forall_not_mem.mpr fun e he => Finset.notMem_empty _ (q.mem_V i e he)
  ext s
  rw [MvPowerSeries.coeff_one]
  change (Fintype.card {q : BalancedQueue A ∅ // q.weight = s} : ℤ) = _
  by_cases hs : s = 0
  · subst s
    let _ : Unique {q : BalancedQueue A ∅ // q.weight = 0} :=
      ⟨⟨⟨emptyQueue A _, emptyQueue_weight A _⟩⟩, fun q => Subtype.ext (hq q.val)⟩
    simp
  · have : IsEmpty {q : BalancedQueue A ∅ // q.weight = s} := ⟨fun ⟨q, h⟩ =>
      hs (h.symm.trans ((congrArg BalancedQueue.weight (hq q)).trans (emptyQueue_weight A _)))⟩
    simp [hs]

private theorem det_mul_balSeries (V : Finset (Fin A.numEdges)) :
    (polyHom k) (1 - adjMatrix A V).det * balSeries A V = 1 := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · have hz : adjMatrix A ∅ = 0 := by ext i j; simp [adjMatrix]
      simp [hz, bal_empty]
    · rw [det_queue_remove A V (A.src e)]
      apply ih
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h =>
        (Finset.mem_filter.mp (show e ∈ sans A V (A.src e) from h.symm ▸ he)).2 rfl⟩

/-- MacMahon's identity identifies the reciprocal determinant with the balanced queue series. -/
theorem macMahon_balancedQueue {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) (s : Fin k →₀ ℕ) :
    MvPowerSeries.coeff s
      (MvPowerSeries.invOfUnit (1 - adjMatrix A V).det.toMvPowerSeries 1) =
      (balancedQueueCount A V s : ℤ) := by
  let p := (polyHom k) (1 - adjMatrix A V).det
  have hc : MvPowerSeries.constantCoeff p = ↑(1 : ℤˣ) := det_one_sub_adjMatrix_coeff_zero A V
  have h : MvPowerSeries.invOfUnit p 1 = balSeries A V := by
    calc
      _ = MvPowerSeries.invOfUnit p 1 * (p * balSeries A V) := by rw [det_mul_balSeries, mul_one]
      _ = _ := by rw [← mul_assoc, MvPowerSeries.invOfUnit_mul _ _ hc, one_mul]
  exact congrArg (MvPowerSeries.coeff s) h

private def appendQueue {V : Finset (Fin A.numEdges)} (q r : BalancedQueue A V) :
    BalancedQueue A V where
  queues i := q.queues i ++ r.queues i
  mem_V i e he := (List.mem_append.mp he).elim (q.mem_V i e) (r.mem_V i e)
  src_eq i e he := (List.mem_append.mp he).elim (q.src_eq i e) (r.src_eq i e)
  balanced i := by simp [List.countP_append, Finset.sum_add_distrib, q.balanced, r.balanced]

private theorem appendQueue_weight {V : Finset (Fin A.numEdges)} (q r : BalancedQueue A V) :
    (appendQueue A q r).weight = q.weight + r.weight := by
  simp [BalancedQueue.weight, appendQueue, Finset.sum_add_distrib]

/-- Every exponent in the determinant support is realized by a balanced queue. -/
theorem det_one_sub_adjMatrix_support_balanced {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) (s : Fin k →₀ ℕ)
    (hs : (Matrix.det (1 - adjMatrix A V)).coeff s ≠ 0) :
    ∃ q : BalancedQueue A V, q.weight = s := by
  classical
  let p := (polyHom k) (1 - adjMatrix A V).det
  let b := balSeries A V
  have hpb : p * b = 1 := det_mul_balSeries A V
  have hp0 : MvPowerSeries.constantCoeff p = 1 := det_one_sub_adjMatrix_coeff_zero A V
  have hb0 := congrArg MvPowerSeries.constantCoeff hpb
  rw [map_mul, hp0, one_mul, map_one] at hb0
  change MvPowerSeries.coeff 0 b = 1 at hb0
  change MvPowerSeries.coeff s p ≠ 0 at hs
  induction hn : totalDegree s using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hz : s = 0
    · exact ⟨emptyQueue A V, (emptyQueue_weight A V).trans hz.symm⟩
    by_contra hnq
    have h := congrArg (MvPowerSeries.coeff s) hpb
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one, ite_eq_right hz] at h
    rw [Finset.sum_eq_single (s, 0), hb0, mul_one] at h
    · exact hs h
    · rintro ⟨a, d⟩ had hne
      have had' : a + d = s := Finset.mem_antidiagonal.mp had
      have hd : d ≠ 0 := by rintro rfl; simp_all
      by_contra hprod
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hprod
      have hlt : totalDegree a < n := by
        have ht := congrArg totalDegree had'
        rw [totalDegree_add, hn] at ht
        have hd' := mt totalDegree_eq_zero_iff.mp hd
        omega
      obtain ⟨q, hq⟩ := ih _ hlt a ha rfl
      change (Fintype.card {r : BalancedQueue A V // r.weight = d} : ℤ) ≠ 0 at hb
      obtain ⟨⟨r, hr⟩⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card
        {r : BalancedQueue A V // r.weight = d} by omega)
      exact hnq ⟨appendQueue A q r, by rw [appendQueue_weight, hq, hr, had']⟩
    · simp

end QueueSeries

end GarrabrantPakCatalan
