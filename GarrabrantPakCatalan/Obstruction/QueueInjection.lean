import GarrabrantPakCatalan.Core.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity

/-!
# Balanced queues and diagonal walk counts

A fixed covering walk supplies the last exits needed to read balanced queues as walks.
-/

namespace GarrabrantPakCatalan

namespace BalancedQueue

variable {k : ℕ} {A : UnitAutomaton k} {V : Finset (Fin A.numEdges)}

/-- The empty outgoing list at every vertex. -/
def empty (A : UnitAutomaton k) (V : Finset (Fin A.numEdges)) : BalancedQueue A V where
  queues _ := []
  mem_V := by simp
  src_eq := by simp
  balanced := by simp

@[simp] theorem empty_weight : (empty A V).weight = 0 := by
  simp [weight, empty]

/-- Concatenate the two outgoing lists separately at every vertex. -/
def append (q₁ q₂ : BalancedQueue A V) : BalancedQueue A V where
  queues w := q₁.queues w ++ q₂.queues w
  mem_V w e h := (List.mem_append.mp h).elim (q₁.mem_V w e) (q₂.mem_V w e)
  src_eq w e h := (List.mem_append.mp h).elim (q₁.src_eq w e) (q₂.src_eq w e)
  balanced w := by simp [Finset.sum_add_distrib, q₁.balanced, q₂.balanced]

@[simp] theorem append_queues (q₁ q₂ : BalancedQueue A V) (w : Fin A.numStates) :
    (q₁.append q₂).queues w = q₁.queues w ++ q₂.queues w := rfl

@[simp] theorem append_weight (q₁ q₂ : BalancedQueue A V) :
    (q₁.append q₂).weight = q₁.weight + q₂.weight := by
  simp [weight, Finset.sum_add_distrib]

private theorem realize_sum {ι : Type*} (S : Finset ι) (f : ι → Fin k →₀ ℕ)
    (h : ∀ i, ∃ q : BalancedQueue A V, q.weight = f i) :
    ∃ q : BalancedQueue A V, q.weight = ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨empty A V, by simp⟩
  | insert i S hi ih =>
    obtain ⟨q, hq⟩ := h i
    obtain ⟨r, hr⟩ := ih
    exact ⟨q.append r, by simp [hi, hq, hr]⟩

end BalancedQueue

/-- Clear the Newton-polytope denominator and complete all but one copy to the diagonal. -/
theorem exists_balancedQueue_filler {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) (Q : MvPolynomial (Fin k) ℤ)
    (hsupp : ∀ s : Fin k →₀ ℕ, Q.coeff s ≠ 0 → ∃ q : BalancedQueue A V, q.weight = s)
    {b : Fin k →₀ ℕ} (hb : InNewtonPolytope Q b)
    {n₀ : ℕ} (hbn₀ : b ≤ diagIndex k n₀)
    (hpos : 0 < balancedQueueCount A V (diagIndex k n₀ - b)) :
    ∃ (tJ : ℕ) (J : BalancedQueue A V), J.weight = b + diagIndex k tJ := by
  classical
  obtain ⟨D, f, hD, hf, hsum⟩ := hb
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  obtain ⟨q, hq⟩ := BalancedQueue.realize_sum Finset.univ f fun i => hsupp _ (hf i)
  obtain ⟨⟨r, hr⟩⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨s, hs⟩ := BalancedQueue.realize_sum (Finset.range D) (fun _ => r.weight)
    (fun _ => ⟨r, rfl⟩)
  refine ⟨D * n₀, q.append s, ?_⟩
  rw [BalancedQueue.append_weight, hq, ← hsum, hs, Finset.sum_const, Finset.card_range,
    hr, diagIndex_mul, succ_nsmul]
  rw [add_right_comm, ← nsmul_add, add_tsub_cancel_of_le hbn₀, add_comm]

namespace QueueTraversal

variable {k : ℕ} (A : UnitAutomaton k)

private abbrev Vertex := Fin A.numStates
private abbrev Edge := Fin A.numEdges
private abbrev Rows := Vertex A → List (Edge A)

/-- A list representation used to peel off edges without casts in the traversal. -/
private inductive Trail : Vertex A → Vertex A → List (Edge A) → Prop
  | nil (v) : Trail v v []
  | cons {v es} (e : Edge A) : Trail (A.dst e) v es → Trail (A.src e) v (e :: es)

private theorem trail_of_walk {U : Finset (Edge A)} {u v : Vertex A} {l : ℕ}
    (T : Walk A U u v l) : Trail A u v (List.ofFn T.edges) := by
  induction l generalizing u with
  | zero =>
    rw [List.ofFn_zero, T.empty_eq rfl]
    exact .nil _
  | succ l ih =>
    let R : Walk A U (A.dst (T.edges 0)) v l :=
      { edges := fun i => T.edges i.succ
        mem_V := fun i => T.mem_V i.succ
        empty_eq := by
          intro h
          subst l
          exact T.dst_last (by omega)
        src_first := fun h => (T.chain 0 (by omega)).symm
        dst_last := fun h => by
          apply Eq.trans _ (T.dst_last (by omega))
          apply congrArg (fun i => A.dst (T.edges i))
          apply Fin.ext
          simp
          omega
        chain := fun i h => T.chain (i + 1) (by omega) }
    rw [List.ofFn_succ]
    let es := T.edges 0 :: List.ofFn R.edges
    exact Eq.mp (congrArg (fun w => Trail A w v es) (T.src_first (by omega)))
      (Trail.cons _ (ih R))

private def prepend {l : ℕ} {v : Vertex A} (e : Edge A)
    (R : Walk A Finset.univ (A.dst e) v l) :
    Walk A Finset.univ (A.src e) v (l + 1) :=
  { edges := Fin.cons e R.edges
    mem_V := by simp
    empty_eq := by simp
    src_first := by simp
    dst_last := by
      intro _
      cases l with
      | zero =>
        exact R.empty_eq rfl
      | succ l =>
        exact R.dst_last (by omega)
    chain := by
      intro i hi
      cases i with
      | zero => exact (R.src_first (by omega)).symm
      | succ i => exact R.chain i (by omega) }

private theorem walk_of_trail {u v : Vertex A} {es : List (Edge A)} (h : Trail A u v es) :
    ∃ T : Walk A Finset.univ u v es.length, List.ofFn T.edges = es := by
  induction h with
  | nil v =>
    exact ⟨⟨Fin.elim0, fun i => i.elim0, fun _ => rfl, by simp, by simp, by simp⟩, by simp⟩
  | @cons v es e h ih =>
    obtain ⟨R, hR⟩ := ih
    let T := prepend A e R
    exact ⟨T, by simpa [T, prepend, List.ofFn_succ] using hR⟩

private def outgoing (es : List (Edge A)) (w : Vertex A) :=
  es.filter fun e => A.src e = w

private def push (c : Vertex A) (e : Edge A) (R : Rows A) : Rows A :=
  fun w => if c = w then e :: R w else R w

private theorem pop {Q : Rows A} {c : Vertex A} {e : Edge A} {es : List (Edge A)}
    (h : Q c = e :: es) : ∃ R : Rows A, Q = push A c e R := by
  refine ⟨Function.update Q c es, ?_⟩
  funext w
  by_cases hw : c = w
  · subst w
    simp [push, h]
  · simp [push, hw, Ne.symm hw]

private def size (Q : Rows A) := ∑ w, (Q w).length

private def incoming (Q : Rows A) (w : Vertex A) :=
  ∑ z, (Q z).countP (fun e => decide (A.dst e = w))

private theorem size_push (c : Vertex A) (e : Edge A) (R : Rows A) :
    size A (push A c e R) = size A R + 1 := by
  unfold size
  have h (w : Vertex A) : (push A c e R w).length = (R w).length + (if c = w then 1 else 0) := by
    by_cases hc : c = w <;> simp [push, hc]
  simp [h, Finset.sum_add_distrib]

private theorem incoming_push (c w : Vertex A) (e : Edge A) (R : Rows A) :
    incoming A (push A c e R) w = incoming A R w + (if A.dst e = w then 1 else 0) := by
  unfold incoming
  have h (z : Vertex A) :
      ((push A c e R z).countP fun f => decide (A.dst f = w)) =
        ((R z).countP fun f => decide (A.dst f = w)) +
        (if c = z then (if A.dst e = w then 1 else 0) else 0) := by
    by_cases hc : c = z <;> simp [push, hc, List.countP_cons]
  simp [h, Finset.sum_add_distrib]

/-- The remaining covering trail starts at `x` while the reader stands at `c`.
The degree equation accounts for the unfinished excursion between these two vertices. -/
private theorem readQueues (Q : Rows A) (c x v : Vertex A) (ts : List (Edge A))
    (ht : Trail A x v ts)
    (hs : ∀ w, ∀ e ∈ Q w, A.src e = w)
    (hc : ∀ w, Q w ≠ [] → ∃ e ∈ ts, A.src e = w)
    (hb : ∀ w, (Q w).length + (if x = w then 1 else 0) =
      incoming A Q w + (if c = w then 1 else 0)) :
    ∃ es, Trail A c v es ∧ ∀ w, outgoing A es w = Q w ++ outgoing A ts w := by
  classical
  cases h : Q c with
  | cons e tail =>
    obtain ⟨R, rfl⟩ := pop A h
    have he := hs c e (by simp [push])
    have sub (w : Vertex A) : R w ⊆ push A c e R w := by
      by_cases hw : c = w <;> simp [push, hw]
    have hs' w f (hf : f ∈ R w) := hs w f (sub w hf)
    have hc' w (hw : R w ≠ []) := hc w (by
      by_cases hz : c = w <;> simp [push, hz, hw])
    have hb' (w : Vertex A) : (R w).length + (if x = w then 1 else 0) =
        incoming A R w + (if A.dst e = w then 1 else 0) := by
      have hh := hb w
      rw [incoming_push] at hh
      by_cases hw : c = w <;> simp [push, hw] at hh <;> omega
    obtain ⟨es, hp, ho⟩ := readQueues R (A.dst e) x v ts ht hs' hc' hb'
    refine ⟨e :: es, ?_, fun w => ?_⟩
    · rw [← he]
      exact .cons _ hp
    · by_cases hw : c = w <;> simpa [outgoing, he, hw, push] using ho w
  | nil =>
    have hx : x = c := by
      have hh := hb c
      by_contra hn
      simp [h, hn] at hh
    subst c
    cases ht with
    | nil =>
      refine ⟨[], .nil _, fun w => ?_⟩
      have hw : Q w = [] := by
        by_contra hn
        simpa using hc w hn
      simp [hw, outgoing]
    | @cons v ts e ht =>
      have hc' (w : Vertex A) (hw : Q w ≠ []) : ∃ f ∈ ts, A.src f = w := by
        obtain ⟨f, hf, rfl⟩ := hc w hw
        rcases List.mem_cons.mp hf with rfl | hf
        · contradiction
        · exact ⟨f, hf, rfl⟩
      have hb' (w : Vertex A) : (Q w).length + (if A.dst e = w then 1 else 0) =
          incoming A Q w + (if A.dst e = w then 1 else 0) := by
        have hh := Nat.add_right_cancel (hb w)
        rw [hh]
      obtain ⟨es, hp, ho⟩ := readQueues Q (A.dst e) (A.dst e) v ts ht hs hc' hb'
      refine ⟨e :: es, .cons _ hp, fun w => ?_⟩
      by_cases hw : A.src e = w
      · subst w
        simpa [outgoing, h] using congrArg (e :: ·) (ho (A.src e))
      · simpa [outgoing, hw] using ho w
termination_by size A Q + ts.length
decreasing_by
  all_goals
    simp_all only [size_push, List.length_cons]
    omega

private noncomputable def listWeight (es : List (Edge A)) : Fin k →₀ ℕ :=
  (es.map fun e => Finsupp.single (A.var e) 1).sum

private theorem weight_outgoing (es : List (Edge A)) :
    (∑ w, listWeight A (outgoing A es w)) = listWeight A es := by
  classical
  induction es with
  | nil => simp [outgoing, listWeight]
  | cons e es ih =>
    have h (w : Vertex A) : listWeight A (outgoing A (e :: es) w) =
        (if A.src e = w then Finsupp.single (A.var e) 1 else 0) +
        listWeight A (outgoing A es w) := by
      by_cases hw : A.src e = w <;> simp [listWeight, outgoing, hw]
    simp only [h, Finset.sum_add_distrib, ih]
    simp [listWeight]

private theorem weight_ofFn {U : Finset (Edge A)} {u v : Vertex A} {l : ℕ}
    (T : Walk A U u v l) : listWeight A (List.ofFn T.edges) = T.weight := by
  simp [listWeight, List.map_ofFn, List.sum_ofFn, Walk.weight, Function.comp_def]

private theorem encode {U V : Finset (Edge A)} (hVU : V ⊆ U) {u v : Vertex A}
    {l : ℕ} (T : Walk A U u v l) (hT : T.edgeSupport = U)
    (Q : BalancedQueue A V) (s : Fin k →₀ ℕ) (hs : Q.weight + T.weight = s) :
    ∃ S : Walk A Finset.univ u v (totalDegree s), S.weight = s ∧ ∀ w,
      outgoing A (List.ofFn S.edges) w = Q.queues w ++ outgoing A (List.ofFn T.edges) w := by
  classical
  have hc (w : Vertex A) (hw : Q.queues w ≠ []) :
      ∃ e ∈ List.ofFn T.edges, A.src e = w := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hw
    have hU := hVU (Q.mem_V w e he)
    rw [← hT, Walk.edgeSupport, Finset.mem_image] at hU
    obtain ⟨i, _, hi⟩ := hU
    exact ⟨e, List.mem_ofFn.mpr ⟨i, hi⟩, Q.src_eq w e he⟩
  obtain ⟨es, hp, ho⟩ := readQueues A Q.queues u u v _ (trail_of_walk A T) Q.src_eq hc
    (fun w => by simp [incoming, Q.balanced])
  obtain ⟨S, hS⟩ := walk_of_trail A hp
  have hw : S.weight = s := by
    rw [← weight_ofFn, hS, ← weight_outgoing, ← hs, ← weight_ofFn A T, ← weight_outgoing]
    simp [ho, listWeight, BalancedQueue.weight, Finset.sum_add_distrib]
  have aux : ∃ (m : ℕ) (W : Walk A Finset.univ u v m), W.weight = s ∧ ∀ w,
      outgoing A (List.ofFn W.edges) w = Q.queues w ++ outgoing A (List.ofFn T.edges) w :=
    ⟨_, S, hw, by simpa only [hS] using ho⟩
  obtain ⟨m, W, hw, ho⟩ := aux
  have hm : totalDegree s = m := hw ▸ W.totalDegree_weight
  subst m
  exact ⟨W, hw, ho⟩

end QueueTraversal

/-- Queue order is recovered from the outgoing subsequences of the resulting walk
by cancelling the fixed filler and covering walk at each vertex. -/
theorem last_exit_queue_injection {k : ℕ} (A : UnitAutomaton k)
    {U V : Finset (Fin A.numEdges)} (hVU : V ⊆ U)
    {u v : Fin A.numStates} {d : ℕ}
    (T : Walk A U u v (totalDegree (diagIndex k d)))
    (hTw : T.weight = diagIndex k d)
    (hTsupp : T.edgeSupport = U)
    {b : Fin k →₀ ℕ} {tJ : ℕ}
    (J : BalancedQueue A V) (hJw : J.weight = b + diagIndex k tJ)
    (n : ℕ) (hbn : b ≤ diagIndex k n) :
    balancedQueueCount A V (diagIndex k n - b) ≤
      walkCount A Finset.univ u v (diagIndex k (n + tJ + d)) := by
  classical
  let s := diagIndex k (n + tJ + d)
  let input := {q : BalancedQueue A V // q.weight = diagIndex k n - b}
  let output := {W : Walk A Finset.univ u v (totalDegree s) // W.weight = s}
  have encode (L : input) : ∃ W : output, ∀ w,
      QueueTraversal.outgoing A (List.ofFn W.val.edges) w =
        L.val.queues w ++ (J.queues w ++ QueueTraversal.outgoing A (List.ofFn T.edges) w) := by
    have hw : (L.val.append J).weight + T.weight = s := by
      rw [BalancedQueue.append_weight, L.property, hJw, hTw, ← add_assoc,
        tsub_add_cancel_of_le hbn]
      simp only [s, diagIndex_add]
    obtain ⟨W, hW, ho⟩ := QueueTraversal.encode A hVU T hTsupp (L.val.append J) s hw
    exact ⟨⟨W, hW⟩, by simpa only [BalancedQueue.append_queues, List.append_assoc] using ho⟩
  choose f hf using encode
  apply Fintype.card_le_of_injective f
  intro L R h
  apply Subtype.ext
  apply BalancedQueue.ext
  funext w
  apply List.append_cancel_right
  exact (hf L w).symm.trans (h ▸ hf R w)

/-- Uniform domination of all multiples of an exponentially bounded sequence is
incompatible with an upper bound by a fixed multiple of its bounded shifts. -/
theorem exponential_shift_contradiction
    (a : ℕ → ℕ) (e : ℕ → ℤ)
    (C N₁ : ℕ) (hC : 1 ≤ C)
    (ha_pos : ∀ n, N₁ ≤ n → 1 ≤ a n)
    (ha_exp : ∀ n, N₁ ≤ n → a n ≤ C ^ n)
    (K T₀ N₀ : ℕ)
    (hbound : ∀ m, N₀ ≤ m →
      e m ≤ (K : ℤ) * ((Finset.range (T₀ + 1)).sup (fun t => a (m + t)) : ℕ))
    (hratio : ∀ M : ℕ, ∃ N₂ : ℕ, ∀ m, N₂ ≤ m → (M : ℤ) * (a m : ℤ) ≤ e m) :
    False := by
  let B := 2 * C ^ T₀
  obtain ⟨N₂, hN₂⟩ := hratio ((K + 1) * B)
  let N := max (max N₀ N₁) N₂
  have step (m : ℕ) (hm : N ≤ m) : ∃ t ≤ T₀, B * a m ≤ a (m + t) := by
    have h := (hN₂ m (by dsimp [N] at hm; omega)).trans (hbound m (by dsimp [N] at hm; omega))
    obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (T₀ + 1))
      ⟨0, by simp⟩ (fun t => a (m + t))
    rw [heq] at h
    have h' : (K + 1) * B * a m ≤ K * a (m + t) := by exact_mod_cast h
    refine ⟨t, by simpa only [Finset.mem_range, Nat.lt_succ_iff] using ht, ?_⟩
    by_contra! hlt
    have := Nat.mul_le_mul_left K hlt.le
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h'
    have : 0 < B * a m := Nat.mul_pos (by dsimp [B]; positivity)
      (ha_pos m (by dsimp [N] at hm; omega))
    rw [Nat.mul_assoc] at h'
    omega
  have iter (l : ℕ) : ∃ m, N ≤ m ∧ m ≤ N + l * T₀ ∧ B ^ l ≤ a m := by
    induction l with
    | zero => exact ⟨N, le_rfl, by simp, by simpa using ha_pos N (by dsimp [N]; omega)⟩
    | succ l ih =>
      obtain ⟨m, hm, hm', ha⟩ := ih
      obtain ⟨t, ht, ht'⟩ := step m hm
      refine ⟨m + t, by omega, by rw [Nat.succ_mul]; omega, ?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left B ha).trans ht'
  let l := C ^ N
  obtain ⟨m, hm, hm', ha⟩ := iter l
  have h := ha.trans ((ha_exp m (by dsimp [N] at hm; omega)).trans
    (Nat.pow_le_pow_right hC hm'))
  dsimp only [B] at h
  rw [mul_pow, pow_add, Nat.mul_comm l T₀, pow_mul] at h
  have hc : 0 < (C ^ T₀) ^ l := by positivity
  have hle := Nat.le_of_mul_le_mul_right h hc
  exact (Nat.lt_two_pow_self (n := l)).not_ge hle

end GarrabrantPakCatalan
