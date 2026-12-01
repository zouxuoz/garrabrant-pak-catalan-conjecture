import GarrabrantPakCatalan.Core.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Proper stars and finite weighted automata
-/

namespace GarrabrantPakCatalan

open MvPowerSeries
open scoped BigOperators

private abbrev PS (k : ℕ) := MvPowerSeries (Fin k) ℕ

variable {k : ℕ}

private theorem pow_vanish {F : PS k} (h : constantCoeff F = 0)
    (s : Fin k →₀ ℕ) {n : ℕ} (hn : totalDegree s < n) : coeff s (F ^ n) = 0 := by
  apply coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by simpa using h)
  change 1 + totalDegree s ≤ n
  omega

private theorem star_trunc {F : PS k} (h : constantCoeff F = 0)
    (s : Fin k →₀ ℕ) {n : ℕ} (hn : totalDegree s < n) :
    coeff s (nrationalStar F) = coeff s (∑ i ∈ Finset.range n, F ^ i) := by
  classical
  rw [map_sum]
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono hn) _ (fun _ _ => rfl)
  intro i hi
  exact pow_vanish h s (by simpa using (Finset.mem_sdiff.mp hi).2)

private theorem degree_right {s : Fin k →₀ ℕ} {p : (Fin k →₀ ℕ) × (Fin k →₀ ℕ)}
    (hp : p ∈ Finset.antidiagonal s) : totalDegree p.2 ≤ totalDegree s := by
  rw [← Finset.mem_antidiagonal.mp hp, totalDegree_add]
  omega

theorem nrationalStar_eq_one_add_mul {F : MvPowerSeries (Fin k) ℕ}
    (hF : constantCoeff F = 0) : nrationalStar F = 1 + F * nrationalStar F := by
  classical
  ext s
  let n := totalDegree s + 1
  have hn : totalDegree s < n := Nat.lt_succ_self _
  rw [star_trunc hF s (hn.trans (Nat.lt_succ_self n)), Finset.sum_range_succ',
    pow_zero, add_comm, map_add, map_add]
  congr 1
  simp only [pow_succ', ← Finset.mul_sum]
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_congr rfl fun p hp =>
    congrArg (_ * ·) (star_trunc hF p.2 ((degree_right hp).trans_lt hn)).symm

private theorem fixed_unique {F B G H : PS k} (hF : constantCoeff F = 0)
    (hg : G = B + F * G) (hh : H = B + F * H) : G = H := by
  classical
  ext s
  induction d : totalDegree s using Nat.strong_induction_on generalizing s with
  | h d ih =>
    conv_lhs => rw [hg]
    conv_rhs => rw [hh]
    simp only [map_add, coeff_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.1 = 0
    · simp [h, coeff_zero_eq_constantCoeff, hF]
    · have hd := congrArg totalDegree (Finset.mem_antidiagonal.mp hp)
      rw [totalDegree_add, d] at hd
      have hpos := mt totalDegree_eq_zero_iff.mp h
      rw [ih _ (by omega) p.2 rfl]

theorem nrationalStar_unique {F G : MvPowerSeries (Fin k) ℕ}
    (hF : constantCoeff F = 0) (hG : G = 1 + F * G) : G = nrationalStar F :=
  fixed_unique hF hG (nrationalStar_eq_one_add_mul hF)

@[simp]
theorem nrationalStar_zero : nrationalStar (0 : MvPowerSeries (Fin k) ℕ) = 1 := by
  simpa using nrationalStar_eq_one_add_mul (F := (0 : PS k)) (by simp)

theorem IsNRational.one : IsNRational (1 : MvPowerSeries (Fin k) ℕ) := by
  simpa using IsNRational.star (k := k) .zero (map_zero _)

private theorem arden {F B G : PS k} (hF : constantCoeff F = 0)
    (hG : G = B + F * G) : G = nrationalStar F * B := by
  apply fixed_unique hF hG
  conv_lhs => rw [nrationalStar_eq_one_add_mul hF]
  ring

/-! A linear expression specifies the terminal multiplicity and outgoing labelled edges
of one state. Multiple occurrences of an edge encode parallel transitions. -/

private inductive Linear {Q : Type} (S : Q → PS k) : PS k → Prop
  | const (n : ℕ) : Linear S n
  | edge (i : Fin k) (q : Q) : Linear S (X i * S q)
  | add {P T : PS k} : Linear S P → Linear S T → Linear S (P + T)

private theorem Linear.rename {Q U : Type} {S : Q → PS k} {T : U → PS k}
    (f : Q → U) (hf : ∀ q, T (f q) = S q) {P : PS k} (h : Linear S P) : Linear T P := by
  induction h with
  | const => exact .const _
  | edge i q => simpa only [hf] using Linear.edge (S := T) i (f q)
  | add _ _ ha hb => exact .add ha hb

private theorem Linear.scale {Q : Type} {S : Q → PS k} {P : PS k}
    (h : Linear S P) (n : ℕ) : Linear S (n * P) := by
  induction n with
  | zero => simpa using Linear.const (S := S) 0
  | succ n ih => simpa [Nat.cast_succ, add_mul] using ih.add h

private theorem Linear.product {Q U : Type} {S : Q → PS k} {T : U → PS k}
    {H : PS k} (f : Q → U) (hf : ∀ q, T (f q) = S q * H)
    {P : PS k} (h : Linear S P) (hc : constantCoeff P = 0 ∨ Linear T H) :
    Linear T (P * H) := by
  induction h with
  | const n =>
    rcases hc with hn | hH
    · have hn' : n = 0 := by simpa using hn
      subst n
      simpa using Linear.const (S := T) 0
    · exact hH.scale n
  | edge i q => simpa only [hf, mul_assoc] using Linear.edge (S := T) i (f q)
  | add h₁ h₂ ih₁ ih₂ =>
    rw [add_mul]
    rcases hc with hz | hH
    · rw [map_add, Nat.add_eq_zero_iff] at hz
      exact .add (ih₁ (.inl hz.1)) (ih₂ (.inl hz.2))
    · exact .add (ih₁ (.inr hH)) (ih₂ (.inr hH))

private def Presented (P : PS k) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (S : Q → PS k), (∀ q, Linear S (S q)) ∧ Linear S P

private theorem presented_of_rational {P : PS k} (h : IsNRational P) : Presented P := by
  induction h with
  | zero =>
    refine ⟨Empty, inferInstance, fun q => q.elim, nofun, ?_⟩
    exact_mod_cast Linear.const (S := fun q : Empty => q.elim (C := PS k)) 0
  | var i =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => ?_, ?_⟩
    · simpa using Linear.const (S := fun _ : Unit => (1 : PS k)) 1
    · simpa using Linear.edge (S := fun _ : Unit => (1 : PS k)) i ()
  | @add F G _ _ ih jh =>
    obtain ⟨Q, _, S, hs, hF⟩ := ih
    obtain ⟨U, _, T, ht, hG⟩ := jh
    let V := Sum.elim S T
    have l := fun {P} (hp : Linear S P) => hp.rename Sum.inl (T := V) (fun _ => rfl)
    have r := fun {P} (hp : Linear T P) => hp.rename Sum.inr (T := V) (fun _ => rfl)
    exact ⟨Q ⊕ U, inferInstance, V, Sum.rec (fun q => l (hs q)) (fun u => r (ht u)),
      (l hF).add (r hG)⟩
  | @mul F G _ _ ih jh =>
    obtain ⟨Q, _, S, hs, hF⟩ := ih
    obtain ⟨U, _, T, ht, hG⟩ := jh
    let V := Sum.elim (fun q => S q * G) T
    have r := fun {P} (hp : Linear T P) => hp.rename Sum.inr (T := V) (fun _ => rfl)
    have l := fun {P} (hp : Linear S P) =>
      hp.product Sum.inl (T := V) (fun _ => rfl) (.inr (r hG))
    exact ⟨Q ⊕ U, inferInstance, V, Sum.rec (fun q => l (hs q)) (fun u => r (ht u)), l hF⟩
  | @star F _ hz ih =>
    obtain ⟨Q, _, S, hs, hF⟩ := ih
    let T := fun q => S q * nrationalStar F
    have hplus := hF.product id (T := T) (fun _ => rfl) (.inl hz)
    have hstar : Linear T (nrationalStar F) := by
      rw [nrationalStar_eq_one_add_mul hz]
      exact (by simpa using Linear.const (S := T) 1 : Linear T 1).add hplus
    exact ⟨Q, inferInstance, T,
      fun q => (hs q).product id (fun _ => rfl) (.inr hstar), hstar⟩

private abbrev Vertex (A : UnitAutomaton k) := Fin A.numStates
private abbrev Out (A : UnitAutomaton k) (u : Vertex A) := {e // A.src e = u}
private abbrev Path (A : UnitAutomaton k) := Walk A Finset.univ

private def tailWalk {A : UnitAutomaton k} {u v : Vertex A} {n : ℕ}
    (w : Path A u v (n + 1)) : Path A (A.dst (w.edges 0)) v n where
  edges i := w.edges i.succ
  mem_V _ := Finset.mem_univ _
  empty_eq h := by subst n; exact w.dst_last (by omega)
  src_first h := (w.chain 0 (by omega)).symm
  dst_last h := by
    convert w.dst_last (Nat.zero_lt_succ n) using 3
    apply Fin.ext
    simp
    omega
  chain i hi := w.chain (i + 1) (by omega)

private def consWalk {A : UnitAutomaton k} {u v : Vertex A} {n : ℕ}
    (e : Out A u) (w : Path A (A.dst e) v n) : Path A u v (n + 1) where
  edges := Fin.cases (motive := fun _ => Fin A.numEdges) e.val w.edges
  mem_V _ := Finset.mem_univ _
  empty_eq := by omega
  src_first _ := e.property
  dst_last _ := by
    cases n with
    | zero => exact w.empty_eq rfl
    | succ n => exact w.dst_last (Nat.zero_lt_succ n)
  chain i hi := by
    cases i with
    | zero => exact (w.src_first (by omega)).symm
    | succ i => exact w.chain i (by omega)

private def splitWalk (A : UnitAutomaton k) (u v : Vertex A) (n : ℕ) :
    Path A u v (n + 1) ≃ Σ e : Out A u, Path A (A.dst e) v n where
  toFun w := ⟨⟨w.edges 0, w.src_first (by omega)⟩, tailWalk w⟩
  invFun p := consWalk p.1 p.2
  left_inv w := by
    apply Walk.ext
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv := by
    rintro ⟨e, w⟩
    rfl

private theorem cons_weight {A : UnitAutomaton k} {u v : Vertex A} {n : ℕ}
    (e : Out A u) (w : Path A (A.dst e) v n) :
    (consWalk e w).weight = Finsupp.single (A.var e) 1 + w.weight := by
  unfold Walk.weight
  rw [Fin.sum_univ_succ]
  rfl

private noncomputable def layer (A : UnitAutomaton k) (u v : Vertex A) (n : ℕ) : PS k :=
  ∑ w : Path A u v n, monomial w.weight 1

private theorem layer_succ (A : UnitAutomaton k) (u v : Vertex A) (n : ℕ) :
    layer A u v (n + 1) = ∑ e : Out A u, X (A.var e) * layer A (A.dst e) v n := by
  classical
  unfold layer
  rw [← (splitWalk A u v n).symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change monomial (consWalk e w).weight 1 = monomial _ 1 * monomial w.weight 1
  rw [cons_weight, monomial_mul_monomial, one_mul]

private theorem coeff_layer (A : UnitAutomaton k) (u v : Vertex A) (s : Fin k →₀ ℕ) :
    coeff s (layer A u v (totalDegree s)) = walkCount A Finset.univ u v s := by
  classical
  simp [layer, walkCount, coeff_monomial, Fintype.card_subtype, eq_comm]

private noncomputable def walksPS (A : UnitAutomaton k) (u v : Vertex A) : PS k :=
  walkCount A Finset.univ u v

private theorem layer_zero (A : UnitAutomaton k) (u v : Vertex A) :
    layer A u v 0 = if u = v then 1 else 0 := by
  classical
  split_ifs with h
  · subst v
    let w : Path A u u 0 := ⟨Fin.elim0, nofun, fun _ => rfl, by omega, by omega, by omega⟩
    let : Unique (Path A u u 0) := ⟨⟨w⟩, fun p => Walk.ext (funext fun i => i.elim0)⟩
    simp [layer, Walk.weight, monomial_zero_one]
  · have : IsEmpty (Path A u v 0) := ⟨fun w => h (w.empty_eq rfl)⟩
    simp [layer]

private theorem degree_sub_var {s : Fin k →₀ ℕ} {i : Fin k}
    (h : Finsupp.single i 1 ≤ s) :
    totalDegree (s - Finsupp.single i 1) + 1 = totalDegree s := by
  simpa only [totalDegree_add, totalDegree_single] using
    congrArg totalDegree (tsub_add_cancel_of_le h)

private theorem walksPS_eq (A : UnitAutomaton k) (u v : Vertex A) :
    walksPS A u v = (if u = v then 1 else 0) +
      ∑ e : Out A u, X (A.var e) * walksPS A (A.dst e) v := by
  classical
  ext s
  change walkCount A Finset.univ u v s = _
  rw [← coeff_layer]
  cases hd : totalDegree s with
  | zero =>
    obtain rfl := totalDegree_eq_zero_iff.mp hd
    simp [layer_zero, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [layer_succ, map_add, map_sum, map_sum]
    have hs : s ≠ 0 := fun h => by simp [h] at hd
    have hc : coeff s (if u = v then (1 : PS k) else 0) = 0 := by
      split <;> simp [coeff_one, hs]
    rw [hc, zero_add]
    apply Finset.sum_congr rfl
    intro e _
    simp only [X_def, coeff_monomial_mul, one_mul]
    split_ifs with h
    · have hdeg := degree_sub_var h
      rw [hd] at hdeg
      rw [← Nat.add_right_cancel hdeg]
      exact coeff_layer ..
    · rfl

private noncomputable def value (A : UnitAutomaton k) (u : Vertex A) : PS k :=
  ∑ v, walksPS A u v * (A.final v : PS k)

private theorem value_eq (A : UnitAutomaton k) (u : Vertex A) :
    value A u = (A.final u : PS k) + ∑ e : Out A u, X (A.var e) * value A (A.dst e) := by
  classical
  unfold value
  conv_lhs => enter [2, v, 1]; rw [walksPS_eq]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (γ := Out A u)]
  simp [ite_mul]

private theorem series_eq (A : UnitAutomaton k) :
    A.series = ∑ u, (A.init u : PS k) * value A u := by
  classical
  ext s
  change A.series s = _
  unfold UnitAutomaton.series value
  simp only [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm (walksPS A u v), ← mul_assoc, ← Nat.cast_mul, ← nsmul_eq_mul, map_nsmul]
  rfl

private theorem rational_sum {ι : Type*} [Fintype ι] {P : ι → PS k}
    (h : ∀ i, IsNRational (P i)) : IsNRational (∑ i, P i) := by
  classical
  suffices ∀ s : Finset ι, IsNRational (∑ i ∈ s, P i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (IsNRational.zero (k := k))
  | insert i s hi ih => simpa [hi] using (h i).add ih

private theorem rational_nat (n : ℕ) : IsNRational (n : PS k) := by
  induction n with
  | zero => simpa using (IsNRational.zero (k := k))
  | succ n ih => simpa only [Nat.cast_succ] using ih.add IsNRational.one

/-- Eliminate the first unknown of a proper linear system using the scalar star identity. -/
private theorem eliminate (n : ℕ) (S B : Fin n → PS k) (M : Fin n → Fin n → PS k)
    (hb : ∀ u, IsNRational (B u)) (hm : ∀ u v, IsNRational (M u v))
    (hz : ∀ u v, constantCoeff (M u v) = 0)
    (hs : ∀ u, S u = B u + ∑ v, M u v * S v) : ∀ u, IsNRational (S u) := by
  classical
  induction n with
  | zero => exact fun u => u.elim0
  | succ n ih =>
    let T := nrationalStar (M 0 0)
    have ht : IsNRational T := (hm 0 0).star (hz 0 0)
    have h0 : S 0 = T * (B 0 + ∑ j : Fin n, M 0 j.succ * S j.succ) := by
      apply arden (hz 0 0)
      conv_lhs => rw [hs 0, Fin.sum_univ_succ]
      ring
    let D := fun i : Fin n => B i.succ + M i.succ 0 * T * B 0
    let N := fun i j : Fin n => M i.succ j.succ + M i.succ 0 * T * M 0 j.succ
    have htail : ∀ i : Fin n, IsNRational (S i.succ) := by
      apply ih (fun i => S i.succ) D N
      · exact fun i => (hb _).add (((hm _ _).mul ht).mul (hb _))
      · exact fun i j => (hm _ _).add (((hm _ _).mul ht).mul (hm _ _))
      · intro i j
        simp [N, hz]
      · intro i
        conv_lhs => rw [hs i.succ, Fin.sum_univ_succ, h0]
        simp only [D, N, add_mul, Finset.sum_add_distrib, ← mul_assoc, mul_add, Finset.mul_sum]
        simp only [mul_assoc]
        ring
    refine Fin.cases ?_ htail
    rw [h0]
    exact ht.mul ((hb 0).add (rational_sum fun j => (hm _ _).mul (htail j)))

theorem isNRational_of_unitAutomaton (A : UnitAutomaton k) : IsNRational A.series := by
  classical
  let M := fun u v : Vertex A =>
    ∑ e : Out A u, if A.dst e = v then (X (A.var e) : PS k) else 0
  have hv : ∀ u, IsNRational (value A u) := by
    apply eliminate A.numStates (value A) (fun u => (A.final u : PS k)) M
    · exact fun u => rational_nat _
    · intro u v
      apply rational_sum
      intro e
      split <;> first | exact IsNRational.var _ | exact IsNRational.zero
    · intro u v
      simp [M, apply_ite]
    · intro u
      rw [value_eq]
      congr 1
      simp only [M, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
  rw [series_eq]
  exact rational_sum fun u => (rational_nat _).mul (hv u)

private theorem value_unique (A : UnitAutomaton k) (S : Vertex A → PS k)
    (hs : ∀ u, S u = (A.final u : PS k) + ∑ e : Out A u, X (A.var e) * S (A.dst e)) :
    ∀ u, value A u = S u := by
  classical
  intro u
  ext s
  induction d : totalDegree s using Nat.strong_induction_on generalizing s u with
  | h d ih =>
    conv_lhs => rw [value_eq]
    conv_rhs => rw [hs]
    simp only [map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [X_def, coeff_monomial_mul, coeff_monomial_mul]
    split_ifs with h
    · rw [ih _ (by have := degree_sub_var h; omega) _ _ rfl]
    · rfl

private noncomputable def term {Q : Type} (S : Q → PS k) (p : Fin k × Q) := X p.1 * S p.2

private theorem Linear.row {Q : Type} {S : Q → PS k} {P : PS k} (h : Linear S P) :
    ∃ (n : ℕ) (l : List (Fin k × Q)), P = (n : PS k) + (l.map (term S)).sum := by
  induction h with
  | const n => exact ⟨n, [], by simp⟩
  | edge i q => exact ⟨0, [(i, q)], by simp [term]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a, l, rfl⟩ := ih₁
    obtain ⟨b, r, rfl⟩ := ih₂
    exact ⟨a + b, l ++ r, by simp; ring⟩

private theorem with_root {F : PS k} (h : Presented F) :
    ∃ (Q : Type) (_ : Fintype Q) (r : Q) (S : Q → PS k), S r = F ∧
      ∀ q, Linear S (S q) := by
  obtain ⟨Q, _, S, hs, hF⟩ := h
  let T : Option Q → PS k := fun q => q.elim F S
  have lift := fun {P} (hp : Linear S P) => hp.rename some (T := T) (fun _ => rfl)
  exact ⟨Option Q, inferInstance, none, T, rfl, fun q => by
    cases q with
    | none => exact lift hF
    | some q => exact lift (hs q)⟩

private noncomputable def rowAutomaton {Q : Type} [Fintype Q]
    (r : Q) (c : Q → ℕ) (l : Q → List (Fin k × Q)) : UnitAutomaton k :=
  let v := Fintype.equivFin Q
  let e := Fintype.equivFin (Σ q, Fin (l q).length)
  { numStates := Fintype.card Q
    numEdges := Fintype.card (Σ q, Fin (l q).length)
    src := fun z => v (e.symm z).1
    dst := fun z => v ((l (e.symm z).1)[(e.symm z).2]).2
    var := fun z => ((l (e.symm z).1)[(e.symm z).2]).1
    init := fun u => if u = v r then 1 else 0
    final := fun u => c (v.symm u) }

private noncomputable def rowOut {Q : Type} [Fintype Q]
    (r : Q) (c : Q → ℕ) (l : Q → List (Fin k × Q)) (q : Q) :
    Fin (l q).length ≃ Out (rowAutomaton r c l) ((Fintype.equivFin Q) q) := by
  classical
  let e := Fintype.equivFin (Σ q, Fin (l q).length)
  let f : Fin (l q).length → Out (rowAutomaton r c l) ((Fintype.equivFin Q) q) :=
    fun j => ⟨e ⟨q, j⟩, by change (Fintype.equivFin Q) ((e.symm (e _)).1) = _; simp⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have h' := e.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj h').2
  · rintro ⟨z, hz⟩
    obtain ⟨⟨p, j⟩, rfl⟩ := e.surjective z
    change (Fintype.equivFin Q) ((e.symm (e ⟨p, j⟩)).1) = _ at hz
    simp at hz
    subst p
    exact ⟨j, rfl⟩

private theorem sum_row {Q : Type} (S : Q → PS k) (l : List (Fin k × Q)) :
    (l.map (term S)).sum = ∑ j : Fin l.length, term S l[j] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (term S x + ·) ih

theorem exists_unitAutomaton_of_isNRational {F : MvPowerSeries (Fin k) ℕ}
    (hF : IsNRational F) : ∃ A : UnitAutomaton k, A.series = F := by
  classical
  obtain ⟨Q, _, r, S, hr, hs⟩ := with_root (presented_of_rational hF)
  choose c l hl using fun q => (hs q).row
  let A := rowAutomaton r c l
  let v := Fintype.equivFin Q
  have hv : ∀ u, value A u = S (v.symm u) := by
    apply value_unique
    intro u
    obtain ⟨q, rfl⟩ := v.surjective u
    rw [v.symm_apply_apply, hl q]
    change _ = (c (v.symm (v q)) : PS k) + _
    rw [v.symm_apply_apply]
    congr 1
    rw [sum_row]
    let inst := @Subtype.fintype (Fin A.numEdges) (fun e => A.src e = v q)
      (fun e => instDecidableEqFin _ (A.src e) (v q)) inferInstance
    apply @Fintype.sum_equiv _ _ _ _ inst _ (rowOut r c l q)
    intro j
    let e := Fintype.equivFin (Σ q, Fin (l q).length)
    let info := fun p : Σ q, Fin (l q).length => (l p.1)[p.2]
    let p : Σ q, Fin (l q).length := ⟨q, j⟩
    change term S (info p) = X (info (e.symm (e p))).1 * S (v.symm (v (info (e.symm (e p))).2))
    rw [v.symm_apply_apply, e.symm_apply_apply]
    rfl
  refine ⟨A, ?_⟩
  rw [series_eq]
  simp only [hv]
  change (∑ u, ((if u = v r then 1 else 0 : ℕ) : PS k) * S (v.symm u)) = F
  simpa [apply_ite, ite_mul] using hr

theorem isNRational_iff_exists_unitAutomaton (F : MvPowerSeries (Fin k) ℕ) :
    IsNRational F ↔ ∃ A : UnitAutomaton k, A.series = F :=
  ⟨exists_unitAutomaton_of_isNRational, fun ⟨A, h⟩ => h ▸ isNRational_of_unitAutomaton A⟩

end GarrabrantPakCatalan
