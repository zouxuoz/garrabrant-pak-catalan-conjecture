import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Core Definitions for `ℕ`-Rational Power Series and Unit-Edge Automata

This module defines the class `R_k` of `ℕ`-rational multivariate formal power series
in `k` variables and the class `D` of their complete main diagonals, matching
Garrabrant and Pak, *Counting With Irrational Tiles* (arXiv:1407.8222, §3.2),
together with the finite-state unit-edge automaton model, walks, balanced edge-queue
families, and lattice points in Newton polytopes used across the proof.
-/

namespace GarrabrantPakCatalan

/-- Total degree `∑ i, s i` of a multi-index `s : Fin k →₀ ℕ`. -/
def totalDegree {k : ℕ} (s : Fin k →₀ ℕ) : ℕ :=
  s.sum fun _ n => n

@[simp]
lemma totalDegree_zero {k : ℕ} : totalDegree (0 : Fin k →₀ ℕ) = 0 := by
  simp [totalDegree]

@[simp]
lemma totalDegree_single {k : ℕ} (i : Fin k) (n : ℕ) :
    totalDegree (Finsupp.single i n) = n := by
  simp [totalDegree]

lemma totalDegree_add {k : ℕ} (s t : Fin k →₀ ℕ) :
    totalDegree (s + t) = totalDegree s + totalDegree t := by
  classical
  simp [totalDegree, Finsupp.sum_add_index']

lemma totalDegree_smul {k : ℕ} (c : ℕ) (s : Fin k →₀ ℕ) :
    totalDegree (c • s) = c * totalDegree s := by
  classical
  induction c with
  | zero => simp
  | succ c ih =>
    rw [succ_nsmul, totalDegree_add, ih, Nat.succ_mul]

lemma totalDegree_eq_zero_iff {k : ℕ} {s : Fin k →₀ ℕ} :
    totalDegree s = 0 ↔ s = 0 := by
  classical
  constructor
  · intro h
    ext i
    by_contra hi
    have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
    have hle : s i ≤ totalDegree s :=
      Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hmem
    have hsi : 0 < s i := Nat.pos_of_ne_zero hi
    omega
  · rintro rfl
    simp

/-- The all-ones diagonal multi-index `n · (1, …, 1) ∈ (Fin k →₀ ℕ)`. -/
noncomputable def diagIndex (k n : ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => n

@[simp]
lemma diagIndex_apply (k n : ℕ) (i : Fin k) : diagIndex k n i = n := rfl

@[simp]
lemma diagIndex_zero (k : ℕ) : diagIndex k 0 = 0 := by
  ext i
  simp

lemma diagIndex_add (k m n : ℕ) : diagIndex k (m + n) = diagIndex k m + diagIndex k n := by
  ext i
  simp

lemma diagIndex_mul (k m n : ℕ) : diagIndex k (m * n) = m • diagIndex k n := by
  ext i
  simp

lemma totalDegree_diagIndex (k n : ℕ) : totalDegree (diagIndex k n) = k * n := by
  classical
  rw [totalDegree, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp

/-- Formal geometric series `∑_{m ≥ 0} F^m` in `ℕ⟦X₁, …, Xₖ⟧`.
When `MvPowerSeries.constantCoeff F = 0`, `(F^m).coeff s = 0` for all `m > totalDegree s`,
so this finite truncation equals the exact infinite Kleene star `(1 - F)⁻¹`. -/
noncomputable def nrationalStar {k : ℕ} (F : MvPowerSeries (Fin k) ℕ) :
    MvPowerSeries (Fin k) ℕ :=
  fun s => ∑ m ∈ Finset.range (totalDegree s + 1), MvPowerSeries.coeff s (F ^ m)

/-- The class `R_k` of `ℕ`-rational formal power series in `k` variables
(Garrabrant–Pak, arXiv:1407.8222, §3.2): the smallest class of formal power series
in `ℕ⟦X₁, …, Xₖ⟧` containing `0` and each variable `Xᵢ`, closed under addition,
multiplication, and proper Kleene star `F ↦ (1 - F)⁻¹` whenever `constantCoeff F = 0`. -/
inductive IsNRational {k : ℕ} : MvPowerSeries (Fin k) ℕ → Prop
  | zero : IsNRational 0
  | var (i : Fin k) : IsNRational (MvPowerSeries.X i)
  | add {F G : MvPowerSeries (Fin k) ℕ} :
      IsNRational F → IsNRational G → IsNRational (F + G)
  | mul {F G : MvPowerSeries (Fin k) ℕ} :
      IsNRational F → IsNRational G → IsNRational (F * G)
  | star {F : MvPowerSeries (Fin k) ℕ} :
      IsNRational F → MvPowerSeries.constantCoeff F = 0 → IsNRational (nrationalStar F)

/-- Complete main diagonal `Δ(F)(n) = [X₁ⁿ ⋯ Xₖⁿ] F(X₁, …, Xₖ)`. -/
noncomputable def mainDiagonal {k : ℕ} (F : MvPowerSeries (Fin k) ℕ) (n : ℕ) : ℕ :=
  MvPowerSeries.coeff (diagIndex k n) F

/-- The class `D` of Garrabrant–Pak (§3.2): sequences equal to the complete main diagonal
of an `ℕ`-rational formal power series in some finite number of variables. -/
def IsNRationalDiagonal (a : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (F : MvPowerSeries (Fin k) ℕ),
    IsNRational F ∧ ∀ n : ℕ, mainDiagonal F n = a n

/-- Eventual agreement with the complete main diagonal of an `ℕ`-rational formal power series
(allowing finitely many exceptional initial terms). -/
def IsEventuallyNRationalDiagonal (a : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (F : MvPowerSeries (Fin k) ℕ) (N₀ : ℕ),
    IsNRational F ∧ ∀ n : ℕ, N₀ ≤ n → mainDiagonal F n = a n

lemma IsNRationalDiagonal.toEventually {a : ℕ → ℕ} (h : IsNRationalDiagonal a) :
    IsEventuallyNRationalDiagonal a := by
  rcases h with ⟨k, F, hF, heq⟩
  exact ⟨k, F, 0, hF, fun n _ => heq n⟩

/-- A finite directed multigraph whose edges each carry a single variable `Xᵢ` (`i : Fin k`),
equipped with nonnegative integer initial and terminal state multiplicities.
Parallel edges with identical `(src, dst, var)` are distinguishable via `Fin numEdges`. -/
structure UnitAutomaton (k : ℕ) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Number of directed edges. -/
  numEdges : ℕ
  /-- Source vertex of each edge. -/
  src : Fin numEdges → Fin numStates
  /-- Target vertex of each edge. -/
  dst : Fin numEdges → Fin numStates
  /-- Single variable label carried by each edge. -/
  var : Fin numEdges → Fin k
  /-- Nonnegative integer initial multiplicity of each state. -/
  init : Fin numStates → ℕ
  /-- Nonnegative integer terminal multiplicity of each state. -/
  final : Fin numStates → ℕ

/-- A walk of length `L` from `u` to `v` in `A` using only edges from `V`. -/
@[ext]
structure Walk {k : ℕ} (A : UnitAutomaton k) (V : Finset (Fin A.numEdges))
    (u v : Fin A.numStates) (L : ℕ) where
  /-- Sequence of edges traversed by the walk. -/
  edges : Fin L → Fin A.numEdges
  /-- Every edge used belongs to `V`. -/
  mem_V : ∀ i : Fin L, edges i ∈ V
  /-- Empty walks require `u = v`. -/
  empty_eq : L = 0 → u = v
  /-- First edge leaves `u` when `L > 0`. -/
  src_first : ∀ h : 0 < L, A.src (edges ⟨0, h⟩) = u
  /-- Last edge enters `v` when `L > 0`. -/
  dst_last : ∀ h : 0 < L, A.dst (edges ⟨L - 1, Nat.sub_lt h Nat.one_pos⟩) = v
  /-- Consecutive edges match head-to-tail. -/
  chain : ∀ (i : ℕ) (h : i + 1 < L),
    A.dst (edges ⟨i, Nat.lt_of_succ_lt h⟩) = A.src (edges ⟨i + 1, h⟩)

/-- Monomial exponent weight of a walk. -/
noncomputable def Walk.weight {k : ℕ} {A : UnitAutomaton k} {V : Finset (Fin A.numEdges)}
    {u v : Fin A.numStates} {L : ℕ} (w : Walk A V u v L) : Fin k →₀ ℕ :=
  ∑ i : Fin L, Finsupp.single (A.var (w.edges i)) 1

/-- Exact set of edges traversed by a walk. -/
def Walk.edgeSupport {k : ℕ} {A : UnitAutomaton k} {V : Finset (Fin A.numEdges)}
    {u v : Fin A.numStates} {L : ℕ} (w : Walk A V u v L) : Finset (Fin A.numEdges) :=
  Finset.univ.image w.edges

lemma Walk.totalDegree_weight {k : ℕ} {A : UnitAutomaton k} {V : Finset (Fin A.numEdges)}
    {u v : Fin A.numStates} {L : ℕ} (w : Walk A V u v L) :
    totalDegree w.weight = L := by
  classical
  unfold Walk.weight
  have hsum : ∀ (S : Finset (Fin L)),
      totalDegree (∑ i ∈ S, Finsupp.single (A.var (w.edges i)) 1) = S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, totalDegree_add, totalDegree_single, ih,
        Finset.card_insert_of_notMem ha]
      omega
  simpa using hsum Finset.univ

noncomputable instance {k : ℕ} (A : UnitAutomaton k) (V : Finset (Fin A.numEdges))
    (u v : Fin A.numStates) (L : ℕ) : Fintype (Walk A V u v L) := by
  classical
  refine Fintype.ofInjective (fun w : Walk A V u v L => w.edges) ?_
  intro w₁ w₂ h
  exact Walk.ext h

/-- Number of walks in `A` from `u` to `v` using edges in `V` with exact weight `s`. -/
noncomputable def walkCount {k : ℕ} (A : UnitAutomaton k) (V : Finset (Fin A.numEdges))
    (u v : Fin A.numStates) (s : Fin k →₀ ℕ) : ℕ := by
  classical
  exact Fintype.card { w : Walk A V u v (totalDegree s) // w.weight = s }

/-- Number of walks in `A` from `u` to `v` with weight `s` whose exact edge support is `U`. -/
noncomputable def exactWalkCount {k : ℕ} (A : UnitAutomaton k) (U : Finset (Fin A.numEdges))
    (u v : Fin A.numStates) (s : Fin k →₀ ℕ) : ℕ := by
  classical
  exact Fintype.card { w : Walk A U u v (totalDegree s) // w.weight = s ∧ w.edgeSupport = U }

/-- The formal power series enumerated by a unit-edge automaton `A`. -/
noncomputable def UnitAutomaton.series {k : ℕ} (A : UnitAutomaton k) :
    MvPowerSeries (Fin k) ℕ :=
  fun s =>
    ∑ u : Fin A.numStates, ∑ v : Fin A.numStates,
      A.init u * A.final v * walkCount A Finset.univ u v s

/-- Monomial adjacency matrix `M_V` of edge subset `V` over `MvPolynomial (Fin k) ℤ`. -/
noncomputable def adjMatrix {k : ℕ} (A : UnitAutomaton k) (V : Finset (Fin A.numEdges)) :
    Matrix (Fin A.numStates) (Fin A.numStates) (MvPolynomial (Fin k) ℤ) :=
  fun u v =>
    ∑ e ∈ V.filter (fun e => A.src e = u ∧ A.dst e = v), MvPolynomial.X (A.var e)

/-- Lattice point membership in the Newton polytope of `Q`: `b` is a rational convex
combination of support exponents of `Q`, cleared to a positive integer denominator `D`. -/
def InNewtonPolytope {k : ℕ} (Q : MvPolynomial (Fin k) ℤ) (b : Fin k →₀ ℕ) : Prop :=
  ∃ (D : ℕ) (f : Fin D → (Fin k →₀ ℕ)),
    0 < D ∧ (∀ r : Fin D, Q.coeff (f r) ≠ 0) ∧ D • b = ∑ r : Fin D, f r

/-- A balanced family of outgoing edge queues on edge subset `V`:
at each vertex `v`, an ordered list `queues v` of edges in `V` leaving `v`,
such that the total number of incoming occurrences into `v` equals `(queues v).length`. -/
@[ext]
structure BalancedQueue {k : ℕ} (A : UnitAutomaton k) (V : Finset (Fin A.numEdges)) where
  /-- Ordered outgoing edge list at each vertex. -/
  queues : Fin A.numStates → List (Fin A.numEdges)
  /-- Every edge occurrence belongs to `V`. -/
  mem_V : ∀ v, ∀ e ∈ queues v, e ∈ V
  /-- Every edge in `queues v` has source `v`. -/
  src_eq : ∀ v, ∀ e ∈ queues v, A.src e = v
  /-- Indegree equals outdegree at every vertex. -/
  balanced : ∀ v : Fin A.numStates,
    (∑ u : Fin A.numStates, (queues u).countP (fun e => decide (A.dst e = v))) =
      (queues v).length

/-- Total monomial weight of a balanced queue family. -/
noncomputable def BalancedQueue.weight {k : ℕ} {A : UnitAutomaton k}
    {V : Finset (Fin A.numEdges)} (q : BalancedQueue A V) : Fin k →₀ ℕ :=
  ∑ v : Fin A.numStates, ((q.queues v).map fun e => Finsupp.single (A.var e) 1).sum

lemma BalancedQueue.totalDegree_weight {k : ℕ} {A : UnitAutomaton k}
    {V : Finset (Fin A.numEdges)} (q : BalancedQueue A V) :
    totalDegree q.weight = ∑ v : Fin A.numStates, (q.queues v).length := by
  classical
  have hlist : ∀ (l : List (Fin A.numEdges)),
      totalDegree (l.map fun e => Finsupp.single (A.var e) 1).sum = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      simp [totalDegree_add, ih]
      omega
  unfold BalancedQueue.weight
  have hsum : ∀ (S : Finset (Fin A.numStates)),
      totalDegree (∑ v ∈ S, ((q.queues v).map fun e => Finsupp.single (A.var e) 1).sum) =
        ∑ v ∈ S, (q.queues v).length := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, totalDegree_add, hlist, ih, Finset.sum_insert ha]
  exact hsum Finset.univ

noncomputable instance {k : ℕ} (A : UnitAutomaton k) (V : Finset (Fin A.numEdges))
    (s : Fin k →₀ ℕ) : Fintype { q : BalancedQueue A V // q.weight = s } := by
  classical
  let bound := totalDegree s
  let target := Fin A.numStates → { l : List (Fin A.numEdges) // l.length ≤ bound }
  have hfin : Fintype target := by
    haveI : Fintype { l : List (Fin A.numEdges) // l.length ≤ bound } := by
      refine Fintype.ofInjective
        (fun x : { l : List (Fin A.numEdges) // l.length ≤ bound } =>
          (fun i : Fin bound => x.1[i.1]? : Fin bound → Option (Fin A.numEdges))) ?_
      intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
      apply Subtype.ext
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < bound
      · exact congrFun h ⟨i, hi⟩
      · have h1 : l₁.length ≤ i := le_trans hl₁ (Nat.le_of_not_lt hi)
        have h2 : l₂.length ≤ i := le_trans hl₂ (Nat.le_of_not_lt hi)
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    infer_instance
  refine @Fintype.ofInjective _ target hfin
    (fun q => fun v => ⟨q.1.queues v, ?_⟩) ?_
  · have hle : (q.1.queues v).length ≤ ∑ u : Fin A.numStates, (q.1.queues u).length :=
      Finset.single_le_sum (f := fun u => (q.1.queues u).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [← q.1.totalDegree_weight, q.2] at hle
    exact hle
  · intro q₁ q₂ h
    apply Subtype.ext
    apply BalancedQueue.ext
    funext v
    have hv := congrFun h v
    exact congrArg Subtype.val hv

/-- Number of balanced edge-queue families on `V` with exact monomial weight `s`. -/
noncomputable def balancedQueueCount {k : ℕ} (A : UnitAutomaton k)
    (V : Finset (Fin A.numEdges)) (s : Fin k →₀ ℕ) : ℕ :=
  Fintype.card { q : BalancedQueue A V // q.weight = s }

end GarrabrantPakCatalan
