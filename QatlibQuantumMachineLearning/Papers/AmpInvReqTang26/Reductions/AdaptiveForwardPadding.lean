/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.AccessModel.ActualAccess
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveQueryPurification
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedQueryVisits

@[expose] public section

/-!
# Fixed forward words for promised adaptive query budgets

[TangWright2025], the proof of Theorem 1.4 in
[the second arXiv version](https://arxiv.org/abs/2507.23787v2), uses a
fixed number of forward queries on the amplitude promise. For a finite
observed query tree, truncate the tree at the allotted number of
queries and coherently record its measurement histories. A known
conditional exchange routes each query on a halted history to a spare
register of the same dimension. Discarding the spare and history
registers gives the original reduced output on inputs whose query
visits beyond the allotted number have zero amplitude.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- On an inactive history, exchange the data and spare coordinate while
leaving the original workspace and the history untouched. -/
def spareRouting {I W H : Type*} (active : H → Bool) : Equiv.Perm (I × (W × H × I)) := by
  let swap : I × (W × H × I) → I × (W × H × I) :=
    fun x => if active x.2.2.1 then x else (x.2.2.2, x.2.1, x.2.2.1, x.1)
  have hswap : Function.Involutive swap := by
    rintro ⟨i, w, h, s⟩
    cases ha : active h <;> simp [swap, ha]
  exact ⟨swap, swap, hswap, hswap⟩

section Slot

variable {I W H : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H]

/-- The routing matrix is a fixed gate once the activity predicate is chosen. -/
def spareRoutingGate (active : H → Bool) :
    Matrix (I × (W × H × I)) (I × (W × H × I)) ℂ :=
  Equiv.Perm.permMatrix ℂ (spareRouting active)

/-- The history-controlled exchange of coordinates is unitary. -/
theorem spare_routing_gate_unitary (active : H → Bool) :
    spareRoutingGate (I := I) (W := W) active ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [spareRoutingGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul]
  simp

/-- Begin and end the slot with the same known exchange and make one
unconditional forward oracle call in between. -/
def routedQuerySlot (active : H → Bool) : Circuit (I × (W × H × I)) :=
  [.gate (spareRoutingGate active), .query, .gate (spareRoutingGate active)]

/-- Each routed slot has one paid forward application and two free
unitary gates in the query model. -/
theorem routed_query_slot_cost (active : H → Bool) :
    IsUnitaryCircuit (routedQuerySlot (I := I) (W := W) active) ∧
      QueryCount (routedQuerySlot (I := I) (W := W) active) = 1 ∧
      GateCount (routedQuerySlot (I := I) (W := W) active) = 2 := by
  simp [routedQuerySlot, spare_routing_gate_unitary]

omit [DecidableEq I] [Fintype W] [Fintype H] in
/-- Apply a tensor-identity query by applying its matrix to the data
coordinate at each fixed value of the workspace. -/
theorem preparation_query_slice {S : Type*} [Fintype S] [DecidableEq S]
    (X : Matrix I I ℂ) (v : QState (I × S)) (i : I) (s : S) :
    ApplyGate (preparationQuery X) v (i, s) = (X *ᵥ fun j => v (j, s)) i := by
  simp [ApplyGate, preparationQuery, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Fintype.sum_prod_type]

/-- Give the permutation-matrix action on each data and spare coordinate
while keeping the history and other workspace coordinates fixed. -/
theorem spare_routing_gate_apply (active : H → Bool)
    (v : QState (I × (W × H × I))) (i : I) (w : W) (h : H) (s : I) :
    ApplyGate (spareRoutingGate active) v (i, w, h, s) =
      if active h then v (i, w, h, s) else v (s, w, h, i) := by
  rw [ApplyGate, spareRoutingGate, Matrix.permMatrix_mulVec]
  cases ha : active h <;> simp [spareRouting, ha]

/-- With one ordinary oracle application, an active history receives
the query on its data register and a halted history on its spare register. -/
theorem run_routed_query_slot (active : H → Bool) (X : Matrix I I ℂ)
    (v : QState (I × (W × H × I))) (i : I) (w : W) (h : H) (s : I) :
    Run (preparationQuery X) (routedQuerySlot active) v (i, w, h, s) =
      if active h then (X *ᵥ fun j => v (j, w, h, s)) i
      else (X *ᵥ fun j => v (i, w, h, j)) s := by
  simp only [routedQuerySlot, run_gate, run_query, run_nil, spare_routing_gate_apply]
  cases ha : active h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, preparation_query_slice,
      spare_routing_gate_apply]
  · simp only [ha, ↓reduceIte, preparation_query_slice, spare_routing_gate_apply]

end Slot

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath.BornBridge


/-- The extra applications routed to the spare register of each frontier
history are exactly the slots after the branch halted. -/
def frontierSpareCalls {J : Type} :
    (P : ObservedCircuit J) → (n : ℕ) → adaptiveFrontierType P n → ℕ
  | .halt _, n, _ => n
  | .step (.gate _) P, n, h => frontierSpareCalls P n h
  | .step .query _, 0, _ => 0
  | .step .query P, n + 1, h => frontierSpareCalls P n h
  | .measure _ _ next, n, h => frontierSpareCalls (next h.1) n h.2
  | .project _ P _, n, .inl h => frontierSpareCalls P n h
  | .project _ _ Q, n, .inr h => frontierSpareCalls Q n h

section Frontier

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- At a frontier, the spare carries a power of the forward oracle
determined by the number of slots after that classical history halted. -/
def paddedFrontierState (X : Matrix I I ℂ) :
    (P : ObservedCircuit (I × W)) → (n : ℕ) → QState (I × W) → QState I →
      QState ((I × W) × adaptiveFrontierType P n × I)
  | .halt _, n, ψ, spare => fun x => (X ^ n *ᵥ spare) x.2.2 * ψ x.1
  | .step (.gate U) P, n, ψ, spare => paddedFrontierState X P n (ApplyGate U ψ) spare
  | .step .query _, 0, ψ, spare => fun x => spare x.2.2 * ψ x.1
  | .step .query P, n + 1, ψ, spare =>
      paddedFrontierState X P n (ApplyGate (preparationQuery (A := W) X) ψ) spare
  | .measure _ label next, n, ψ, spare => fun x =>
      paddedFrontierState X (next x.2.1.1) n
        (Collapse ψ (Finset.univ.filter fun i => label i = x.2.1.1)) spare
        (x.1, x.2.1.2, x.2.2)
  | .project A P Q, n, ψ, spare => fun x =>
      match x.2.1 with
      | .inl h => paddedFrontierState X P n (ProjectiveBranch A false ψ) spare (x.1, h, x.2.2)
      | .inr h => paddedFrontierState X Q n (ProjectiveBranch A true ψ) spare (x.1, h, x.2.2)

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
/-- Unused spare-call counters start at zero on every history. -/
theorem frontier_spare_calls_zero (P : ObservedCircuit (I × W))
    (h : adaptiveFrontierType P 0) : frontierSpareCalls P 0 h = 0 := by
  induction P with
  | halt b => rfl
  | step s P ih =>
    cases s with
    | gate U => exact ih h
    | query => rfl
  | measure k label next ih => exact ih h.1 h.2
  | project A P Q ihP ihQ =>
    cases h with
    | inl h => exact ihP h
    | inr h => exact ihQ h


/-- The padded state factors separately in every orthogonal history label
into the source branch and its spare state. -/
theorem padded_frontier_state_factor (X : Matrix I I ℂ)
    (P : ObservedCircuit (I × W)) (n : ℕ) (ψ : QState (I × W)) (spare : QState I)
    (i : I × W) (h : adaptiveFrontierType P n) (s : I) :
    paddedFrontierState X P n ψ spare (i, h, s) =
      (X ^ (frontierSpareCalls P n h) *ᵥ spare) s *
        adaptiveFrontierRun (preparationQuery (A := W) X) P n ψ (i, h) := by
  induction P generalizing n ψ with
  | halt b => rfl
  | step op P ih =>
    cases op with
    | gate U => exact ih n (ApplyGate U ψ) h
    | query =>
      cases n with
      | zero => simp [paddedFrontierState, frontierSpareCalls, adaptiveFrontierRun]
      | succ n => exact ih n (ApplyGate (preparationQuery (A := W) X) ψ) h
  | measure k label next ih =>
    exact ih h.1 n (Collapse ψ (Finset.univ.filter fun i => label i = h.1)) h.2
  | project A P Q ihP ihQ =>
    cases h with
    | inl h => exact ihP n (ProjectiveBranch A false ψ) h
    | inr h => exact ihQ n (ProjectiveBranch A true ψ) h

/-- Before the first query, the spare is independent of the frontier and
the amplitudes in the data and history registers are independent of the oracle. -/
theorem padded_frontier_state_zero (X : Matrix I I ℂ)
    (P : ObservedCircuit (I × W)) (ψ : QState (I × W)) (spare : QState I)
    (i : I × W) (h : adaptiveFrontierType P 0) (s : I) :
    paddedFrontierState X P 0 ψ spare (i, h, s) =
      spare s * adaptiveFrontierRun 1 P 0 ψ (i, h) := by
  rw [padded_frontier_state_factor, frontier_spare_calls_zero, pow_zero, Matrix.one_mulVec]
  rw [adaptiveFrontierRun_zero_eq _ 1]

/-- Each slot routes the oracle to the data coordinate on active histories
and to the spare on the halted histories. -/
def paddedFrontierQuery (X : Matrix I I ℂ) (P : ObservedCircuit (I × W)) (n : ℕ)
    (v : QState ((I × W) × adaptiveFrontierType P n × I)) :
      QState ((I × W) × adaptiveFrontierType P n × I) :=
  fun x => if adaptiveFrontierActive P n x.2.1 then
    ((preparationQuery (A := W) X) *ᵥ fun y => v (y, x.2.1, x.2.2)) x.1
  else (X *ᵥ fun t => v (x.1, x.2.1, t)) x.2.2

set_option backward.isDefEq.respectTransparency false in
/-- Querying the active or spare register and then advancing the recorded
frontier produces the exact next padded state. -/
theorem padded_frontier_advance (X : Matrix I I ℂ) (P : ObservedCircuit (I × W))
    (n : ℕ) (ψ : QState (I × W)) (spare : QState I)
    (i : I × W) (h : adaptiveFrontierType P (n + 1)) (s : I) :
    adaptiveFrontierAdvance P n
      (fun x => paddedFrontierQuery X P n (paddedFrontierState X P n ψ spare) (x.1, x.2, s))
      (i, h) = paddedFrontierState X P (n + 1) ψ spare (i, h, s) := by
  induction P generalizing n ψ with
  | halt b =>
    simp only [adaptiveFrontierAdvance, paddedFrontierQuery, adaptiveFrontierActive,
      Bool.false_eq_true, ↓reduceIte, paddedFrontierState]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
  | step op P ih =>
    cases op with
    | gate U => exact ih n (ApplyGate U ψ) h
    | query =>
      cases n with
      | zero =>
        let O : Matrix (I × W) (I × W) ℂ := preparationQuery (A := W) X
        change adaptiveFrontierRun 1 P 0
          (fun j => (O *ᵥ fun k => spare s * ψ k) j) (i, h) =
            paddedFrontierState X P 0 (O *ᵥ ψ) spare (i, h, s)
        have hsmul : (fun j => (O *ᵥ fun k => spare s * ψ k) j) =
            spare s • (O *ᵥ ψ) := Matrix.mulVec_smul O (spare s) ψ
        rw [hsmul, adaptiveFrontierRun_smul, padded_frontier_state_zero]
        rfl
      | succ n => exact ih n (ApplyGate (preparationQuery (A := W) X) ψ) h
  | measure k label next ih =>
    simpa only [adaptiveFrontierAdvance, paddedFrontierQuery, adaptiveFrontierActive,
      paddedFrontierState] using
      (ih h.1 n (Collapse ψ (Finset.univ.filter fun i => label i = h.1)) h.2)
  | project A P Q ihP ihQ =>
    cases h with
    | inl h =>
      simpa only [adaptiveFrontierAdvance, paddedFrontierQuery, adaptiveFrontierActive,
        paddedFrontierState] using (ihP n (ProjectiveBranch A false ψ) h)
    | inr h =>
      simpa only [adaptiveFrontierAdvance, paddedFrontierQuery, adaptiveFrontierActive,
        paddedFrontierState] using (ihQ n (ProjectiveBranch A true ψ) h)

end Frontier

section Word

variable {I W H : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H]

/-- Group the data, workspace and history as the coordinates of a known gate
and keep the spare as its untouched tensor factor. -/
def spareLayout (I W H : Type) : (((I × W) × H) × I) ≃ I × (W × H × I) where
  toFun x := (x.1.1.1, x.1.1.2, x.1.2, x.2)
  invFun x := (((x.1, x.2.1), x.2.2.1), x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extend a known data-history unitary by the identity on the spare. -/
def spareLift (U : Matrix ((I × W) × H) ((I × W) × H) ℂ) :
    Matrix (I × (W × H × I)) (I × (W × H × I)) ℂ :=
  relabelGate (spareLayout I W H) (preparationQuery (A := I) U)

/-- Lifting a unitary to the spare register keeps it unitary. -/
theorem spare_lift_unitary {U : Matrix ((I × W) × H) ((I × W) × H) ℂ}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    spareLift U ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.submatrix_equiv_mem_unitary.mpr
  exact tensorGate_unitary hU (Submonoid.one_mem _)

omit [DecidableEq W] [DecidableEq H] in
/-- An extended gate acts on the data and history amplitudes at each value
of the spare independently. -/
theorem spare_lift_apply (U : Matrix ((I × W) × H) ((I × W) × H) ℂ)
    (v : QState (I × (W × H × I))) (i : I) (w : W) (h : H) (s : I) :
    ApplyGate (spareLift U) v (i, w, h, s) =
      ApplyGate U (fun x => v (x.1.1, x.1.2, x.2, s)) ((i, w), h) := by
  let e := spareLayout I W H
  let z := relabelState e.symm v
  have hz : relabelState e z = v := by
    simpa only [z, Equiv.symm_symm] using (relabelState_relabelState e.symm v)
  have ht := congrFun (applyGate_relabelGate e (preparationQuery (A := I) U) z) (i, w, h, s)
  rw [hz] at ht
  change ApplyGate (spareLift U) v (i, w, h, s) =
    ApplyGate (preparationQuery (A := I) U) z (((i, w), h), s) at ht
  rw [preparation_query_slice] at ht
  exact ht

/-- Embed each frontier history into its designated physical coordinate
with the same spare amplitudes. -/
def packSpareFrontier {K : Type} [Fintype K] [DecidableEq K] (e : K ↪ H)
    (v : QState ((I × W) × K × I)) : QState (I × (W × H × I)) :=
  fun z => (adaptiveHistoryCoordinateMatrix e *ᵥ fun x => v (x.1, x.2, z.2.2.2))
    ((z.1, z.2.1), z.2.2.1)

/-- Routing realizes the padded frontier query on every embedded history
and leaves unused coordinates zero. -/
theorem run_routed_packed_frontier (P : ObservedCircuit (I × W)) (n : ℕ)
    (e : adaptiveFrontierType P n ↪ H) (X : Matrix I I ℂ)
    (v : QState ((I × W) × adaptiveFrontierType P n × I)) :
    Run (preparationQuery X)
      (routedQuerySlot (adaptiveEmbeddedActive e (adaptiveFrontierActive P n)))
      (packSpareFrontier e v) =
        packSpareFrontier e (paddedFrontierQuery X P n v) := by
  funext z
  obtain ⟨i, w, h, s⟩ := z
  classical
  by_cases hh : ∃ k, e k = h
  · obtain ⟨k, rfl⟩ := hh
    rw [run_routed_query_slot, adaptiveEmbeddedActive_image]
    simp only [packSpareFrontier, adaptiveHistoryCoordinateMatrix_apply_image,
      paddedFrontierQuery]
    by_cases ha : adaptiveFrontierActive P n k = true
    · simp only [ite_eq_left ha]
      exact (preparation_query_slice X (fun y => v (y, k, s)) i w).symm
    · simp only [ite_eq_right ha]
  · have hzero (a : I) (t : I) :
        packSpareFrontier e v (a, w, h, t) = 0 :=
      adaptiveHistoryCoordinateMatrix_apply_outside e _ (a, w) h (fun k hk => hh ⟨k, hk⟩)
    rw [run_routed_query_slot, show packSpareFrontier e (paddedFrontierQuery X P n v)
        (i, w, h, s) = 0 from adaptiveHistoryCoordinateMatrix_apply_outside e _
          (i, w) h (fun k hk => hh ⟨k, hk⟩)]
    split_ifs <;> simp [hzero, Matrix.mulVec, dotProduct]

/-- Use a unitary initial gate, one routed query per slot, and one known
frontier advancement gate after each query. -/
def routedFrontierWord
    (U₀ : Matrix ((I × W) × H) ((I × W) × H) ℂ)
    (U : ℕ → Matrix ((I × W) × H) ((I × W) × H) ℂ)
    (active : ℕ → H → Bool) : ℕ → Circuit (I × (W × H × I))
  | 0 => [.gate (spareLift U₀)]
  | n + 1 => routedFrontierWord U₀ U active n ++
      (routedQuerySlot (active n) ++ [.gate (spareLift (U n))])

/-- The fixed word is unitary and contains exactly as many forward
applications as the number of allotted slots. -/
theorem routed_frontier_word_cost
    (U₀ : Matrix ((I × W) × H) ((I × W) × H) ℂ)
    (U : ℕ → Matrix ((I × W) × H) ((I × W) × H) ℂ)
    (active : ℕ → H → Bool) (n : ℕ) (hU₀ : U₀ ∈ Matrix.unitaryGroup _ ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) :
    IsUnitaryCircuit (routedFrontierWord U₀ U active n) ∧
      QueryCount (routedFrontierWord U₀ U active n) = n := by
  induction n with
  | zero => simp [routedFrontierWord, spare_lift_unitary hU₀]
  | succ n ih =>
    rw [routedFrontierWord, isUnitaryCircuit_append, isUnitaryCircuit_append,
      queryCount_append, queryCount_append, ih.2]
    have hc := routed_query_slot_cost (I := I) (W := W) (active n)
    simp [ih.1, hc.1, hc.2.1, spare_lift_unitary (hU n)]

set_option maxHeartbeats 1200000 in
/-- A finite adaptive forward circuit has a single unitary word at any
specified query horizon. The word preserves every frontier branch with
its history label and unused-query spare factor, for every forward oracle
and normalized or unnormalized source input. -/
theorem observed_forward_routed_word (P : ObservedCircuit (I × W))
    (hP : observedWellFormed P) (n : ℕ) :
    let H := Fin (observedTreeNodes P + 1)
    ∃ C : Circuit (I × (W × H × I)),
      IsUnitaryCircuit C ∧ QueryCount C = n ∧
      ∀ (X : Matrix I I ℂ) (ψ : QState (I × W)) (spare : QState I),
      Run (preparationQuery X) C
          (fun z => if z.2.2.1 = 0 then spare z.2.2.2 * ψ (z.1, z.2.1) else 0) =
        packSpareFrontier (adaptiveHistorySlots P n) (paddedFrontierState X P n ψ spare) := by
  classical
  let H := Fin (observedTreeNodes P + 1)
  let e := adaptiveHistorySlots P
  let blank : H := 0
  obtain ⟨U₀, hU₀, hinit⟩ := adaptiveFrontierInitial_transport P hP blank (e 0)
  have htrans (j : ℕ) := adaptiveFrontierLayer_transport P hP j (e j) (e (j + 1))
  choose U hU hstep using htrans
  let active j := adaptiveEmbeddedActive (e j) (adaptiveFrontierActive P j)
  let C := routedFrontierWord U₀ U active n
  obtain ⟨hC, hq⟩ := routed_frontier_word_cost U₀ U active n hU₀ hU
  refine ⟨C, hC, hq, ?_⟩
  intro X ψ spare
  have hrun (j : ℕ) :
      Run (preparationQuery X) (routedFrontierWord U₀ U active j)
          (fun z => if z.2.2.1 = blank then spare z.2.2.2 * ψ (z.1, z.2.1) else 0) =
        packSpareFrontier (e j) (paddedFrontierState X P j ψ spare) := by
    induction j with
    | zero =>
      funext z
      obtain ⟨i, w, h, s⟩ := z
      rw [routedFrontierWord, run_gate, run_nil, spare_lift_apply]
      have hs : (fun x : (I × W) × H =>
          if x.2 = blank then spare s * ψ x.1 else 0) =
            (fun x => if x.2 = blank then (spare s • ψ) x.1 else 0) := rfl
      rw [hs, hinit, adaptiveFrontierRun_smul]
      unfold packSpareFrontier
      congr 1
      funext x
      exact (padded_frontier_state_zero X P ψ spare x.1 x.2 s).symm
    | succ j ih =>
      rw [routedFrontierWord, run_append, ih, run_append]
      rw [show active j = adaptiveEmbeddedActive (e j) (adaptiveFrontierActive P j) from rfl,
        run_routed_packed_frontier]
      funext z
      obtain ⟨i, w, h, s⟩ := z
      rw [run_gate, run_nil, spare_lift_apply]
      let v := paddedFrontierQuery X P j (paddedFrontierState X P j ψ spare)
      have hv :
          (fun x : (I × W) × H => packSpareFrontier (e j) v (x.1.1, x.1.2, x.2, s)) =
            adaptiveHistoryCoordinateMatrix (e j) *ᵥ fun x => v (x.1, x.2, s) := by
        funext ⟨⟨a, b⟩, c⟩
        rfl
      change ApplyGate (U j)
        (fun x => packSpareFrontier (e j) v (x.1.1, x.1.2, x.2, s)) ((i, w), h) = _
      rw [hv, hstep]
      unfold packSpareFrontier
      congr 1
      funext x
      exact padded_frontier_advance X P j ψ spare x.1 x.2 s
  exact hrun n

end Word

section Density

variable {I H S : Type*} [Fintype H] [Fintype S]

/-- Orthogonal classical histories contribute additively to the output
density matrix. A normalized spare state for each history contributes
one to that history's partial trace, regardless of the history's spare state. -/
theorem history_spare_trace (v : I × H → ℂ) (u : H → S → ℂ)
    (hu : ∀ h, ∑ s, ‖u h s‖ ^ 2 = 1) (i j : I) :
    (∑ h, ∑ s, (v (i, h) * u h s) * star (v (j, h) * u h s)) =
      ∑ h, v (i, h) * star (v (j, h)) := by
  apply Finset.sum_congr rfl
  intro h _
  calc
    _ = ∑ s, (v (i, h) * star (v (j, h))) * ((‖u h s‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro s _
      have hs : ((‖u h s‖ ^ 2 : ℝ) : ℂ) = star (u h s) * u h s := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [hs, star_mul]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← Complex.ofReal_sum, hu h, Complex.ofReal_one, mul_one]

end Density

section FinalState

variable {I W H : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H]

/-- The partial trace of the packed state over histories and spare
coordinates yields the original sum of branch operators, with each term
conditioned on the given original workspace index. -/
theorem packed_spare_frontier_trace (X : Matrix I I ℂ) (hX : X ∈ Matrix.unitaryGroup I ℂ)
    (P : ObservedCircuit (I × W)) (n : ℕ) (e : adaptiveFrontierType P n ↪ H)
    (ψ : QState (I × W)) (spare : QState I) (hs : Normalized spare) (i j : I) (w : W) :
    let v := packSpareFrontier e (paddedFrontierState X P n ψ spare)
    let a := adaptiveFrontierRun (preparationQuery X) P n ψ
    (∑ h, ∑ s, v (i, w, h, s) * star (v (j, w, h, s))) =
      ∑ k : adaptiveFrontierType P n, a ((i, w), k) * star (a ((j, w), k)) := by
  classical
  let v := packSpareFrontier e (paddedFrontierState X P n ψ spare)
  let g := fun h : H => ∑ s, v (i, w, h, s) * star (v (j, w, h, s))
  let a := adaptiveFrontierRun (preparationQuery (A := W) X) P n ψ
  let R : Finset H := Finset.univ.map e
  let u (k : (adaptiveFrontierType P n)) := X ^ (frontierSpareCalls P n k) *ᵥ spare
  have hu (k : (adaptiveFrontierType P n)) : Normalized (u k) :=
    normalized_applyGate (pow_mem hX _) hs
  have hv (b : I) (k : (adaptiveFrontierType P n)) (s : I) :
      v (b, w, e k, s) = a ((b, w), k) * u k s := by
    rw [show v (b, w, e k, s) =
      paddedFrontierState X P n ψ spare ((b, w), k, s) from
        adaptiveHistoryCoordinateMatrix_apply_image e _ (b, w) k]
    rw [padded_frontier_state_factor, mul_comm]
  have hzero {h : H} (hout : h ∉ R) : g h = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hne (k : (adaptiveFrontierType P n)) : e k ≠ h := by
      intro he
      apply hout
      change h ∈ (Finset.univ : Finset (adaptiveFrontierType P n)).map e
      rw [Finset.mem_map]
      exact ⟨k, Finset.mem_univ k, he⟩
    have hz : v (i, w, h, s) = 0 :=
      adaptiveHistoryCoordinateMatrix_apply_outside e _ (i, w) h hne
    rw [hz, zero_mul]
  change (∑ h, g h) = _
  rw [← Finset.sum_subset (Finset.subset_univ R) (fun _ _ h => hzero h), Finset.sum_map]
  change (∑ k : (adaptiveFrontierType P n), ∑ s, v (i, w, e k, s) * star (v (j, w, e k, s))) = _
  simp only [hv]
  exact history_spare_trace (fun z : (I × W) × (adaptiveFrontierType P n) => a z) u hu (i, w) (j, w)

omit [Fintype H] [DecidableEq H] in
/-- Once the allotted query count reaches the finite tree's depth, the
frontier history sum is exactly the sum over its terminal trace states. -/
theorem terminal_frontier_density (O : Matrix (I × W) (I × W) ℂ)
    (P : ObservedCircuit (I × W)) (n : ℕ) (hn : observedQueryDepth P ≤ n)
    (ψ : QState (I × W)) (i j : I) (w : W) :
    let a := adaptiveFrontierRun O P n ψ
    (∑ k : adaptiveFrontierType P n, a ((i, w), k) * star (a ((j, w), k))) =
      ((observedTraces O P ψ).map (fun t => t.state (i, w) * star (t.state (j, w)))).sum := by
  let a := adaptiveFrontierRun O P n ψ
  let L := adaptiveFrontierEnumeration P n
  let e := adaptiveFrontierEnumerationEquiv P n
  let g (k : adaptiveFrontierType P n) := a ((i, w), k) * star (a ((j, w), k))
  let f (v : QState (I × W)) := v (i, w) * star (v (j, w))
  have hl := congrArg (fun ys : List (QState (I × W)) => (ys.map f).sum)
    (adaptiveFrontierEnumeration_final O P n hn ψ)
  have ho : List.ofFn (fun k => g (e k)) = L.map g := List.ofFn_getElem_eq_map L g
  change (∑ k, g k) = _
  calc
    _ = ∑ k : Fin L.length, g (e k) := (e.sum_comp g).symm
    _ = (L.map g).sum := by rw [← ho, List.sum_ofFn]
    _ = _ := by simpa only [List.map_map, Function.comp_def] using hl

omit [Fintype H] [DecidableEq H] in
/-- With any budget covering the depth of a finite observed forward
circuit, one fixed word uses exactly that many forward queries and gives
the same reduced output matrix for every unitary oracle. -/
theorem observed_forward_same_output_fixed_budget (P : ObservedCircuit (I × W))
    (hP : observedWellFormed P) (n : ℕ) (hn : observedQueryDepth P ≤ n) :
    let H := Fin (observedTreeNodes P + 1)
    ∃ C : Circuit (I × (W × H × I)),
      IsUnitaryCircuit C ∧ QueryCount C = n ∧
      ∀ (X : Matrix I I ℂ) (_ : X ∈ Matrix.unitaryGroup I ℂ)
        (ψ : QState (I × W)) (spare : QState I) (_ : Normalized spare),
      let v := Run (preparationQuery X) C
        (fun z => if z.2.2.1 = 0 then spare z.2.2.2 * ψ (z.1, z.2.1) else 0)
      ∀ i j : I,
        (∑ w, ∑ h, ∑ s, v (i, w, h, s) * star (v (j, w, h, s))) =
          ∑ w, ((observedTraces (preparationQuery X) P ψ).map (fun t =>
            t.state (i, w) * star (t.state (j, w)))).sum := by
  obtain ⟨C, hC, hcount, hrun⟩ := observed_forward_routed_word P hP n
  refine ⟨C, hC, hcount, ?_⟩
  intro X hX ψ spare hs
  dsimp only
  intro i j
  rw [hrun X ψ spare]
  apply Finset.sum_congr rfl
  intro w _
  exact (packed_spare_frontier_trace X hX P n (adaptiveHistorySlots P n) ψ spare hs i j w).trans
    (terminal_frontier_density (preparationQuery X) P n hn ψ i j w)

end FinalState

section PromisedBudget

variable {J : Type} [Fintype J] [DecidableEq J]

/-- All terminal branch states of a finite observed program vanish when the
input vector vanishes. -/
private theorem observed_traces_zero (O : Matrix J J ℂ) (P : ObservedCircuit J) :
    ∀ t ∈ observedTraces O P 0, t.state = 0 := by
  have hg (G : Matrix J J ℂ) : ApplyGate G 0 = 0 := by simp [ApplyGate]
  have hc (S : Finset J) : Collapse (0 : QState J) S = 0 := by
    unfold Collapse
    exact hg _
  have hp (M : Matrix J J ℂ) (b : Bool) : ProjectiveBranch M b 0 = 0 := by
    unfold ProjectiveBranch
    exact hg _
  induction P with
  | halt b => simp [observedTraces]
  | step s P ih =>
    cases s with
    | gate U => simpa [observedTraces, hg] using ih
    | query => simpa [observedTraces, hg] using ih
  | measure k label next ih =>
    simp only [observedTraces, hc, List.mem_flatten, List.mem_ofFn, List.mem_map,
      exists_exists_eq_and]
    rintro t ⟨o, v, hv, rfl⟩
    exact ih o v hv
  | project A P Q ihP ihQ =>
    intro t ht
    simp only [observedTraces, hp, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ihP v hv
    · exact ihQ v hv

/-- Sum the outer-product entries of the unnormalized terminal branches
of a finite observed circuit. -/
def observedOutputEntry (O : Matrix J J ℂ) (P : ObservedCircuit J)
    (ψ : QState J) (i j : J) : ℂ :=
  ((observedTraces O P ψ).map (fun t => t.state i * star (t.state j))).sum

/-- When every attempted call beyond the promised budget has zero input
amplitude, truncation at that budget preserves the original quantum
output. This allows the worst-case bound to hold only on promised inputs. -/
theorem truncate_preserves_output_on_support (O : Matrix J J ℂ) (P : ObservedCircuit J)
    (n : ℕ) (ψ : QState J)
    (hcap : ∀ v ∈ observedQueryVisits O P ψ, n ≤ v.1 → v.2 = 0) (i j : J) :
    observedOutputEntry O (truncateObservedQueries P n) ψ i j =
      observedOutputEntry O P ψ i j := by
  induction P generalizing n ψ with
  | halt b => rfl
  | step s P ih =>
    cases s with
    | gate U =>
      simpa only [observedOutputEntry, truncateObservedQueries, observedTraces, List.map_map,
        Function.comp_def] using (ih n (ApplyGate U ψ) hcap)
    | query =>
      cases n with
      | zero =>
        have hz : ψ = 0 := hcap (0, ψ) (List.mem_cons_self) (by simp)
        subst ψ
        rw [truncateObservedQueries]
        simp only [observedOutputEntry, observedTraces, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Pi.zero_apply, zero_mul, add_zero]
        apply Eq.symm
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        have ht' : t ∈ observedTraces O (.step .query P) 0 := ht
        rw [observed_traces_zero O _ t ht', Pi.zero_apply, zero_mul]
      | succ n =>
        have hc : ∀ v ∈ observedQueryVisits O P (ApplyGate O ψ), n ≤ v.1 → v.2 = 0 := by
          intro v hv h
          exact hcap (v.1 + 1, v.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
            (Nat.succ_le_succ h)
        simpa only [observedOutputEntry, truncateObservedQueries, observedTraces, List.map_map,
          Function.comp_def] using (ih n (ApplyGate O ψ) hc)
  | measure k label next ih =>
    simp only [observedOutputEntry, truncateObservedQueries, observedTraces, List.map_flatten,
      List.sum_flatten, List.map_map, Function.comp_def, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro o _
    apply ih
    intro v hv h
    exact hcap v (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨o, rfl⟩, hv⟩) h
  | project A P Q ihP ihQ =>
    simp only [observedOutputEntry, truncateObservedQueries, observedTraces, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]
    congr 1
    · apply ihP
      intro v hv h
      exact hcap v (List.mem_append_left _ hv) h
    · apply ihQ
      intro v hv h
      exact hcap v (List.mem_append_right _ hv) h

end PromisedBudget

section PromisedForwardWord

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Truncate once at the desired budget and then use spare-register routing
to obtain one fixed word. On each input oracle satisfying the pathwise
budget, it preserves the full reduced output and uses exactly the budget
in ordinary forward calls. -/
theorem observed_forward_same_output_on_promise (P : ObservedCircuit (I × W))
    (hP : observedWellFormed P) (n : ℕ) :
    let H := Fin (observedTreeNodes (truncateObservedQueries P n) + 1)
    ∃ C : Circuit (I × (W × H × I)),
      IsUnitaryCircuit C ∧ QueryCount C = n ∧
      ∀ (X : Matrix I I ℂ) (_ : X ∈ Matrix.unitaryGroup I ℂ)
        (ψ : QState (I × W)) (spare : QState I) (_ : Normalized spare),
      (∀ p ∈ observedQueryVisits (preparationQuery X) P ψ, n ≤ p.1 → p.2 = 0) →
      let v := Run (preparationQuery X) C
        (fun z => if z.2.2.1 = 0 then spare z.2.2.2 * ψ (z.1, z.2.1) else 0)
      ∀ i j : I,
        (∑ w, ∑ h, ∑ s, v (i, w, h, s) * star (v (j, w, h, s))) =
          ∑ w, observedOutputEntry (preparationQuery X) P ψ (i, w) (j, w) := by
  let T := truncateObservedQueries P n
  have ht : observedWellFormed T := observedWellFormed_truncate P hP n
  have hb : observedQueryDepth T ≤ n :=
    (observedQueryDepth_eq_budget T).le.trans (observedQueryBudget_truncate_le P n)
  obtain ⟨C, hC, hcount, hrun⟩ := observed_forward_same_output_fixed_budget T ht n hb
  refine ⟨C, hC, hcount, ?_⟩
  intro X hX ψ spare hs hcap
  dsimp only
  intro i j
  rw [hrun X hX ψ spare hs i j]
  exact Finset.sum_congr rfl fun w _ =>
    truncate_preserves_output_on_support (preparationQuery X) P n ψ hcap (i, w) (j, w)

end PromisedForwardWord

section GateLayers

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Multiply neighboring known gates to extract one initial layer and one
layer after each query, in execution order. -/
def forwardGateLayer : Circuit J → ℕ → Matrix J J ℂ
  | [], _ => 1
  | .gate U :: C, 0 => forwardGateLayer C 0 * U
  | .gate _ :: C, j + 1 => forwardGateLayer C (j + 1)
  | .query :: _, 0 => 1
  | .query :: C, j + 1 => forwardGateLayer C j

/-- The merged layers of a unitary word are themselves unitary. -/
theorem forward_gate_layer_unitary (C : Circuit J) (hC : IsUnitaryCircuit C) (j : ℕ) :
    forwardGateLayer C j ∈ Matrix.unitaryGroup J ℂ := by
  induction C generalizing j with
  | nil => exact Submonoid.one_mem _
  | cons s C ih =>
    cases s with
    | gate U =>
      obtain ⟨hU, htail⟩ := (isUnitaryCircuit_gate U C).mp hC
      cases j with
      | zero => exact mul_mem (ih htail 0) hU
      | succ j => exact ih htail (j + 1)
    | query =>
      cases j with
      | zero => exact Submonoid.one_mem _
      | succ j => exact ih ((isUnitaryCircuit_query C).mp hC) j

/-- Execute known gate layers with the same forward oracle between consecutive layers. -/
def forwardLayerRun (O : Matrix J J ℂ) (g : ℕ → Matrix J J ℂ) (ψ : QState J) :
    ℕ → QState J
  | 0 => ApplyGate (g 0) ψ
  | j + 1 => ApplyGate (g (j + 1)) (ApplyGate O (forwardLayerRun O g ψ j))

/-- Pulling out a leading known gate changes only the input to the remaining layers. -/
private theorem forward_layer_run_gate (O U : Matrix J J ℂ) (C : Circuit J)
    (ψ : QState J) (j : ℕ) :
    forwardLayerRun O (forwardGateLayer (.gate U :: C)) ψ j =
      forwardLayerRun O (forwardGateLayer C) (ApplyGate U ψ) j := by
  induction j with
  | zero => exact applyGate_mul _ _ _
  | succ j ih =>
    simpa only [forwardLayerRun, forwardGateLayer] using
      congrArg (fun v : QState J => ApplyGate (forwardGateLayer C (j + 1)) (ApplyGate O v)) ih

/-- Pulling out a leading query executes one oracle call before the remaining layers. -/
private theorem forward_layer_run_query (O : Matrix J J ℂ) (C : Circuit J)
    (ψ : QState J) (j : ℕ) :
    forwardLayerRun O (forwardGateLayer (.query :: C)) ψ (j + 1) =
      forwardLayerRun O (forwardGateLayer C) (ApplyGate O ψ) j := by
  induction j with
  | zero => simp [forwardLayerRun, forwardGateLayer]
  | succ j ih =>
    simpa only [forwardLayerRun, forwardGateLayer] using
      congrArg (fun v : QState J => ApplyGate (forwardGateLayer C (j + 1)) (ApplyGate O v)) ih

/-- The merged layers give the same complete state as running the original word. -/
theorem forward_layer_run_eq_word (O : Matrix J J ℂ) (C : Circuit J) (ψ : QState J) :
    forwardLayerRun O (forwardGateLayer C) ψ (QueryCount C) = Run O C ψ := by
  induction C generalizing ψ with
  | nil => simp [forwardLayerRun, forwardGateLayer]
  | cons s C ih =>
    cases s with
    | gate U => rw [queryCount_gate, run_gate, forward_layer_run_gate, ih]
    | query => rw [queryCount_query, run_query, forward_layer_run_query, ih]

end GateLayers

section PreparationContract

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The merged layers give a preparation-oracle word with a designated
input and good predicate. The unused scalar readout is zero. -/
def forwardPreparationOfWord (C : Circuit (I × A)) (hC : IsUnitaryCircuit C)
    (ψ : QState (I × A)) (hψ : Normalized ψ) (start : I) (good : I → Bool) :
    PreparationAlgorithm I A where
  start := start
  goodData := good
  init := ψ
  hinit := hψ
  step := forwardGateLayer C
  hstep t := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (forward_gate_layer_unitary C hC t)
    simpa only [Matrix.star_eq_conjTranspose] using hu
  value _ := 0

/-- The preparation-word interface consumes the same query count and
preserves every output amplitude. -/
theorem forward_preparation_of_word_run (C : Circuit (I × A)) (hC : IsUnitaryCircuit C)
    (ψ : QState (I × A)) (hψ : Normalized ψ) (start : I) (good : I → Bool) (X : Matrix I I ℂ) :
    preparationRun (forwardPreparationOfWord C hC ψ hψ start good) X (QueryCount C) =
      Run (preparationQuery X) C ψ := by
  have he (j : ℕ) :
      preparationRun (forwardPreparationOfWord C hC ψ hψ start good) X j =
        forwardLayerRun (preparationQuery X) (forwardGateLayer C) ψ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [preparationRun, forwardLayerRun, ih]
      rfl
  rw [he, forward_layer_run_eq_word]

end PreparationContract

section WorkspaceCoordinates

variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- Change the basis labels of the auxiliary register while preserving the
data register and preparation convention. -/
def reindexPreparationWorkspace (e : A ≃ B) (Alg : PreparationAlgorithm I A) :
    PreparationAlgorithm I B where
  start := Alg.start
  goodData := Alg.goodData
  init := relabelState (Equiv.prodCongr (Equiv.refl I) e) Alg.init
  hinit := normalized_relabelState _ Alg.hinit
  step t := relabelGate (Equiv.prodCongr (Equiv.refl I) e) (Alg.step t)
  hstep t := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
    apply Matrix.submatrix_equiv_mem_unitary.mpr
    exact Matrix.mem_unitaryGroup_iff'.mpr (by
      simpa only [Matrix.star_eq_conjTranspose] using Alg.hstep t)
  value := Alg.value ∘ (Equiv.prodCongr (Equiv.refl I) e).symm

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] in
/-- Reindexing the auxiliary factor of a forward query leaves it an identity factor. -/
private theorem reindex_workspace_query (e : A ≃ B) (X : Matrix I I ℂ) :
    relabelGate (Equiv.prodCongr (Equiv.refl I) e) (preparationQuery (A := A) X) =
      preparationQuery (A := B) X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [relabelGate, preparationQuery, Matrix.reindex_apply, Matrix.one_apply]

/-- Relabeling the workspace commutes with each interleaved step and each
forward oracle query. -/
theorem reindex_preparation_workspace_run (e : A ≃ B) (Alg : PreparationAlgorithm I A)
    (X : Matrix I I ℂ) (n : ℕ) :
    preparationRun (reindexPreparationWorkspace e Alg) X n =
      relabelState (Equiv.prodCongr (Equiv.refl I) e) (preparationRun Alg X n) := by
  let f := Equiv.prodCongr (Equiv.refl I) e
  induction n with
  | zero => exact applyGate_relabelGate f (Alg.step 0) Alg.init
  | succ n ih =>
    rw [preparationRun, ih, ← reindex_workspace_query e]
    change ApplyGate (relabelGate f (Alg.step (n + 1)))
      (ApplyGate (relabelGate f (preparationQuery X)) (relabelState f (preparationRun Alg X n))) = _
    rw [applyGate_relabelGate, applyGate_relabelGate]
    rfl

/-- A change of workspace basis labels leaves the reduced output matrix unchanged. -/
theorem reindex_preparation_workspace_output (e : A ≃ B) (Alg : PreparationAlgorithm I A)
    (X : Matrix I I ℂ) (n : ℕ) :
    preparationOutput (reindexPreparationWorkspace e Alg) X n = preparationOutput Alg X n := by
  ext i j
  simp only [preparationOutput, reindex_preparation_workspace_run, relabelState_apply]
  exact e.symm.sum_comp fun a => preparationRun Alg X n (i, a) * star (preparationRun Alg X n (j, a))

end WorkspaceCoordinates

section AdaptiveAmplification

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Reduced output of a finite measured preparation algorithm, summing the
unnormalized output states over all classical histories and workspace values. -/
def observedPreparationOutput (X : Matrix I I ℂ) (P : ObservedCircuit (I × W))
    (ψ : QState (I × W)) : Matrix I I ℂ :=
  fun i j => ∑ w, observedOutputEntry (preparationQuery X) P ψ (i, w) (j, w)

/-- A finite observed amplification algorithm with a worst-case forward
query budget on the stated amplitude promise gives a fixed forward
algorithm satisfying the same trace-distance contract and budget. -/
theorem observed_amplification_preparation_contract (P : ObservedCircuit (I × W))
    (hP : observedWellFormed P) (ψ : QState (I × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ) (aStar : ℝ)
    (hAmplify : ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
      aStar ≤ preparationAmplitude start good X → 0 < preparationAmplitude start good X →
      (∀ p ∈ observedQueryVisits (preparationQuery X) P ψ, n ≤ p.1 → p.2 = 0) ∧
      (observedPreparationOutput X P ψ -
        Matrix.vecMulVec (preparationGoodVector start good X)
          (star (preparationGoodVector start good X))).traceNorm / 2 ≤ 0.01) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧ SolvesAmplification Alg n aStar := by
  let H := Fin (observedTreeNodes (truncateObservedQueries P n) + 1)
  let spare : QState I := Qatlib.Foundations.PureStateMath.Ket start
  have hs : Normalized spare := normalized_ket start
  obtain ⟨C, hC, hCount, hOutput⟩ := observed_forward_same_output_on_promise P hP n
  let init : QState (I × (W × H × I)) :=
    fun z => if z.2.2.1 = 0 then spare z.2.2.2 * ψ (z.1, z.2.1) else 0
  have hinit : Normalized init := by
    have hi := normalized_relabelState (spareLayout I W H)
      (normalized_tensorState (normalized_tensorState hψ (normalized_ket (0 : H))) hs)
    convert hi using 1
    funext ⟨i, w, h, s⟩
    by_cases h0 : h = 0
    · simp [init, relabelState, spareLayout, TensorState, Qatlib.Foundations.PureStateMath.Ket, h0, mul_comm]
    · simp [init, relabelState, spareLayout, TensorState, Qatlib.Foundations.PureStateMath.Ket, h0]
  let Alg := forwardPreparationOfWord C hC init hinit start good
  have hsolves : SolvesAmplification Alg n aStar := by
    intro X hX ha hpos
    obtain ⟨hcap, hAmp⟩ := hAmplify X hX ha hpos
    have hx : X ∈ Matrix.unitaryGroup I ℂ := Matrix.mem_unitaryGroup_iff'.mpr
      (by simpa only [Matrix.star_eq_conjTranspose] using hX)
    have hRun : preparationRun Alg X n = Run (preparationQuery X) C init := by
      exact (congrArg (preparationRun Alg X) hCount.symm).trans
        (forward_preparation_of_word_run C hC init hinit start good X)
    have hρ : preparationOutput Alg X n = observedPreparationOutput X P ψ := by
      ext i j
      simp only [preparationOutput, hRun, Fintype.sum_prod_type, observedPreparationOutput]
      exact hOutput X hx ψ spare hs hcap i j
    rw [hρ]
    exact hAmp
  let e := Fintype.equivFin (W × H × I)
  refine ⟨_, reindexPreparationWorkspace e Alg, rfl, rfl, ?_⟩
  intro X hX ha hpos
  rw [reindex_preparation_workspace_output]
  exact hsolves X hX ha hpos

end AdaptiveAmplification

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
