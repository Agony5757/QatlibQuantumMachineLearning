/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.CircCompLiu24.MainResults.ChunkAddressing
public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.EulerDecomposition
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

@[expose] public section

/-!
# Circuit and Born inputs for quantum parameter adaptation

[The source](https://arxiv.org/abs/2410.09846v2), equations (1), (2), and
(5)–(8), uses one indexed layer of Boolean-basis rotations and adjacent
CNOTs to prepare the state whose probabilities are passed to the mapper.
The word executes the factors of each displayed matrix product from right
to left. The mapper remains a classical input to these declarations.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CircCompLiu24.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.Euler (ryMat ryMat_mem_unitaryGroup)
open Qatlib.Concepts.GateVocabulary.GateVocab (relabelGate_mem_unitaryGroup)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
  (wireGate wireGate_unitary cnotGate cnotGate_unitary)
open Qatlib.Papers.CircCompLiu24.MainResults (qubitCount)

noncomputable section
open scoped Matrix

/-- The circuit's single-wire half-angle rotation written on a Boolean basis. -/
def adaptationRotation (angle : ℝ) : Matrix Bool Bool ℂ :=
  relabelGate boolEquivFin2.symm (ryMat angle)

/-- The rotation factors of one layer, indexed over the qubit register. -/
def adaptationRotations {n : ℕ} (angles : Fin n → ℝ) : List (Matrix (Reg n) (Reg n) ℂ) :=
  (List.finRange n).map fun j => wireGate n j (adaptationRotation (angles j))

/-- The adjacent CNOT factors of equation (1), in matrix product order. -/
def adaptationEntanglers (n : ℕ) : List (Matrix (Reg n) (Reg n) ℂ) :=
  (List.finRange (n - 1)).map fun i : Fin (n - 1) =>
    have hi := i.isLt
    cnotGate n ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- One layer of equation (1). The rightmost factor acts first. -/
def adaptationLayer {n : ℕ} (angles : Fin n → ℝ) : Circuit (Reg n) :=
  ((adaptationEntanglers n ++ adaptationRotations angles).reverse).map Step.gate

private theorem run_reversed_gates {I : Type} [Fintype I] [DecidableEq I]
    (factors : List (Matrix I I ℂ)) (state : QState I) :
    Run 1 (factors.reverse.map Step.gate) state = ApplyGate factors.prod state := by
  induction factors with
  | nil => simp [applyGate_one]
  | cons g tail induction_tail =>
      rw [List.reverse_cons, List.map_append, run_append, induction_tail]
      simp [Run, applyGate_mul]

/-- Running the layer implements precisely the product of the two indexed families in
equation (1). The statement applies to any input state of the register. -/
theorem adaptation_layer_run {n : ℕ} (angles : Fin n → ℝ) (state : QState (Reg n)) :
    Run 1 (adaptationLayer angles) state =
      ApplyGate ((adaptationEntanglers n).prod * (adaptationRotations angles).prod) state := by
  rw [adaptationLayer, run_reversed_gates, List.prod_append]

private theorem adaptation_layer_unitary {n : ℕ} (angles : Fin n → ℝ) :
    IsUnitaryCircuit (adaptationLayer angles) := by
  intro g hg
  simp only [adaptationLayer, List.mem_map, List.mem_reverse, List.mem_append] at hg
  obtain ⟨f, hf, heq⟩ := hg
  have hfg : f = g := Step.gate.inj heq
  subst g
  rcases hf with hf | hf
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact cnotGate_unitary _ _ _ (fun h => by
      have hval := congrArg Fin.val h
      change i.val = i.val + 1 at hval
      omega)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact wireGate_unitary n j _ ((relabelGate_mem_unitaryGroup _ _).mpr (ryMat_mem_unitaryGroup _))

private theorem gates_only_counts {I : Type} (gs : List (Matrix I I ℂ)) :
    QueryCount (gs.map Step.gate) = 0 ∧ GateCount (gs.map Step.gate) = gs.length := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g rest ih => exact ⟨ih.1, congrArg (fun k => k + 1) ih.2⟩

/-- The successive indexed layers of the parameter-generating circuit. -/
def adaptationWord {n : ℕ} (angles : ℕ → Fin n → ℝ) : ℕ → Circuit (Reg n)
  | 0 => []
  | layers + 1 => adaptationWord angles layers ++ adaptationLayer (angles layers)

/-- For each layer, the physical word uses n rotations and n−1 CNOTs and makes no oracle call. -/
theorem adaptation_word_cost {n : ℕ} (angles : ℕ → Fin n → ℝ) (layers : ℕ) :
    IsUnitaryCircuit (adaptationWord angles layers) ∧
      QueryCount (adaptationWord angles layers) = 0 ∧
      GateCount (adaptationWord angles layers) = layers * (n + (n - 1)) := by
  induction layers with
  | zero => simp [adaptationWord]
  | succ layers ih =>
      have cost := gates_only_counts ((adaptationEntanglers n ++
        adaptationRotations (angles layers)).reverse)
      refine ⟨(isUnitaryCircuit_append _ _).2 ⟨ih.1, adaptation_layer_unitary _⟩, ?_, ?_⟩
      · simp only [adaptationWord, queryCount_append, adaptationLayer, ih.2.1, cost.1, Nat.zero_add]
      · rw [adaptationWord, gateCount_append, ih.2.2]
        change layers * (n + (n - 1)) + GateCount
          ((adaptationEntanglers n ++ adaptationRotations (angles layers)).reverse.map Step.gate) = _
        rw [cost.2]
        simp only [List.length_reverse, List.length_append, adaptationEntanglers, adaptationRotations,
          List.length_map, List.length_finRange, Nat.succ_mul]
        ac_rfl

/-- The normalized adaptation state prepared from the all-zero register. -/
def adaptationState {n : ℕ} (angles : ℕ → Fin n → ℝ) (layers : ℕ) : QState (Reg n) :=
  Run 1 (adaptationWord angles layers) (Ket (fun _ => false))

/-- The next layer takes the previous prepared state as its input and applies the
specified rotation and entanglement matrices to it. -/
theorem adaptation_state_succ {n : ℕ} (angles : ℕ → Fin n → ℝ) (layers : ℕ) :
    adaptationState angles (layers + 1) =
      ApplyGate ((adaptationEntanglers n).prod * (adaptationRotations (angles layers)).prod)
        (adaptationState angles layers) := by
  rw [adaptationState, adaptationWord, run_append, adaptation_layer_run]
  rfl

/-- Normalization follows from the actual unitary gates of the prepared state. -/
theorem adaptation_state_normalized {n : ℕ} (angles : ℕ → Fin n → ℝ) (layers : ℕ) :
    Normalized (adaptationState angles layers) :=
  (adaptation_word_cost angles layers).1.normalized_run (oracle := 1) (by simp) (normalized_ket _)

/-- The first m labels in binary order, for the unbatched mapping in equation (2). -/
def adaptationBasis (m : ℕ) (i : Fin m) : Reg (qubitCount m) :=
  (bitVecEquiv _).symm ⟨i.val, i.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩

/-- Distinct parameter indices in equation (2) select different basis labels. -/
theorem adaptation_basis_injective (m : ℕ) : Function.Injective (adaptationBasis m) := by
  intro i j h
  exact Fin.ext (congrArg (fun v : Fin (2 ^ qubitCount m) => v.val)
    ((bitVecEquiv _).symm.injective h))

/-- Equation (2) evaluates the mapper using the basis bits and probability generated by
the actual circuit word of equation (1). -/
def adaptationValues (m layers : ℕ) (angles : ℕ → Fin (qubitCount m) → ℝ)
    (mapper : Reg (qubitCount m) → ℝ → ℝ) : Fin m → ℝ :=
  fun i => mapper (adaptationBasis m i)
    (BornProb (adaptationState angles layers) (adaptationBasis m i))

/-- Equations (5)–(8) use the same executable ansatz at the compressed chunk width. -/
def adaptationBatched {m width : ℕ} (hwidth : 0 < width) (layers : ℕ)
    (angles : ℕ → Fin (qubitCount (chunkCount m width)) → ℝ)
    (mapper : Reg (qubitCount (chunkCount m width)) → ℝ → Fin width → ℝ) : Fin m → ℝ :=
  batchedValues hwidth (fun b => mapper b (BornProb (adaptationState angles layers) b))

end
end Qatlib.Papers.CircCompLiu24.MainResults
