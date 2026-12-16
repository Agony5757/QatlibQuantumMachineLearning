/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.QTrainLiu24.MainResults.AnsatzResources
public import QatlibQuantumMachineLearning.Papers.QTrainLiu24.MainResults.GenerationModel.SourceGenerationModel
public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.EulerDecomposition
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

@[expose] public section

/-!
# Rotation and readout in the Quantum-Train circuit

The addressed schedule in Figure 1 of [the source](https://arxiv.org/abs/2405.11304v2)
evaluates the half-angle rotation of equation (4) and adjacent controlled-X
gates on the binary register. Measuring the final state supplies the
probability coordinate of the input in equations (2) and (3).
-/

set_option autoImplicit false

namespace Qatlib.Papers.QTrainLiu24.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.Euler (ryMat ryMat_eq ryMat_mem_unitaryGroup)
open Qatlib.Concepts.GateVocabulary.GateVocab (relabelGate_mem_unitaryGroup)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
  (wireGate wireGate_unitary cnotGate cnotGate_unitary)
open Qatlib.Papers.QTrainLiu24.MainResults.GenerationModel
  (QTInput MappingModel generatedParameter qubitCount qubitCount_coverage)

open scoped Matrix

noncomputable section

/-- Equation (4) on the Boolean single-wire basis. -/
def qtRotation (angle : ℝ) : Matrix Bool Bool ℂ :=
  relabelGate boolEquivFin2.symm (ryMat angle)

/-- The half-angle signs in the actual gate are those of equation (4). -/
theorem qt_rotation_entries (angle : ℝ) (i j : Fin 2) :
    qtRotation angle (boolEquivFin2.symm i) (boolEquivFin2.symm j) =
      (!![(Real.cos (angle / 2) : ℂ), -(Real.sin (angle / 2) : ℂ);
          (Real.sin (angle / 2) : ℂ), (Real.cos (angle / 2) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [← ryMat_eq]
  simp [qtRotation, relabelGate]

/-- The control and target of a scheduled CNOT must be distinct. -/
def AnsGate.Valid {n : ℕ} : AnsGate n → Prop
  | .rotation _ _ => True
  | .cnot i j => i ≠ j

/-- The adjacent CNOT chain only applies gates on distinct wires. -/
theorem ans_block_valid (n b : ℕ) : ∀ g ∈ ansBlock n b, g.Valid := by
  intro g hg
  simp only [ansBlock, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · trivial
  · intro e
    have h := congrArg Fin.val e
    change i.val = i.val + 1 at h
    omega

/-- Every addressed gate in the repeated ansatz is valid. -/
theorem ans_word_valid (n b : ℕ) : ∀ g ∈ ansWord n b, g.Valid := by
  induction b with
  | zero => simp [ansWord]
  | succ b ih =>
      intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact ih g h
      · exact ans_block_valid n b g h

/-- Evaluate the indexed rotations and CNOTs as matrices on the data register. -/
def qtGate {n : ℕ} (angles : ℕ → Fin n → ℝ) : AnsGate n → Matrix (Reg n) (Reg n) ℂ
  | .rotation b i => wireGate n i (qtRotation (angles b i))
  | .cnot i j => cnotGate n i j

/-- Every valid addressed gate evaluates to a unitary matrix. -/
theorem qt_gate_unitary {n : ℕ} (angles : ℕ → Fin n → ℝ) (g : AnsGate n) (hg : g.Valid) :
    qtGate angles g ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  cases g with
  | rotation b i =>
      exact wireGate_unitary n i _ ((relabelGate_mem_unitaryGroup _ _).mpr (ryMat_mem_unitaryGroup _))
  | cnot i j => exact cnotGate_unitary n i j hg

/-- The Figure 1 word in execution order from the left side of the diagram. -/
def qtWord {n : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ) : Circuit (Reg n) :=
  (ansWord n blocks).map fun g => .gate (qtGate angles g)

/-- The fixed word evaluates unitary gates and has no oracle calls. -/
theorem qt_word_cost {n : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ) :
    IsUnitaryCircuit (qtWord angles blocks) ∧ QueryCount (qtWord angles blocks) = 0 := by
  have h (gates : List (AnsGate n)) (valid : ∀ g ∈ gates, g.Valid) :
      IsUnitaryCircuit (gates.map fun g => .gate (qtGate angles g)) ∧
        QueryCount (gates.map fun g => .gate (qtGate angles g)) = 0 := by
    induction gates with
    | nil => exact ⟨isUnitaryCircuit_nil, rfl⟩
    | cons g rest ih =>
        obtain ⟨hu,hq⟩ := ih (fun h hh => valid h (List.mem_cons_of_mem g hh))
        have hg := qt_gate_unitary angles g (valid g (List.mem_cons_self))
        exact ⟨(isUnitaryCircuit_gate _ _).mpr ⟨hg,hu⟩, hq⟩
  exact h _ (ans_word_valid n blocks)

/-- The state prepared by the complete word from all zero wires. -/
def qtState {n : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ) : QState (Reg n) :=
  Run 1 (qtWord angles blocks) (Ket (fun _ => false))

/-- The circuit starts in the zero basis state and preserves its norm. -/
theorem qt_state_normalized {n : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ) :
    Normalized (qtState angles blocks) := by
  exact (qt_word_cost angles blocks).1.normalized_run (oracle := 1) (by simp) (normalized_ket _)

/-- An actual measured basis probability with the unit interval witness. -/
def qtMeasuredInput {n : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ) (basis : Reg n) :
    QTInput n where
  basis := basis
  prob := ⟨BornProb (qtState angles blocks) basis, bornProb_nonneg _ _, by
    have h := bornProb_sum_eq_one (qt_state_normalized angles blocks)
    rw [← h]
    exact Finset.single_le_sum (fun j _ => bornProb_nonneg _ j) (Finset.mem_univ basis)⟩

/-- The new mapper input uses the specified bit string and the actual Born probability. -/
theorem qt_measured_input {n : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ) (basis : Reg n) :
    (qtMeasuredInput angles blocks basis).basis = basis ∧
      ((qtMeasuredInput angles blocks basis).prob : ℝ) = BornProb (qtState angles blocks) basis :=
  ⟨rfl, rfl⟩

/-- Evaluate the classical mapping model on each indexed output of the circuit. -/
def qtWeights {n m : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ)
    (index : Fin m ↪ Reg n) (mapper : MappingModel n) : Fin m → ℝ :=
  fun i => generatedParameter mapper (qtMeasuredInput angles blocks (index i))

/-- Equation (3) holds for each index of the resulting classical parameter vector. -/
theorem qt_weights_generation {n m : ℕ} (angles : ℕ → Fin n → ℝ) (blocks : ℕ)
    (index : Fin m ↪ Reg n) (mapper : MappingModel n) (i : Fin m) :
    qtWeights angles blocks index mapper i =
      mapper (qtMeasuredInput angles blocks (index i)) := rfl

/-- The first m computational basis strings in binary order, as in Section II-A. -/
def qtBasisIndex (m : ℕ) (hm : 1 ≤ m) : Fin m ↪ Reg (qubitCount m) where
  toFun i := (bitVecEquiv (qubitCount m)).symm
    ⟨i.val, i.isLt.trans_le (qubitCount_coverage m hm)⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun v : Fin (2 ^ qubitCount m) => v.val)
      ((bitVecEquiv _).symm.injective hij)

/-- Each output index selects its own numeric basis outcome. -/
theorem qt_basis_index (m : ℕ) (hm : 1 ≤ m) (i : Fin m) :
    ((bitVecEquiv (qubitCount m)) (qtBasisIndex m hm i)).val = i.val := by
  simp [qtBasisIndex]

end
end Qatlib.Papers.QTrainLiu24.MainResults
