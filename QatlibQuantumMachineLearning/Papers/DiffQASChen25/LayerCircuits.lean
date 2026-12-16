/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMachineLearning.Papers.DiffQASChen25.MainResults.SourceDifferentiableEnsemble
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

/-!
# Four-wire differentiable circuit candidates

[DiffQASChen25], Figure 3 and Table I. Each single-layer candidate applies
optional Hadamards, an Ent or Cyc CNOT pattern, and a common-axis
rotation on each wire. Equation (7) combines the measured outputs
classically with the same vector of rotation parameters in each circuit.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.DiffQASChen25.LayerCircuits

open Qatlib.Papers.DiffQASChen25.MainResults.SourceDifferentiableEnsemble
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators

/-- The X, Y, and Z generators in the order of Table I. -/
def axisGenerator (axis : RotationChoice) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    if axis = 0 then (if a = b then 0 else 1)
    else if axis = 1 then (if a = b then 0 else if a then Complex.I else -Complex.I)
    else (if a = b then if a then -1 else 1 else 0)

/-- All three Pauli generators are Hermitian. -/
private theorem axis_hermitian (axis : RotationChoice) : (axisGenerator axis).IsHermitian := by
  unfold Matrix.IsHermitian
  ext a b
  by_cases hX : axis = 0 <;> by_cases hY : axis = 1 <;>
    cases a <;> cases b <;>
    simp [axisGenerator, Matrix.conjTranspose_apply, hX, hY]

/-- The source's half-angle rotation on the chosen axis. -/
def axisRotation (axis : RotationChoice) (angle : ℝ) : Matrix Bool Bool ℂ :=
  HamiltonianEvolution (axisGenerator axis) (angle / 2)

/-- The exact CNOT schedule in Figure 3. The two disjoint first Ent gates are serialized. -/
def entangler (choice : EntangleChoice) : List (ReflectionGate 4) :=
  if choice = 0 then [.inr (0, 1), .inr (2, 3), .inr (1, 2)]
  else [.inr (0, 1), .inr (1, 2), .inr (2, 3), .inr (3, 0)]

/-- The initial Hadamards, the entangler, and the four shared-angle rotations. -/
def candidateWord (c : SingleLayerCandidate) (θ : Fin 4 → ℝ) : List (ReflectionGate 4) :=
  (if c.1 then List.ofFn (fun w : Fin 4 => Sum.inl (w, Hadamard)) else []) ++
    (entangler c.2.1 ++ List.ofFn (fun w : Fin 4 => Sum.inl (w, axisRotation c.2.2 (θ w))))

/-- Every scheduled CNOT has distinct wires, and every scheduled local gate is unitary. -/
theorem candidate_legal (c : SingleLayerCandidate) (θ : Fin 4 → ℝ) :
    ∀ g ∈ candidateWord c θ, reflectionGateLegal g := by
  intro g hg
  unfold candidateWord at hg
  rcases List.mem_append.mp hg with h | h
  · cases hH : c.1
    · simp [hH] at h
    · have hlocal : g ∈ List.ofFn (fun w : Fin 4 => Sum.inl (w, Hadamard)) := by
        simpa [hH] using h
      obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hlocal
      exact hadamard_unitary
  · rcases List.mem_append.mp h with he | hr
    · by_cases hE : c.2.1 = 0
      · simp only [entangler, hE, ite_true, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp only [reflectionGateLegal] <;> decide
      · simp only [entangler, hE, ite_false, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp only [reflectionGateLegal] <;> decide
    · obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hr
      exact hamiltonianEvolution_unitary (axis_hermitian c.2.2) (θ w / 2)

/-- The Born readout of a candidate on the unencoded four-qubit input. -/
def candidateOutput (c : SingleLayerCandidate) (θ : Fin 4 → ℝ) (x : Reg 4) : ℝ :=
  BornProb (Run (1 : Matrix (Reg 4) (Reg 4) ℂ)
    (reflectionCompile (candidateWord c θ)) (Ket (ZeroStr 4))) x

/-- Every candidate word sends the zero input to a normalized state. -/
theorem candidate_normalized (c : SingleLayerCandidate) (θ : Fin 4 → ℝ) :
    Normalized (Run (1 : Matrix (Reg 4) (Reg 4) ℂ)
      (reflectionCompile (candidateWord c θ)) (Ket (ZeroStr 4))) := by
  rw [run_reflectionCompile]
  exact normalized_applyGate (reflectionProgramMatrix_unitary _
    (candidate_legal c θ)) (normalized_ket _)

/-- Equation (7) instantiated with the 12 executable words and a common rotation vector. -/
theorem shared_readout (w : SingleLayerCandidate → ℝ) (θ : Fin 4 → ℝ) (x : Reg 4) :
    sharedEnsemble (fun c angles => candidateOutput c angles x) w θ =
      ∑ c, w c * candidateOutput c θ x := rfl

end Qatlib.Papers.DiffQASChen25.LayerCircuits
