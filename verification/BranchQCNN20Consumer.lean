module

import QatlibQuantumMachineLearning.Papers.BranchQCNN20.BranchingChannelAndParameters

/-! Ordinary consumer for `BranchQCNN20` (`arXiv:2012.14439v1`). -/

set_option autoImplicit false

namespace BranchQCNN20Consumer

open QatlibQuantumMachineLearning.Papers.BranchQCNN20
open scoped Matrix

example (U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (O : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceC (ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ) = branchChannel U ρ ∧
    Matrix.trace (liftObs O * (ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ)) =
      Matrix.trace (O * branchChannel U ρ) := by
  have h := sec2_branching_channel_coherent_dilation_equivalence U ρ O
  exact ⟨h.2.2.1, h.2.2.2⟩

example (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    branchChannel (fun _ : Fin 2 => U₀) ρ = qcnnChannel U₀ ρ :=
  sec3_qcnn_specialization_and_strict_separation.1 U₀ ρ

example :
    qcnnParams 3 2 1 = 66 ∧ bqcnnParams 2 3 2 1 = 111 := by
  have h := sec2_parameter_count_and_executed_depth_invariance 2 3 2 1 2 1 1 (by decide) (by decide)
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

example : (∫ F in (0 : ℝ)..1, haarFidelityDensity 8 F) = 1 :=
  (sec2_eq2_haar_fidelity_density_normalized 8 (by decide)).2.2.2

example : printedEq8Term 0 (1 : ℂ) = 1 ∧ printedEq8Term 1 (-1 : ℂ) = 2 := by
  have h := erratum_e001_eq8_mae_formula_and_correction
  exact ⟨h.1, h.2.1⟩

end BranchQCNN20Consumer
