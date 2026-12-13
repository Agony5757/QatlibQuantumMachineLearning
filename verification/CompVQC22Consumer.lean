module

import QatlibQuantumMachineLearning.Papers.CompVQC22.PruningAndCompilation

/-! Ordinary consumer for `CompVQC22` (`arXiv:2207.01578v2`). -/

set_option autoImplicit false

namespace CompVQC22Consumer

open QatlibQuantumMachineLearning.Papers.CompVQC22
open scoped Matrix BigOperators

example :
    rxGate 0 = 1 ∧
    rxGate (4 * Real.pi) = 1 ∧
    crxGate 0 = 1 ∧
    crxGate (4 * Real.pi) = 1 ∧
    rxGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    crxGate (2 * Real.pi) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] ∧
    ¬ IsPruningLevel crxGate (2 * Real.pi) :=
  eq5_eq6_eq7_eq8_pruning_levels_and_relative_phase

example (c : ℂ) (hc : star c * c = 1) (ψ : Fin 2 → ℂ) (O : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ x, star (((c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ) x) *
      (((c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ) x) = star (ψ x) * ψ x) ∧
    (∑ x, star (bellVec x) * ((crxGate (2 * Real.pi) *ᵥ bellVec) x) = 0) := by
  have h := lemma3_1_global_phase_gates_are_unobservable c hc ψ O
  exact ⟨h.2.1, h.2.2.2.2.1⟩

example (θ : ℝ) :
    rzGate (5 * Real.pi / 2) * sxGate * rzGate (θ + Real.pi) * sxGate * rzGate (Real.pi / 2) =
      Complex.I • rxGate θ ∧
    rxCompiledDepth (Real.pi / 2) = 1 := by
  have h := eq9_rx_basis_decompositions_and_table1_depth θ
  exact ⟨h.1, h.2.2.2.2.2⟩

example (θ : ℝ) (h0 : 0 ≤ θ) (h4 : θ ≤ 4 * Real.pi) :
    (IsPruningLevel rxGate θ ↔ (θ = 0 ∨ θ = 2 * Real.pi ∨ θ = 4 * Real.pi)) ∧
    (IsPruningLevel cryGate θ ↔ (θ = 0 ∨ θ = 4 * Real.pi)) := by
  have h := lemma3_1_rx_ry_rz_cry_pruning_levels θ h0 h4
  exact ⟨h.1, h.2.2.2.1⟩

example :
    IsQuantizationLevel rxCompiledDepth (3 * Real.pi / 2) ∧
    (¬ ∃ β, IsQuantizationLevel (fun _ => (1 : ℕ)) β) := by
  have h := lemma3_2_table1_levels_and_cor3_1_compilation_awareness
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

example :
    ¬ IsPruningLevel crzGate Real.pi ∧
    ¬ IsPruningLevel crzSymGate Real.pi := by
  have h := erratum_e001_fig4f_crz_pi_is_not_a_pruning_level
  exact ⟨h.2.2.1, h.2.2.2.1⟩

end CompVQC22Consumer
