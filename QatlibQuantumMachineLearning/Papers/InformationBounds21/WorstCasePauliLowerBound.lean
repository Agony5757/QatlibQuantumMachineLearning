module

public import QatlibQuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound

/-!
# Classical lower bound for simultaneous signed Pauli prediction

Theorem 3 of arXiv:2101.02464v2 concerns signed predictions of all Pauli
expectations from classical memory. A successful signed predictor also
predicts the magnitudes of all nonidentity expectations. The actual
adaptive finite-outcome single-copy model therefore consumes the Pauli
transcript lower bound shared with arXiv:2112.00778v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.InformationBounds21

open Matrix
open QatlibQuantumMachineLearning.Papers.LearningExperiments21
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped Classical ComplexOrder

/-- Simultaneous signed prediction of all Pauli words to quarter accuracy,
with the given failure probability on every state, forces an exponential
number of adaptive single-copy measurements in the finite-outcome model. -/
public theorem conventional_signed_pauli_sample_bound {n t : ℕ} {O : Type*} [Fintype O]
    (hn : 0 < n) (policy : ConventionalPauliPolicy n t O)
    (estimate : (Fin n → Fin 4) → (Fin t → O) → ℝ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide (∃ a, (1 : ℝ) / 4 ≤
          |estimate a leaf - (trace (pauliWord a * ρ)).re|)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) := by
  apply conventional_pauli_estimation_bound hn policy (fun a leaf => |estimate a.val leaf|) δ
  intro ρ hρ htr a
  refine (acceptanceProb_mono _ _ _ ?_).trans (herror ρ hρ htr)
  intro leaf hleaf
  exact decide_eq_true ⟨a.val, (of_decide_eq_true hleaf).trans (abs_abs_sub_abs_le_abs_sub _ _)⟩

end QatlibQuantumMachineLearning.Papers.InformationBounds21
