/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledCompilation
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledLowerBound

@[expose] public section

/-!
# Compiled controlled-query lower bounds

For fixed genuine controlled forward words, the finite-phase compiler
supplies the conversion used in [TangWright2025], Remark 3.5. The two
amplitude lower bounds then follow with their original forward-query
count and dimensional regimes.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- Theorem 1.4 with genuine controlled forward calls, using the actual
finite-phase compiler in Remark 3.5. -/
theorem controlled_forward_amplification_lower_bound :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Bool × Fin anc)) (hd : 0 < d),
        0 < aStar → aStar < 0.125 → 8 * C < ((2 * d : ℕ) : ℝ) →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesControlledAmplification Alg n aStar →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) :=
  theorem1_4_controlled_forward_amplification finite_phase_forward_decontrol

/-- Theorem 1.5 with genuine controlled forward calls, using the actual
finite-phase compiler in Remark 3.5. -/
theorem controlled_forward_estimation_lower_bound :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Bool × Fin anc)) (hd : 0 < d),
        0 < eps → eps < 0.025 → 8 * C < ((2 * d : ℕ) : ℝ) →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesControlledEstimation Alg n eps →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) :=
  theorem1_5_controlled_forward_estimation finite_phase_forward_decontrol

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
