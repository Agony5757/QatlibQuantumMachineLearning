/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingObs
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MomentStability

@[expose] public section

/-!
# Error from reconstructing the cooling observable

In [PurifyLearn24], Appendix B.2, the measured observable uses powers of
the reconstructed small marginal. Its bias depends on the perturbation
of that marginal and on the effective observable on the small register.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- Pairing the purification against a product observable is a trace
pairing on the small register. -/
theorem small_obs_pair {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (T : Matrix B B ℂ) :
    (pureState ψ * (O ⊗ₖ T)).trace = (T * (ψᴴ * O * ψ)ᵀ).trace := by
  rw [bipartite_obs, weighted_trace, Matrix.mul_assoc (ψ * Tᵀ) ψᴴ O,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact ((Matrix.trace_transpose _).symm).trans (by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose])

/-- Reconstructing the small marginal with error at most `ε` in trace
and operator norms gives a geometric bound for the cooling readout bias. -/
theorem cooling_bias {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (est : Matrix B B ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hρ : ‖traceFirst (pureState ψ)‖ ≤ 1)
    (hop : ‖est - traceFirst (pureState ψ)‖ ≤ ε)
    (htr : (est - traceFirst (pureState ψ)).traceNorm ≤ ε) (t : ℕ) :
    ‖(pureState ψ * (O ⊗ₖ (est ^ t))).trace -
      (O * traceSecond (pureState ψ) ^ (t + 1)).trace‖ ≤
      ((1 + ε) ^ t - 1) * ‖(ψᴴ * O * ψ)ᵀ‖ := by
  rw [← cooling_readout, small_obs_pair, small_obs_pair, ← Matrix.trace_sub, ← Matrix.sub_mul]
  exact (Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_traceNorm_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (moment_perturb _ _ hε hρ hop htr t) (norm_nonneg _)))

end Qatlib.Papers.PurifyLearn24.MainResults
