/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityReadout
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stability of the purification-assisted moment estimator

[PurifyLearn24], Appendix B.1 estimates powers of the small marginal from
its tomographic reconstruction. Replacing one factor at a time bounds the
resulting moment error for noncommuting matrices.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The trace-norm perturbation estimate of [PurifyLearn24], Eq. (B3),
before replacing the geometric bound by its linear estimate.
The tomographic estimate need not be positive or have trace one. -/
theorem moment_perturb {B : Type*} [Fintype B] [DecidableEq B]
    (ρ est : Matrix B B ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hρ : ‖ρ‖ ≤ 1) (hop : ‖est - ρ‖ ≤ ε) (htr : (est - ρ).traceNorm ≤ ε) (t : ℕ) :
    (est ^ t - ρ ^ t).traceNorm ≤ (1 + ε) ^ t - 1 := by
  have hest : ‖est‖ ≤ 1 + ε := by
    calc
      ‖est‖ = ‖ρ + (est - ρ)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖ρ‖ + ‖est - ρ‖ := norm_add_le _ _
      _ ≤ 1 + ε := add_le_add hρ hop
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : est ^ (t + 1) - ρ ^ (t + 1) =
        est * (est ^ t - ρ ^ t) + (est - ρ) * ρ ^ t := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    have hpow : ‖ρ ^ t‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos t with hz | hp
      · rw [hz, pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
      · exact (norm_pow_le' ρ hp).trans (pow_le_one₀ (norm_nonneg _) hρ)
    calc
      (est ^ (t + 1) - ρ ^ (t + 1)).traceNorm ≤
          (est * (est ^ t - ρ ^ t)).traceNorm + ((est - ρ) * ρ ^ t).traceNorm := by
        rw [hs]
        exact Matrix.traceNorm_add_le _ _
      _ ≤ ‖est‖ * (est ^ t - ρ ^ t).traceNorm + (est - ρ).traceNorm * ‖ρ ^ t‖ :=
        add_le_add (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
          (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
      _ ≤ (1 + ε) * ((1 + ε) ^ t - 1) + ε * 1 :=
        add_le_add (mul_le_mul hest ih (Matrix.traceNorm_nonneg _) (by positivity))
          (mul_le_mul htr hpow (norm_nonneg _) hε)
      _ = (1 + ε) ^ (t + 1) - 1 := by
        rw [pow_succ]
        ring

/-- Applying the same error estimate to the small-register reconstruction bounds
the error against the actual larger-register moment in [PurifyLearn24], Theorem 3
and Appendix B.1. Only the small-register estimation error enters the bound. -/
theorem estimated_moment {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ψ : Matrix A B ℂ) (est : Matrix B B ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ‖traceFirst (pureState ψ)‖ ≤ 1)
    (hop : ‖est - traceFirst (pureState ψ)‖ ≤ ε)
    (htr : (est - traceFirst (pureState ψ)).traceNorm ≤ ε) (t : ℕ) :
    ‖(est ^ (t + 1)).trace - ((traceSecond (pureState ψ)) ^ (t + 1)).trace‖ ≤
      (1 + ε) ^ (t + 1) - 1 := by
  rw [trace_moments ψ t, ← Matrix.trace_sub]
  exact (Matrix.abs_trace_le_traceNorm _).trans
    (moment_perturb (traceFirst (pureState ψ)) est hε hB hop htr (t + 1))

end Qatlib.Papers.PurifyLearn24.MainResults
