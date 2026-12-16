/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Statistics.BornMetrics.FiniteStats.MetricCore

@[expose] public section

/-!
# Normalized trace readout from unitary tomography

[TangWright2025], Section 1.1, observes that learning the unitary channel also
estimates the magnitude of its normalized trace. This module gives the
postprocessing error bound for an estimated matrix with an arbitrary global phase.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The target statistic is the magnitude of the trace divided by the dimension. -/
noncomputable def normalizedTraceMagnitude {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  ‖X.trace‖ / (D : ℝ)

/-- The norm of a diagonal entry is at most the matrix operator norm. -/
private theorem diagonal_le_operator {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
    ‖A i i‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ (Fin D) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have h := Matrix.l2_opNorm_mulVec A e
  have hcoord := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin D) ℂ).symm (A *ᵥ e)) i
  have ha : ((EuclideanSpace.equiv (Fin D) ℂ).symm (A *ᵥ e)).ofLp i = A i i := by
    simp [e]
  rw [he, mul_one] at h
  simpa only [ha] using hcoord.trans h

/-- Dividing the trace magnitude by the dimension gives a Lipschitz statistic with
constant one for the operator norm. -/
theorem normalized_trace_operator_error {D : ℕ} (hD : 0 < D)
    (X Y : Matrix (Fin D) (Fin D) ℂ) :
    |normalizedTraceMagnitude X - normalizedTraceMagnitude Y| ≤ ‖X - Y‖ := by
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have htrace (A : Matrix (Fin D) (Fin D) ℂ) : ‖A.trace‖ ≤ (D : ℝ) * ‖A‖ := by
    unfold Matrix.trace
    calc
      ‖∑ i : Fin D, A i i‖ ≤ ∑ i : Fin D, ‖A i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin D, ‖A‖ := Finset.sum_le_sum (fun i _ => diagonal_le_operator A i)
      _ = _ := by simp [nsmul_eq_mul]
  unfold normalizedTraceMagnitude
  rw [← sub_div, abs_div, abs_of_pos hDreal]
  apply (div_le_iff₀ hDreal).mpr
  calc
    |‖X.trace‖ - ‖Y.trace‖| ≤ ‖(X - Y).trace‖ := by
      rw [Matrix.trace_sub]
      exact abs_norm_sub_norm_le _ _
    _ ≤ (D : ℝ) * ‖X - Y‖ := htrace _
    _ = _ := mul_comm _ _

/-- The normalized trace magnitude is unchanged by an unknown global phase. -/
theorem normalized_trace_phase {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℂ) (φ : ℂ)
    (hφ : ‖φ‖ = 1) :
    normalizedTraceMagnitude (φ • Y) = normalizedTraceMagnitude Y := by
  simp [normalizedTraceMagnitude, Matrix.trace_smul, hφ]

/-- Every phase-aligned matrix estimate immediately gives a trace estimate with the same error. -/
theorem tomography_trace_readout {D : ℕ} (hD : 0 < D) (X Y : Matrix (Fin D) (Fin D) ℂ)
    (φ : ℂ) (hφ : ‖φ‖ = 1) (δ : ℝ) (hClose : ‖X - φ • Y‖ ≤ δ) :
    |normalizedTraceMagnitude Y - normalizedTraceMagnitude X| ≤ δ := by
  rw [abs_sub_comm, ← normalized_trace_phase Y φ hφ]
  exact (normalized_trace_operator_error hD X (φ • Y)).trans hClose

end Qatlib.Papers.AmpInvReqTang26.Reductions
