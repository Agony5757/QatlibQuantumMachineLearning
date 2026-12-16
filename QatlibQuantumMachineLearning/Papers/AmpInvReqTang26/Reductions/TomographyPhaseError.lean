/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Statistics.BornMetrics.FiniteStats.MetricCore
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Phase-aligned operator error for unitary estimates

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1),
Definition 1.4, measures operator error after optimizing over global phase.
Compactness of the unit circle makes the minimum attainable, so the
readout can use an exact phase-alignment witness without changing the error.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

open scoped Matrix.Norms.L2Operator

/-- The operator norm distance minimized over a phase on the second matrix. -/
noncomputable def projectiveOperatorError {D : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  sInf ((fun φ : ℂ => ‖X - φ • Y‖) '' Metric.sphere 0 1)

/-- The minimum error is attained by a phase of norm one. -/
theorem projective_operator_error_attained {D : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ‖X - φ • Y‖ = projectiveOperatorError X Y := by
  let f (φ : ℂ) := ‖X - φ • Y‖
  have hS : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hc : Continuous f := (continuous_const.sub (continuous_id.smul continuous_const)).norm
  obtain ⟨φ, hφ, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hS hc.continuousOn
  refine ⟨φ, by simpa [Metric.mem_sphere] using hφ, ?_⟩
  change f φ = sInf (f '' Metric.sphere 0 1)
  apply le_antisymm
  · apply le_csInf (hS.image f)
    rintro _ ⟨z, hz, rfl⟩
    exact hmin hz
  · have hmem : f φ ∈ f '' Metric.sphere 0 1 := ⟨φ, hφ, rfl⟩
    apply csInf_le _ hmem
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg _

/-- An achieved error bound is equivalent to a concrete phase-aligned error bound. -/
theorem projective_operator_error_le_iff {D : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :
    projectiveOperatorError X Y ≤ δ ↔ ∃ φ : ℂ, ‖φ‖ = 1 ∧ ‖X - φ • Y‖ ≤ δ := by
  constructor
  · intro h
    obtain ⟨φ, hφ, heq⟩ := projective_operator_error_attained X Y
    exact ⟨φ, hφ, heq.trans_le h⟩
  · rintro ⟨φ, hφ, hle⟩
    refine le_trans (csInf_le ?_ ?_) hle
    · refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact norm_nonneg _
    · exact ⟨φ, by simpa [Metric.mem_sphere] using hφ, rfl⟩

end Qatlib.Papers.AmpInvReqTang26.Reductions
