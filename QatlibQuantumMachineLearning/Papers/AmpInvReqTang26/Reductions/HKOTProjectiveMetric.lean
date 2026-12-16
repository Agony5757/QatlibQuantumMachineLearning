/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.TomographyPhaseError

@[expose] public section

/-!
# Pseudometric for phase-invariant estimation

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
Definition 1.4 and Proposition 2.4, compare estimates up to global phase.
The attained operator error gives the distance on unitary estimates used
to select the central observation.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {D : ℕ}

/-- The attained projective operator error is nonnegative. -/
theorem projective_operator_error_nonneg (X Y : Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ projectiveOperatorError X Y := by
  obtain ⟨_, _, h⟩ := projective_operator_error_attained X Y
  rw [← h]
  exact norm_nonneg _

/-- A matrix has zero operator error relative to itself after phase alignment. -/
theorem projective_operator_error_self (X : Matrix (Fin D) (Fin D) ℂ) :
    projectiveOperatorError X X = 0 := by
  apply le_antisymm _ (projective_operator_error_nonneg X X)
  exact (projective_operator_error_le_iff _ _ _).2 ⟨1, by simp, by simp⟩

/-- Conjugating an aligning scalar reverses a phase-invariant comparison. -/
theorem projective_operator_error_comm (X Y : Matrix (Fin D) (Fin D) ℂ) :
    projectiveOperatorError X Y = projectiveOperatorError Y X := by
  have hrev (A B : Matrix (Fin D) (Fin D) ℂ) :
      projectiveOperatorError B A ≤ projectiveOperatorError A B := by
    obtain ⟨φ, hφ, h⟩ := projective_operator_error_attained A B
    apply (projective_operator_error_le_iff _ _ _).2
    have hstar : ‖star φ‖ = 1 := by simpa only [norm_star] using hφ
    refine ⟨star φ, hstar, ?_⟩
    have hcancel : star φ * φ = 1 := by
      rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, hφ]
      norm_num
    have heq : star φ • (A - φ • B) = star φ • A - B := by
      rw [smul_sub, smul_smul, hcancel, one_smul]
    calc
      ‖B - star φ • A‖ = ‖star φ • (A - φ • B)‖ := by rw [heq, norm_sub_rev]
      _ ≤ projectiveOperatorError A B := by rw [norm_smul, hstar, one_mul, h]
  exact le_antisymm (hrev Y X) (hrev X Y)

/-- The normalized phases in two comparisons can be composed, so their errors satisfy
the triangle inequality. -/
theorem projective_operator_error_triangle (X Y Z : Matrix (Fin D) (Fin D) ℂ) :
    projectiveOperatorError X Z ≤ projectiveOperatorError X Y + projectiveOperatorError Y Z := by
  obtain ⟨a, ha, he⟩ := projective_operator_error_attained X Y
  obtain ⟨b, hb, hf⟩ := projective_operator_error_attained Y Z
  apply (projective_operator_error_le_iff _ _ _).2
  refine ⟨a * b, by simp [ha, hb], ?_⟩
  have h := dist_triangle X (a • Y) ((a * b) • Z)
  simp only [dist_eq_norm, ← smul_smul a b Z, ← smul_sub, norm_smul, ha, one_mul, he, hf] at h
  simpa only [smul_smul] using h

/-- A scoped pseudometric on unitary matrices given by projective operator error. -/
@[instance_reducible] noncomputable def hkotProjectiveMetric (D : ℕ) : PseudoMetricSpace (Matrix.unitaryGroup (Fin D) ℂ) where
  dist U V := projectiveOperatorError U.val V.val
  dist_self U := projective_operator_error_self U.val
  dist_comm U V := projective_operator_error_comm U.val V.val
  dist_triangle U V W := projective_operator_error_triangle U.val V.val W.val

end Qatlib.Papers.AmpInvReqTang26.Reductions
