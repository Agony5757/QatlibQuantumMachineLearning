/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.TomographyPhaseError
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# The dimension-one case of phase-invariant tomography

In dimension one all unitary matrices represent the same unitary channel.
A fixed zero-query output has zero projective error. The other HKOT
base-layer estimates use the nonempty orthogonal sphere in higher dimension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- The fixed identity estimate has exact zero error against any unitary in dimension one. -/
theorem hkot_dimension_one_exact (Z : Matrix.unitaryGroup (Fin 1) ℂ) :
    projectiveOperatorError (1 : Matrix (Fin 1) (Fin 1) ℂ) Z.val = 0 := by
  let a := Z.val 0 0
  have hn : Normalized (ApplyGate Z.val (Ket 0)) :=
    normalized_applyGate Z.property (normalized_ket 0)
  change (∑ i : Fin 1, ‖ApplyGate Z.val (Ket 0) i‖ ^ 2) = 1 at hn
  simp only [Fin.sum_univ_one, applyGate_eq_mulVec_ket] at hn
  have ha : ‖a‖ = 1 := by
    change ‖a‖ ^ 2 = 1 at hn
    nlinarith only [hn, norm_nonneg a]
  have hne : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; norm_num)
  have hζ : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have hphase : (a⁻¹ : ℂ) • Z.val = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    exact inv_mul_cancel₀ hne
  apply le_antisymm
  · exact (projective_operator_error_le_iff _ _ _).mpr ⟨_, hζ, by rw [hphase, sub_self, norm_zero]⟩
  · obtain ⟨c, _, hc⟩ := projective_operator_error_attained (1 : Matrix (Fin 1) (Fin 1) ℂ) Z.val
    rw [← hc]
    exact norm_nonneg _

end Qatlib.Papers.AmpInvReqTang26.Reductions
