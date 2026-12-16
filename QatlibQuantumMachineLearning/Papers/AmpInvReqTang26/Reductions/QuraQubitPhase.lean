/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitClean

@[expose] public section

/-!
# The phase convention of the five-query reversal word

The five-query branch of [QURA](https://arxiv.org/abs/2403.04704v1)
uses the ordinary input operator in each slot. The action as a
matrix for a general two-dimensional unitary is its adjoint times
the cube of its determinant. This phase is one on special unitaries.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- Each of the five ordinary forward slots contributes a phase.
The adjoint of the original oracle adds one more phase when the
output is expressed using that oracle's adjoint. -/
theorem qura_qubit_inverse_determinant_phase (X : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hX : X ∈ Matrix.unitaryGroup (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    Run (X ⊗ₖ (1 : Matrix (Bool × QuraQubitLabel) (Bool × QuraQubitLabel) ℂ))
      quraQubitCleanWord (TensorState v quraQubitCleanAncilla) =
      X.det ^ 3 • TensorState (Xᴴ *ᵥ v) quraQubitCleanAncilla := by
  obtain ⟨z, hz, U, hU, he⟩ := special_unitary_representative (by simp [ZMod.card]) X hX
  have hDet : X.det = z ^ 2 := by
    rw [he, Matrix.det_smul, ZMod.card, (Matrix.mem_specialUnitaryGroup_iff.mp hU).2, mul_one]
  have hrun := forward_word_oracle_smul
    (U ⊗ₖ (1 : Matrix (Bool × QuraQubitLabel) (Bool × QuraQubitLabel) ℂ)) quraQubitCleanWord
    z 1 (TensorState v quraQubitCleanAncilla)
  rw [one_smul, mul_one, qura_qubit_clean_word_budget.2, qura_qubit_clean_special U hU] at hrun
  have hZ : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [hDet, he, Matrix.smul_kronecker, hrun, Matrix.conjTranspose_smul, Matrix.smul_mulVec]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, TensorState]
  have hp : (z ^ 2) ^ 3 * star z = z ^ 5 := by
    rw [← pow_mul, show 2 * 3 = 5 + 1 by decide, pow_succ, mul_assoc, mul_comm z (star z), hZ, mul_one]
  calc
    _ = ((z ^ 2) ^ 3 * star z) * ((Uᴴ *ᵥ v) p.1 * quraQubitCleanAncilla p.2) := by rw [hp]
    _ = _ := by ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
