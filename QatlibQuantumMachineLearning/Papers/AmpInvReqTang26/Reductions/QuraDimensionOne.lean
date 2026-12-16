/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversePhaseTransport
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraInverseWord

@[expose] public section

/-!
# The one-dimensional case of unitary reversal

The count in [QURA](https://arxiv.org/abs/2403.04704v1),
Theorem 1, is zero in dimension one. Every unitary operator
there acts only by a phase, and the empty word implements
its inverse channel exactly.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- The formula for the original query count gives zero in dimension one. -/
theorem qura_one_dimensional_budget : quraQueryBudget 1 = 0 := by
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hratio : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp
  simp [quraQueryBudget, quraAdvance, Real.arcsin_one, hratio, Nat.ceil_one]

/-- On the one-dimensional input, the empty word implements the
unitary inverse channel, with a common phase on all vectors. -/
theorem qura_one_dimensional_inverse (X : Matrix (ZMod 1) (ZMod 1) ℂ)
    (hX : X ∈ Matrix.unitaryGroup _ ℂ) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState (ZMod 1),
      Run (X ⊗ₖ (1 : Matrix Unit Unit ℂ)) ([] : Circuit (ZMod 1 × Unit))
        (TensorState v (Ket ())) = φ • TensorState (Xᴴ *ᵥ v) (Ket ()) := by
  have hSpecial (U : Matrix (ZMod 1) (ZMod 1) ℂ)
      (hU : U ∈ Matrix.specialUnitaryGroup _ ℂ) (v : QState (ZMod 1)) :
      Run (U ⊗ₖ (1 : Matrix Unit Unit ℂ)) ([] : Circuit (ZMod 1 × Unit))
        (TensorState v (Ket ())) = TensorState (Uᴴ *ᵥ v) (Ket ()) := by
    have hEntry : U default default = 1 :=
      (Matrix.det_unique U).symm.trans (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
    have hOne : U = 1 := by
      ext i j
      rw [Subsingleton.elim i default, Subsingleton.elim j default, hEntry, Matrix.one_apply_eq]
    simp [hOne]
  exact special_unitary_inverse_transport (by simp) [] (Ket ()) hSpecial X hX

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
