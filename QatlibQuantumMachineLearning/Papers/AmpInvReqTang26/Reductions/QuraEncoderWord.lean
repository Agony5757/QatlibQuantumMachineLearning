/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraEncoding

@[expose] public section

/-!
# The reversal encoder as an actual oracle word

The [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
Equation (S32), surrounds a conjugate-oracle word by known label
Fourier gates and known Weyl factors. The encoder pays the original
physical query count of the conjugate subroutine.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Concepts.CopyEvolution.Discriminate (parallel_select_mul)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

variable {D : ℕ} [NeZero D]

/-- The right Weyl factors of the encoder select operator. -/
def reversalEncoderBefore (D : ℕ) [NeZero D] :
    Matrix ((ZMod D × ZMod D) × ZMod D) ((ZMod D × ZMod D) × ZMod D) ℂ :=
  select (fun p : ZMod D × ZMod D => reversalClock (-p.1) * reversalShift p.2)

/-- The left Weyl factors of the encoder select operator. -/
def reversalEncoderAfter (D : ℕ) [NeZero D] :
    Matrix ((ZMod D × ZMod D) × ZMod D) ((ZMod D × ZMod D) × ZMod D) ℂ :=
  select (fun p : ZMod D × ZMod D => reversalClock p.1 * reversalShift p.2)

/-- The known inverse Fourier gate used on both sides of the encoder. -/
def reversalEncoderFourier (D : ℕ) [NeZero D] :
    Matrix ((ZMod D × ZMod D) × ZMod D) ((ZMod D × ZMod D) × ZMod D) ℂ :=
  TensorGate (reversalLabelFourier D)ᴴ (1 : Matrix (ZMod D) (ZMod D) ℂ)

/-- Compose the actual conjugation word with the known encoder gates. -/
def reversalEncoderWord (C : Circuit ((ZMod D × ZMod D) × ZMod D)) :
    Circuit ((ZMod D × ZMod D) × ZMod D) :=
  [.gate (reversalEncoderFourier D), .gate (reversalEncoderBefore D)] ++ C ++
    [.gate (reversalEncoderAfter D), .gate (reversalEncoderFourier D)]

/-- The encoder has the exact query count of its conjugate subroutine,
and every known added gate is unitary. -/
theorem reversal_encoder_word_cost (C : Circuit ((ZMod D × ZMod D) × ZMod D))
    (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (reversalEncoderWord C) ∧ QueryCount (reversalEncoderWord C) = QueryCount C := by
  have hb : reversalEncoderBefore D ∈ Matrix.unitaryGroup _ ℂ := by
    apply select_unitary
    intro p
    exact Submonoid.mul_mem _ (reversal_clock_unitary _) (reversal_shift_unitary _)
  have ha : reversalEncoderAfter D ∈ Matrix.unitaryGroup _ ℂ := by
    apply select_unitary
    intro p
    exact Submonoid.mul_mem _ (reversal_clock_unitary _) (reversal_shift_unitary _)
  have hF : reversalEncoderFourier D ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (reversal_label_inv_fourier_unitary D) (by simp)
  constructor
  · simp [reversalEncoderWord, hC, hF, hb, ha]
  · simp [reversalEncoderWord, queryCount_append]

/-- The encoder word realizes Equation (S32) on all input amplitudes if
its supplied forward subroutine realizes the entrywise conjugated
oracle on the data register, preserving the label register. -/
theorem reversal_encoder_word_run (U : Matrix (ZMod D) (ZMod D) ℂ)
    (C : Circuit ((ZMod D × ZMod D) × ZMod D))
    (hC : ∀ w : QState ((ZMod D × ZMod D) × ZMod D),
      Run (TensorGate 1 U) C w = TensorGate 1 (U.map star) *ᵥ w)
    (v : QState ((ZMod D × ZMod D) × ZMod D)) :
    Run (TensorGate 1 U) (reversalEncoderWord C) v = reversalEncoder U *ᵥ v := by
  have hord : TensorGate (1 : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) (U.map star) =
      select (fun _ : ZMod D × ZMod D => U.map star) := by
    ext ⟨j, m⟩ ⟨k, n⟩
    simp only [tensorGate_apply, select, Matrix.of_apply, Matrix.one_apply]
    split <;> simp_all
  have hselect : reversalEncoderAfter D *
        (TensorGate 1 (U.map star) * reversalEncoderBefore D) =
      select (fun p : ZMod D × ZMod D => reversalEncoderSelect (U.map star) p.1 p.2) := by
    simp only [reversalEncoderAfter, reversalEncoderBefore, hord, parallel_select_mul,
      reversalEncoderSelect, Matrix.mul_assoc]
  simp only [reversalEncoderWord, run_append, run_gate, run_nil, hC, ApplyGate]
  change (_ *ᵥ (_ *ᵥ (_ *ᵥ (_ *ᵥ (_ *ᵥ v))))) =
    (reversalEncoderFourier D *
      select (fun p : ZMod D × ZMod D => reversalEncoderSelect (U.map star) p.1 p.2) *
      reversalEncoderFourier D) *ᵥ v
  rw [← hselect]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
