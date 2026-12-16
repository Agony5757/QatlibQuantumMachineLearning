/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.ParallelQSVT
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Weyl operators and the shifted reversal decoder

The [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
Appendix A, uses two Weyl-select families. This module proves the
transpose identity of Lemma S1 and realizes the shifted decoder
of Equation (S7) by a single ordinary forward oracle query.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Concepts.CopyEvolution.Discriminate (parallel_select_mul)
open Qatlib.Concepts.QuditTeleport.TeleportCore (sum_stdAddChar_mul)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

variable {D : ℕ} [NeZero D]

/-- The clock factor with exponent `j` in the Weyl basis. -/
def reversalClock (j : ZMod D) : Matrix (ZMod D) (ZMod D) ℂ :=
  diagonal (fun i => ZMod.stdAddChar (j * i))

/-- The shift factor with exponent `k`, sending basis label `i` to `i+k`. -/
def reversalShift (k : ZMod D) : Matrix (ZMod D) (ZMod D) ℂ :=
  of (fun m n => if m = n + k then 1 else 0)

/-- A clock factor is unitary because each additive character has norm one. -/
theorem reversal_clock_unitary (j : ZMod D) :
    reversalClock j ∈ Matrix.unitaryGroup (ZMod D) ℂ :=
  diagonal_mem_unitaryGroup _ (fun i => ZMod.stdAddChar.norm_apply (j * i))

/-- A cyclic shift is a unitary permutation on the residue labels. -/
theorem reversal_shift_unitary (k : ZMod D) :
    reversalShift k ∈ Matrix.unitaryGroup (ZMod D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext m n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reversalShift, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  simp

/-- The select block of Equation (S6), with `V` in the queried slot. -/
def reversalEncoderSelect (V : Matrix (ZMod D) (ZMod D) ℂ) (j k : ZMod D) :
    Matrix (ZMod D) (ZMod D) ℂ :=
  reversalClock j * reversalShift k * V * (reversalClock (-j) * reversalShift k)

/-- The select block of Equation (S7), with `U` in the queried slot. -/
def reversalDecoderSelect (U : Matrix (ZMod D) (ZMod D) ℂ) (j k : ZMod D) :
    Matrix (ZMod D) (ZMod D) ℂ :=
  reversalShift (-j) * reversalClock (-k) * U * (reversalShift (-j) * reversalClock k)

/-- Left multiplication by a shift moves the row backwards by the shift. -/
private theorem reversal_shift_mul_apply (V : Matrix (ZMod D) (ZMod D) ℂ) (k m n : ZMod D) :
    (reversalShift k * V) m n = V (m - k) n := by
  have he (r : ZMod D) : m = r + k ↔ r = m - k := by
    constructor <;> intro h <;> rw [h] <;> abel
  simp [Matrix.mul_apply, reversalShift, ite_mul, he]

/-- Right multiplication by a shift advances the column by the shift. -/
private theorem reversal_mul_shift_apply (V : Matrix (ZMod D) (ZMod D) ℂ) (k m n : ZMod D) :
    (V * reversalShift k) m n = V m (n + k) := by
  simp [Matrix.mul_apply, reversalShift, mul_ite]

/-- A Weyl block has the shifted entry and one linear character in the clock label. -/
theorem reversal_encoder_select_apply (V : Matrix (ZMod D) (ZMod D) ℂ) (j k m n : ZMod D) :
    reversalEncoderSelect V j k m n =
      ZMod.stdAddChar ((m - n - k) * j) * V (m - k) (n + k) := by
  have he : reversalEncoderSelect V j k =
      reversalClock j * (reversalShift k * V) * reversalClock (-j) * reversalShift k := by
    simp only [reversalEncoderSelect, Matrix.mul_assoc]
  rw [he, reversal_mul_shift_apply]
  unfold reversalClock
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, reversal_shift_mul_apply]
  rw [show (m - n - k) * j = j * m + -j * (n + k) by ring, AddChar.map_add_eq_mul]
  ring

/-- A shifted decoder block has the two shifted indices of its ordinary oracle. -/
theorem reversal_decoder_select_apply (U : Matrix (ZMod D) (ZMod D) ℂ) (j k m n : ZMod D) :
    reversalDecoderSelect U j k m n =
      ZMod.stdAddChar ((n - m - j) * k) * U (m + j) (n - j) := by
  have he : reversalDecoderSelect U j k =
      reversalShift (-j) * (reversalClock (-k) * (U * reversalShift (-j) * reversalClock k)) := by
    simp only [reversalDecoderSelect, Matrix.mul_assoc]
  rw [he, reversal_shift_mul_apply]
  unfold reversalClock
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, reversal_mul_shift_apply]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  rw [show (n - m - j) * k = -k * (m + j) + k * n by ring, AddChar.map_add_eq_mul]
  ring

/-- Lemma S1. The normalized sum of Weyl blocks equals matrix transpose. -/
theorem reversal_weyl_sum_transpose (V : Matrix (ZMod D) (ZMod D) ℂ) :
    (D : ℂ)⁻¹ • ∑ k : ZMod D, ∑ j : ZMod D, reversalEncoderSelect V j k = Vᵀ := by
  ext m n
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.transpose_apply,
    reversal_encoder_select_apply, ← Finset.sum_mul, sum_stdAddChar_mul, ite_mul, zero_mul]
  have he (k : ZMod D) : m - n - k = 0 ↔ k = m - n := by
    rw [sub_eq_zero, eq_comm]
  simp_rw [he]
  rw [Finset.sum_ite_eq' _ _ (fun k => (D : ℂ) * V (m - k) (n + k))]
  simp only [Finset.mem_univ, ite_true]
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hm : m - (m - n) = n := by abel
  have hn : n + (m - n) = m := by abel
  rw [hm, hn, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The two known controlled Weyl products of the shifted decoder. -/
def reversalDecoderWord (D : ℕ) [NeZero D] :
    Circuit ((ZMod D × ZMod D) × ZMod D) :=
  [.gate (select (fun p : ZMod D × ZMod D => reversalShift (-p.1) * reversalClock p.2)),
   .query,
   .gate (select (fun p : ZMod D × ZMod D => reversalShift (-p.1) * reversalClock (-p.2)))]

/-- The fixed gates of the decoder are unitary, and the decoder uses
exactly one forward call to the original data oracle. -/
theorem reversal_decoder_word_cost (D : ℕ) [NeZero D] :
    IsUnitaryCircuit (reversalDecoderWord D) ∧ QueryCount (reversalDecoderWord D) = 1 := by
  refine ⟨?_, rfl⟩
  unfold reversalDecoderWord
  simp only [isUnitaryCircuit_gate, isUnitaryCircuit_query, isUnitaryCircuit_nil,
    and_true]
  constructor <;> apply select_unitary <;> intro p <;>
    exact Submonoid.mul_mem _ (reversal_shift_unitary _) (reversal_clock_unitary _)

/-- The decoder word actually realizes the exact select matrix of Equation (S7). -/
theorem reversal_decoder_word_run (U : Matrix (ZMod D) (ZMod D) ℂ)
    (v : QState ((ZMod D × ZMod D) × ZMod D)) :
    Run (TensorGate (1 : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) U)
      (reversalDecoderWord D) v =
      (select (fun p : ZMod D × ZMod D => reversalDecoderSelect U p.1 p.2)) *ᵥ v := by
  have hord :
      TensorGate (1 : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) U =
        select (fun _ : ZMod D × ZMod D => U) := by
    ext ⟨j,m⟩ ⟨k,n⟩
    simp only [tensorGate_apply, select, Matrix.of_apply, Matrix.one_apply]
    split <;> simp_all
  simp only [reversalDecoderWord, run_gate, run_query, run_nil, ApplyGate,
    Matrix.mulVec_mulVec, hord, parallel_select_mul, reversalDecoderSelect, Matrix.mul_assoc]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
