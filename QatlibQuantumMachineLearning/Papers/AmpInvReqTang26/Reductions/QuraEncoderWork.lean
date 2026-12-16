/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ConjugatePort
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InverseSpectator
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraEncoderWord

@[expose] public section

/-!
# The exact reversal encoder with its private work register

The encoder of [QURA](https://arxiv.org/abs/2403.04704v1),
Equation (S32), uses the antisymmetric implementation of the
conjugate representation. All unknown calls use the data port
in the forward direction, and the work register is restored.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select_unitary)
open Qatlib.Concepts.GateVocabulary.GateVocab
  (relabelCircuit relabelCircuit_legality_resources run_relabelCircuit_readout)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState)
open Qatlib.Foundations.QueryWordCore.Circuit

/-- On the encoder data and two label registers, the exact QURA encoder
takes D-1 ordinary forward queries, with the private work restored for
any vector on the data and labels, including entangled vectors. -/
theorem reversal_encoder_forward_word (n : ℕ) :
    let I := ZMod (n + 2)
    let J := (I × I) × I
    let A := Fin n → Fin (n + 2)
    let anc : QState A := Ket (fun _ => 0)
    ∃ C : Circuit (J × A), IsUnitaryCircuit C ∧ QueryCount C = n + 1 ∧
      ∀ (U : Matrix I I ℂ), U ∈ Matrix.specialUnitaryGroup I ℂ → ∀ v : QState J,
        Run (TensorGate (TensorGate (1 : Matrix (I × I) (I × I) ℂ) U) (1 : Matrix A A ℂ))
          C (TensorState v anc) = TensorState (reversalEncoder U *ᵥ v) anc := by
  let D := n + 2
  let I := ZMod D
  let L := I × I
  let J := L × I
  let A := Fin n → Fin (n + 2)
  let anc : QState A := Ket (fun _ => 0)
  obtain ⟨C, hC, hCount, hRun⟩ := conjugate_forward_port n (I := I) (ZMod.finEquiv (n + 2)).toEquiv
  let e : L × (I × A) ≃ J × A := (Equiv.prodAssoc L I A).symm
  let C' := relabelCircuit e (attachSpectator L C)
  have hTransport := relabelCircuit_legality_resources e (attachSpectator L C)
  have hC' : IsUnitaryCircuit C' := hTransport.1.mpr (attach_spectator_unitary C hC)
  have hCount' : QueryCount C' = n + 1 :=
    hTransport.2.1.trans ((attach_spectator_query_count C).trans hCount)
  let F := reversalEncoderFourier D
  let B := reversalEncoderBefore D
  let E := reversalEncoderAfter D
  have hF : F ∈ Matrix.unitaryGroup J ℂ :=
    tensorGate_unitary (reversal_label_inv_fourier_unitary D) (by simp)
  have hB : B ∈ Matrix.unitaryGroup J ℂ := by
    apply select_unitary
    intro p
    exact Submonoid.mul_mem _ (reversal_clock_unitary _) (reversal_shift_unitary _)
  have hE : E ∈ Matrix.unitaryGroup J ℂ := by
    apply select_unitary
    intro p
    exact Submonoid.mul_mem _ (reversal_clock_unitary _) (reversal_shift_unitary _)
  let G (M : Matrix J J ℂ) := TensorGate M (1 : Matrix A A ℂ)
  have hUnitary (M : Matrix J J ℂ) (hM : M ∈ Matrix.unitaryGroup J ℂ) :
      G M ∈ Matrix.unitaryGroup (J × A) ℂ := tensorGate_unitary hM (by simp)
  refine ⟨[.gate (G F), .gate (G B)] ++ C' ++ [.gate (G E), .gate (G F)], ?_, ?_, ?_⟩
  · simp [hC']
    exact ⟨hUnitary F hF, hUnitary B hB, hUnitary E hE, hUnitary F hF⟩
  · simp [queryCount_append, hCount']
  · intro U hU v
    let X := G (TensorGate (1 : Matrix L L ℂ) U)
    let M := TensorGate (1 : Matrix L L ℂ) (U.map star)
    have hMiddle (w : QState J) :
        Run X C' (TensorState w anc) = TensorState (M *ᵥ w) anc := by
      let input : QState (L × (I × A)) := fun p => w (p.1, p.2.1) * anc p.2.2
      have hOracle : relabelGate e (TensorGate (1 : Matrix L L ℂ)
          (TensorGate U (1 : Matrix A A ℂ))) = X := by
        ext ⟨⟨r, i⟩, a⟩ ⟨⟨s, j⟩, b⟩
        change (1 : Matrix L L ℂ) r s * (U i j * (1 : Matrix A A ℂ) a b) =
          ((1 : Matrix L L ℂ) r s * U i j) * (1 : Matrix A A ℂ) a b
        exact (mul_assoc _ _ _).symm
      have ht := (run_relabelCircuit_readout e (TensorGate (1 : Matrix L L ℂ)
        (TensorGate U (1 : Matrix A A ℂ))) (attachSpectator L C) input ∅).1
      rw [hOracle] at ht
      change Run X C' (TensorState w anc) = _ at ht
      rw [ht]
      funext ⟨⟨r, i⟩, a⟩
      have hslice := attach_spectator_run_slice (TensorGate U (1 : Matrix A A ℂ)) C input r
      have hclean := hRun U hU (fun j => w (r, j))
      change (fun q => Run (TensorGate (1 : Matrix L L ℂ) (TensorGate U (1 : Matrix A A ℂ)))
        (attachSpectator L C) input (r, q)) =
        Run (TensorGate U (1 : Matrix A A ℂ)) C (TensorState (fun j => w (r, j)) anc) at hslice
      rw [hclean] at hslice
      have hKnown := congrFun (spectator_gate_slice (U.map star) w r) i
      exact (congrFun hslice (i, a)).trans (by
        change ((U.map star) *ᵥ (fun j => w (r, j))) i * anc a = (M *ᵥ w) (r, i) * anc a
        exact congrArg (· * anc a) hKnown.symm)
    have hGate (V : Matrix J J ℂ) (w : QState J) :
        ApplyGate (G V) (TensorState w anc) = TensorState (V *ᵥ w) anc := by
      simpa only [G, ApplyGate, Matrix.one_mulVec] using
        applyGate_tensorGate V (1 : Matrix A A ℂ) w anc
    have hEnc := reversal_encoder_word_run U [.gate M] (fun _ => rfl) v
    simp only [reversalEncoderWord, run_append, run_gate, run_nil, ApplyGate] at hEnc
    change Run X _ (TensorState v anc) = _
    simp only [run_append, run_gate, run_nil, hGate, hMiddle]
    rw [← hEnc]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
