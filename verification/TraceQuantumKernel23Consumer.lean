module

import QatlibQuantumMachineLearning.Papers.TraceQuantumKernel23.TraceForm
import Mathlib.Tactic.NormNum

open QatlibQuantumMachineLearning.Papers.TraceQuantumKernel23
open Qatlib.Foundations.PureStateMath (Reg)

private noncomputable def oneQubitState (b : Bool) : MState (Reg 1) :=
  MState.pure (Ket.basis (fun _ => b))

private noncomputable def taggedState (b : Bool) : MState (Reg 1 × Bool) :=
  MState.prod (oneQubitState b) MState.uniform

example (O : OrthonormalBasis (Fin 4) ℝ (HermitianMat (Reg 1) ℂ)) :
    (traceGram O (fun _ => (1 / 2 : ℝ)) (fun b => (oneQubitState b).M)).PosSemidef :=
  traceGram_posSemidef O _ (by norm_num) _

example (O : OrthonormalBasis (Fin 4) ℝ (HermitianMat (Reg 1) ℂ)) :
    traceGram O (fun _ => (Fintype.card (Reg 1) : ℝ)⁻¹) (fun b => (oneQubitState b).M)
      false true = ((oneQubitState false).M.mat * (oneQubitState true).M.mat).trace.re :=
  traceGram_uniform_eq_fidelity O oneQubitState false true

example : projectedTraceKernel (taggedState false) (taggedState true) =
    weightedTraceKernel pauliObs (fun _ => (1 / 2 : ℝ) ^ (1 : ℕ))
      (oneQubitState false).M (oneQubitState true).M := by
  simp only [projectedTraceKernel, taggedState, MState.traceRight_prod_eq]
  exact traceFeature_eq_pauli _ _

example : projectedGaussianKernel 1
    (fun _ : Fin 1 => taggedState false) (fun _ : Fin 1 => taggedState false) = 1 := by
  rw [projectedGaussianKernel_eq_pauli]
  simp

#check @projectedTraceKernel_eq_pauli
#check @projectedTraceKernel_sum_eq_pauli
#check @projectedGaussianKernel_eq_pauli
