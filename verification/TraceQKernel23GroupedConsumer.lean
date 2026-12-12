module

import QatlibQuantumMachineLearning.Papers.TraceQKernel23.GroupedSupport

open QatlibQuantumMachineLearning.Papers.TraceQKernel23
open Qatlib.Foundations.PureStateMath (Reg)

example (ρ σ : MState (Reg 2)) :
    subsystemKernelSum 1 ρ σ =
      weightedTraceKernel pauliObs (groupedPauliWeight 1) ρ.M σ.M :=
  subsystemKernelSum_eq_grouped 1 ρ σ

example (ρ σ : MState (Reg 3)) :
    subsystemKernelSum 3 ρ σ = traceFeature ρ.M σ.M := subsystemKernelSum_full ρ σ

example (ρ : MState (Reg 2)) (a : Fin ({0} : Finset (Fin 2)).card → Fin 4) :
    traceFeature (pauliObs a) (subsystemReducedState {0} ρ).M =
      traceFeature (pauliObs (subsystemWordExtension {0} a)) ρ.M := by
  exact subsystemTraceFeature_eq_global _ _ _

example : (∑ a : Fin 2 → Fin 4, groupedPauliWeight 1 a ^ 2) = 5 / 4 :=
  groupedPauliWeight_two_one

example (ρ σ : MState (Reg 4)) :
    subsystemKernelSum 2 ρ σ =
      (2 ^ 2 * Real.sqrt (Nat.choose 4 2))⁻¹ *
        ∑ H ∈ Finset.range (2+1), Real.sqrt ((Nat.choose 4 H * 3^H : ℕ) : ℝ) *
          ((4-H).choose (2-H) : ℝ) * bodyPauliKernel H ρ σ :=
  subsystemKernelSum_eq_body (by decide) ρ σ
