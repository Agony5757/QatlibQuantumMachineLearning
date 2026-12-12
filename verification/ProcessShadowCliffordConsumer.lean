module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.CliffordMomentBound

open Qatlib.Foundations.PureStateMath (Reg)
open MeasureTheory QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- Invariance by the one-qubit axis cycle suffices for the second-moment
bound of the X feature. -/
example [MeasurableSpace (MState (Reg 1))]
    (μ : Measure (MState (Reg 1))) [IsProbabilityMeasure μ]
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) μ μ)
    (hMeas : ∀ p : Fin 1 → Fin 4, AEMeasurable (pauliStateFeature p) μ) :
    (∫ ρ, (pauliStateFeature (localPauli 1) ρ)^2 ∂μ) ≤ (2/3 : ℝ) := by
  have hWeight : pauliWeight (localPauli 1) = 1 := by
    simp [pauliWeight, localPauli]
  simpa only [hWeight, pow_one] using clifford_pauli_moment_le μ hCycle hMeas (localPauli 1)
