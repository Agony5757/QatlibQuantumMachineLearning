module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ApproximateVariance
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.WalshUpperVariance

open MeasureTheory
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

private abbrev QubitUnitary := Matrix.unitaryGroup (Fin 2) ℂ
private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

example [MeasurableSpace QubitUnitary] [BorelSpace QubitUnitary]
    (ν : Measure QubitUnitary) [IsProbabilityMeasure ν]
    (T T₀ : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hT : ∀ M, T M = twoCopyTwirlMeasure ν M)
    (hT₀ : ∀ M, T₀ M = twoCopyTwirlMeasure normalizedUnitaryHaar M)
    (hLo : (T - T₀).IsCompletelyPositive) (hHi : (T₀ - T).IsCompletelyPositive)
    (H G : QubitMatrix) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → QubitUnitary) (θ : ℝ) (ψ : Fin 2 → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : QubitMatrix) i j)
      (((-Complex.I) • G * (U θ : QubitMatrix)) i j) θ) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    let variance (μ : Measure QubitUnitary) :=
      (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2
    variance ν = variance normalizedUnitaryHaar := by
  intro g variance
  have h := qubit_strong_design_gradient_variance ν T T₀ hT hT₀ 0
    (by simpa using hLo) (by simpa using hHi) H G hH hG U θ ψ hU
  change (1 - 0) * variance normalizedUnitaryHaar ≤ variance ν ∧
    variance ν ≤ (1 + 0) * variance normalizedUnitaryHaar at h
  simp only [sub_zero, add_zero, one_mul] at h
  exact le_antisymm h.2 h.1

example [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)] :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    let var := fun μ : Measure (Matrix.unitaryGroup (Fin 4) ℂ) =>
      (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2
    var walshEnsemble < (5 / 8 : ℝ) * var normalizedUnitaryHaar := by
  exact two_qubit_walsh_variance_counterexample.2.2.2.2

example [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)] :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    let var := fun μ : Measure (Matrix.unitaryGroup (Fin 4) ℂ) =>
      (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2
    ∃ (ε : ℝ) (ν : Measure (Matrix.unitaryGroup (Fin 4) ℂ)),
      0 < ε ∧ ε < 1 / 100 ∧ IsProbabilityMeasure ν ∧ (1 + ε) * var normalizedUnitaryHaar < var ν := by
  obtain ⟨ε, ν, _, hp, he, _, hν, _, _, _, hvar⟩ :=
    two_qubit_walsh_upper_variance_counterexample (1 / 100) (by norm_num)
  exact ⟨ε, ν, hp, he, hν, hvar⟩

example [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    (ν : Measure (Matrix.unitaryGroup (Fin 4) ℂ)) [IsProbabilityMeasure ν]
    (hlo : ENNReal.ofReal (1 - 1 / 5) • normalizedUnitaryHaar ≤ ν)
    (hhi : ν ≤ ENNReal.ofReal (1 + 1 / 5) • normalizedUnitaryHaar)
    (H G : Matrix (Fin 4) (Fin 4) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (Fin 4) ℂ) (θ : ℝ) (ψ : Fin 4 → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (Fin 4) (Fin 4) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (Fin 4) (Fin 4) ℂ)) i j) θ) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    let var (μ : Measure (Matrix.unitaryGroup (Fin 4) ℂ)) :=
      (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2
    var ν ≤ (1 + 1 / 5) * var normalizedUnitaryHaar := by
  exact (measure_order_gradient_variance ν (1 / 5) (by norm_num) (by norm_num)
    hlo hhi H G hG U θ ψ hU).2
