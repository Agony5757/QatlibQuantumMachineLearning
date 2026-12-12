module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ProbabilityMoments

open MeasureTheory QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix

/-- The continuous-ensemble result accepts the actual constant unitary
ansatz with zero generator and returns the corresponding variance. -/
example {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)]
    (μ : Measure (Matrix.unitaryGroup N ℂ)) [IsProbabilityMeasure μ]
    (hFirst : MatchesFirstMomentMeasure μ) (hSecond : MatchesSecondMomentMeasure μ)
    (H : Matrix N N ℂ) (hH : H.IsHermitian)
    (V : Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∫ v, (deriv (fun _ : ℝ => learningCost H (pureDensity ψ) V v) θ) ^ 2 ∂μ) -
        (∫ v, deriv (fun _ : ℝ => learningCost H (pureDensity ψ) V v) θ ∂μ) ^ 2 = 0 := by
  have hDeriv (i j : N) : HasDerivAt (fun _ : ℝ => (V : Matrix N N ℂ) i j)
      (((-Complex.I) • (0 : Matrix N N ℂ) * (V : Matrix N N ℂ)) i j) θ := by
    simpa using hasDerivAt_const θ ((V : Matrix N N ℂ) i j)
  have h := measure_design_gradient_variance μ hFirst hSecond H 0 hH
    Matrix.isHermitian_zero (fun _ => V) θ ψ hψ hDeriv
  calc
    _ = 2 * traceCoefficient H * generatorVariance 0 ((V : Matrix N N ℂ).mulVec ψ) := h
    _ = 0 := by simp [generatorVariance]
