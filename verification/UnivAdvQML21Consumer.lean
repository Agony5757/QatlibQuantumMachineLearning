module

import QatlibQuantumMachineLearning.Papers.UnivAdvQML21.HaarSpaceAndQNFLEndToEnd

/-! Ordinary consumer for `UnivAdvQML21` end-to-end obligation closure (`arXiv:2102.07788v1`). -/

set_option autoImplicit false

namespace UnivAdvQML21EndToEndConsumer

open MeasureTheory QatlibQuantumMachineLearning.Papers.UnivAdvQML21
open scoped Matrix

example {d : ℕ} (W A B : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnitaryMat W) :
    normalizedHSDist (W * A * Wᴴ) (W * B * Wᴴ) = normalizedHSDist A B :=
  (su_d_group_and_hilbert_schmidt_invariance.2.1 W A B hW).2.2.1

example {X : Type} [PseudoMetricSpace X] {ι : Type} (E : ι → Set X) (ε : ℝ) (x : X)
    (hx : x ∈ metricThickening (⋂ i, E i) ε) :
    x ∈ ⋂ i, metricThickening (E i) ε :=
  (shared_perturbation_vs_neighborhood_intersection.1 E ε x).2.2 hx

example :
    halfTraceDistSq (basisKet (0 : Fin 2)) (basisKet (1 : Fin 2)) = 1 ∧
    fullTraceNormSq (basisKet (0 : Fin 2)) (basisKet (1 : Fin 2)) = 4 :=
  eqS12_half_trace_convention_and_integral_eqS15.1

example {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (ν_T : Measure T) [IsProbabilityMeasure ν_T]
    (ν_S : Measure S) [IsProbabilityMeasure ν_S]
    {d d₀ N : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀)
    (R μ_E : T → S → ℝ)
    (hS15_pt : ∀ t s, R t s ≤ μ_E t s + ((d₀ - 1) / d₀) * (1 - μ_E t s))
    (hIntR_S : ∀ t, Integrable (fun s => R t s) ν_S)
    (hIntM_S : ∀ t, Integrable (fun s => μ_E t s) ν_S)
    (hIntR_T : Integrable (fun t => ∫ s, R t s ∂ν_S) ν_T)
    (hIntM_T : Integrable (fun t => ∫ s, μ_E t s ∂ν_S) ν_T)
    (hLemmaB1 : 1 - (N ^ 2 + d + 1) / (d * (d + 1)) ≤ ∫ t, (∫ s, R t s ∂ν_S) ∂ν_T) :
    1 - (d₀ / (d * (d + 1))) * (N ^ 2 + d + 1) ≤ ∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T :=
  eqS16_integrated_qnfl_risk_lower_bound ν_T ν_S hd hd₀ R μ_E hS15_pt
    hIntR_S hIntM_S hIntR_T hIntM_T hLemmaB1

end UnivAdvQML21EndToEndConsumer
