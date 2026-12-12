module

import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponLearner

open Finset Matrix
open QatlibQuantumMachineLearning.Papers.ProperQPAC24
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability

/-- The cancellation count works over composite padding, as required by the paper. -/
example : 4 * (univ.filter (fun x : Fin 2 → ZMod 4 => (∑ j, x j) = 0)).card = 4 ^ 2 :=
  card_padding_zero_sum_mul univ univ_nonempty

example : (paddedSector (p := 2) (t := 1) ({0} : Finset (Fin 2)) 0).Nonempty ∧
    canonicalSector (n := 2) (p := 2) (t := 1) 0 = ∅ :=
  ⟨paddedSector_zero_nonempty _ (singleton_nonempty _), canonicalSector_zero_eq_empty (by decide)⟩

example (fallback : PadBasis 2 2 1) :
    (paddingFourier * paddedEnsemble ({0} : Finset (Fin 2)) * paddingFourierᴴ -
      paddedApprox fallback {0}).traceNorm / 2 ≤ Real.sqrt (1 / 2) := by
  simpa using paddedApprox_trace_distance fallback {0} (singleton_nonempty _)

#check paddedApprox_eq_classical_draw
#check paddedApprox_outcome_prob_eq_classical_draw
#check paddedApprox_test_gap_le

example (e : Fin 4 ≃ PadBasis 2 2 1) (fallback : PadBasis 2 2 1) (E : FinitePOVM Bool 4) :
    testGap
      (povmRecordLaw E _ (paddedEnsemble_density_on_fin e fallback {0} (singleton_nonempty _)))
      (povmRecordLaw (paddedFourierPOVM e E) _
        (paddedApprox_density_on_fin e fallback {0} (singleton_nonempty _))) id ≤ Real.sqrt (1 / 2) := by
  simpa using paddedApprox_unrotated_test_gap_le e fallback {0} (singleton_nonempty _)
    E id

example (fallback : PadBasis 2 2 0) :
    paddedApprox fallback ({0} : Finset (Fin 2)) =
      paddingFourier * paddedEnsemble ({0} : Finset (Fin 2)) * paddingFourierᴴ :=
  paddedApprox_eq_rotated_zero_samples fallback {0}

example {p : ℕ} [NeZero p] (e : Fin 1 ≃ PadBasis 25 p 0) (fallback : PadBasis 25 p 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (20 : ℝ) ^ qpccLowerBound 20 1 δ / δ ^ 2 ≤ p)
    (E : FinitePOVM (↥(couponSetChoices 25 20)) 1)
    (hsuccess : 1 - δ ≤ paddedQuantumCouponSuccess e fallback 1 (by decide) E) :
    qpccLowerBound 20 1 δ ≤ 0 := by
  simpa using paddedQuantumCoupon_lower_bound_all e fallback (by decide) (by decide)
    (by decide) hδ hδ4 hp E hsuccess
