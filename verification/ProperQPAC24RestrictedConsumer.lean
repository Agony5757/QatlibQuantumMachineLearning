module

import QatlibQuantumMachineLearning.Papers.ProperQPAC24.RestrictedCouponUniverse

open QatlibQuantumMachineLearning.Papers.ProperQPAC24
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt

example (S : Finset (Fin 3)) :
    (paddedEnsemble (p := 2) (t := 1) (S.map (Fin.castAddEmb 2))).submatrix
      (paddedBasisEmbedding (Fin.castAddEmb 2)) (paddedBasisEmbedding (Fin.castAddEmb 2)) =
        paddedEnsemble S :=
  paddedEnsemble_submatrix_prefix S

example {p t d : ℕ} [NeZero p] (e : Fin d ≃ PadBasis 21 p t)
    (fallback : PadBasis 21 p t) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (15 : ℝ) ^ qpccLowerBound 15 1 δ / δ ^ 2 ≤ p)
    (M : FinitePOVM (↥(couponSetChoices 21 15)) d)
    (hsuccess : ∀ S : ↥(couponSetChoices 21 15),
      1 - δ ≤ paddedCouponSuccessAt e fallback 1 S.val (couponChoice_nonempty (by decide) S) M) :
    qpccLowerBound 15 1 δ ≤ (t : ℝ) :=
  paddedQuantumCoupon_lower_bound_of_le e fallback (by decide) (by decide) (by decide) hδ hδ4
    hp M hsuccess

example {p d : ℕ} [NeZero p] (e : Fin d ≃ PadBasis 21 p 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (15 : ℝ) ^ qpccLowerBound 15 1 δ / δ ^ 2 ≤ p)
    (M : FinitePOVM (↥(couponSetChoices 21 15)) d)
    (hsuccess : ∀ (S : ↥(couponSetChoices 21 15)) (f : Fin 21 → ZMod p),
      1 - δ ≤ paddedCouponSuccessForPadding e 1 S.val (couponChoice_nonempty (by decide) S) f M) :
    qpccLowerBound 15 1 δ ≤ 0 := by
  simpa only [Nat.cast_zero] using
    paddedQuantumCoupon_lower_bound_of_pointwise_success e (by decide) (by decide) (by decide)
      hδ hδ4 hp M hsuccess
