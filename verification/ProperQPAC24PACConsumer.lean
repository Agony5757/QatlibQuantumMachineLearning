module

import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACBasisReadout
import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACClassVC
import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACConfidence

open QatlibQuantumMachineLearning.Papers.ProperQPAC24

example {p : ℕ} [NeZero p] :
    (paddedPACClass (Nat.ceil (5 / (5 * (1 / 484 : ℝ))) + 5)
      (Nat.ceil (5 / (5 * (1 / 484 : ℝ)))) p).vcDim = 5 :=
  paddedPACClass_corollary43_vcDim (d := 5) (by norm_num) (by norm_num)

open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt

example {p t D : ℕ} [NeZero p]
    (q : Fin D ≃ PACBasis (corollary43CouponCount 5 (1 / 484) + 5) p t)
    (hp : corollary43PaddingTarget (corollary43CouponCount 5 (1 / 484))
      (Nat.floor ((1 / 484 : ℝ) * (corollary43CouponCount 5 (1 / 484) : ℝ))) ≤ p)
    (M : FinitePOVM (↥(couponSetChoices (corollary43CouponCount 5 (1 / 484) + 5)
      (corollary43CouponCount 5 (1 / 484)))) D)
    (h : IsPaddedProperPAC q M (1 / 484) (1 / 16)) :
    (5 * Real.log (1 / (1 / 484)) + Real.log (1 / (1 / 16))) / (32 * (1 / 484)) ≤ (t : ℝ) := by
  exact paddedPAC_two_term_lower_bound (d := 5) (by decide) (by norm_num) le_rfl
    (by norm_num) le_rfl q hp M h

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

example {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) (D : FinDist (Fin n × ZMod p))
    (hsize : (Sᶜ.card : ℝ) * Real.log 2 - Real.log (1 / 16) ≤ 1 / 484 * t) :
    MeasureProb (paddedPACCopies S D) (Finset.univ.filter (fun a : PACBasis n p t =>
      1 / 484 < ∑ x, if memorizingHypothesis Prod.fst a x ≠ paddedPACConcept S x then D.prob x else 0)) ≤ 1 / 16 :=
  improperQuantumPAC_failure_le S D le_rfl (by norm_num) (by norm_num) hsize
