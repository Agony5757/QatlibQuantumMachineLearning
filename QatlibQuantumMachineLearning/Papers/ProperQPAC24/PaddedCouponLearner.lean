module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.ClassicalCouponLearner
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponLowerBound
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponMeasurement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The quantum padded coupon learner

A proper learner observes the original padded coupon states and returns a size-`k` subset.
The signature simulation induces a stochastic classical rule by averaging its outcome law over
an independent padding word. The comparison applies to the same success event on both learners.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset Matrix
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability

/-- A simulated learner's guess law is the average of the transported measurement over uniform
padding words. It depends on the observed coupon word and never on the unknown hidden set. -/
noncomputable def paddedClassicalGuess {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (E : FinitePOVM (↥(couponSetChoices n k)) d) (w : Fin t → Fin n) (G : Finset (Fin n)) : ℝ :=
  if hG : G ∈ couponSetChoices n k then
    (∑ x : Fin t → ZMod p, (povmRecordLaw (paddedFourierPOVM e E) _
      (paddedSignature_density_on_fin e fallback (modularSignature (w, x)))).prob ⟨G, hG⟩) /
        (p : ℝ) ^ t
  else 0

/-- Every classical guess mass produced by the simulator is nonnegative. -/
theorem paddedClassicalGuess_nonneg {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (E : FinitePOVM (↥(couponSetChoices n k)) d) (w : Fin t → Fin n) (G : Finset (Fin n))
    (hG : G ∈ couponSetChoices n k) : 0 ≤ paddedClassicalGuess e fallback E w G := by
  rw [paddedClassicalGuess, dite_eq_left hG]
  exact div_nonneg (sum_nonneg fun x _ =>
    (povmRecordLaw (paddedFourierPOVM e E) _
      (paddedSignature_density_on_fin e fallback (modularSignature (w, x)))).nonneg _) (by positivity)

/-- The simulator returns a probability distribution over size-`k` guesses. -/
theorem paddedClassicalGuess_sum_one {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (E : FinitePOVM (↥(couponSetChoices n k)) d) (w : Fin t → Fin n) :
    (∑ G ∈ couponSetChoices n k, paddedClassicalGuess e fallback E w G) = 1 := by
  classical
  rw [← Finset.sum_coe_sort]
  simp only [paddedClassicalGuess, dite_eq_left (Subtype.property _)]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [(povmRecordLaw (paddedFourierPOVM e E) _
    (paddedSignature_density_on_fin e fallback (modularSignature (w, _)))).sum_one]
  simp [ZMod.card]

private theorem comparison_prob_eq_couponWord_sum {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (S : Finset (Fin n))
    (hS : S.Nonempty) (E : FinitePOVM (↥(couponSetChoices n k)) d)
    (G : ↥(couponSetChoices n k)) :
    (povmRecordLaw (paddedFourierPOVM e E) _ (paddedApprox_density_on_fin e fallback S hS)).prob G =
      ((S.card : ℝ) ^ t)⁻¹ * ∑ w ∈ couponWords S t, paddedClassicalGuess e fallback E w G := by
  rw [paddedApprox_outcome_prob_eq_classical_draw e fallback S hS (paddedFourierPOVM e E) G,
    sum_product]
  simp only [paddedClassicalGuess, dite_eq_left G.property]
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The padded coupon success event counts proposed coupons outside the hidden set. -/
def paddedCouponTest {n k : ℕ} (m : ℕ) (S : Finset (Fin n))
    (G : ↥(couponSetChoices n k)) : Bool := decide ((G.val \ S).card ≤ m)

/-- The original quantum learner's success probability conditional on a fixed hidden set. -/
noncomputable def paddedCouponSuccessAt {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (m : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (E : FinitePOVM (↥(couponSetChoices n k)) d) : ℝ :=
  ∑ G with paddedCouponTest m S G = true,
    (povmRecordLaw E _ (paddedEnsemble_density_on_fin e fallback S hS)).prob G

private theorem comparison_acceptance_eq_classical {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (m : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (E : FinitePOVM (↥(couponSetChoices n k)) d) :
    (∑ G with paddedCouponTest m S G = true,
      (povmRecordLaw (paddedFourierPOVM e E) _ (paddedApprox_density_on_fin e fallback S hS)).prob G) =
    ∑ w, couponWordLikelihood S w * couponGuessSuccess k m (paddedClassicalGuess e fallback E) S w := by
  rw [couponWordLikelihood_sum_mul_eq_average]
  simp_rw [comparison_prob_eq_couponWord_sum e fallback S hS E]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_filter]
  simp only [paddedCouponTest, decide_eq_true_eq, couponGuessSuccess]
  exact Finset.sum_coe_sort (couponSetChoices n k) (fun G =>
    if (G \ S).card ≤ m then paddedClassicalGuess e fallback E w G else (0 : ℝ))

/-- Success on each genuinely padded quantum input is bounded by success of the simulator
on the corresponding classical coupon experiment plus the comparison error. -/
theorem paddedCouponSuccessAt_le {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (m : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (E : FinitePOVM (↥(couponSetChoices n k)) d) :
    paddedCouponSuccessAt e fallback m S hS E ≤
      (∑ w, couponWordLikelihood S w * couponGuessSuccess k m (paddedClassicalGuess e fallback E) S w) +
        Real.sqrt ((S.card : ℝ) ^ t / p) := by
  have hgap := paddedApprox_unrotated_test_gap_le e fallback S hS E (paddedCouponTest m S)
  unfold testGap at hgap
  rw [comparison_acceptance_eq_classical e fallback m S hS E] at hgap
  have h := (le_abs_self _).trans hgap
  exact sub_le_iff_le_add'.mp h

/-- A hidden-set choice of positive size is nonempty. -/
theorem couponChoice_nonempty {n k : ℕ} (hk : 0 < k) (S : ↥(couponSetChoices n k)) :
    S.val.Nonempty := Finset.card_pos.mp ((mem_couponSetChoices.mp S.property).symm ▸ hk)

/-- The genuine quantum learner's success averaged over uniformly random size-`k` hidden sets. -/
noncomputable def paddedQuantumCouponSuccess {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (m : ℕ) (hk : 0 < k)
    (E : FinitePOVM (↥(couponSetChoices n k)) d) : ℝ :=
  ((couponSetChoices n k).card : ℝ)⁻¹ * ∑ S : ↥(couponSetChoices n k),
    paddedCouponSuccessAt e fallback m S.val (couponChoice_nonempty hk S) E

/-- The comparison transfers success averaged over uniformly random hidden sets. -/
theorem paddedQuantumCouponSuccess_le {n p t d k m : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (hk : 0 < k) (hkn : k ≤ n)
    (E : FinitePOVM (↥(couponSetChoices n k)) d) :
    paddedQuantumCouponSuccess e fallback m hk E ≤
      classicalCouponSuccess k m (paddedClassicalGuess e fallback E) + Real.sqrt ((k : ℝ) ^ t / p) := by
  have hprior : ((couponSetChoices n k).card : ℝ) ≠ 0 := by
    simpa [couponSetChoices, card_powersetCard] using
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne' : (n.choose k : ℝ) ≠ 0)
  unfold paddedQuantumCouponSuccess classicalCouponSuccess
  calc
    _ ≤ ((couponSetChoices n k).card : ℝ)⁻¹ * ∑ S : ↥(couponSetChoices n k),
        ((∑ w, couponWordLikelihood S.val w *
          couponGuessSuccess k m (paddedClassicalGuess e fallback E) S.val w) +
          Real.sqrt ((k : ℝ) ^ t / p)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro S _
      simpa only [mem_couponSetChoices.mp S.property] using
        paddedCouponSuccessAt_le e fallback m S.val (couponChoice_nonempty hk S) E
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, mul_add,
        ← mul_assoc _ (((couponSetChoices n k).card : ℝ)) _, inv_mul_cancel₀ hprior, one_mul]
      rw [Finset.sum_coe_sort (couponSetChoices n k) (fun S =>
        ∑ w : Fin t → Fin n, couponWordLikelihood S w *
          couponGuessSuccess k m (paddedClassicalGuess e fallback E) S w)]

/-- Theorem 1.4 for the extremal universe size `n = k + 5m`.
The padding requirement is the original real-power threshold from the fixed edition. -/
theorem paddedQuantumCoupon_lower_bound_all {n p t d k m : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (hn : n = k + 5 * m) (hk : 0 < k) (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (k : ℝ) ^ qpccLowerBound k m δ / δ ^ 2 ≤ p)
    (E : FinitePOVM (↥(couponSetChoices n k)) d)
    (hsuccess : 1 - δ ≤ paddedQuantumCouponSuccess e fallback m hk E) :
    qpccLowerBound k m δ ≤ (t : ℝ) := by
  by_contra! hlt
  have hkn : k ≤ n := by omega
  have hnat : 10 * m ≤ k := by
    by_contra! hsmall
    have hsmallR : (k : ℝ) < 10 * (m : ℝ) := by exact_mod_cast hsmall
    have hratio : ((k : ℝ) + 1) / (10 * (m : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hlog₁ : Real.log (((k : ℝ) + 1) / (10 * (m : ℝ) + 1)) ≤ 0 :=
      Real.log_nonpos (by positivity) hratio
    have hlog₂ : Real.log (1 - 4 * δ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hz : qpccLowerBound k m δ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog₁)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog₂)
    exact hlt.not_ge (hz.trans (Nat.cast_nonneg t))
  have hlt' : (t : ℝ) < (k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (m : ℝ) + 1)) +
      (k : ℝ) * Real.log (1 - 2 * (2 * δ)) := by
    simpa only [qpccLowerBound, show 1 - 2 * (2 * δ) = 1 - 4 * δ by ring] using hlt
  have hclassical := classicalCouponSuccess_lt_of_samples_lt hn hk hm hnat (by linarith : 2 * δ < 1 / 2)
    hlt' (paddedClassicalGuess e fallback E) (paddedClassicalGuess_nonneg e fallback E)
    (paddedClassicalGuess_sum_one e fallback E)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hpw : (k : ℝ) ^ t ≤ (k : ℝ) ^ qpccLowerBound k m δ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hlt.le
  have hsq : (k : ℝ) ^ t / p ≤ δ ^ 2 := by
    apply (div_le_iff₀ hp_pos).mpr
    exact hpw.trans (by simpa only [mul_comm (p : ℝ)] using (div_le_iff₀ (sq_pos_of_pos hδ)).mp hp)
  have herr : Real.sqrt ((k : ℝ) ^ t / p) ≤ δ :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hδ.le)
  have hquantum := paddedQuantumCouponSuccess_le (m := m) e fallback hk hkn E
  linarith

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
