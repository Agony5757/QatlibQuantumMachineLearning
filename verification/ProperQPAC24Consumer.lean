module

import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponLowerBound
import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedFourierEnsemble
import QatlibQuantumMachineLearning.Papers.ProperQPAC24.UnpaddedCouponAlgorithm

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.ProperQPAC24
open Matrix

#check @lemmaB1_telescoping_product
#check @lemmaB1_mgf_bound
#check @lemmaB1_strict_below_threshold
#check @lemmaB2_hypergeometric_hoeffding_bound
#check @lemmaB3_classical_failure_lower_bound
#check @lemma42_proper_pac_to_qpcc_reduction
#check @theorem14_qpcc_sample_lower_bound
#check @corollary43_proper_pac_explicit_omega

example : Qatlib.Foundations.PureStateMath.Normalized
    (paddedCopies (n := 2) (p := 2) (t := 1) Finset.univ (fun i => i.val)) :=
  normalized_paddedCopies _ Finset.univ_nonempty _

example :
    let a : PadBasis 2 2 1 := (fun _ => 0, fun _ => 1)
    let b : PadBasis 2 2 1 := (fun _ => 0, fun _ => 0)
    modularSignature a = modularSignature (b.1, a.2) ∧
      (paddingFourier (n := 2) (p := 2) (t := 1) * paddedEnsemble Finset.univ * paddingFourierᴴ :
        Matrix (PadBasis 2 2 1) (PadBasis 2 2 1) ℂ) a b = 0 := by
  intro a b
  refine ⟨rfl, ?_⟩
  rw [padded_fourier_entry, ite_eq_right]
  intro h
  have hs := congrFun h.2.2 (0 : Fin 2)
  simp [a, b, modularSignature] at hs

example :
    let a : PadBasis 1 2 2 := (fun _ => 0, fun _ => 0)
    let b : PadBasis 1 2 2 := (fun _ => 0, fun _ => 1)
    (paddingFourier (n := 1) (p := 2) (t := 2) * paddedEnsemble Finset.univ * paddingFourierᴴ :
      Matrix (PadBasis 1 2 2) (PadBasis 1 2 2) ℂ) a b = 1 / 4 := by
  intro a b
  have hs : modularSignature a = modularSignature b := by
    funext q
    have hq : q = 0 := Subsingleton.elim _ _
    subst q
    decide
  rw [padded_fourier_entry, ite_eq_left ⟨fun _ => Finset.mem_univ _,
    fun _ => Finset.mem_univ _, hs⟩]
  norm_num

#check @subsetState_normalized
#check @algorithm1_meas1_probs
#check @algorithm1_meas2_branch_masses
#check @stepExpectedK_le
#check @eq3_1_expected_K_bound
#check @algorithm1StepProb_sum_one
#check @algorithm1StepProb_expected_symDiff
#check @algorithm1Dist_expected_symDiff_le
#check @algorithm1Dist_failure_prob_le_expected_symDiff
#check @algorithm1_classical_failure_le
#check @algorithm1_quantum_exact_samples_failure_le
#check @algorithm1_quantum_original_regime_failure_le
#check @erratum_e003_theorem1_2_counterexample
#check @erratum_e003_algorithm1_counterexample

example : Qatlib.Foundations.PureStateMath.Normalized
    (subsetState (n := 3) ({0, 1} : Finset (Fin 3))) :=
  subsetState_normalized (by decide)

example :
    ∑ G' : Finset (Fin 3), algorithm1StepProb ({0, 1} : Finset (Fin 3)) ∅ G' = 1 :=
  algorithm1StepProb_sum_one (by decide) ∅

example :
    let S : Finset (Fin 3) := {0, 1}
    let δ : ℝ := 1 / 1000
    S.card = 2 ∧
    3 * ((3 - 2 : ℕ) : ℝ) * Real.log (Real.exp 1 * ((3 - 2 : ℕ) : ℝ)) ≤ (3 : ℝ) ∧
    (2 : ℝ) * Real.log ((3 - 2 : ℕ) : ℝ) + (2 : ℝ) * Real.log (Real.exp 1 / δ) < 16 ∧
    δ < ∑ G : Finset (Fin 3), if Finset.univ \ G ≠ S then algorithm1Dist S 16 G else 0 :=
  erratum_e003_algorithm1_counterexample

example {n k ℓ : ℕ} (hk : 0 < k) (hkn : k < n) {S : Finset (Fin n)} (hS : S.card = k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hregime : 3 * ((n - k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ) / δ) ≤ (n : ℝ))
    (hℓ : (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) + (k : ℝ) * Real.log (Real.exp 1 / δ) ≤ (ℓ : ℝ)) :
    (∑ G : Finset (Fin n), if Finset.univ \ G ≠ S then algorithm1Dist S ℓ G else 0) ≤ δ :=
  algorithm1_quantum_exact_samples_failure_le hk hkn hS hδ0 hδ1 hregime hℓ

example {n k ℓ : ℕ} (hk : 0 < k) (hkn : k < n) {S : Finset (Fin n)} (hS : S.card = k)
    {δ : ℝ} (hδ0 : 0 < δ)
    (h3m_lt : 3 * ((n - k : ℕ) : ℝ) < (n : ℝ))
    (hregime : 3 * ((n - k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ)) ≤ (n : ℝ))
    (hℓ : (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) +
      (k : ℝ) * (1 + Real.log (1 / δ)) / (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ (ℓ : ℝ)) :
    (∑ G : Finset (Fin n), if Finset.univ \ G ≠ S then algorithm1Dist S ℓ G else 0) ≤ δ :=
  algorithm1_quantum_original_regime_failure_le hk hkn hS hδ0 h3m_lt hregime hℓ

example {n k ℓ : ℕ} (hk : 0 < k) {S : Finset (Fin n)} (hS : S.card = k)
    {δ : ℝ} (hδ : 0 < δ)
    (hℓ : (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log (1 / δ) ≤ (ℓ : ℝ)) :
    (∑ w : Fin ℓ → Fin n,
        if Finset.image w Finset.univ ≠ S then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0) ≤
      δ :=
  algorithm1_classical_failure_le hk hS hδ hℓ
