module

import QatlibQuantumMachineLearning.Papers.ExactTNN23.CouponAndNaive
import QatlibQuantumMachineLearning.Papers.ExactTNN23.JointTraining
import QatlibQuantumMachineLearning.Papers.ExactTNN23.JuntaAlgorithm4
import QatlibQuantumMachineLearning.Papers.ExactTNN23.JuntaPreamplification
import QatlibQuantumMachineLearning.Papers.ExactTNN23.ScheduleSaving

open Finset Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open QatlibQuantumMachineLearning.Papers.ExactTNN23

example {n : ℕ} (c h : Reg n → Bool) :
    MeasureProb (refineRound c h (π / 10) 0) (jointFlags n) =
      Real.sin (π / 10) ^ 2 * (((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n) :=
  refine_initial_mass c h _

example {n : ℕ} (c : Reg n → Bool) :
    Real.sin (5 * π / 14) ^ 2 <
      MeasureProb (jointRound c (opposite c) (π / 10) 2) (jointFlags n) := by
  have he : tnnErrors c (opposite c) = univ := by ext x; simp [tnnErrors, opposite]
  have hcard : ((tnnErrors c (opposite c)).card : ℝ) / (2 : ℝ) ^ n = 1 := by
    rw [he, card_univ, card_reg]
    push_cast
    exact div_self (by positivity)
  have hu := joint_eq72_repaired c (opposite c) (π / 10) (π / 10) 2 (by positivity)
    (by linarith [Real.pi_pos]) (by rw [hcard, mul_one])
    (by norm_num; linarith [Real.pi_pos]) (by norm_num)
  norm_num at hu
  exact hu

example {n : ℕ} (c : Reg n → Bool) :
    MeasureProb (refineRound c (opposite c) (π / 10) 2) (jointFlags n) <
      Real.sin (5 * π / 14) ^ 2 :=
  (refine_eq72_counterexample c).2.2

example {n : ℕ} (c h : Reg n → Bool) (hne : h ≠ c) :
    ∃ m ∈ dyadicRounds (refineCap n),
      1 / 2 ≤ MeasureProb (jointRound c h (π / 10) m) (originalFlags n) := by
  obtain ⟨m, hm, hhalf⟩ := joint_dyadic_half c h hne
  exact ⟨m, hm, hhalf.trans (original_readout_ge _)⟩

example {n : ℕ} (c h : Reg n → Bool) (hne : h ≠ c) :
    jointScanMiss c h (refinedShots n 5) ≤ 1 / 20 :=
  joint_profile_false_stop c h hne

example {n : ℕ} (c : Reg n → Bool) :
    jointScanMiss c c (refinedShots n 5) = 1 :=
  jointScan_true_stop c _

example {n : ℕ} (c : Reg n → Bool) :
    jointRisk c (refinedShots n (Nat.clog 2 (20 * scanBudget n))) (scanBudget n)
      (fun _ => false) ≤ 1 / 20 :=
  joint_training_95 c _

example {n : ℕ} :
    (∑ j : JointShot n (fun _ => 5), preparedInputQueries (preparedAAWord (jointSeed n) j.1.val)) =
      ∑ m ∈ dyadicRounds (refineCap n), 5 * (2 * m + 1) :=
  jointScan_access n (fun _ => 5)

example : (∑ m ∈ range (angleCap (minAngle 8) + 1), (⌈classShots 8 m⌉₊ : ℝ)) <
    (2 : ℝ) ^ 8 * Real.log ((2 : ℝ) ^ 8) :=
  rounded_shots_saving (by decide)

example {n : ℕ} (hn : 8 ≤ n) :
    (∑ m ∈ range (angleCap (minAngle n) + 1), classShots n m) <
      (2 : ℝ) ^ n * Real.log ((2 : ℝ) ^ n) :=
  classShots_saving hn

-- Batch 18C additions: CouponAndNaive, JuntaPreamplification, JuntaAlgorithm4
example {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) < couponExpected N N ∧
      couponExpected N N ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) :=
  couponExpected_log_bounds hN

example (n : ℕ) (c h : Reg n → Bool) :
    naiveRisk c (naivePhaseShots n) (n + 1) h ≤ 1 / 20 :=
  (naive_algorithm1_95_exact_learning n c h).1

example {n k : ℕ} (hkn : k < n) (c : Reg n → Bool) :
    1 / 2 ≤ MeasureProb (juntaPreampState c k) (lowWeightGraph n k) :=
  (juntaPreamp_born_and_half hkn c).2

example {n : ℕ} (c : Finset (Fin n) → Bool) (actives errors corrects : Finset (Finset (Fin n)))
    (herr : ∀ e ∈ errors, monomialParity actives e ≠ c e)
    (hcor : ∀ y ∈ corrects, monomialParity actives y = c y) :
    ∀ x ∈ errors ∪ corrects,
      monomialParity (alg4Update actives errors corrects) x = c x :=
  alg4Update_fixes_measured c actives errors corrects herr hcor

example {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    n * ∑ _ ∈ dyadicRounds (refineCap n), 2 ^ k ≤ n * ((n + 3) * 2 ^ k) :=
  (junta_total_shots_eq101 hn k).2
