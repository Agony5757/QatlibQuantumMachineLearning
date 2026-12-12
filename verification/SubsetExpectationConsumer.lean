module

import QatlibQuantumMachineLearning.Papers.KernelAccuracy.SubsetExpectation

open QatlibQuantumMachineLearning.Papers.KernelAccuracy

/-- Sampling all of a singleton population returns its only score. -/
example (value : ℝ) :
    uniformSubsetExpectation ({()} : Finset Unit) (fun _ => value) 1 = value := by
  have h : ({()} : Finset Unit).powersetCard 1 = {{()}} := by decide
  simp [uniformSubsetExpectation, h, subsetMaximum, sampledAxisScore]

/-- The two positive sizes of a two-axis population have ordered expectations. -/
example (score : Fin 2 → ℝ) :
    uniformSubsetExpectation Finset.univ score 1 ≤ uniformSubsetExpectation Finset.univ score 2 :=
  uniform_subset_expectation_mono _ _ (by decide) (by decide) (by simp)
