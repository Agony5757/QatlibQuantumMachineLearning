import QatlibQuantumMachineLearning.Papers.QEnsemble17.QuantumEnsembleClassifiers

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.QEnsemble17

example {Θ : Type*} [Fintype Θ]
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (hZ : 0 < ∑ θ : Θ, w θ) (f : Θ → Bool) :=
  ensemble_state_probs_and_decision_rule w hw hZ f

example := erratum_e001_section3_swapped_branch_subsets

example {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (a : Θ → ℝ) (ha0 : ∀ θ, 0 ≤ a θ) (ha1 : ∀ θ, a θ ≤ 1) (f : Θ → Bool) :=
  accuracy_postselection_acceptance_and_conditional a ha0 ha1 f

example {Θ : Type*} [Fintype Θ]
    (a : Θ → ℝ) (ha : ∀ θ, 0 ≤ a θ) (hZ : 0 < ∑ θ : Θ, a θ) (f : Θ → Bool) :=
  erratum_e002_section4_sigma_z_vs_projector a ha hZ f

example {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (neg : Θ → Θ) (hinv : ∀ θ, neg (neg θ) = θ)
    (inPos : Θ → Bool) (hpart : ∀ θ, inPos (neg θ) = !(inPos θ))
    (a : Θ → ℝ) (ha : ∀ θ, a (neg θ) = 1 - a θ)
    (f : Θ → Bool) (hf : ∀ θ, f (neg θ) = !(f θ)) :=
  point_symmetric_ensemble_reduction neg hinv inPos hpart a ha f hf

example := erratum_e003_eq7_missing_factor_two

example (F : ℝ → ℝ) (hFsym : ∀ u, F (-u) = 1 - F u) (μminus μplus σ : ℝ) (hσ : 0 < σ) :=
  section6_1d_orientation_diff_and_midpoint_symmetry F hFsym μminus μplus σ hσ

example := erratum_e004_section6_midpoint_formula_typo
