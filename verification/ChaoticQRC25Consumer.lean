module

import QatlibQuantumMachineLearning.Papers.ChaoticQRC25.SynchronizationAndJacobian

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.ChaoticQRC25
open scoped Matrix

#check @bornProb_eq_heisenberg_expectation
#check @bornProb_nonneg_and_sum_one
#check @leakyUpdate_simplex_invariant
#check @ridge_regression_global_minimum
#check @unitary_conjugation_preserves_frobNormSq
#check @rfqrc_exact_contraction_and_esp
#check @recurrent_qrc_lipschitz_contraction
#check @recurrent_qrc_closed_loop_jacobian_directional
#check @rfqrc_closed_loop_jacobian_directional
#check @recurrent_qrc_open_loop_conditional_jacobian
#check @rfqrc_open_loop_conditional_jacobian
#check @rfqrc_cle_stability_monotonicity_and_dgs
#check @depolarizing_channel_contraction
#check @amplitude_damping_kraus_nonunital_and_contraction

example {α : Type*} [DecidableEq α] (ε : ℝ) (p_u : α → ℝ) (r : α → ℝ) (k j : α) :
    HasDerivAt (fun x : ℝ => (1 - ε) * (Function.update r j x k) + ε * p_u k)
      (if k = j then 1 - ε else 0) (r j) :=
  rfqrc_open_loop_conditional_jacobian ε p_u r k j

example {α ι : Type*} [DecidableEq α]
    (ε : ℝ) (p : (α → ℝ) → ι → α → ℝ) (u : ι) (r : α → ℝ) (k j : α) (dp_kj : ℝ)
    (hp : HasDerivAt (fun x : ℝ => p (Function.update r j x) u k) dp_kj (r j)) :
    HasDerivAt (fun x : ℝ => (1 - ε) * (Function.update r j x k) + ε * p (Function.update r j x) u k)
      ((if k = j then 1 - ε else 0) + ε * dp_kj) (r j) :=
  recurrent_qrc_open_loop_conditional_jacobian ε p u r k j dp_kj hp

example {dt : ℝ} (hdt : 0 < dt) (lamStar ε : ℝ)
    (hlam : lamStar < 0) (hε_lo : 1 - Real.exp (dt * lamStar) < ε) (hε1 : ε < 1) :
    rfqrcCLE ε dt < lamStar ∧ lamStar < 0 :=
  (rfqrc_cle_stability_monotonicity_and_dgs hdt).2.2 lamStar ε hlam hε_lo hε1

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (htr1 : Matrix.trace ρ₁ = 1) (htr2 : Matrix.trace ρ₂ = 1) :
    frobNormSq (amplitudeDampingChannel p ρ₁ - amplitudeDampingChannel p ρ₂) ≤
      (1 - p) * frobNormSq (ρ₁ - ρ₂) :=
  (amplitude_damping_kraus_nonunital_and_contraction hp0 hp1 ρ₁ ρ₂ htr1 htr2).2.2.2
