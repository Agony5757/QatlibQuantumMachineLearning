import QatlibQuantumMachineLearning.Papers.QGANLoad19.BornLossAndParamShift

set_option autoImplicit false

open scoped BigOperators Matrix
open QatlibQuantumMachineLearning.Papers.QGANLoad19

example {α : Type*} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) (hU : Uᴴ * U = 1)
    (ψ : α → ℂ) (hψ : ∑ k : α, ‖ψ k‖ ^ 2 = 1) (D : α → ℝ) (hD0 : ∀ j, 0 < D j)
    (hD1 : ∀ j, D j ≤ 1) :=
  bornProb_simplex_and_loss_nonneg U hU ψ hψ D hD0 hD1

example {β γ : Type*} [Fintype β] [Fintype γ] (W : γ → Fin 2 × β → ℂ) (v : Fin 2 × β → ℂ)
    (D : γ → ℝ) (θ : ℝ) :=
  eqD6_single_ry_parameter_shift_and_loss_grad W v D θ

example := erratum_e001_eqD5_dropped_zero_state_witness

example := erratum_e002_eqE2_ks_negative_radicand
