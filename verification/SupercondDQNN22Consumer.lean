module

import QatlibQuantumMachineLearning.Papers.SupercondDQNN22.BackpropAndLossGradients

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.SupercondDQNN22
open scoped Matrix

#check @forwardLayerChannel_trace
#check @layer_forward_backward_duality
#check @chain_forward_backward_duality
#check @interior_layer_expectation_localization
#check @trace_conj_hasDerivAt
#check @pauliRot_hasDerivAt
#check @eq_S5_parameter_shift_rule
#check @mixed_fidelity_derivative_trace_identity
#check @pure_fidelity_sqrt_hasDerivAt
#check @erratum_e001_fidelity_observable_witness
#check @erratum_e002_backward_channel_printed_witness
#check @meanLoss_hasDerivAt
#check @alg2_hamiltonian_energy_parameter_shift
#check @backprop_two_layer_resource_bound

example {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (v0 : β) (ρ : Matrix α α ℂ) (σ : Matrix β β ℂ) :
    Matrix.trace (σ * forwardLayerChannel U v0 ρ) =
      Matrix.trace (backwardLayerChannel U v0 σ * ρ) :=
  layer_forward_backward_duality U v0 ρ σ

example {α : Type*} [Fintype α] [DecidableEq α] (v0 : α)
    (prefixUs suffixUs : List (Matrix (α × α) (α × α) ℂ))
    (U : Matrix (α × α) (α × α) ℂ) (ρ_in X : Matrix α α ℂ) :
    Matrix.trace (X * forwardChain v0 (prefixUs ++ [U] ++ suffixUs) ρ_in) =
      Matrix.trace (backwardChain v0 suffixUs X *
        forwardLayerChannel U v0 (forwardChain v0 prefixUs ρ_in)) :=
  interior_layer_expectation_localization v0 prefixUs suffixUs U ρ_in X

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B P M K : Matrix ι ι ℂ) (hP2 : P * P = 1) (hPh : Pᴴ = P) (θ : ℝ) :
    let U : ℝ → Matrix ι ι ℂ := fun u => A * pauliRot P u * B
    HasDerivAt (fun u => Matrix.trace (K * (U u * M * (U u)ᴴ)))
      ((1 / 2 : ℂ) * (Matrix.trace (K * (U (θ + Real.pi / 2) * M * (U (θ + Real.pi / 2))ᴴ)) -
        Matrix.trace (K * (U (θ - Real.pi / 2) * M * (U (θ - Real.pi / 2))ᴴ)))) θ :=
  eq_S5_parameter_shift_rule A B P M K hP2 hPh θ

example {α : Type*} [Fintype α] [DecidableEq α] (v0 : α)
    (prefixUs suffixUs : List (Matrix (α × α) (α × α) ℂ))
    (A B P : Matrix (α × α) (α × α) ℂ) (hP2 : P * P = 1) (hPh : Pᴴ = P)
    (ρ_in H : Matrix α α ℂ) (θ : ℝ) :
    let U : ℝ → Matrix (α × α) (α × α) ℂ := fun u => A * pauliRot P u * B
    let ρ_prev := forwardChain v0 prefixUs ρ_in
    let σ_cur := backwardChain v0 suffixUs H
    HasDerivAt (fun u => Matrix.trace (H * forwardChain v0 (prefixUs ++ [U u] ++ suffixUs) ρ_in))
      ((1 / 2 : ℂ) *
        (Matrix.trace (σ_cur * forwardLayerChannel (U (θ + Real.pi / 2)) v0 ρ_prev) -
         Matrix.trace (σ_cur * forwardLayerChannel (U (θ - Real.pi / 2)) v0 ρ_prev))) θ :=
  alg2_hamiltonian_energy_parameter_shift v0 prefixUs suffixUs A B P hP2 hPh ρ_in H θ

example {f : ℝ → ℝ} {df θ₀ : ℝ} (hf : HasDerivAt f df θ₀) (hpos : 0 < f θ₀) :
    HasDerivAt (fun θ => Real.sqrt (f θ)) (df / (2 * Real.sqrt (f θ₀))) θ₀ :=
  pure_fidelity_sqrt_hasDerivAt hf hpos

example (L : ℕ) (w : Fin (L + 1) → ℕ) (l : Fin L) (nParams : ℕ) :
    w l.castSucc + w l.succ ≤ ∑ i : Fin (L + 1), w i ∧
    2 * nParams = nParams + nParams :=
  backprop_two_layer_resource_bound L w l nParams
