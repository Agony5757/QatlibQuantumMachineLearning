module

import QatlibQuantumMachineLearning.Papers.MetastabQNN24.LayerChannelAndLindblad
import QatlibQuantumMachineLearning.Papers.MetastabQNN24.TrainingGradientAndMetastability

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.MetastabQNN24
open scoped Matrix

#check @qubitRaise_identities
#check @printedSigmaPlus_eq_two_lower
#check @layerChannel_eq_kraus
#check @layerChannel_trace
#check @ptraceLeft_swap_conj
#check @lindbladGen_trace_zero
#check @collision_exact_lindblad_coefficients
#check @erratum_e001_printed_sigmaPlus_dissipator
#check @erratum_e001_concrete_2x2_witness
#check @sequential_first_order_lindblad_sum
#check @initSpinState_norm_and_magnetization
#check @symmetric_update_matches_sum_to_dt
#check @onesided_update_commutator_gap
#check @forward_backward_adjoint_duality
#check @magLoss_hasDerivAt
#check @negative_gradient_descent_nonpos
#check @metastability_spectral_plateau_bound

example :
    let J := qubitRaise
    let ρ := vacProj
    let Vp := matKron J printedSigmaPlus + matKron Jᴴ printedSigmaPlusᴴ
    let rho0 := matKron ρ vacProj
    lindbladGen 0 J ρ = excProj - vacProj ∧
    ptraceRight (Vp * rho0 * Vp - ((1 / 2 : ℂ)) • (Vp * Vp * rho0 + rho0 * (Vp * Vp))) = 0 :=
  erratum_e001_concrete_2x2_witness

example (θ : ℝ) :
    (∑ i : Fin 2, ‖initSpinState θ i‖ ^ 2) = 1 ∧
    1 / 2 * (‖initSpinState θ 0‖ ^ 2 - ‖initSpinState θ 1‖ ^ 2) = 1 / 2 * Real.cos θ :=
  initSpinState_norm_and_magnetization θ

example (H J ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (lindbladGen H J ρ) = 0 :=
  lindbladGen_trace_zero H J ρ

example (g : Fin 3 → ℝ) :
    ∑ α : Fin 3, g α * (-g α) = -(∑ α : Fin 3, g α ^ 2) ∧
    ∑ α : Fin 3, g α * (-g α) ≤ 0 :=
  negative_gradient_descent_nonpos g
