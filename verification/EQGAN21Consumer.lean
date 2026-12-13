import QatlibQuantumMachineLearning.Papers.EQGAN21.SwapTestAndModeCollapse

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.EQGAN21

example (θ : ℝ) (ψ ζ : Fin 2 → ℂ) (hψ : ketNormSq ψ = 1) (hζ : ketNormSq ζ = 1) :=
  eq6_eq7_controlled_partial_swap_readout θ ψ ζ hψ hζ

example (F θd : ℝ) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :=
  eq5_eq7_minimax_nash_equilibrium F θd hF0 hF1

example := supplement_qugan_two_cycle_mode_collapse
