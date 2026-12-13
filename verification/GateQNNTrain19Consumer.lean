module

import QatlibQuantumMachineLearning.Papers.GateQNNTrain19.GateModelAndTraining

set_option autoImplicit false

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.GateQNNTrain19

example {d : ℕ} := eq1_eq13_gate_model_and_loss (d := d)

example := prop1_thm1_dag_and_linear_transition

example {d : ℕ} (W D₀ : Matrix (Fin d) (Fin d) ℂ) (H₀ δ_L : Matrix (Fin d) (Fin 1) ℂ) :=
  thm2_rqnn_unrolling_and_backward W D₀ H₀ δ_L

example := thm3_thm4_lemma1_step_cost_and_descent_audit
