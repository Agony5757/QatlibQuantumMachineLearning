import QatlibQuantumMachineLearning.Papers.AltaiskyQNN01.LinearPerceptronConvergence

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.AltaiskyQNN01

example {n : ℕ} (η : ℝ) (d : Fin 2 → ℂ)
    (x : Fin n → Fin 2 → ℂ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :=
  eq7_single_step_general η d x w

example {n : ℕ} (η : ℝ) (d : Fin 2 → ℂ)
    (x : Fin n → Fin 2 → ℂ) (hx : ∀ j : Fin n, ketNormSq (x j) = 1)
    (w₀ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) :=
  eq7_normalized_inputs_and_iterated η d x hx w₀ t

example {n : ℕ} (hn : 1 ≤ n) (d : Fin 2 → ℂ)
    (x : Fin n → Fin 2 → ℂ) (hx : ∀ j : Fin n, ketNormSq (x j) = 1)
    (w₀ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :=
  eq7_convergence_and_one_step_exact hn d x hx w₀

example := learning_rule_nonunitary_witness
