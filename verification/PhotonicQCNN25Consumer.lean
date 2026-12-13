import QatlibQuantumMachineLearning.Papers.PhotonicQCNN25.PoolingKrausAndErratum

set_option autoImplicit false

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.PhotonicQCNN25

example {d₁ d₂ : ℕ}
    (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (hU₁ : U₁ᴴ * U₁ = 1)
    (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hU₂ : U₂ᴴ * U₂ = 1)
    (x : Fin d₁ → Fin d₂ → ℂ) :=
  registerConv_preserves_norm U₁ hU₁ U₂ hU₂ x

example (x : Fin 4 × Fin 4 → ℝ) :=
  poolKraus_complete_and_trace_preserving x

example (x : Fin 4 × Fin 4 → ℝ) :=
  eqD1_repaired_exact_entries x

example := erratum_e001_eqD1_printed_trace_counterexamples
