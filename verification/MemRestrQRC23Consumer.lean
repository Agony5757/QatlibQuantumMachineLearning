module

import QatlibQuantumMachineLearning.Papers.MemRestrQRC23.ComplexityAndEncoding

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.MemRestrQRC23
open scoped Matrix

#check @eq1_qcqa_closed_form
#check @eq2_lcqa_effective_and_padded_bounds
#check @lcqa_strict_savings_and_speedup
#check @erratum_e001_lcqa_per_step_off_by_one
#check @eq4_encodeKet_norm_and_expectations
#check @fading_memory_truncation_error
#check @eq8_two_qubit_pauli_generators_commute
#check @readout_multiplexing_counts

example (M : ℕ) : 2 * qcqaOps M = M * (M + 1) ∧ qcqaOps M = M * (M + 1) / 2 :=
  eq1_qcqa_closed_form M

example (n M : ℕ) (hn : 1 ≤ n) (h2n : 2 * n ≤ M) : lcqaOps n M < qcqaOps M :=
  (lcqa_strict_savings_and_speedup n M hn).1 h2n

example (n M : ℕ) (hM : 1 ≤ M) :
    lcqaOps n M < (n + 1) * M ∧ (n + 1) * M - lcqaOps n M = M :=
  erratum_e001_lcqa_per_step_off_by_one n M hM

example {u : ℝ} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    (∑ i : Fin 2, ‖encodeKet u i‖ ^ 2 = 1) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, star (encodeKet u i) * pauliZ i j * encodeKet u j = (-u : ℂ)) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, star (encodeKet u i) * pauliX i j * encodeKet u j =
      (Real.sqrt (1 - u ^ 2) : ℂ)) :=
  eq4_encodeKet_norm_and_expectations hlo hhi

example :
    (pauliXXᴴ = pauliXX ∧ pauliYYᴴ = pauliYY ∧ pauliZZᴴ = pauliZZ) ∧
    (pauliXX * pauliXX = 1 ∧ pauliYY * pauliYY = 1 ∧ pauliZZ * pauliZZ = 1) ∧
    (pauliXX * pauliYY = pauliYY * pauliXX ∧
     pauliYY * pauliZZ = pauliZZ * pauliYY ∧
     pauliZZ * pauliXX = pauliXX * pauliZZ) :=
  eq8_two_qubit_pauli_generators_commute
