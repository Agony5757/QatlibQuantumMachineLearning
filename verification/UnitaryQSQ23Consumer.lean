module

import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.LocalTest

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliCoefficient)
open QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

/-- Querying the entire Pauli basis at zero tolerance forces the answer one. -/
example {n : ℕ} (U : Matrix.unitaryGroup (Reg n) ℂ) (x : ℝ)
    (h : accepts (choiState U) (pauliTest Finset.univ) 0 x) : x = 1 := by
  have hx := (one_query_iff U _ _ _ le_rfl).mp h
  rw [pauli_mass_one, abs_nonpos_iff] at hx
  exact sub_eq_zero.mp hx

/-- The one-site complement returns an influence estimate without an extra query. -/
example (U : Matrix.unitaryGroup (Reg 2) ℂ) (x : ℝ)
    (h : accepts (choiState U) (pauliTest (Finset.univ.filter fun p => p 0 = 0)) (1 / 16) x) :
    |1 - x - ∑ p ∈ Finset.univ.filter (fun p => p 0 ≠ 0), ‖pauliCoefficient U.val p‖ ^ 2| ≤
      1 / 16 :=
  influence_query U 0 _ _ (by norm_num) h

/-- Threshold one half gives at most 64 queries per site and no output
whose magnitude is below one quarter. -/
example {n : ℕ} (U : Matrix.unitaryGroup (Reg n) ℂ) (a : List (Fin 4) → ℝ)
    (ha : ValidReplies U (1 / 2) a) :
    ((search a (1 / 2) n).2 : ℝ) ≤ 64 * n ∧
      ∀ p, List.ofFn p ∈ (search a (1 / 2) n).1 → 1 / 4 ≤ ‖pauliCoefficient U.val p‖ := by
  obtain ⟨hcount, _, hsound⟩ := goldreich_levin_qsq ha (by norm_num) (by norm_num)
  refine ⟨hcount.trans_eq (by ring), fun p hp => ?_⟩
  exact le_trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2 / 2) (hsound p hp)
