module

import QatlibQuantumMachineLearning.Papers.LWEQuantum17.FieldBVAndLWE
import QatlibQuantumMachineLearning.Papers.LWEQuantum17.LPNAndSIS

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.LWEQuantum17

#check @sum_charZMod_mul
#check @sum_charZMod_dot
#check @noiselessLWEState_normalized
#check @noisySubsetLWEState_normalized
#check @noiseless_fieldBV_success_prob
#check @noisy_fieldBV_success_prob_eq
#check @erratum_e001_theoremIV_1_counterexample
#check @theoremIV_1_noisy_fieldBV_lower_bound
#check @lemmaIV_2_completeness
#check @lemmaIV_2_soundness_count
#check @theoremB_1_and_IV_3_lwe_bound
#check @corollaryC_2_lwr_reduction
#check @lemmaC_1_lpn_prob_eq
#check @lemmaC_1_lpn_lower_bound
#check @appendixC_2_ring_lwe_constant_noise_phase
#check @sis_correct_candidate_prob_one
#check @sis_wrong_candidate_prob_inv_q
#check @theoremC_4_sis_failure_bound

example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let s : Fin 1 → ZMod 3 := 0
    let e : (Fin 1 → ZMod 3) → ℤ := fun a =>
      if a 0 = 0 then 0 else if a 0 = 1 then 1 else -1
    (∀ a, |e a| ≤ 1) ∧
    (∑ jstar ∈ Finset.univ.filter (fun x : ZMod 3 => x ≠ 0),
        ‖qftAction (noisySubsetLWEState Finset.univ s e) (fun i => -(jstar * s i), jstar)‖ ^ 2) = 0 :=
  erratum_e001_theoremIV_1_counterexample

example (s : Fin 2 → ZMod 11) :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    (∑ jstar ∈ Finset.univ.filter (fun x : ZMod 11 => x ≠ 0),
        ‖qftAction (noiselessLWEState s) (fun i => -(jstar * s i), jstar)‖ ^ 2) =
      ((11 - 1 : ℕ) : ℝ) / (11 : ℝ) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact noiseless_fieldBV_success_prob s

example (s : Fin 2 → ZMod 11) (e : (Fin 2 → ZMod 11) → ℤ) (he : ∀ a, |e a| ≤ 1) :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    1 / (20 * ((1 : ℕ) : ℝ)) ≤
      ∑ jstar ∈ Finset.univ.filter (fun x : ZMod 11 => x ≠ 0),
        ‖qftAction (noisySubsetLWEState Finset.univ s e) (fun i => -(jstar * s i), jstar)‖ ^ 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact corollaryC_2_lwr_reduction (k := 1) (by decide) (by decide) s e he

example (v : Fin 3 → ZMod 5) (i0 : Fin 3) :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    sisZeroOutcomeProb v i0 (-v i0) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sis_correct_candidate_prob_one v i0

example {n k L : ℕ} (hn : 0 < n) (hk : 0 < k) {q η : ℝ} (hq : 1 < q) (hη : 0 < η)
    (hL : Real.log (2 * (k : ℝ) * (n : ℝ) / η) / Real.log q ≤ (L : ℝ)) :
    (n : ℝ) * ((2 * (k : ℝ)) * (q⁻¹) ^ L) ≤ η :=
  theoremC_4_sis_failure_bound hn hk hq hη hL
