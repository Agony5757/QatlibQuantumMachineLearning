module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PaperQueryScaling

/-! Uniform small-error resource rates for the local process-shadow algorithm. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- The degree-dependent resource power admits one uniform exponential
constant for each fixed locality, over all registers and small errors. -/
private theorem calibrated_resource_power_le_exp (κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1/2 →
      (6 * (max n 1 : ℕ) : ℝ)^(7 * calibratedPauliDegree ε + 2*κ + 1) ≤
        Real.exp (C * Real.log (n : ℝ) * Real.log (1/ε)) := by
  let l : ℝ := Real.log 2
  let d : ℝ := Real.log (3/2)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hd : 0 < d := Real.log_pos (by norm_num)
  let K : ℝ := 3/d + 1/l
  let C : ℝ := 4 * (7*K + (2*(κ:ℝ)+1)/l)
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n ε hn hε hεUpper
  let L := Real.log (1/ε)
  let N := Real.log (n : ℝ)
  let k := calibratedPauliDegree ε
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := (by norm_num : (0:ℝ) < 2).trans_le hnR
  have hnLog : l ≤ N := Real.log_le_log (by norm_num) hnR
  have hN : 0 < N := hl.trans_le hnLog
  have hL : l ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hε).2 (by linarith))
  have hL0 : 0 < L := hl.trans_le hL
  have hKBound : (k : ℝ) ≤ K * L := by
    have hLog := (calibrated_pauli_degree_lt_log ε hε (by linarith)).le
    have hNum : (l + 2 * L) / d ≤ (3 * L) / d :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    have hNorm : 1 ≤ L / l := (le_div_iff₀ hl).2 (by simpa using hL)
    calc
      _ ≤ (l + 2*L)/d + 1 := hLog
      _ ≤ (3*L)/d + L/l := add_le_add hNum hNorm
      _ = _ := by dsimp [K]; ring
  have hConst : 2*(κ:ℝ)+1 ≤ ((2*(κ:ℝ)+1)/l) * L := by
    have hOne : 1 ≤ L/l := (le_div_iff₀ hl).2 (by simpa using hL)
    calc
      _ = (2*(κ:ℝ)+1) * 1 := (mul_one _).symm
      _ ≤ (2*(κ:ℝ)+1) * (L/l) := mul_le_mul_of_nonneg_left hOne (by positivity)
      _ = _ := by ring
  have hExp : (7*(k:ℝ)+2*(κ:ℝ)+1) ≤ (7*K + (2*(κ:ℝ)+1)/l)*L := by
    linarith [mul_le_mul_of_nonneg_left hKBound (by norm_num : (0:ℝ) ≤ 7)]
  have hBase : Real.log (6 * (n:ℝ)) ≤ 4 * N := by
    have h := Real.log_le_log (by positivity : 0 < 6 * (n:ℝ))
      (show 6*(n:ℝ) ≤ 8*(n:ℝ) by linarith)
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_mul (show (2:ℝ)^3 ≠ 0 by norm_num) hnPos.ne',
      Real.log_pow, Nat.cast_ofNat] at h
    change Real.log (6*(n:ℝ)) ≤ 3*l+N at h
    linarith
  rw [max_eq_left (by omega : 1 ≤ n)]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
  rw [Real.log_pow, Real.log_exp]
  push_cast
  change (7*(k:ℝ)+2*(κ:ℝ)+1) * Real.log (6*(n:ℝ)) ≤ C * N * L
  calc
    _ ≤ ((7*K + (2*(κ:ℝ)+1)/l)*L) * (4*N) :=
      mul_le_mul hExp hBase (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- For fixed locality, one constant gives the source's exponential
form for the total query count, inverse tolerance, and counted sparse
training overhead, uniformly over n, ε, the batch size and confidence. -/
theorem calibrated_local_uniform_resource_rates (κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n observables : ℕ) (ε δ : ℝ),
      2 ≤ n → 0 < observables → 0 < ε → ε ≤ 1/2 → 0 < δ → δ ≤ 1 →
      let k := calibratedPauliDegree ε
      let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
      let S := stabilizerQuerySamples n k observables accuracy δ
      let R := Real.exp (C * Real.log (n : ℝ) * Real.log (1/ε))
      observables * S ≤ observables * max 1 ⌈256 * Real.log (2 * (n : ℝ) * observables / δ) * R⌉₊ ∧
      1 / (accuracy / 2)^2 ≤ 128 * R ∧
      (sparsePauliTrainingOps n k observables S : ℝ) ≤
        9 * ((observables * S : ℕ) : ℝ) * R := by
  obtain ⟨C, hC, hUniform⟩ := calibrated_resource_power_le_exp κ
  refine ⟨C, hC, ?_⟩
  intro n observables ε δ hn hM hε hεUpper hδ hδ1 k accuracy S R
  let r : ℝ := 6 * (max n 1 : ℕ)
  have hr : (3 : ℝ) ≤ r := by
    have h : (1 : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast le_max_right n 1
    dsimp [r]
    linarith
  have hr1 : 1 ≤ r := (by norm_num : (1 : ℝ) ≤ 3).trans hr
  have hExp : r^(7*k+2*κ+1) ≤ R := hUniform n ε hn hε hεUpper
  have hConf : 0 ≤ Real.log (2 * (n : ℝ) * observables / δ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).2
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hMR : (1 : ℝ) ≤ observables := by exact_mod_cast (show 1 ≤ observables by omega)
    have hProd : 1 ≤ (n:ℝ) * observables :=
      one_le_mul_of_one_le_of_one_le (by linarith) hMR
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine (calibrated_local_query_count_source_log n κ observables ε δ hn hM hε hδ hδ1).trans ?_
    apply Nat.mul_le_mul_left
    apply max_le_max le_rfl
    apply Nat.ceil_le_ceil
    exact mul_le_mul_of_nonneg_left hExp (by positivity)
  · refine (calibrated_local_inverse_tolerance_sq_source_pow n κ ε hε).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hr1 (show 6*k+2*κ+1 ≤ 7*k+2*κ+1 by omega)).trans hExp)
      (by norm_num)
  · have hS : 0 < S := Nat.zero_lt_one.trans_le (le_max_left _ _)
    have hCount := sparse_pauli_training_ops_le n k observables S hS
    have hCountReal : (sparsePauliTrainingOps n k observables S : ℝ) ≤
        ((observables * S : ℕ) : ℝ) * (r^k * (2*(k:ℝ)+9)) := by
      dsimp [r]
      exact_mod_cast hCount
    have hDegree (j : ℕ) : 2*j+1 ≤ 3^j := by
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    have hDegreeReal : 2*(k:ℝ)+1 ≤ (3:ℝ)^k := by exact_mod_cast hDegree k
    have hFactor : 2*(k:ℝ)+9 ≤ 9*r^k := by
      have h := hDegreeReal.trans (pow_le_pow_left₀ (by norm_num) hr k)
      nlinarith only [h, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc
      _ ≤ ((observables*S : ℕ) : ℝ) * (r^k * (2*(k:ℝ)+9)) := hCountReal
      _ ≤ ((observables*S : ℕ) : ℝ) * (r^k * (9*r^k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFactor (by positivity)) (by positivity)
      _ = 9 * ((observables*S : ℕ) : ℝ) * r^(k+k) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hr1 (show k+k ≤ 7*k+2*κ+1 by omega)).trans hExp)
        (by positivity)

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
