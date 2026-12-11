module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparseTrainingCost

/-! Explicit source-form query, tolerance, and post-query training bounds. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- Isolate the paper's confidence factor from the degree-dependent
feature count in the sample bound. -/
private theorem local_query_confidence_log_le (n k observables : ℕ) (δ : ℝ)
    (hn : 2 ≤ n) (hM : 0 < observables) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    max 0 (2 * Real.log (2 * pauliFeatureCap n k / (δ / observables))) ≤
      2 * (2*k+1) * Real.log (2 * (n : ℝ) * observables / δ) := by
  let nr : ℝ := n
  let mr : ℝ := observables
  let a := 2 * mr / δ
  let b := 2 * nr * mr / δ
  let r := 6 * nr
  let cap : ℝ := pauliFeatureCap n k
  have hnR : 2 ≤ nr := by
    dsimp [nr]
    exact_mod_cast hn
  have hM1 : 1 ≤ mr := by
    dsimp [mr]
    exact_mod_cast (show 1 ≤ observables by omega)
  have hMpos : 0 < mr := by linarith
  have hn1 : 1 ≤ nr := by linarith
  have hn0 : 0 < nr := by linarith
  have hA : 2 ≤ a := by
    apply (le_div_iff₀ hδ).2
    linarith
  have hBProduct : b = nr * a := by dsimp [a,b]; ring
  have hb : 2 * nr ≤ b := by
    rw [hBProduct, mul_comm 2 nr]
    exact mul_le_mul_of_nonneg_left hA hn0.le
  have hB1 : 1 ≤ b := by linarith
  have hB0 : 0 < b := by linarith
  have hA0 : 0 < a := by linarith
  have hR0 : 0 < r := by dsimp [r]; positivity
  have hCap0 : 0 < cap := by
    change 0 < (pauliFeatureCap n k : ℝ)
    exact_mod_cast Nat.mul_pos (by omega : 0 < k+1)
      (pow_pos (by omega : 0 < 3 * max n 1) k)
  have hCap : cap ≤ r^k := by
    have h := pauli_feature_cap_le_pow n k
    rw [max_eq_left (by omega : 1 ≤ n)] at h
    dsimp [cap,r,nr]
    exact_mod_cast h
  have hLogA : Real.log a ≤ Real.log b := by
    apply Real.log_le_log hA0
    rw [hBProduct]
    exact le_mul_of_one_le_left hA0.le hn1
  have hLogR : Real.log r ≤ 2 * Real.log b := by
    have hLe : r ≤ b^2 := calc
      r ≤ (2 * nr)^2 := by
        dsimp [r]
        nlinarith [mul_nonneg hn0.le (show 0 ≤ nr-2 by linarith)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hb 2
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hR0 hLe
  have hArg : 2 * cap / (δ / mr) = a * cap := by
    dsimp [a]
    rw [div_div_eq_mul_div]
    ring
  have hLog : Real.log (2 * cap / (δ / mr)) ≤ ((2*k+1 : ℕ) : ℝ) * Real.log b := by
    rw [hArg]
    calc
      _ ≤ Real.log (a * r^k) := Real.log_le_log (mul_pos hA0 hCap0)
        (mul_le_mul_of_nonneg_left hCap hA0.le)
      _ = Real.log a + (k : ℝ) * Real.log r := by
        rw [Real.log_mul hA0.ne' (pow_ne_zero _ hR0.ne'), Real.log_pow]
      _ ≤ _ := by
        push_cast
        have h := mul_le_mul_of_nonneg_left hLogR (Nat.cast_nonneg k : (0:ℝ) ≤ k)
        linarith
  change max 0 (2 * Real.log (2 * cap / (δ / mr))) ≤
    2 * (2 * (k : ℝ) + 1) * Real.log b
  apply max_le
  · exact mul_nonneg (by positivity) (Real.log_nonneg hB1)
  · push_cast at hLog
    calc
      _ ≤ 2 * ((2 * (k : ℝ) + 1) * Real.log b) := mul_le_mul_of_nonneg_left hLog (by norm_num)
      _ = _ := by ring

/-- For the calibrated degree, the error-dependent denominator in the
resource estimate is itself bounded by a register-size power. -/
private theorem calibrated_inverse_error_sq_le_pow (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    1 / ε^2 ≤ (6 * (max n 1 : ℕ) : ℝ)^(calibratedPauliDegree ε+1) := by
  let k := calibratedPauliDegree ε + 1
  let r : ℝ := 6 * (max n 1 : ℕ)
  have hTail : (2/3 : ℝ)^k ≤ ε^2/2 := calibrated_pauli_degree_tail_le ε hε
  have hTailPos : 0 < (2/3 : ℝ)^k := by positivity
  have hInv : 1 / (ε^2/2) ≤ 1 / (2/3 : ℝ)^k := one_div_le_one_div_of_le hTailPos hTail
  have hR : (3/2 : ℝ) ≤ r := by
    have h : (1 : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast le_max_right n 1
    dsimp [r]
    linarith
  calc
    _ ≤ 1 / (ε^2/2) := one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg ε])
    _ ≤ 1 / (2/3 : ℝ)^k := hInv
    _ = (3/2 : ℝ)^k := by rw [one_div, ← inv_pow]; congr 1; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hR _

/-- The calibrated local query budget has the source confidence-log
factor times an explicit degree-dependent power of the register size. -/
private theorem calibrated_local_query_bound_with_confidence_log (n κ observables : ℕ) (ε δ : ℝ)
    (hn : 2 ≤ n) (hM : 0 < observables) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let k := calibratedPauliDegree ε
    observables * stabilizerQuerySamples n k observables
      (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε) δ ≤
    observables * max 1 ⌈256 * (2*k+1) * Real.log (2 * (n : ℝ) * observables / δ) *
      (6 * (max n 1 : ℕ) : ℝ)^(6*k+2*κ+1)⌉₊ := by
  intro k
  let r : ℝ := 6 * (max n 1 : ℕ)
  let conf : ℝ := Real.log (2 * (n : ℝ) * observables / δ)
  have hConf : 0 ≤ 2 * (2*(k : ℝ)+1) * conf := by
    have h := local_query_confidence_log_le n k observables δ hn hM hδ hδ1
    exact (le_max_left 0 _).trans h
  have hExp : 1 / ε^2 ≤ r^(k+1) := calibrated_inverse_error_sq_le_pow n ε hε
  refine (calibrated_local_query_count_le_pow n k κ observables ε δ hε).trans ?_
  apply Nat.mul_le_mul_left
  apply max_le_max le_rfl
  apply Nat.ceil_le_ceil
  have hLog := local_query_confidence_log_le n k observables δ hn hM hδ hδ1
  calc
    _ ≤ (2 * (2*(k : ℝ)+1) * conf) * (128 * r^(5*k+2*κ) * r^(k+1)) := by
      apply mul_le_mul hLog _ (by positivity) hConf
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by
      change (2 * (2*(k : ℝ)+1) * conf) * (128 * r^(5*k+2*κ) * r^(k+1)) =
        256 * (2*(k : ℝ)+1) * conf * r^(6*k+2*κ+1)
      rw [show 6*k+2*κ+1=(5*k+2*κ)+(k+1) by omega, pow_add]
      ring

/-- The calibrated total query count is bounded by the source
confidence factor times one register-size power. -/
theorem calibrated_local_query_count_source_log (n κ observables : ℕ) (ε δ : ℝ)
    (hn : 2 ≤ n) (hM : 0 < observables) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let k := calibratedPauliDegree ε
    observables * stabilizerQuerySamples n k observables
      (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε) δ ≤
    observables * max 1 ⌈256 * Real.log (2 * (n : ℝ) * observables / δ) *
      (6 * (max n 1 : ℕ) : ℝ)^(7*k+2*κ+1)⌉₊ := by
  intro k
  let r : ℝ := 6 * (max n 1 : ℕ)
  let conf := Real.log (2 * (n : ℝ) * observables / δ)
  have hR : 3 ≤ r := by
    have h : (1 : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast le_max_right n 1
    dsimp [r]
    linarith
  have hk (l : ℕ) : 2*l+1 ≤ 3^l := by
    induction l with
    | zero => norm_num
    | succ l ih => rw [pow_succ]; omega
  have hReal : 2*(k:ℝ)+1 ≤ (3:ℝ)^k := by exact_mod_cast hk k
  have hConf : 0 ≤ conf := by
    have h := local_query_confidence_log_le n k observables δ hn hM hδ hδ1
    have hPos : 0 < 2 * (2*(k:ℝ)+1) := by positivity
    exact (mul_nonneg_iff_of_pos_left hPos).mp ((le_max_left 0 _).trans h)
  refine (calibrated_local_query_bound_with_confidence_log n κ observables ε δ hn hM hε hδ hδ1).trans ?_
  apply Nat.mul_le_mul_left
  apply max_le_max le_rfl
  apply Nat.ceil_le_ceil
  calc
    _ ≤ 256 * r^k * conf * r^(6*k+2*κ+1) := by
      gcongr
      exact hReal.trans (pow_le_pow_left₀ (by norm_num) hR _)
    _ = _ := by
      change 256 * r^k * conf * r^(6*k+2*κ+1) = 256 * conf * r^(7*k+2*κ+1)
      rw [show 7*k+2*κ+1=k+(6*k+2*κ+1) by omega, pow_add]
      ring

/-- The source-form inverse squared tolerance has only a single
register-size power at the calibrated logarithmic degree. -/
theorem calibrated_local_inverse_tolerance_sq_source_pow (n κ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let k := calibratedPauliDegree ε
    1 / (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε / 2)^2 ≤
      128 * (6 * (max n 1 : ℕ) : ℝ)^(6*k+2*κ+1) := by
  intro k
  let r : ℝ := 6 * (max n 1 : ℕ)
  refine (calibrated_local_inverse_tolerance_sq_le_pow n k κ ε hε).trans ?_
  calc
    _ = 128 * r^(5*k+2*κ) * (1 / ε^2) := by rw [div_eq_mul_one_div]
    _ ≤ 128 * r^(5*k+2*κ) * r^(k+1) :=
      mul_le_mul_of_nonneg_left (calibrated_inverse_error_sq_le_pow n ε hε) (by positivity)
    _ = _ := by
      change _ = 128 * r^(6*k+2*κ+1)
      rw [show 6*k+2*κ+1=(5*k+2*κ)+(k+1) by omega, pow_add r (5*k+2*κ) (k+1), mul_assoc]

/-- At the calibrated sample size, the cost of the sparse post-query
loop is bounded by the source-form query budget times the per-word
local arithmetic factor. -/
theorem calibrated_local_training_count_source_log (n κ observables : ℕ) (ε δ : ℝ)
    (hn : 2 ≤ n) (hM : 0 < observables) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let k := calibratedPauliDegree ε
    let S := stabilizerQuerySamples n k observables
      (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε) δ
    let Q := observables * max 1 ⌈256 * Real.log (2 * (n : ℝ) * observables / δ) *
      (6 * (max n 1 : ℕ) : ℝ)^(7*k+2*κ+1)⌉₊
    sparsePauliTrainingOps n k observables S ≤ Q * ((6 * max n 1)^k * (2*k+9)) := by
  intro k S Q
  have hS : 0 < S := Nat.zero_lt_one.trans_le (le_max_left _ _)
  exact (sparse_pauli_training_ops_le n k observables S hS).trans
    (Nat.mul_le_mul_right _ (calibrated_local_query_count_source_log n κ observables ε δ hn hM hε hδ hδ1))

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
