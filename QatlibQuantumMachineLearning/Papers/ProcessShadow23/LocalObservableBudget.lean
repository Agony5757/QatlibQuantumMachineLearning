module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.CalibratedPauliPrediction

/-! Bounds for the common training budget on Pauli-local observables. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Real linear combinations of Pauli observables of weight at most κ.
In particular, an observable given by a sum of such few-body Pauli
terms belongs to this subspace. -/
noncomputable def pauliDegreeSubspace (n κ : ℕ) : Submodule ℝ (HermitianMat (Reg n) ℂ) :=
  Submodule.span ℝ (pauliObservable '' {p : Fin n → Fin 4 | pauliWeight p ≤ κ})

/-- An explicit sum of real multiples of Pauli words supported on at
most κ sites gives a member of the κ-local Pauli subspace. -/
theorem sum_pauli_smul_mem_degree {n κ : ℕ} {I : Type*} (terms : Finset I)
    (p : I → Fin n → Fin 4) (coeff : I → ℝ)
    (hDegree : ∀ i ∈ terms, pauliWeight (p i) ≤ κ) :
    (∑ i ∈ terms, coeff i • pauliObservable (p i)) ∈ pauliDegreeSubspace n κ := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨p i, hDegree i hi, rfl⟩

/-- An observable in the κ-local Pauli subspace has zero overlap with
every Pauli word of weight strictly greater than κ. -/
theorem inner_pauli_eq_zero_of_degree {n κ : ℕ} {O : HermitianMat (Reg n) ℂ}
    (hO : O ∈ pauliDegreeSubspace n κ) (p : Fin n → Fin 4) (hp : κ < pauliWeight p) :
    inner ℝ (pauliObservable p) O = 0 := by
  refine Submodule.span_induction (p := fun A _ => inner ℝ (pauliObservable p) A = 0)
    ?_ (by simp) ?_ ?_ hO
  · rintro _ ⟨q, hq, rfl⟩
    have hne : p ≠ q := by rintro rfl; exact (not_le_of_gt hp) hq
    rw [HermitianMat.inner_eq_re_trace]
    change (pauliWord p * pauliWord q).trace.re = 0
    simp [pauli_word_trace_mul, hne]
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro a x _ hx
    rw [real_inner_smul_right, hx, mul_zero]

/-- If an observable has operator norm at most one and Pauli support of
weight at most κ, its Pauli one-norm is bounded uniformly by the number
of Pauli strings of weight at most κ. -/
theorem observable_pauli_one_norm_le_of_degree {n κ : ℕ} (O : HermitianMat (Reg n) ℂ)
    (hO : ‖O.mat‖ ≤ 1)
    (hHigh : ∀ p : Fin n → Fin 4, κ < pauliWeight p → inner ℝ (pauliObservable p) O = 0) :
    observablePauliOneNorm O ≤ (pauliFeatureCap n κ : ℝ) := by
  classical
  let W := Fin n → Fin 4
  let low := Finset.univ.filter (fun p : W => pauliWeight p ≤ κ)
  let coeff (p : W) := (1/2 : ℝ)^n * inner ℝ (pauliObservable p) O
  have hIdentity : (CPTPMap.id (dIn := Reg n)).dual O = O := by
    apply HermitianMat.ext
    change (MatrixMap.id (Reg n) ℂ).dual O.mat = O.mat
    rw [MatrixMap.dual_id]
    rfl
  have hCoeff (p : W) : |coeff p| ≤ 1 := by
    simpa only [processPauliCoefficient, hIdentity] using
      process_pauli_coefficient_abs_le_one CPTPMap.id O hO p
  have hCard : low.card = Fintype.card {p : W // pauliWeight p ≤ κ} := by
    let e : low ≃ {p : W // pauliWeight p ≤ κ} :=
      Equiv.subtypeEquivRight (fun p => by simp [low])
    rw [← Fintype.card_coe, Fintype.card_congr e]
  calc
    observablePauliOneNorm O = ∑ p ∈ low, |coeff p| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : pauliWeight p ≤ κ
      · simp [hp, coeff]
      · simp [hp, hHigh p (lt_of_not_ge hp)]
    _ ≤ ∑ _p ∈ low, (1 : ℝ) := Finset.sum_le_sum fun p _ => hCoeff p
    _ = (low.card : ℝ) := by simp
    _ ≤ _ := by
      rw [hCard]
      exact_mod_cast card_low_degree_pauli_le n κ

/-- For a batch of κ-local observables, all queries use a common
tolerance depending on n, κ, and ε, independently of the batch length.
The batch length still enters the logarithmic confidence allocation. -/
theorem calibrated_local_pauli_batch_prediction {n κ : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] [MeasurableSpace (StabilizerDraw n)]
    [MeasurableSingletonClass (StabilizerDraw n)] [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ)
    (hO : ∀ j, ‖(O j).mat‖ ≤ 1) (hLocal : ∀ j, O j ∈ pauliDegreeSubspace n κ)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let k := calibratedPauliDegree ε
    let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
    let τ := accuracy / 2
    let S := Fin (stabilizerQuerySamples n k (Fintype.card J) accuracy δ)
    let μ := Measure.pi (fun _ : J => Measure.pi (fun _ : S => stabilizerDrawLaw n))
    ∀ reply : J → (S → StabilizerDraw n) → S → ℝ,
      (∀ (hτ : 0 ≤ τ) j draw s, (stabilizerProcessQuery (O j) (hO j) τ hτ (draw s)).accepts
        E (reply j draw s)) →
      μ.real {draw | ∃ j, ε^2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
        pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
          (draw j) (reply j (draw j))) ρ)^2 ∂ν} ≤ δ :=
  calibrated_pauli_batch_prediction_of_scale ν hPauli hCycle hMeas E O hO _
    (fun j => observable_pauli_one_norm_le_of_degree (O j) (hO j)
      (inner_pauli_eq_zero_of_degree (hLocal j))) ε δ hε hδ

/-- A polynomial bound in the two Pauli word counts and in 3^k
for the inverse squared query tolerance of the local predictor. -/
theorem calibrated_local_inverse_tolerance_sq_le (n k κ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    1 / (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε / 2)^2 ≤
      8 * (pauliFeatureCap n k : ℝ) * ((3 : ℝ)^k)^2 *
        (2 + 2 * (3 : ℝ)^k * (pauliFeatureCap n κ : ℝ))^2 / ε^2 := by
  let count : ℝ := pauliFeatureCap n k
  let scale : ℝ := pauliFeatureCap n κ
  let base : ℝ := (3 : ℝ)^k
  let root := Real.sqrt (2 * count)
  let factor := max 2 (1 + 2 * Real.sqrt base * scale)
  have hCount : 0 < count := by
    change 0 < (pauliFeatureCap n k : ℝ)
    exact_mod_cast Nat.mul_pos (by omega : 0 < k + 1)
      (pow_pos (by omega : 0 < 3 * max n 1) k)
  have hBase : 1 ≤ base := one_le_pow₀ (by norm_num)
  have hBasePos : 0 < base := zero_lt_one.trans_le hBase
  have hScale : 0 ≤ scale := Nat.cast_nonneg _
  have hRoot : 0 < root := Real.sqrt_pos.2 (by positivity)
  have hFactor : 0 < factor := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hSqrt : Real.sqrt base ≤ base := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hBasePos.le).1
    rw [Real.sq_sqrt hBasePos.le]
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hBase hBasePos.le
  have hFactorLe : factor ≤ 2 + 2 * base * scale := by
    apply max_le
    · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hBasePos.le) hScale]
    · have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSqrt (by norm_num : (0 : ℝ) ≤ 2)) hScale
      linarith
  have hFactorSq := (sq_le_sq₀ hFactor.le (hFactor.le.trans hFactorLe)).2 hFactorLe
  have hRootSq : root^2 = 2 * count := Real.sq_sqrt (by positivity)
  calc
    _ = (root^2 * (base^2 * factor^2) * 4) / ε^2 := by
      change 1 / (ε / (root * (base * factor)) / 2)^2 = _
      field_simp
      norm_num
    _ = 8 * count * base^2 * factor^2 / ε^2 := by rw [hRootSq]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hFactorSq (by positivity)) (sq_nonneg _)

/-- For ε at most one, the chosen degree grows at most logarithmically
with the reciprocal of the requested error. -/
theorem calibrated_pauli_degree_lt_log (ε : ℝ) (hε : 0 < ε) (hεUpper : ε ≤ 1) :
    (calibratedPauliDegree ε : ℝ) <
      (Real.log 2 + 2 * Real.log (1 / ε)) / Real.log (3/2) + 1 := by
  have hPositive : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hRatio : 1 ≤ 2 / ε^2 := (le_div_iff₀ hPositive).2 (by
    nlinarith [sq_nonneg (1 - ε)])
  have hLog : Real.log (2 / ε^2) = Real.log 2 + 2 * Real.log (1 / ε) := by
    rw [Real.log_div (by norm_num) (ne_of_gt hPositive), Real.log_pow,
      Real.log_div one_ne_zero hε.ne', Real.log_one]
    ring
  unfold calibratedPauliDegree
  rw [← hLog]
  exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hRatio) (Real.log_nonneg (by norm_num)))

/-- A single power bounds the number of low-degree features. -/
theorem pauli_feature_cap_le_pow (n k : ℕ) :
    pauliFeatureCap n k ≤ (6 * max n 1)^k := by
  have hk : k + 1 ≤ 2^k := Nat.lt_two_pow_self
  unfold pauliFeatureCap
  calc
    _ ≤ 2^k * (3 * max n 1)^k := Nat.mul_le_mul_right _ hk
    _ = _ := by rw [← mul_pow]; ring

/-- The inverse squared tolerance of the local predictor has a power
bound in the register size, with exponent linear in the two degrees. -/
theorem calibrated_local_inverse_tolerance_sq_le_pow
    (n k κ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    1 / (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε / 2)^2 ≤
      128 * (6 * (max n 1 : ℕ) : ℝ)^(5*k+2*κ) / ε^2 := by
  let r : ℝ := 6 * (max n 1 : ℕ)
  have hr : 3 ≤ r := by
    have hn : (1 : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast le_max_right n 1
    dsimp [r]
    linarith
  have hBase : (3 : ℝ)^k ≤ r^k := pow_le_pow_left₀ (by norm_num) hr _
  have hCount (q : ℕ) : (pauliFeatureCap n q : ℝ) ≤ r^q := by
    have h : (pauliFeatureCap n q : ℝ) ≤ ((6 * max n 1)^q : ℕ) := by
      exact_mod_cast pauli_feature_cap_le_pow n q
    simpa [r] using h
  have hRk : 1 ≤ r^k := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 3).trans hr)
  have hRκ : 1 ≤ r^κ := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 3).trans hr)
  have hProd : 1 ≤ r^k * r^κ := one_le_mul_of_one_le_of_one_le hRk hRκ
  have hScaleBound : 2 + 2 * (3 : ℝ)^k * (pauliFeatureCap n κ : ℝ) ≤ 4 * (r^k * r^κ) := by
    have hmul := mul_le_mul hBase (hCount κ) (by positivity) (by positivity)
    nlinarith only [hmul,hProd]
  calc
    _ ≤ _ := calibrated_local_inverse_tolerance_sq_le n k κ ε hε
    _ ≤ (8 * r^k * (r^k)^2 * (4 * (r^k * r^κ))^2) / ε^2 := by
      gcongr
      exact hCount k
    _ = _ := by
      congr 1
      change 8 * r^k * (r^k)^2 * (4 * (r^k * r^κ))^2 =
        128 * r^(5*k+2*κ)
      rw [pow_add, Nat.mul_comm 5 k, Nat.mul_comm 2 κ, pow_mul r k 5, pow_mul r κ 2]
      ring

/-- The local predictor uses one query per observable and draw. In the
total budget, the number of observables also enters the confidence
logarithm, and the degree-dependent overhead is bounded by one power. -/
theorem calibrated_local_query_count_le_pow (n k κ observables : ℕ) (ε δ : ℝ) (hε : 0 < ε) :
    observables * stabilizerQuerySamples n k observables
      (calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε) δ ≤
    observables * max 1 ⌈
      max 0 (2 * Real.log (2 * pauliFeatureCap n k / (δ / observables))) *
        (128 * (6 * (max n 1 : ℕ) : ℝ)^(5*k+2*κ) / ε^2)⌉₊ := by
  apply Nat.mul_le_mul_left
  unfold stabilizerQuerySamples
  apply max_le_max le_rfl
  apply Nat.ceil_le_ceil
  rw [div_eq_mul_one_div]
  exact mul_le_mul (le_max_right _ _)
    (calibrated_local_inverse_tolerance_sq_le_pow n k κ ε hε)
    (by positivity) (le_max_left _ _)

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
