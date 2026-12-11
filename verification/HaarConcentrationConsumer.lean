module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarConcentration
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

private noncomputable def basisZero (n : ℕ) : Fin (2 ^ n) → ℂ :=
  Pi.single ⟨0, pow_pos (by decide) n⟩ 1

private theorem basisZero_unit (n : ℕ) : star (basisZero n) ⬝ᵥ basisZero n = 1 := by
  simp [basisZero, dotProduct, Pi.single_apply]

private def paritySign (n : ℕ) (i : Fin (2 ^ n)) : ℂ :=
  if i.val % 2 = 0 then 1 else -1

private def diagParity (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal (paritySign n)

private theorem diagParity_hermitian (n : ℕ) : (diagParity n).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [diagParity, paritySign]
    split_ifs <;> simp
  · simp [diagParity, h, Ne.symm h]

private theorem diagParity_sq (n : ℕ) : (diagParity n) ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  simp only [diagParity, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp [paritySign]
    split_ifs <;> norm_num
  · simp [h]

private theorem diagParity_trace_sq (n : ℕ) :
    (((diagParity n) ^ 2).trace).re ≤ 1 * (2 : ℝ) ^ n := by
  rw [diagParity_sq, Matrix.trace_one, Fintype.card_fin]
  have hre : (((2 ^ n : ℕ) : ℂ)).re = (2 : ℝ) ^ n := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re, Nat.cast_pow, Nat.cast_ofNat]
  rw [hre, one_mul]

private theorem opNorm_one_le {N : Type*} [Fintype N] [DecidableEq N] :
    ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

private def dilatedParity (n : ℕ) : Matrix (Fin (2 ^ n) × Unit) (Fin (2 ^ n) × Unit) ℂ :=
  diagParity n ⊗ₖ (1 : Matrix Unit Unit ℂ)

private theorem dilatedParity_hermitian (n : ℕ) : (dilatedParity n).IsHermitian := by
  unfold dilatedParity Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, (diagParity_hermitian n).eq, Matrix.conjTranspose_one]

private theorem dilatedParity_sq (n : ℕ) : (dilatedParity n) ^ 2 = 1 := by
  rw [pow_two, dilatedParity, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hmul : diagParity n * diagParity n = 1 := by simpa only [pow_two] using diagParity_sq n
  rw [hmul, Matrix.one_kronecker_one]

private theorem diagParity_trace_norm_le (n : ℕ) :
    ‖(diagParity n).trace‖ ≤ 1 * (2 : ℝ) ^ n := by
  have htr : ‖(diagParity n).trace‖ ≤ ∑ _i : Fin (2 ^ n), (1 : ℝ) := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [diagParity, paritySign]
    split_ifs <;> simp
  simpa using htr

private theorem unit_one_eigenvalue (r : Unit) :
    (Matrix.isHermitian_one (n := Unit) (α := ℂ)).eigenvalues r = 1 := by
  have hv := (Matrix.isHermitian_one (n := Unit) (α := ℂ)).mulVec_eigenvectorBasis r
  have hne : ((Matrix.isHermitian_one (n := Unit) (α := ℂ)).eigenvectorBasis r : Unit → ℂ) () ≠ 0 := by
    intro hz
    have : ‖((Matrix.isHermitian_one (n := Unit) (α := ℂ)).eigenvectorBasis r)‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [hz]
    linarith [((Matrix.isHermitian_one (n := Unit) (α := ℂ)).eigenvectorBasis.orthonormal.1 r)]
  have h0 := congrFun hv ()
  simp only [Matrix.one_mulVec, Pi.smul_apply] at h0
  have hC : ((Matrix.isHermitian_one (n := Unit) (α := ℂ)).eigenvalues r : ℂ) = 1 := by
    apply mul_right_cancel₀ hne
    simpa [one_mul] using h0.symm
  exact Complex.ofReal_injective hC

example [∀ n, MeasurableSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    (P Q : ∀ n, Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (θ : ℕ → ℝ) :
    let g := fun n v => deriv (fun t =>
      learningCost (diagParity n) (pureDensity (basisZero n))
        (singleLayerCircuit (diagParity n) (diagParity_hermitian n) (P n) (Q n) t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂normalizedUnitaryHaar) -
      (∫ v, g n v ∂normalizedUnitaryHaar)^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) :=
  normalized_haar_layered_gradient_variance_bigO
    (fun n => Fintype.card_fin (2 ^ n))
    diagParity diagParity diagParity_hermitian diagParity_hermitian
    P Q θ basisZero basisZero_unit
    1 1 (Filter.Eventually.of_forall fun n => ⟨diagParity_trace_sq n, by
      rw [diagParity_sq]
      exact opNorm_one_le⟩)

example [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    (H G : Matrix (Fin 4) (Fin 4) ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (P Q : Matrix.unitaryGroup (Fin 4) ℂ) (θ : ℝ)
    (htrace : (H ^ 2).trace.re ≤ 4) (hnorm : ‖G ^ 2‖ ≤ 1) :
    let g := fun v => deriv (fun t =>
      learningCost H (pureDensity (basisZero 2)) (singleLayerCircuit G hG P Q t) v) θ
    normalizedUnitaryHaar.real {v | (1 / 2 : ℝ) ≤ |g v|} ≤ 4 := by
  let G' := (P : Matrix (Fin 4) (Fin 4) ℂ) * G * (P : Matrix (Fin 4) (Fin 4) ℂ).conjTranspose
  have hG' : G'.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hG
  have hnorm' : ‖G' ^ 2‖ ≤ 1 := by
    rw [show G' = _ from rfl, conjugate_generator_sq_norm]
    exact hnorm
  have h := (normalized_haar_gradient_chebyshev H G' hH hG'
    (singleLayerCircuit G hG P Q) θ (basisZero 2) (basisZero_unit 2)
    (single_layer_circuit_hasDerivAt G hG P Q θ) (by simp) 1 1
    (by simpa using htrace) hnorm' (1 / 2) (by norm_num)).2
  simpa using h.trans (by norm_num)

example [∀ n, MeasurableSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    (P Q : ∀ n, Matrix.unitaryGroup (Fin (2 ^ n) × Unit) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, Unit → (Fin (2 ^ n) × Unit) × Unit → ℂ)
    (hψ : ∀ n i, ‖(WithLp.toLp 2 (ψ n i) : EuclideanSpace ℂ ((Fin (2 ^ n) × Unit) × Unit))‖ = 1) :
    let K (_ : Unit) : Matrix Unit Unit ℂ := 1
    let g := fun n v => deriv (fun t =>
      productReferenceEnsembleCost (fun _ : Unit => (1 : ℝ))
        (fun _ => diagParity n) K (ψ n)
        (singleLayerCircuit (dilatedParity n) (dilatedParity_hermitian n) (P n) (Q n) t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂normalizedUnitaryHaar) -
      (∫ v, g n v ∂normalizedUnitaryHaar)^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  refine haar_layered_reference_variance_bigO
    (fun n => Fintype.card_fin (2 ^ n))
    (fun _ _ => (1 : ℝ)) (fun _ _ => by norm_num) (fun _ => by simp)
    (fun n _ => diagParity n) (fun n _ => diagParity_hermitian n)
    (fun _ _ => 1) (fun _ _ => Matrix.isHermitian_one)
    dilatedParity dilatedParity_hermitian
    P Q θ ψ hψ 1 1 1 1 (by norm_num) ?_
  refine Filter.Eventually.of_forall fun n => ⟨fun _ => diagParity_trace_norm_le n, ?_, ?_, ?_⟩
  · intro _ _
    have hmul : diagParity n * diagParity n = 1 := by simpa only [pow_two] using diagParity_sq n
    rw [hmul, Matrix.trace_one, Fintype.card_fin]
    simp
  · intro _ r
    simp [unit_one_eigenvalue r]
  · rw [dilatedParity_sq]
    exact opNorm_one_le

example {J : ℕ → Type*} [∀ n, Fintype (J n)]
    [∀ n, MeasurableSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    (weight : ∀ n, J n → ℝ) (target : ∀ n, J n → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hw : ∀ n j, 0 ≤ weight n j) (hw' : ∀ n, ∑ j, weight n j = 1)
    (hm : ∀ᶠ n in Filter.atTop, MatchesSecondMoment (weight n) (target n))
    (P Q : ∀ n, Matrix.unitaryGroup (Fin (2 ^ n) × Unit) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, Unit → (Fin (2 ^ n) × Unit) × Unit → ℂ)
    (hψ : ∀ n i, ‖(WithLp.toLp 2 (ψ n i) : EuclideanSpace ℂ ((Fin (2 ^ n) × Unit) × Unit))‖ = 1) :
    let K (_ : Unit) : Matrix Unit Unit ℂ := 1
    let g := fun n v => deriv (fun t =>
      productReferenceEnsembleCost (fun _ : Unit => (1 : ℝ))
        (fun _ => diagParity n) K (ψ n)
        (singleLayerCircuit (dilatedParity n) (dilatedParity_hermitian n) (P n) (Q n) t) v) (θ n)
    (fun n => (∑ j, weight n j * (g n (target n j)) ^ 2) -
      (∑ j, weight n j * g n (target n j))^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  refine finite_layered_reference_variance_bigO
    (fun n => Fintype.card_fin (2 ^ n)) weight target hw hw' hm
    (fun _ _ => (1 : ℝ)) (fun _ _ => by norm_num) (fun _ => by simp)
    (fun n _ => diagParity n) (fun n _ => diagParity_hermitian n)
    (fun _ _ => 1) (fun _ _ => Matrix.isHermitian_one)
    dilatedParity dilatedParity_hermitian
    P Q θ ψ hψ 1 1 1 1 (by norm_num) ?_
  refine Filter.Eventually.of_forall fun n => ⟨fun _ => diagParity_trace_norm_le n, ?_, ?_, ?_⟩
  · intro _ _
    have hmul : diagParity n * diagParity n = 1 := by simpa only [pow_two] using diagParity_sq n
    rw [hmul, Matrix.trace_one, Fintype.card_fin]
    simp
  · intro _ r
    simp [unit_one_eigenvalue r]
  · rw [dilatedParity_sq]
    exact opNorm_one_le

example [∀ n, MeasurableSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    (ν : ∀ n, Measure (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hlo : ∀ n, ENNReal.ofReal (1 - 1 / 5) • normalizedUnitaryHaar ≤ ν n)
    (hhi : ∀ n, ν n ≤ ENNReal.ofReal (1 + 1 / 5) • normalizedUnitaryHaar)
    (P Q : ∀ n, Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (θ : ℕ → ℝ) :
    let g := fun n v => deriv (fun t =>
      learningCost (diagParity n) (pureDensity (basisZero n))
        (singleLayerCircuit (diagParity n) (diagParity_hermitian n) (P n) (Q n) t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂(ν n)) - (∫ v, g n v ∂(ν n))^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  let G' (n : ℕ) :=
    (P n : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * diagParity n *
      (P n : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).conjTranspose
  have hG' (n : ℕ) : (G' n).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ (diagParity_hermitian n)
  exact measure_order_gradient_variance_bigO
    (fun n => Fintype.card_fin (2 ^ n)) ν (fun _ => 1 / 5)
    (Filter.Eventually.of_forall fun n => ⟨by norm_num, by norm_num, hlo n, hhi n⟩)
    diagParity G' diagParity_hermitian hG'
    (fun n => singleLayerCircuit (diagParity n) (diagParity_hermitian n) (P n) (Q n)) θ
    basisZero basisZero_unit
    (fun n => single_layer_circuit_hasDerivAt (diagParity n) (diagParity_hermitian n) (P n) (Q n) (θ n))
    P diagParity (fun _ => rfl)
    1 1 (Filter.Eventually.of_forall fun n => ⟨diagParity_trace_sq n, by
      rw [diagParity_sq]
      exact opNorm_one_le⟩)
