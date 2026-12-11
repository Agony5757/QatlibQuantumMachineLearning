module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.DilatedVariance
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.Concentration

/-! From the normalized ensemble and local-generator budgets of (C12) to the Haar bound. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

/-- The absolute weight of the reference-expanded ensemble is at most the
largest absolute reference eigenvalue when the training weights sum to one. -/
theorem ensemble_abs_weight_le {I : Type*} [Fintype I]
    (p w : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (W : ℝ) (hw : ∀ i, |w i| ≤ W) :
    (∑ i, |p i * w i|) ≤ W := by
  calc
    _ ≤ ∑ i, p i * W := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hw i) (hp i)
    _ = W := by rw [← Finset.sum_mul, hp', one_mul]

/-- The source's normalized expanded ensemble obeys the dimension bound
under any finite measure with raw second Haar moments. -/
theorem measure_normalized_ensemble_variance_dim_le {I : Type*} [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (μ : Measure (Matrix.unitaryGroup S ℂ))
    [IsFiniteMeasure μ] (hMoment : MatchesSecondMomentMeasure μ) (p w : I → ℝ) (H : I → Matrix S S ℂ)
    (hH : ∀ i, (H i).IsHermitian)
    (G₀ G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (V : Matrix.unitaryGroup (S × D) ℂ)
    (heffective : G = (V : Matrix (S × D) (S × D) ℂ) * G₀ * (V : Matrix _ _ ℂ).conjTranspose)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → S × D → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) (hw : ∀ i, |w i| ≤ W)
    (hGenerator : ‖G₀ ^ 2‖ ≤ L) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost (fun i => p i * w i) H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂μ) - (∫ v, g v ∂μ)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S := by
  apply measure_dilated_ensemble_variance_dim_le μ hMoment _ H hH G hG U θ ψ hψ hU A T W L hT hTrace hPair
    (ensemble_abs_weight_le p w hp hp' W hw)
  rw [Matrix.l2_opNorm_toEuclideanCLM, pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    hG.eq, ← pow_two, heffective, conjugate_generator_sq_norm]
  exact hGenerator

/-- Equation (C12) with its paper weights and generator-square budget.
The effective generator is a unitary conjugate of the local generator
at the point being differentiated. -/
theorem haar_normalized_ensemble_variance_dim_le {I : Type*} [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (hDim : 1 < Fintype.card S) (p w : I → ℝ) (H : I → Matrix S S ℂ)
    (hH : ∀ i, (H i).IsHermitian)
    (G₀ G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (V : Matrix.unitaryGroup (S × D) ℂ)
    (heffective : G = (V : Matrix (S × D) (S × D) ℂ) * G₀ * (V : Matrix _ _ ℂ).conjTranspose)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → S × D → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) (hw : ∀ i, |w i| ≤ W)
    (hGenerator : ‖G₀ ^ 2‖ ≤ L) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost (fun i => p i * w i) H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S :=
  measure_normalized_ensemble_variance_dim_le normalizedUnitaryHaar (normalized_haar_matches_second_moment hDim) p w H hH G₀ G hG V heffective U θ ψ hψ hU A T W L hT
    hTrace hPair hp hp' hw hGenerator

/-- A signed two-term decomposition can have total weight one and
arbitrarily large total absolute weight. -/
theorem signed_reference_weight_abs_unbounded (B : ℝ) :
    ∃ q : Bool → ℝ, (∑ i, q i) = 1 ∧ B < ∑ i, |q i| := by
  let m := |B| + 1
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let q (i : Bool) := if i then 1 + m else -m
  refine ⟨q, ?_, ?_⟩
  · simp [q]
  · have hm' : 0 ≤ 1 + m := by positivity
    simp [q, abs_of_nonneg hm, abs_of_nonneg hm']
    dsimp only [m]
    linarith [le_abs_self B]

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
