module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarFirstMoment
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarTwoCopySupport

/-! The exact two-copy moment and gradient variance for normalized Haar. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix Kronecker

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem single_conjugate_entry (v : Matrix.unitaryGroup N ℂ) (a b i j : N × N) :
    twoCopyConjugate v (Matrix.single a b 1) i j =
      let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
      W i a * star (W j b) := by
  let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
  let K : Matrix (N × N) (N × N) ℂ := Matrix.single a b 1
  change (W * K * W.conjTranspose) i j = W i a * star (W j b)
  unfold K
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
  · intro k _ hk
    simp [Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) a b i k hk W]
  · simp

private theorem trace_single_copy_swap (a b : N × N) :
    (Matrix.single a b 1 * (copySwap : Matrix (N × N) (N × N) ℂ)).trace =
      (copySwap : Matrix (N × N) (N × N) ℂ) a b := by
  have h (x y : N × N) :
      (copySwap : Matrix (N × N) (N × N) ℂ) x y = copySwap y x := by
    have hs : x = y.swap ↔ y = x.swap := by
      constructor <;> intro he <;> simpa using (congrArg Prod.swap he).symm
    simp [copySwap, hs]
  rw [Matrix.trace_single_mul, one_smul, h b a]

variable [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]

/-- The entrywise two-copy moment of the normalized Haar probability
measure equals the direct and crossed coefficients in Eq. (A1). -/
theorem normalized_haar_matches_second_moment (hDim : 1 < Fintype.card N) :
    MatchesSecondMomentMeasure (normalizedUnitaryHaar (N := N)) := by
  refine ⟨hDim, fun i j a b => ⟨integrable_haar_two_copy_entry i j a b, ?_⟩⟩
  let K : Matrix (N × N) (N × N) ℂ := Matrix.single a b 1
  let T := twoCopyTwirlMeasure normalizedUnitaryHaar K
  obtain ⟨α, β, hT⟩ := two_copy_invariant_decomposition hDim T
    (fun u => normalized_haar_two_copy_fixed u K)
  have hCoefficients := normalized_haar_two_copy_coefficients hDim K α β hT
  have hEntry := congrArg (fun M : Matrix (N × N) (N × N) ℂ => M i j) hT
  change (∫ v, twoCopyConjugate v K i j ∂(normalizedUnitaryHaar (N := N))) = _ at hEntry
  simp only [K, single_conjugate_entry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hEntry
  rw [hEntry, hCoefficients.1, hCoefficients.2]
  have hTrace : K.trace = (1 : Matrix (N × N) (N × N) ℂ) a b := by
    by_cases hab : a = b
    · subst b
      simp [K]
    · simp [K, hab, Matrix.one_apply_ne hab]
  rw [hTrace, trace_single_copy_swap (N := N) a b]
  unfold haarSecondEntry
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Equation (9) for the actual unitary ansatz and a target drawn from
the normalized Haar probability measure on the complex unitary group. -/
theorem normalized_haar_gradient_variance (hDim : 1 < Fintype.card N)
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    (∫ v, (g v)^2 ∂(normalizedUnitaryHaar (N := N))) -
      (∫ v, g v ∂(normalizedUnitaryHaar (N := N)))^2 =
        2 * traceCoefficient H * generatorVariance G ((U θ : Matrix N N ℂ).mulVec ψ) :=
  measure_design_gradient_variance normalizedUnitaryHaar normalized_haar_matches_first_moment
    (normalized_haar_matches_second_moment hDim) H G hH hG U θ ψ hψ hU

/-- The crossed second moment for actual normalized Haar, retaining both
observables and both tangents separately. -/
theorem haar_traceless_cross_moment (hDim : 1 < Fintype.card N)
    (H K B C : Matrix N N ℂ) (hB : B.trace = 0) :
    (∫ v : Matrix.unitaryGroup N ℂ,
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace *
      ((v : Matrix N N ℂ) * K * (v : Matrix N N ℂ).conjTranspose * C).trace
        ∂normalizedUnitaryHaar) =
    (((H * K).trace - H.trace * K.trace / Fintype.card N) /
      ((Fintype.card N : ℂ)^2 - 1)) * (B * C).trace :=
  integral_traceless_cross_moment (normalized_haar_matches_second_moment hDim) H K B C hB

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
