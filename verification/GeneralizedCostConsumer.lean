module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ApproximateMeanCounterexample
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ChannelOrderCounterexample
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.CrossTermCounterexample
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.DilatedVariance
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.GeneralizedCost
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.LayeredGenerator
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ReferenceDecomposition
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.SignedReferenceCounterexample

open scoped BigOperators Matrix
open MeasureTheory
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

/-- The witness exposes a derivative of one to an ordinary importer
when the inverse target precedes the replacing qubit ansatz. -/
example (V : Matrix.unitaryGroup Bool ℂ) :
    deriv (fun t => targetThenAnsatzExpectation (qubitSign.kronecker (1 : HermitianMat Unit ℂ))
      (MState.pure (Ket.basis false ⊗ᵠ Ket.basis ())) (CPTPMap.replacement (phaseState t)) V) 0 = 1 :=
  (target_then_ansatz_replacement_deriv V).deriv

#check mean_reference_cost_deriv_zero
#check haar_mean_reference_cost_deriv_zero
#check haar_reference_differentiation_commutes
#check haar_target_then_ansatz_mean_deriv_eq_one
#check haar_traceless_cross_moment
#check haar_cross_term_differs_from_printed_C15
#check spectral_reference_normalized_expectation
#check finite_reference_cost_expansion
#check haar_product_reference_variance_dim_le
#check finite_unitary_targets_match_second_measure
#check finite_product_reference_variance_dim_le
#check finite_layered_reference_variance_dim_le

/-- At two system qubits, the signed decomposition gives an actual
Haar gradient variance of at least eight at the origin. -/
example [MeasurableSpace (Matrix.unitaryGroup (Bool × (Fin 1 → Bool)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Bool × (Fin 1 → Bool)) ℂ)] :
    let g := fun v => deriv (fun θ => learningCost signedAmplifiedObservable
      (pureDensity (signedZeroBasis (fun _ : Fin 1 => false))) (signedAmplifiedAnsatz θ) v) 0
    8 ≤ (∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 := by
  have bound := signed_amplified_qubit_variance 1
  norm_num at bound
  exact bound

/-- At two system qubits, the signed decomposition with a spanning
training ensemble has actual Haar gradient variance at least eight. -/
example [MeasurableSpace (Matrix.unitaryGroup (Bool × (Fin 1 → Bool)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Bool × (Fin 1 → Bool)) ℂ)] :
    let g := fun v => deriv (fun θ => signedSpanningCost (fun _ : Fin 1 => false) θ v) 0
    8 ≤ (∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 := by
  have bound := signed_spanning_haar_qubit_variance 1
  norm_num at bound
  exact bound

/-- An ordinary consumer can instantiate the approximate-design example
with epsilon one half and obtain a mean actual derivative of one third. -/
example [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    ∃ ν : Measure (Matrix.unitaryGroup Bool ℂ), IsProbabilityMeasure ν ∧
      (∫ v, deriv (fun t => qubitTiltCost t v) 0 ∂ν) = 1 / 3 := by
  obtain ⟨ν, _, _, hν, _, _, _, _, hMean, _⟩ :=
    strong_approx_design_nonzero_mean (1 / 2) (by norm_num) (by norm_num)
  exact ⟨ν, hν, by simpa only [mul_one_div, mul_one, div_self (by norm_num : (2 : ℝ) ≠ 0)] using hMean⟩

/-- Instantiate the actual derivative bound with (n) qubits in S and
an independent finite dilation. The bound retains the physical (2^n) denominator. -/
example {n : ℕ} (hn : 1 < 2 ^ n)
    {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ)]
    (q : I → ℝ) (H : I → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hH : ∀ i, (H i).IsHermitian)
    (G : Matrix ((Fin n → Bool) × D) ((Fin n → Bool) × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup ((Fin n → Bool) × D) ℂ)
    (θ : ℝ) (ψ : I → (Fin n → Bool) × D → ℂ) (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt
      (fun t => (U t : Matrix ((Fin n → Bool) × D) ((Fin n → Bool) × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix ((Fin n → Bool) × D) ((Fin n → Bool) × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * (2:ℝ) ^ n)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * (2:ℝ) ^ n)
    (hWeight : ∑ i, |q i| ≤ W)
    (hGenerator : ‖Matrix.toEuclideanCLM (n := (Fin n → Bool) × D) (𝕜 := ℂ) G‖ ^ 2 ≤ L) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost q H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      (8 * W^2 * (T + A^2) * L) / (2:ℝ) ^ n := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  have hd : 1 < Fintype.card (Fin n → Bool) := hcard ▸ hn
  have res := haar_dilated_ensemble_variance_dim_le hd q H hH G hG U θ ψ hψ hU A T W L hT
    (by simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using hTrace)
    (by simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using hPair) hWeight hGenerator
  simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using res
