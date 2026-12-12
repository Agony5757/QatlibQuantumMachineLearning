module

import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.QubitBall
import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LocalPauliScaling
import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerCounterexample
import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerSignal
import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.DirectionMoments

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Verification.NonUnitalBP24

open Matrix
open QatlibQuantumMachineLearning.Papers.NonUnitalBP24

/-- Complete damping is an actual nonunital qubit channel to which Lemma 5 applies. -/
theorem complete_damping_contracts (ρ σ : MState (Fin 2)) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      qubitHSDistance (amplitudeDampingChannel 1 (by norm_num) (by norm_num) ρ)
        (amplitudeDampingChannel 1 (by norm_num) (by norm_num) σ) ≤ q * qubitHSDistance ρ σ := by
  let N := amplitudeDampingChannel 1 (by norm_num) (by norm_num)
  have hn : N.map 1 ≠ 1 := by
    intro h
    change MatrixMap.of_kraus (amplitudeDampingKraus 1) (amplitudeDampingKraus 1) 1 = 1 at h
    rw [amplitudeDamping_apply (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)] at h
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) h
    norm_num at h00
  have hc := lemma5_nonunital_qubit_hs_contractive N hn
  let q := Real.sqrt (1 - 2 * vecNormSq (qubitCoherenceShift N))
  exact ⟨q, hc.1, hc.2.1, hc.2.2 ρ σ⟩

/-- The two-qubit counterexample satisfies the repaired bound and violates the printed bound. -/
theorem two_qubit_coefficient_bounds :
    Real.sqrt 2 < nonidentityCoefficientNorm twoQubitOneLocalCoefficients ∧
      nonidentityCoefficientNorm twoQubitOneLocalCoefficients ≤ Real.sqrt 6 := by
  refine ⟨eq36_counterexample_two_qubits, ?_⟩
  have h := localPauli_coefficientNorm_le_factorial (n := 2) (K := 1)
    twoQubitOneLocalCoefficients (by decide) (by decide) (hmax := 1)
    (by norm_num) twoQubitOneLocalCoefficients_local
    (fun p _ => twoQubitOneLocalCoefficients_abs_le_one p)
  have h' : nonidentityCoefficientNorm twoQubitOneLocalCoefficients ≤
      Real.sqrt 3 * Real.sqrt 2 := by simpa using h
  rwa [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) * 2 = 6 by norm_num] at h'

open QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerExample

/-- The two physical circuits disagree by an exact exponential factor at a late gate. -/
theorem fixed_width_gradient_witness (k : ℕ) :
    |deriv (fun θ => noisyCost (List.replicate k 0) θ 0) (Real.pi / 2)| =
      (1 / 2 : ℝ) * (1 / 4 : ℝ)^k ∧
    |deriv (fun θ => noiselessCost (List.replicate k 0) θ 0) (Real.pi / 2)| = 1 := by
  refine ⟨?_, penultimate_noiseless_abs_deriv_one k⟩
  rw [(noisyCost_hasDerivAt (List.replicate k 0) (Real.pi / 2) 0).deriv]
  simp [abs_mul]

/-- In the alternative circuit a reset followed by a transverse rotation
gives a nonvanishing gradient for arbitrarily long prefixes. -/
example (k : ℕ) : deriv (fun θ => resetCost (List.replicate k 0) 0 θ plusState) 0 = 1 / 2 :=
  resetCost_late_derivative _ _ _

/-- Compare any early gate with a late one using the same depth constant. -/
example (before after : List ℝ) (x θ φ : ℝ) :
    |deriv (fun t => noisyCost (before ++ t :: after) θ φ) x| ≤
      (1 / 2 : ℝ) * (1 / 4 : ℝ)^(before.length + 1 + after.length) :=
  (all_locations_suppressed _ θ φ).2 before after x rfl

/-- A unit direction has second moment one over the dimension. -/
example {d : ℕ} (v : Fin d → ℝ) (hv : vecNormSq v = 1) :
    (∑ b : Fin d → Bool, dotProduct v (signDirection b) ^ 2) / (2 : ℝ)^d = 1 / d := by
  rw [sign_projection_second_moment, hv]

/-- A positive power bound on the early matrix permits complete reset. -/
example (v : Fin 3 → ℝ) :
    vecNorm (krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus 1) *ᵥ v) ≤
      (1 / 4 : ℝ) * vecNorm v := by
  rw [reset_linear_zero]
  exact mul_nonneg (by norm_num) (vecNorm_nonneg _)

end QatlibQuantumMachineLearning.Verification.NonUnitalBP24
