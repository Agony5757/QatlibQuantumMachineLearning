module

public import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.AmplitudeDamping
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Fixed-width amplitude-damping trainability example for arXiv:2402.08721v6 §5.2. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerExample

open Matrix
open scoped ComplexOrder

/-- The input density matrix is a positive semidefinite rank-one projector. -/
theorem purePlus_psd : (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] :
    Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h := (Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℂ)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec, smul_eq_mul]

/-- The physical |+⟩ density matrix. -/
noncomputable def plusState : MState (Fin 2) where
  M := ⟨!![1 / 2, 1 / 2; 1 / 2, 1 / 2], purePlus_psd.isHermitian.isSelfAdjoint⟩
  nonneg := HermitianMat.zero_le_iff.mpr purePlus_psd
  tr := by
    change (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 1
    norm_num [Matrix.trace_fin_two]

/-- The relative phase of a computational-basis rotation. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem phase_add (θ φ : ℝ) : phase (θ + φ) = phase θ * phase φ := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_star (θ : ℝ) : star (phase θ) = phase (-θ) := by
  change (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp [phase, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem phase_star_mul (θ : ℝ) : (starRingEnd ℂ) (phase θ) * phase θ = 1 := by
  change star (phase θ) * phase θ = 1
  rw [phase_star, ← phase_add, neg_add_cancel, phase_zero]

/-- A single Kraus operator for the diagonal unitary. -/
noncomputable def phaseGate (θ : ℝ) (_ : Unit) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, phase θ]

/-- The diagonal gate has a trace-preserving Kraus representation. -/
theorem phaseGate_complete (θ : ℝ) :
    (∑ k, (phaseGate θ k)ᴴ * phaseGate θ k) = 1 := by
  rw [Fintype.sum_unique]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, phase_star_mul]

/-- The Kraus matrix is the standard Pauli-Z rotation times a common phase. -/
theorem phaseGate_eq_pauliZ_rotation (θ : ℝ) :
    phaseGate θ () =
      phase (θ / 2) • Matrix.diagonal ![phase (-θ / 2), phase (θ / 2)] := by
  have h0 : phase (θ / 2) * phase (-θ / 2) = 1 := by
    rw [← phase_add, show θ / 2 + -θ / 2 = 0 by ring, phase_zero]
  have h1 : phase (θ / 2) * phase (θ / 2) = phase θ := by
    rw [← phase_add, show θ / 2 + θ / 2 = θ by ring]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseGate, smul_eq_mul, h0, h1]

/-- The qubit Z rotation channel, with the common global phase removed from its Kraus matrix. -/
noncomputable def rotZ (θ : ℝ) : CPTPMap (Fin 2) (Fin 2) :=
  CPTPMap.of_kraus_CPTPMap (phaseGate θ) (phaseGate_complete θ)

private theorem rotZ_m10 (θ : ℝ) (ρ : MState (Fin 2)) :
    (rotZ θ ρ).M.mat 1 0 = phase θ * ρ.M.mat 1 0 := by
  change MatrixMap.of_kraus (phaseGate θ) (phaseGate θ) ρ.M.mat 1 0 = _
  rw [MatrixMap.of_kraus_eq_sum_conj, LinearMap.sum_apply, Fintype.sum_unique]
  simp [phaseGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact Or.inl rfl

private theorem damping_m10 {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ρ : MState (Fin 2)) :
    (amplitudeDampingChannel γ hγ hγ1 ρ).M.mat 1 0 =
      (Real.sqrt (1 - γ) : ℂ) * ρ.M.mat 1 0 := by
  change MatrixMap.of_kraus (amplitudeDampingKraus γ) (amplitudeDampingKraus γ) ρ.M.mat 1 0 = _
  rw [amplitudeDamping_apply hγ hγ1]
  rfl

/-- The layer sequence in Eq. (40) for this example, in chronological order. -/
noncomputable def run (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    List ℝ → MState (Fin 2) → MState (Fin 2)
  | [], ρ => ρ
  | θ :: θs, ρ => run γ hγ hγ1 θs (amplitudeDampingChannel γ hγ hγ1 (rotZ θ ρ))

/-- The lower off-diagonal entry acquires the product of damping and phase factors. -/
theorem run_m10 (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (angles : List ℝ) (ρ : MState (Fin 2)) :
    (run γ hγ hγ1 angles ρ).M.mat 1 0 =
      ((Real.sqrt (1 - γ) : ℂ) ^ angles.length) * phase angles.sum * ρ.M.mat 1 0 := by
  induction angles generalizing ρ with
  | nil => simp [run, phase_zero]
  | cons θ θs ih =>
    rw [run, ih, damping_m10, rotZ_m10, List.length_cons, List.sum_cons, phase_add, pow_succ]
    ring

/-- Measurement of the Pauli X observable on the actual physical output state. -/
noncomputable def costX (ρ : MState (Fin 2)) : ℝ :=
  ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * ρ.M.mat).trace.re

private theorem costX_eq_m10 (ρ : MState (Fin 2)) : costX ρ = 2 * (ρ.M.mat 1 0).re := by
  have h := ρ.M.H.apply 0 1
  unfold costX
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change ((0 * ρ.M.mat 0 0 + 1 * ρ.M.mat 1 0) +
    (1 * ρ.M.mat 0 1 + 0 * ρ.M.mat 1 1)).re = _
  simp only [zero_mul, one_mul, zero_add, add_zero, Complex.add_re]
  rw [← h]
  simp
  ring

/-- The prefix contains strong damping; the last two layers have weak damping. -/
noncomputable def noisyCost (early : List ℝ) (θ φ : ℝ) : ℝ :=
  costX (run (1 / 2) (by norm_num) (by norm_num) [θ, φ]
    (run (15 / 16) (by norm_num) (by norm_num) early plusState))

/-- The corresponding noiseless cost, with the same parameterized unitary layers. -/
noncomputable def noiselessCost (early : List ℝ) (θ φ : ℝ) : ℝ :=
  costX (run 0 (by norm_num) (by norm_num) (early ++ [θ, φ]) plusState)

private theorem sqrt_damp_strong : Real.sqrt (1 - (15 / 16 : ℝ)) = 1 / 4 := by
  rw [show (1 : ℝ) - 15 / 16 = (1 / 4 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_damp_weak_sq : ((Real.sqrt (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
  norm_num

/-- The Pauli X signal decays by a factor of four at every early layer. -/
theorem noisyCost_formula (early : List ℝ) (θ φ : ℝ) :
    noisyCost early θ φ = (1 / 2) * (1 / 4 : ℝ)^early.length *
      Real.cos (early.sum + θ + φ) := by
  rw [noisyCost, costX_eq_m10, run_m10, run_m10, sqrt_damp_strong]
  have hl : ([θ, φ] : List ℝ).length = 2 := rfl
  rw [hl, sqrt_damp_weak_sq]
  have hstate : plusState.M.mat 1 0 = (1 / 2 : ℂ) := rfl
  rw [hstate]
  have hphase : phase ([θ, φ] : List ℝ).sum * phase early.sum =
      phase (early.sum + θ + φ) := by
    rw [← phase_add]
    congr 1
    simp only [List.sum_cons, List.sum_nil, add_zero]
    ring
  have hc : (phase (early.sum + θ + φ)).re = Real.cos (early.sum + θ + φ) :=
    Complex.exp_ofReal_mul_I_re _
  have hs : ((1 / 2 : ℂ) * phase ([θ, φ] : List ℝ).sum *
      ((↑(1 / 4 : ℝ)) ^ early.length * phase early.sum * (1 / 2 : ℂ))) =
      (((1 / 4 : ℝ) * (1 / 4 : ℝ)^early.length : ℝ) : ℂ) * phase (early.sum + θ + φ) := by
    rw [← hphase]
    push_cast
    ring
  rw [hs, Complex.re_ofReal_mul, hc]
  ring

/-- Removing the noise recovers the full-amplitude cosine fringe. -/
theorem noiselessCost_formula (early : List ℝ) (θ φ : ℝ) :
    noiselessCost early θ φ = Real.cos (early.sum + θ + φ) := by
  rw [noiselessCost, costX_eq_m10, run_m10]
  simp only [sub_zero, Real.sqrt_one, Complex.ofReal_one, one_pow, one_mul]
  rw [List.sum_append]
  have hstate : plusState.M.mat 1 0 = (1 / 2 : ℂ) := rfl
  rw [hstate, mul_comm (phase _) (1 / 2 : ℂ),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [phase, Complex.exp_ofReal_mul_I_re, List.sum_cons, List.sum_nil, add_zero]
  rw [← add_assoc (early.sum) θ φ]
  ring

/-- A late-layer derivative that retains an exponentially decaying prefix factor. -/
theorem noisyCost_hasDerivAt (early : List ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t => noisyCost early t φ)
      ((1 / 2 : ℝ) * (1 / 4 : ℝ)^early.length * -(Real.sin (early.sum + θ + φ))) θ := by
  have harg : HasDerivAt (fun t : ℝ => early.sum + t + φ) 1 θ :=
    ((hasDerivAt_id θ).const_add early.sum).add_const φ
  convert (harg.cos.const_mul ((1 / 2 : ℝ) * (1 / 4 : ℝ)^early.length)) using 1
  · exact funext fun t => noisyCost_formula early t φ
  · ring

/-- The noiseless circuit has the ordinary unsuppressed sinusoidal derivative. -/
theorem noiselessCost_hasDerivAt (early : List ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t => noiselessCost early t φ) (-(Real.sin (early.sum + θ + φ))) θ := by
  have harg : HasDerivAt (fun t : ℝ => early.sum + t + φ) 1 θ :=
    ((hasDerivAt_id θ).const_add early.sum).add_const φ
  convert harg.cos using 1
  · exact funext fun t => noiselessCost_formula early t φ
  · ring

/-- The same depth dependence holds for the gradient at an arbitrary early location. -/
theorem noisyCost_early_hasDerivAt (anglesBefore anglesAfter : List ℝ) (x θ φ : ℝ) :
    HasDerivAt (fun t => noisyCost (anglesBefore ++ t :: anglesAfter) θ φ)
      ((1 / 2 : ℝ) * (1 / 4 : ℝ)^(anglesBefore.length + 1 + anglesAfter.length) *
        -(Real.sin (anglesBefore.sum + x + anglesAfter.sum + θ + φ))) x := by
  have harg : HasDerivAt (fun t : ℝ => anglesBefore.sum + t + anglesAfter.sum + θ + φ) 1 x :=
    ((((hasDerivAt_id x).const_add anglesBefore.sum).add_const anglesAfter.sum).add_const θ).add_const φ
  convert (harg.cos.const_mul ((1 / 2 : ℝ) * (1 / 4 : ℝ)^(anglesBefore.length + 1 + anglesAfter.length))) using 1
  · funext t
    rw [noisyCost_formula]
    simp [List.sum_append, Nat.add_comm 1, add_assoc]
  · ring

/-- The final location also has the same depth-dependent suppression. -/
theorem noisyCost_last_hasDerivAt (early : List ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t => noisyCost early θ t)
      ((1 / 2 : ℝ) * (1 / 4 : ℝ)^early.length * -(Real.sin (early.sum + θ + φ))) φ := by
  have harg : HasDerivAt (fun t : ℝ => early.sum + θ + t) 1 φ :=
    (hasDerivAt_id φ).const_add (early.sum + θ)
  convert (harg.cos.const_mul ((1 / 2 : ℝ) * (1 / 4 : ℝ)^early.length)) using 1
  · exact funext fun t => noisyCost_formula early θ t
  · ring

/-- Uniform suppression at the penultimate layer while the noiseless gradient can be one. -/
theorem penultimate_uniform_bound (early : List ℝ) (θ φ : ℝ) :
    |deriv (fun t => noisyCost early t φ) θ| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ)^early.length := by
  have hcoef : 0 ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ)^early.length := by positivity
  rw [(noisyCost_hasDerivAt early θ φ).deriv, abs_mul, abs_of_nonneg hcoef, abs_neg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcoef

/-- The noiseless late gradient attains magnitude one at every depth. -/
theorem penultimate_noiseless_abs_deriv_one (k : ℕ) :
    |deriv (fun t => noiselessCost (List.replicate k 0) t 0) (Real.pi / 2)| = 1 := by
  rw [(noiselessCost_hasDerivAt (List.replicate k 0) (Real.pi / 2) 0).deriv, abs_neg]
  simp

/-- Nonzero amplitude damping is non-unital as a bundled Physlib channel. -/
theorem damping_unital_failure {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (amplitudeDampingChannel γ hγ.le hγ1).map 1 ≠ 1 := by
  intro h
  change MatrixMap.of_kraus (amplitudeDampingKraus γ) (amplitudeDampingKraus γ) 1 = 1 at h
  rw [amplitudeDamping_apply hγ.le hγ1] at h
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 0 0).re) h
  norm_num at h00
  linarith

/-- Early-layer linear norm is at most 1/4, uniformly for every input. -/
theorem early_linear_le (v : Fin 3 → ℝ) :
    vecNorm (krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus (15 / 16)) *ᵥ v) ≤
      (1 / 4 : ℝ) * vecNorm v := by
  simpa only [sqrt_damp_strong] using
    amplitudeDamping_contracts (γ := 15 / 16) (by norm_num) (by norm_num) v

/-- Late-layer smallest singular value is at least 1/2, with strict contraction as well. -/
theorem late_linear_bounds (v : Fin 3 → ℝ) :
    let M := krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus (1 / 2))
    (1 / 2 : ℝ) * vecNorm v ≤ vecNorm (M *ᵥ v) ∧
      vecNorm (M *ᵥ v) ≤ Real.sqrt (1 / 2) * vecNorm v := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [amplitudeDamping_matrix (γ := 1 / 2) (by norm_num) (by norm_num)]
    have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 / 2 : ℝ)) := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
      norm_num
    have hsq : (1 / 2 : ℝ)^2 * vecNormSq v ≤
        vecNormSq (Matrix.diagonal (amplitudeDampingRates (1 / 2)) *ᵥ v) := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mulVec_diagonal, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hi : (1 / 2 : ℝ) ≤ amplitudeDampingRates (1 / 2) i := by
        unfold amplitudeDampingRates
        split_ifs <;> first | exact hroot | norm_num
      exact (sq_le_sq₀ (by norm_num) (by linarith)).mpr hi
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (vecNorm_nonneg _)) (vecNorm_nonneg _)).mp
    simpa only [mul_pow, vecNorm, Real.sq_sqrt (vecNormSq_nonneg _)] using hsq
  · have h := amplitudeDamping_contracts (γ := 1 / 2) (by norm_num) (by norm_num) v
    norm_num at h ⊢
    exact h

/-- Definition 2 holds simultaneously at every location of the noisy circuit.
The exponent counts the early layers, so the total depth is `k + 2`. -/
theorem all_locations_suppressed (k : ℕ) (θ φ : ℝ) :
    let bound := (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k
    (∀ early : List ℝ, early.length = k →
      |deriv (fun t => noisyCost early t φ) θ| ≤ bound ∧
      |deriv (fun t => noisyCost early θ t) φ| ≤ bound) ∧
    (∀ (before after : List ℝ) (x : ℝ), before.length + 1 + after.length = k →
      |deriv (fun t => noisyCost (before ++ t :: after) θ φ) x| ≤ bound) := by
  intro bound
  have hb : 0 ≤ bound := by unfold bound; positivity
  have hs (z : ℝ) : |bound * -Real.sin z| ≤ bound := by
    rw [abs_mul, abs_of_nonneg hb, abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one z) hb
  constructor
  · intro early hk
    rw [(noisyCost_hasDerivAt early θ φ).deriv, (noisyCost_last_hasDerivAt early θ φ).deriv, hk]
    exact ⟨hs _, hs _⟩
  · intro before after x hk
    rw [(noisyCost_early_hasDerivAt before after x θ φ).deriv, hk]
    exact hs _

/-- The derivative equals the actual difference of the two shifted Pauli X costs. -/
theorem noisyCost_parameter_shift (early : List ℝ) (θ φ : ℝ) :
    deriv (fun t => noisyCost early t φ) θ =
      (noisyCost early (θ + Real.pi / 2) φ - noisyCost early (θ - Real.pi / 2) φ) / 2 := by
  rw [(noisyCost_hasDerivAt early θ φ).deriv, noisyCost_formula, noisyCost_formula,
    show early.sum + (θ + Real.pi / 2) + φ = early.sum + θ + φ + Real.pi / 2 by ring,
    show early.sum + (θ - Real.pi / 2) + φ = early.sum + θ + φ - Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two]
  ring

/-- Two half-damping layers with zero phase halve the incoming X expectation. -/
theorem two_late_readout (ρ : MState (Fin 2)) :
    costX (run (1 / 2) (by norm_num) (by norm_num) [0, 0] ρ) = (ρ.M.mat 1 0).re := by
  rw [costX_eq_m10, run_m10, show ([0, 0] : List ℝ).length = 2 by rfl,
    sqrt_damp_weak_sq, show ([0, 0] : List ℝ).sum = 0 by simp, phase_zero]
  simp

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LateLayerExample
