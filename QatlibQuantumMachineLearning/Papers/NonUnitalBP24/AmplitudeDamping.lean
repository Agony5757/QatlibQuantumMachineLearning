module

public import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.KrausCoherence
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import Mathlib.Tactic.FinCases

/-! Eq. (92) of Singkanipa and Lidar gives a physical single-qubit amplitude-damping
channel. Its coefficients here use the normalized Pauli basis of Eq. (15). -/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
  (pauliMatrix pauliX pauliY pauliZ pauliMatrix_zero pauliMatrix_one pauliMatrix_two
    pauliExpectation trace_pauliX_mul trace_pauliY_mul trace_pauliZ_mul bloch_reconstruction)

/-- The three Hilbert–Schmidt-normalized Pauli matrices in the order X, Y, Z. -/
noncomputable def normalizedPauli (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliMatrix i

private theorem inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- The normalized Pauli family has zero trace and identity trace Gram matrix. -/
theorem normalizedPauli_trace_gram :
    (∀ i, (normalizedPauli i).trace = 0) ∧
      ∀ i j, (normalizedPauli i * normalizedPauli j).trace.re = if i = j then 1 else 0 := by
  constructor
  · intro i
    fin_cases i <;>
      simp [normalizedPauli, Matrix.trace_fin_two, pauliX, pauliY, pauliZ]
  · intro i j
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [normalizedPauli, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, ← mul_assoc]
    fin_cases i <;> fin_cases j <;>
      norm_num [trace_pauliX_mul, trace_pauliY_mul, trace_pauliZ_mul, pauliX, pauliY, pauliZ,
        Complex.I_mul_I] <;> nlinarith [hs]

/-- Every physical qubit state has Eq. (10)'s expansion in the normalized Pauli basis. -/
theorem normalizedPauli_expansion (ρ : MState (Fin 2)) :
    ρ.M.mat = coherenceExpansion normalizedPauli (coherenceCoords normalizedPauli ρ.M.mat) := by
  have hcoord (i : Fin 3) :
      coherenceCoords normalizedPauli ρ.M.mat i =
        (Real.sqrt 2)⁻¹ * pauliExpectation i ρ.M.mat := by
    unfold coherenceCoords normalizedPauli pauliExpectation
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hoff : ((Fintype.card (Fin 2) : ℝ) : ℂ)⁻¹ = 1 / 2 := by norm_num
  have hscale :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, inv_sqrt_two_mul_self]
    norm_num
  calc
    _ = (1 / 2 : ℂ) •
        (1 + ∑ i, (pauliExpectation i ρ.M.mat : ℂ) • pauliMatrix i) :=
      bloch_reconstruction ρ.M.mat ⟨ρ.psd, ρ.tr'⟩
    _ = _ := by
      simp only [coherenceExpansion, smul_add, Finset.smul_sum, hcoord, normalizedPauli,
        Complex.ofReal_mul, smul_smul]
      rw [hoff]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_right_comm, hscale]

/-- The two Kraus operators of the amplitude-damping channel in Eq. (92). -/
noncomputable def amplitudeDampingKraus (γ : ℝ) (α : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if α = 0 then !![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)]
  else !![0, (Real.sqrt γ : ℂ); 0, 0]

private theorem sqrt_mul_complex {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The amplitude-damping Kraus family satisfies the trace-preserving completeness relation. -/
theorem amplitudeDamping_complete {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∑ α, (amplitudeDampingKraus γ α)ᴴ * amplitudeDampingKraus γ α) = 1 := by
  ext i j
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [amplitudeDampingKraus, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, sqrt_mul_complex hγ, sqrt_mul_complex (sub_nonneg.mpr hγ1)]

/-- The amplitude-damping channel acting on Physlib mixed states. -/
noncomputable def amplitudeDampingChannel (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    CPTPMap (Fin 2) (Fin 2) :=
  CPTPMap.of_kraus_CPTPMap (amplitudeDampingKraus γ) (amplitudeDamping_complete hγ hγ1)

/-- The concrete matrix entries of the amplitude-damping channel from its Kraus sum. -/
theorem amplitudeDamping_apply {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    MatrixMap.of_kraus (amplitudeDampingKraus γ) (amplitudeDampingKraus γ) X =
      !![X 0 0 + (γ : ℂ) * X 1 1, (Real.sqrt (1 - γ) : ℂ) * X 0 1;
        (Real.sqrt (1 - γ) : ℂ) * X 1 0, ((1 - γ : ℝ) : ℂ) * X 1 1] := by
  have hq : (Real.sqrt γ : ℂ) ^ 2 = (γ : ℂ) := by
    simpa only [pow_two] using sqrt_mul_complex hγ
  have hr : (Real.sqrt (1 - γ) : ℂ) ^ 2 = 1 - (γ : ℂ) := by
    simpa [pow_two] using sqrt_mul_complex (sub_nonneg.mpr hγ1)
  rw [MatrixMap.of_kraus_eq_sum_conj, LinearMap.sum_apply, Fin.sum_univ_two]
  change amplitudeDampingKraus γ 0 * X * (amplitudeDampingKraus γ 0)ᴴ +
    amplitudeDampingKraus γ 1 * X * (amplitudeDampingKraus γ 1)ᴴ = _
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [amplitudeDampingKraus]
  all_goals ring_nf
  all_goals first | rw [hq] | rw [hr]
  all_goals ring

/-- The three damping coefficients, in coherence-coordinate order X, Y, Z. -/
noncomputable def amplitudeDampingRates (γ : ℝ) : Fin 3 → ℝ :=
  fun i => if i = 2 then 1 - γ else Real.sqrt (1 - γ)

private theorem amplitudeDamping_apply_pauli {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (j : Fin 3) :
    MatrixMap.of_kraus (amplitudeDampingKraus γ) (amplitudeDampingKraus γ) (pauliMatrix j) =
      (amplitudeDampingRates γ j : ℂ) • pauliMatrix j := by
  rw [amplitudeDamping_apply hγ hγ1]
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [amplitudeDampingRates, pauliX, pauliY, pauliZ, smul_eq_mul]
  all_goals ring

/-- In the normalized Pauli basis, the linear coefficients of amplitude damping are the
diagonal entries √(1−γ), √(1−γ), and 1−γ. -/
theorem amplitudeDamping_matrix {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus γ) =
      Matrix.diagonal (amplitudeDampingRates γ) := by
  ext i j
  change (normalizedPauli i * MatrixMap.of_kraus (amplitudeDampingKraus γ)
    (amplitudeDampingKraus γ) (normalizedPauli j)).trace.re = _
  have hmap :
      MatrixMap.of_kraus (amplitudeDampingKraus γ) (amplitudeDampingKraus γ) (normalizedPauli j) =
        (amplitudeDampingRates γ j : ℂ) • normalizedPauli j := by
    unfold normalizedPauli
    rw [map_smul, amplitudeDamping_apply_pauli hγ hγ1, smul_comm]
  rw [hmap, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    normalizedPauli_trace_gram.2, Matrix.diagonal_apply]
  split_ifs with h <;> simp_all

/-- The amplitude-damping shift is zero on X and Y, and γ/√2 on the normalized Z axis. -/
theorem amplitudeDamping_shift {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    krausCoherenceShift normalizedPauli (amplitudeDampingKraus γ) =
      ![0, 0, γ * (Real.sqrt 2)⁻¹] := by
  ext i
  simp only [krausCoherenceShift, coherenceCoords, normalizedPauli, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Fintype.card_fin, Nat.cast_ofNat]
  rw [amplitudeDamping_apply hγ hγ1]
  fin_cases i <;>
    norm_num [trace_pauliX_mul, trace_pauliY_mul, trace_pauliZ_mul, Matrix.one_apply, Complex.sub_re]
  all_goals ring

/-- A physical amplitude-damping output has precisely the calculated affine coordinates. -/
theorem amplitudeDamping_output_coords {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ : MState (Fin 2)) :
    coherenceCoords normalizedPauli ((amplitudeDampingChannel γ hγ hγ1) ρ).M.mat =
      affineMap (Matrix.diagonal (amplitudeDampingRates γ)) ![0, 0, γ * (Real.sqrt 2)⁻¹]
        (coherenceCoords normalizedPauli ρ.M.mat) := by
  rw [← amplitudeDamping_matrix hγ hγ1, ← amplitudeDamping_shift hγ hγ1]
  exact prop1_kraus_coherence normalizedPauli _ _ ρ (normalizedPauli_expansion ρ)

/-- Iteration of the physical channel agrees with the layered affine model used in Theorem 1. -/
theorem amplitudeDamping_iterate_coords {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ : MState (Fin 2)) (L : ℕ) :
    coherenceCoords normalizedPauli
        (((fun σ => amplitudeDampingChannel γ hγ hγ1 σ)^[L]) ρ).M.mat =
      layeredCoherence L (fun _ => krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus γ))
        (fun _ => krausCoherenceShift normalizedPauli (amplitudeDampingKraus γ))
        (coherenceCoords normalizedPauli ρ.M.mat) := by
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [Function.iterate_succ_apply', amplitudeDamping_output_coords, ih,
        ← amplitudeDamping_matrix hγ hγ1, ← amplitudeDamping_shift hγ hγ1]
      rfl

/-- The linear part of amplitude damping contracts by √(1−γ) in coherence norm. -/
theorem amplitudeDamping_contracts {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : Fin 3 → ℝ) :
    vecNorm (krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus γ) *ᵥ v) ≤
      Real.sqrt (1 - γ) * vecNorm v := by
  let s := Real.sqrt (1 - γ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 - γ := Real.sq_sqrt (sub_nonneg.mpr hγ1)
  have hs1 : s ≤ 1 := (sq_le_sq₀ hs0 zero_le_one).mp (by rw [hsq]; linarith)
  have hss : 1 - γ ≤ s := by
    rw [← hsq, pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hs0
  have hsqNorm :
      vecNormSq (krausCoherenceMatrix normalizedPauli (amplitudeDampingKraus γ) *ᵥ v) ≤
        s ^ 2 * vecNormSq v := by
    rw [amplitudeDamping_matrix hγ hγ1]
    unfold vecNormSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Matrix.mulVec_diagonal, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hi0 : 0 ≤ amplitudeDampingRates γ i := by
      unfold amplitudeDampingRates
      split_ifs <;> first | exact sub_nonneg.mpr hγ1 | exact hs0
    have his : amplitudeDampingRates γ i ≤ s := by
      unfold amplitudeDampingRates
      split_ifs <;> first | exact hss | exact le_rfl
    exact (sq_le_sq₀ hi0 hs0).mpr his
  apply (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg hs0 (vecNorm_nonneg _))).mp
  simpa only [vecNorm, mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)] using hsqNorm

/-- The coherence shift has Euclidean norm γ/√2, strictly positive for nonzero damping. -/
theorem amplitudeDamping_shift_norm {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    vecNorm (krausCoherenceShift normalizedPauli (amplitudeDampingKraus γ)) =
      γ * (Real.sqrt 2)⁻¹ := by
  rw [amplitudeDamping_shift hγ hγ1]
  simp [vecNorm, vecNormSq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg hγ (inv_nonneg.mpr (Real.sqrt_nonneg _)))]

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
