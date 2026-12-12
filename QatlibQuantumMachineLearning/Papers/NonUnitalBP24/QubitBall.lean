module

public import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.AmplitudeDamping
public import Mathlib.Analysis.Matrix.PosDef

/-! The single-qubit non-unital contraction lemma of arXiv:2402.08721v6, Appendix E.2. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

open Matrix
open scoped ComplexOrder
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliX pauliY pauliZ)

open scoped MatrixOrder in
/-- Lemma 1, inequality direction. The Kadison–Schwarz bound and trace preservation
give purity nonincrease for a unital channel in any finite dimension. -/
theorem unital_purity_le {A : Type*} [Fintype A] [DecidableEq A]
    (N : CPTPMap A A) (hu : N.map 1 = 1) (ρ : MState A) :
    ((N ρ).M.mat * (N ρ).M.mat).trace.re ≤ (ρ.M.mat * ρ.M.mat).trace.re := by
  have h := Matrix.PosSemidef.trace_mono
    (MatrixMap.cp_subunital_kadison_schwarz N.cp hu.le ρ.M.mat)
  rw [N.TP] at h
  change ((N ρ).M.matᴴ * (N ρ).M.mat).trace ≤ (ρ.M.matᴴ * ρ.M.mat).trace at h
  rw [(N ρ).M.H.eq, ρ.M.H.eq] at h
  exact h.1

private noncomputable def rawQubit (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let x := ((Real.sqrt 2)⁻¹ * v 0 : ℝ)
  let y := ((Real.sqrt 2)⁻¹ * v 1 : ℝ)
  let z := ((Real.sqrt 2)⁻¹ * v 2 : ℝ)
  !![1 / 2 + (z : ℂ), (x : ℂ) - (y : ℂ) * Complex.I;
    (x : ℂ) + (y : ℂ) * Complex.I, 1 / 2 - (z : ℂ)]

private theorem coherenceExpansion_eq_rawQubit (v : Fin 3 → ℝ) :
    coherenceExpansion normalizedPauli v = rawQubit v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coherenceExpansion, normalizedPauli, rawQubit, Fin.sum_univ_three, pauliX, pauliY,
      pauliZ, Matrix.one_apply, Complex.ofReal_mul, smul_eq_mul] <;> ring

private theorem rawQubit_hermitian (v : Fin 3 → ℝ) : (rawQubit v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rawQubit, sub_eq_add_neg]

private theorem rawQubit_trace (v : Fin 3 → ℝ) : (rawQubit v).trace = 1 := by
  simp [rawQubit, Matrix.trace_fin_two]; ring

private theorem inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem rawQubit_det (v : Fin 3 → ℝ) :
    (rawQubit v).det = ((1 / 4 - vecNormSq v / 2 : ℝ) : ℂ) := by
  have hdet (x y z : ℂ) :
      (1 / 2 + z) * (1 / 2 - z) - (x - y * Complex.I) * (x + y * Complex.I) =
        1 / 4 - (x ^ 2 + y ^ 2 + z ^ 2) := by
    calc
      _ = 1 / 4 - (x ^ 2 + z ^ 2) + y ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [Matrix.det_fin_two]
  change ((1 / 2 + ((Real.sqrt 2)⁻¹ * v 2 : ℝ)) *
      (1 / 2 - ((Real.sqrt 2)⁻¹ * v 2 : ℝ)) -
      (((Real.sqrt 2)⁻¹ * v 0 : ℝ) - ((Real.sqrt 2)⁻¹ * v 1 : ℝ) * Complex.I) *
        (((Real.sqrt 2)⁻¹ * v 0 : ℝ) + ((Real.sqrt 2)⁻¹ * v 1 : ℝ) * Complex.I) : ℂ) = _
  have hreal :
      (1 / 4 : ℝ) -
        (((Real.sqrt 2)⁻¹ * v 0) ^ 2 + ((Real.sqrt 2)⁻¹ * v 1) ^ 2 +
          ((Real.sqrt 2)⁻¹ * v 2) ^ 2) = 1 / 4 - vecNormSq v / 2 := by
    simp only [mul_pow, inv_sqrt_two_sq, vecNormSq, Fin.sum_univ_three]
    ring
  rw [hdet]
  have hcast := congrArg Complex.ofReal hreal
  push_cast at hcast ⊢
  exact hcast

private theorem two_by_two_trace_one_sq (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B.trace = 1) : B * B + B.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = B := by
  rw [Matrix.trace_fin_two] at hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  · linear_combination (B 0 0) * hB
  · linear_combination (B 0 1) * hB
  · linear_combination (B 1 0) * hB
  · linear_combination (B 1 1) * hB

/-- The inputs in Appendix E.2 are exactly the normalized Pauli ball of radius 1/√2. -/
theorem qubit_coherence_ball_iff_posSemidef (v : Fin 3 → ℝ) :
    (coherenceExpansion normalizedPauli v).PosSemidef ↔ vecNormSq v ≤ 1 / 2 := by
  rw [coherenceExpansion_eq_rawQubit]
  constructor
  · intro h
    have hdet := (Complex.nonneg_iff.mp h.det_nonneg).1
    rw [rawQubit_det, Complex.ofReal_re] at hdet
    linarith
  · intro hv
    let B := rawQubit v
    have hdet : 0 ≤ B.det := by
      change 0 ≤ (rawQubit v).det
      rw [rawQubit_det, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith, rfl⟩
    have h := (Matrix.posSemidef_conjTranspose_mul_self B).add
      (Matrix.PosSemidef.one.smul hdet)
    rwa [(rawQubit_hermitian v).eq, two_by_two_trace_one_sq B (rawQubit_trace v)] at h

/-- Every real vector in the Pauli ball is represented by a physical Physlib state. -/
noncomputable def qubitOfCoherence (v : Fin 3 → ℝ) (hv : vecNormSq v ≤ 1 / 2) :
    MState (Fin 2) where
  M := ⟨coherenceExpansion normalizedPauli v,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (by
      rw [coherenceExpansion_eq_rawQubit]
      exact rawQubit_hermitian v)⟩
  nonneg := HermitianMat.zero_le_iff.mpr ((qubit_coherence_ball_iff_posSemidef v).mpr hv)
  tr := by
    change (coherenceExpansion normalizedPauli v).trace.re = 1
    rw [coherenceExpansion_eq_rawQubit, rawQubit_trace, Complex.one_re]

/-- Reconstruction recovers the given normalized Pauli coordinates. -/
theorem qubitOfCoherence_coords (v : Fin 3 → ℝ) (hv : vecNormSq v ≤ 1 / 2) :
    coherenceCoords normalizedPauli (qubitOfCoherence v hv).M.mat = v :=
  coherenceCoords_expansion normalizedPauli normalizedPauli_trace_gram.1
    normalizedPauli_trace_gram.2 v

/-- Every physical qubit lies in the normalized coherence ball. -/
theorem qubit_coherence_ball (ρ : MState (Fin 2)) :
    vecNormSq (coherenceCoords normalizedPauli ρ.M.mat) ≤ 1 / 2 := by
  apply (qubit_coherence_ball_iff_posSemidef _).mp
  rw [← normalizedPauli_expansion]
  exact ρ.psd

/-- Linear and affine coefficients of a general bundled Physlib qubit channel. -/
noncomputable def qubitCoherenceMatrix (N : CPTPMap (Fin 2) (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => coherenceCoords normalizedPauli (N.map (normalizedPauli j)) i

/-- Translation of the origin under the channel in normalized coordinates. -/
noncomputable def qubitCoherenceShift (N : CPTPMap (Fin 2) (Fin 2)) : Fin 3 → ℝ :=
  fun i => (1 / 2 : ℝ) * coherenceCoords normalizedPauli (N.map 1) i

/-- The CPTP action on qubit states agrees with its affine representation. -/
theorem qubit_channel_coherence_affine (N : CPTPMap (Fin 2) (Fin 2)) (ρ : MState (Fin 2)) :
    coherenceCoords normalizedPauli (N ρ).M.mat =
      affineMap (qubitCoherenceMatrix N) (qubitCoherenceShift N)
        (coherenceCoords normalizedPauli ρ.M.mat) := by
  let v := coherenceCoords normalizedPauli ρ.M.mat
  change coherenceCoords normalizedPauli (N.map ρ.M.mat) =
    affineMap (qubitCoherenceMatrix N) (qubitCoherenceShift N) v
  rw [show ρ.M.mat = coherenceExpansion normalizedPauli v from normalizedPauli_expansion ρ]
  funext i
  simp only [coherenceCoords, coherenceExpansion, map_add, map_smul, map_sum, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    Complex.add_re, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, affineMap,
    Pi.add_apply, Matrix.mulVec, dotProduct, qubitCoherenceMatrix, qubitCoherenceShift]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · norm_num [Fintype.card_fin, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-- The normalized translation vanishes exactly for unital maps. -/
theorem qubit_coherenceShift_eq_zero_iff_unital (N : CPTPMap (Fin 2) (Fin 2)) :
    qubitCoherenceShift N = 0 ↔ N.map 1 = 1 := by
  have hzero : vecNormSq (0 : Fin 3 → ℝ) ≤ 1 / 2 := by simp [vecNormSq]
  let σ := qubitOfCoherence 0 hzero
  have hσ : σ.M.mat = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    norm_num [σ, qubitOfCoherence, coherenceExpansion, Fintype.card_fin]
  have hσ' := qubit_channel_coherence_affine N σ
  rw [qubitOfCoherence_coords, affineMap, Matrix.mulVec_zero, zero_add] at hσ'
  constructor
  · intro h
    have hN : (N σ).M.mat = σ.M.mat := by
      rw [normalizedPauli_expansion (N σ), hσ', h]
      rfl
    change N.map σ.M.mat = σ.M.mat at hN
    rw [hσ, map_smul] at hN
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℂ) ≠ 0)) hN
  · intro h
    funext i
    simp [qubitCoherenceShift, h, coherenceCoords, normalizedPauli_trace_gram.1]

private theorem vecNormSq_smul {m : ℕ} (a : ℝ) (v : Fin m → ℝ) :
    vecNormSq (a • v) = a ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem vecNormSq_zero_eq_iff {m : ℕ} (v : Fin m → ℝ) :
    vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 ≤ vecNormSq v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hz : v i = 0 := by nlinarith
    exact hz
  · rintro rfl
    simp [vecNormSq]

/-- Evaluating the channel at antipodal inputs makes the translation cross terms cancel. -/
theorem affine_linear_sq_le_of_preserves_ball {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (c : Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (hball : ∀ v, vecNormSq v ≤ r → vecNormSq (affineMap M c v) ≤ r)
    (v : Fin m → ℝ) :
    vecNormSq (M *ᵥ v) ≤ (1 - vecNormSq c / r) * vecNormSq v := by
  have hboundary (u : Fin m → ℝ) (hu : vecNormSq u = r) :
      vecNormSq (M *ᵥ u) + vecNormSq c ≤ r := by
    have hneg : vecNormSq (-u) = r := by simpa [vecNormSq] using hu
    have hp := hball u hu.le
    have hm := hball (-u) hneg.le
    rw [affineMap] at hp
    rw [affineMap, Matrix.mulVec_neg] at hm
    have hpara : vecNormSq (M *ᵥ u + c) + vecNormSq (-(M *ᵥ u) + c) =
        2 * (vecNormSq (M *ᵥ u) + vecNormSq c) := by
      simp only [vecNormSq, Pi.add_apply, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  by_cases hv : vecNormSq v = 0
  · rw [(vecNormSq_zero_eq_iff v).mp hv, Matrix.mulVec_zero]
    simp [vecNormSq]
  · have hvp := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hv)
    let a := Real.sqrt (r / vecNormSq v)
    have ha : a ^ 2 = r / vecNormSq v := Real.sq_sqrt (div_nonneg hr.le hvp.le)
    have hu : vecNormSq (a • v) = r := by
      rw [vecNormSq_smul, ha, div_mul_cancel₀ r hv]
    have hb := hboundary (a • v) hu
    rw [Matrix.mulVec_smul, vecNormSq_smul, ha] at hb
    have hbound : r / vecNormSq v * vecNormSq (M *ᵥ v) ≤ r - vecNormSq c := by
      linarith
    have hscaled : r * vecNormSq (M *ᵥ v) ≤ (r - vecNormSq c) * vecNormSq v := by
      rw [← show (r / vecNormSq v * vecNormSq (M *ᵥ v)) * vecNormSq v =
        r * vecNormSq (M *ᵥ v) by field_simp]
      exact mul_le_mul_of_nonneg_right hbound hvp.le
    apply (mul_le_mul_iff_of_pos_left hr).mp
    calc
      _ ≤ (r - vecNormSq c) * vecNormSq v := hscaled
      _ = _ := by field_simp

/-- A physical qubit channel maps the entire coherence ball into itself. -/
theorem qubit_channel_preserves_coherence_ball (N : CPTPMap (Fin 2) (Fin 2)) (v : Fin 3 → ℝ)
    (hv : vecNormSq v ≤ 1 / 2) :
    vecNormSq (affineMap (qubitCoherenceMatrix N) (qubitCoherenceShift N) v) ≤ 1 / 2 := by
  have h := qubit_coherence_ball (N (qubitOfCoherence v hv))
  rwa [qubit_channel_coherence_affine, qubitOfCoherence_coords] at h

/-- A qubit channel's translation bounds its squared linear contraction factor. -/
theorem qubit_channel_linear_contraction_sq (N : CPTPMap (Fin 2) (Fin 2)) (v : Fin 3 → ℝ) :
    vecNormSq (qubitCoherenceMatrix N *ᵥ v) ≤
      (1 - 2 * vecNormSq (qubitCoherenceShift N)) * vecNormSq v := by
  convert affine_linear_sq_le_of_preserves_ball (qubitCoherenceMatrix N) (qubitCoherenceShift N)
    (by norm_num : (0 : ℝ) < 1 / 2) (qubit_channel_preserves_coherence_ball N) v using 1
  ring

/-- The Hilbert–Schmidt distance of two physical qubit density matrices. -/
noncomputable def qubitHSDistance (ρ σ : MState (Fin 2)) : ℝ :=
  let D := ρ.M.mat - σ.M.mat
  Real.sqrt ((Dᴴ * D).trace.re)

/-- Hilbert–Schmidt distance is Euclidean distance in the normalized Pauli coordinates. -/
theorem qubitHSDistance_eq_coherenceNorm (ρ σ : MState (Fin 2)) :
    qubitHSDistance ρ σ = vecNorm
      (coherenceCoords normalizedPauli ρ.M.mat - coherenceCoords normalizedPauli σ.M.mat) := by
  let D := ρ.M.mat - σ.M.mat
  let v := coherenceCoords normalizedPauli ρ.M.mat - coherenceCoords normalizedPauli σ.M.mat
  have hD : Dᴴ = D := by
    dsimp [D]
    exact (ρ.M.H.sub σ.M.H).eq
  have hcoords : coherenceCoords normalizedPauli D = v := by
    funext i
    simp [D, v, coherenceCoords, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hexp : D = ∑ j, (v j : ℂ) • normalizedPauli j := by
    change ρ.M.mat - σ.M.mat = _
    conv_lhs =>
      rw [normalizedPauli_expansion ρ, normalizedPauli_expansion σ]
    simp only [coherenceExpansion, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, v,
      Pi.sub_apply, Complex.ofReal_sub, sub_smul]
  change Real.sqrt ((Dᴴ * D).trace.re) = Real.sqrt (vecNormSq v)
  rw [hD]
  congr 1
  conv_lhs => rw [show D * D = (∑ j, (v j : ℂ) • normalizedPauli j) * D from
    congrArg (· * D) hexp]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul]
  change (∑ j, v j * coherenceCoords normalizedPauli D j) = vecNormSq v
  simp only [hcoords, vecNormSq, pow_two]

/-- Lemma 5 of 2402.08721v6. Every non-unital qubit CPTP channel strictly contracts
Hilbert–Schmidt distance, with explicit uniform factor √(1−2‖c‖²). -/
theorem lemma5_nonunital_qubit_hs_contractive (N : CPTPMap (Fin 2) (Fin 2))
    (hnonunital : N.map 1 ≠ 1) :
    let q := Real.sqrt (1 - 2 * vecNormSq (qubitCoherenceShift N))
    0 ≤ q ∧ q < 1 ∧
      ∀ ρ σ : MState (Fin 2), qubitHSDistance (N ρ) (N σ) ≤ q * qubitHSDistance ρ σ := by
  let s := vecNormSq (qubitCoherenceShift N)
  let q := Real.sqrt (1 - 2 * s)
  have hshift : qubitCoherenceShift N ≠ 0 :=
    fun h => hnonunital ((qubit_coherenceShift_eq_zero_iff_unital N).mp h)
  have hs0 : 0 < s := lt_of_le_of_ne (vecNormSq_nonneg _) fun hs =>
    hshift ((vecNormSq_zero_eq_iff _).mp hs.symm)
  have hs : s ≤ 1 / 2 := by
    simpa only [affineMap, Matrix.mulVec_zero, zero_add] using
      qubit_channel_preserves_coherence_ball N 0 (by simp [vecNormSq])
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqSq : q ^ 2 = 1 - 2 * s := Real.sq_sqrt (by linarith)
  refine ⟨hq0, (sq_lt_sq₀ hq0 zero_le_one).mp (by linarith), ?_⟩
  intro ρ σ
  rw [qubitHSDistance_eq_coherenceNorm, qubitHSDistance_eq_coherenceNorm,
    qubit_channel_coherence_affine, qubit_channel_coherence_affine]
  apply (lemma3_hs_contractive_iff_linear _ _ q).mpr
  intro v
  apply (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg hq0 (vecNorm_nonneg _))).mp
  rw [mul_pow, vecNorm, vecNorm, Real.sq_sqrt (vecNormSq_nonneg _),
    Real.sq_sqrt (vecNormSq_nonneg _), hqSq]
  exact qubit_channel_linear_contraction_sq N v

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
