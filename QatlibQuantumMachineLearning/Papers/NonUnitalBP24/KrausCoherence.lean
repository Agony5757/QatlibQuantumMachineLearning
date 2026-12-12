module

public import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LimitSetsAndNIBP
public import QuantumInfo.Channels.Bundled

/-! The coherence-vector transformation of a finite Kraus channel in Proposition 1 and
Appendix B of Singkanipa and Lidar (arXiv:2402.08721v6). -/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

open Matrix

variable {A κ : Type*} [Fintype A] [DecidableEq A] [Fintype κ] {m : ℕ}

/-- The trace coordinates in a family of traceless Hermitian basis matrices. -/
noncomputable def coherenceCoords (F : Fin m → Matrix A A ℂ) (X : Matrix A A ℂ) : Fin m → ℝ :=
  fun i => (F i * X).trace.re

/-- The identity offset and the coherence coordinates reconstruct the input as in Eq. (10). -/
noncomputable def coherenceExpansion (F : Fin m → Matrix A A ℂ) (v : Fin m → ℝ) :
    Matrix A A ℂ :=
  ((Fintype.card A : ℝ)⁻¹ : ℂ) • 1 + ∑ j, (v j : ℂ) • F j

/-- The linear coefficient matrix from the Kraus channel in Eq. (14a). -/
noncomputable def krausCoherenceMatrix (F : Fin m → Matrix A A ℂ) (K : κ → Matrix A A ℂ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => coherenceCoords F (MatrixMap.of_kraus K K (F j)) i

/-- The coherence shift of the maximally mixed input, as in Eq. (14b). -/
noncomputable def krausCoherenceShift (F : Fin m → Matrix A A ℂ) (K : κ → Matrix A A ℂ) :
    Fin m → ℝ :=
  fun i => (Fintype.card A : ℝ)⁻¹ * coherenceCoords F (MatrixMap.of_kraus K K 1) i

omit [DecidableEq A] in
private theorem kraus_apply (K : κ → Matrix A A ℂ) (X : Matrix A A ℂ) :
    MatrixMap.of_kraus K K X = ∑ α, K α * X * (K α)ᴴ := by
  simp [MatrixMap.of_kraus, LinearMap.sum_apply]

omit [DecidableEq A] in
private theorem cast_trace_mul_of_hermitian {X Y : Matrix A A ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (((X * Y).trace.re : ℝ) : ℂ) = (X * Y).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star ((X * Y).trace) = (X * Y).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq,
    Matrix.trace_mul_comm]

omit [DecidableEq A] in
private theorem isHermitian_kraus_term (K : Matrix A A ℂ) {X : Matrix A A ℂ}
    (hX : X.IsHermitian) : (K * X * Kᴴ).IsHermitian := by
  change (K * X * Kᴴ)ᴴ = K * X * Kᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

omit [DecidableEq A] in
/-- In a Hermitian basis the complex sum in Eq. (14a) is real and exactly gives the
linear coordinates of the Physlib Kraus map. -/
theorem krausCoherenceMatrix_entry (F : Fin m → Matrix A A ℂ) (K : κ → Matrix A A ℂ)
    (hF : ∀ i, (F i).IsHermitian) (i j : Fin m) :
    (krausCoherenceMatrix F K i j : ℂ) = ∑ α, (F i * (K α * F j * (K α)ᴴ)).trace := by
  simp only [krausCoherenceMatrix, coherenceCoords, kraus_apply, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun α _ =>
    cast_trace_mul_of_hermitian (hF i) (isHermitian_kraus_term (K α) (hF j))

/-- In a Hermitian basis the trace sum in Eq. (14b) gives the exact real affine shift. -/
theorem krausCoherenceShift_entry (F : Fin m → Matrix A A ℂ) (K : κ → Matrix A A ℂ)
    (hF : ∀ i, (F i).IsHermitian) (i : Fin m) :
    (krausCoherenceShift F K i : ℂ) =
      ((Fintype.card A : ℝ)⁻¹ : ℂ) * ∑ α, (F i * (K α * (K α)ᴴ)).trace := by
  simp only [krausCoherenceShift, coherenceCoords, kraus_apply, Matrix.mul_one, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv]
  congr 1
  exact Finset.sum_congr rfl fun α _ => by
    simpa only [Matrix.mul_one] using
      cast_trace_mul_of_hermitian (hF i)
        (isHermitian_kraus_term (K α) Matrix.isHermitian_one)

/-- Taking the trace coordinates of the expansion recovers the supplied coefficient vector
for a trace-orthonormal traceless family. -/
theorem coherenceCoords_expansion (F : Fin m → Matrix A A ℂ)
    (htrace : ∀ i, (F i).trace = 0)
    (horth : ∀ i j, (F i * F j).trace.re = if i = j then 1 else 0)
    (v : Fin m → ℝ) :
    coherenceCoords F (coherenceExpansion F v) = v := by
  funext i
  simp only [coherenceCoords, coherenceExpansion, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, htrace,
    Matrix.trace_sum, smul_eq_mul]
  simp [horth, mul_ite]

/-- The actual finite Kraus map induces the affine transformation of Eq. (13) on every
input represented by the reconstruction of Eq. (10). -/
theorem kraus_coherence_affine (F : Fin m → Matrix A A ℂ) (K : κ → Matrix A A ℂ)
    (v : Fin m → ℝ) :
    coherenceCoords F (MatrixMap.of_kraus K K (coherenceExpansion F v)) =
      affineMap (krausCoherenceMatrix F K) (krausCoherenceShift F K) v := by
  funext i
  simp only [coherenceCoords, coherenceExpansion, map_add, map_smul, map_sum, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    Complex.add_re, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, affineMap,
    Pi.add_apply, Matrix.mulVec, dotProduct, krausCoherenceMatrix, krausCoherenceShift]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-- Proposition 1 for a bundled Physlib CPTP channel acting on a physical input state.
The spanning hypothesis expresses that Eq. (10) holds in the chosen trace coordinates. -/
theorem prop1_kraus_coherence (F : Fin m → Matrix A A ℂ) (K : κ → Matrix A A ℂ)
    (hK : ∑ α, (K α)ᴴ * K α = 1) (ρ : MState A)
    (hρ : ρ.M.mat = coherenceExpansion F (coherenceCoords F ρ.M.mat)) :
    coherenceCoords F ((CPTPMap.of_kraus_CPTPMap K hK) ρ).M.mat =
      affineMap (krausCoherenceMatrix F K) (krausCoherenceShift F K)
        (coherenceCoords F ρ.M.mat) := by
  change coherenceCoords F (MatrixMap.of_kraus K K ρ.M.mat) = _
  calc
    _ = coherenceCoords F
        (MatrixMap.of_kraus K K (coherenceExpansion F (coherenceCoords F ρ.M.mat))) :=
      congrArg (fun X => coherenceCoords F (MatrixMap.of_kraus K K X)) hρ
    _ = _ := kraus_coherence_affine F K _

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
