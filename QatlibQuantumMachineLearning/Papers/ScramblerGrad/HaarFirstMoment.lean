module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.NormalizedHaar
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Group.Integral

/-! First conjugation moment of normalized Haar measure on the unitary group. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

private def conjugate (u : Matrix.unitaryGroup N ℂ) (H : Matrix N N ℂ) : Matrix N N ℂ :=
  (u : Matrix N N ℂ) * H * (u : Matrix N N ℂ).conjTranspose

private theorem conjugate_mul (u v : Matrix.unitaryGroup N ℂ) (H : Matrix N N ℂ) :
    conjugate (u * v) H = conjugate u (conjugate v H) := by
  change ((u : Matrix N N ℂ) * (v : Matrix N N ℂ)) * H *
    ((u : Matrix N N ℂ) * (v : Matrix N N ℂ)).conjTranspose =
    (u : Matrix N N ℂ) * ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) *
      (u : Matrix N N ℂ).conjTranspose
  simp only [Matrix.conjTranspose_mul, mul_assoc]

private def signFlip (i : N) : Matrix.unitaryGroup N ℂ :=
  let s := fun k : N => if k = i then (-1 : ℂ) else 1
  ⟨Matrix.diagonal s, Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [s, hk])⟩

private theorem sign_flip_off_diagonal (i j : N) (hij : i ≠ j) (H : Matrix N N ℂ) :
    conjugate (signFlip i) H i j = -H i j := by
  have hji : j ≠ i := Ne.symm hij
  change (Matrix.diagonal (fun k : N => if k = i then (-1 : ℂ) else 1) * H *
    (Matrix.diagonal (fun k : N => if k = i then (-1 : ℂ) else 1)).conjTranspose) i j = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [hji]

private def permutationUnitary (σ : Equiv.Perm N) : Matrix.unitaryGroup N ℂ :=
  ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp)⟩

private theorem permutation_conjugate (σ : Equiv.Perm N) (H : Matrix N N ℂ) (i j : N) :
    conjugate (permutationUnitary σ) H i j = H (σ i) (σ j) := by
  change ((σ.permMatrix ℂ) * H * (σ.permMatrix ℂ).conjTranspose) i j = _
  rw [Matrix.conjTranspose_permMatrix]
  change ((σ.toPEquiv.toMatrix : Matrix N N ℂ) * H *
    ((σ⁻¹).toPEquiv.toMatrix : Matrix N N ℂ)) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm]

variable [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]

private theorem integral_haar_off_diagonal (H : Matrix N N ℂ) (i j : N) (hij : i ≠ j) :
    (∫ v, conjugate v H i j ∂(normalizedUnitaryHaar (N := N))) = 0 := by
  apply integral_eq_zero_of_mul_left_eq_neg (g := signFlip i)
  intro v
  rw [conjugate_mul, sign_flip_off_diagonal i j hij]

private theorem integral_haar_diagonal_eq (H : Matrix N N ℂ) (i j : N) :
    (∫ v, conjugate v H i i ∂(normalizedUnitaryHaar (N := N))) =
    (∫ v, conjugate v H j j ∂(normalizedUnitaryHaar (N := N))) := by
  have h := integral_mul_left_eq_self (μ := normalizedUnitaryHaar)
    (fun v : Matrix.unitaryGroup N ℂ => conjugate v H i i)
    (permutationUnitary (Equiv.swap i j))
  simp_rw [conjugate_mul, permutation_conjugate, Equiv.swap_apply_left] at h
  exact h.symm

private theorem integral_haar_diagonal_sum (H : Matrix N N ℂ) :
    (∑ i, ∫ v, conjugate v H i i ∂(normalizedUnitaryHaar (N := N))) = H.trace := by
  rw [← integral_finsetSum Finset.univ (f := fun i v => conjugate v H i i)
    (fun i _ => integrable_haar_conjugation_entry H i i)]
  have hTrace (v : Matrix.unitaryGroup N ℂ) : (∑ i, conjugate v H i i) = H.trace := by
    have hU : (v : Matrix N N ℂ).conjTranspose * (v : Matrix N N ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp v.property
    change ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose).trace = _
    rw [Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul]
  simp_rw [hTrace, integral_const, probReal_univ, one_smul]

/-- Normalized Haar measure has the first moment in Proposition 1. Left
translation by a sign flip kills off-diagonal entries, permutation
invariance makes the diagonal entries equal, and trace fixes their value. -/
theorem normalized_haar_matches_first_moment :
    MatchesFirstMomentMeasure (normalizedUnitaryHaar (N := N)) := by
  intro H i j
  refine ⟨integrable_haar_conjugation_entry H i j, ?_⟩
  change (∫ v, conjugate v H i j ∂(normalizedUnitaryHaar (N := N))) = _
  by_cases hij : i = j
  · subst j
    have hSum := integral_haar_diagonal_sum H
    have hConst : (∑ j, ∫ v, conjugate v H j j ∂(normalizedUnitaryHaar (N := N))) =
        ∑ _j : N, ∫ v, conjugate v H i i ∂(normalizedUnitaryHaar (N := N)) :=
      Finset.sum_congr rfl fun j _ => integral_haar_diagonal_eq H j i
    rw [hConst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
    have hCard : (Fintype.card N : ℂ) ≠ 0 := by
      have : Nonempty N := ⟨i⟩
      exact_mod_cast Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card N)
    rw [Matrix.one_apply_eq, mul_one]
    exact (eq_div_iff hCard).2 (by rwa [mul_comm])
  · rw [integral_haar_off_diagonal H i j hij, Matrix.one_apply_ne hij, mul_zero]

/-- Proposition 1 for targets drawn from the normalized Haar measure on the
complex unitary group. The integrand is the actual derivative of the cost. -/
theorem normalized_haar_mean_gradient_zero
    (H G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ) :
    (∫ v, deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
      ∂(normalizedUnitaryHaar (N := N))) = 0 :=
  measure_design_mean_gradient_zero normalizedUnitaryHaar normalized_haar_matches_first_moment
    H G hG U θ ψ hU

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
