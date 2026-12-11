module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.NormalizedHaar
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Group.Integral

/-! Conjugation invariance and trace constraints on the Haar two-copy twirl. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix Kronecker

variable {N : Type*} [Fintype N] [DecidableEq N]
variable [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
/-- Conjugation on two copies by the same unitary. -/
def twoCopyConjugate (u : Matrix.unitaryGroup N ℂ) (K : Matrix (N × N) (N × N) ℂ) :
    Matrix (N × N) (N × N) ℂ :=
  let W := (u : Matrix N N ℂ) ⊗ₖ (u : Matrix N N ℂ)
  W * K * W.conjTranspose

private theorem integrable_haar_twirl_entry (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    Integrable (fun u : Matrix.unitaryGroup N ℂ => twoCopyConjugate u K i j)
      normalizedUnitaryHaar := by
  let W (u : Matrix.unitaryGroup N ℂ) := (u : Matrix N N ℂ) ⊗ₖ (u : Matrix N N ℂ)
  change Integrable (fun u => (W u * K * (W u).conjTranspose) i j) normalizedUnitaryHaar
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  apply integrable_finsetSum
  intro b _
  apply integrable_finsetSum
  intro a _
  have heq : (fun u => W u i a * K a b * star (W u j b)) =
      (fun u => K a b * (W u i a * star (W u j b))) := by
    funext u
    ring
  rw [heq]
  exact (integrable_haar_two_copy_entry i j a b).const_mul _

private theorem integral_sandwich_entry {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (A : X → Matrix I I ℂ) (L R : Matrix I I ℂ)
    (hA : ∀ a b, Integrable (fun x => A x a b) μ) (i j : I) :
    (∫ x, (L * A x * R) i j ∂μ) =
      (L * (Matrix.of fun a b => ∫ x, A x a b ∂μ) * R) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  have hTerm (a b : I) : Integrable (fun x => (L i a * A x a b) * R b j) μ :=
    ((hA a b).const_mul _).mul_const _
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hTerm a b))]
  simp_rw [integral_finsetSum _ (fun a _ => hTerm a _), integral_mul_const, integral_const_mul]

/-- The normalized Haar two-copy twirl is fixed by conjugation by every
Kronecker square of a unitary, by left invariance of Haar measure. -/
theorem normalized_haar_two_copy_fixed (u : Matrix.unitaryGroup N ℂ)
    (K : Matrix (N × N) (N × N) ℂ) :
    twoCopyConjugate u (twoCopyTwirlMeasure normalizedUnitaryHaar K) =
      twoCopyTwirlMeasure normalizedUnitaryHaar K := by
  ext i j
  let W := (u : Matrix N N ℂ) ⊗ₖ (u : Matrix N N ℂ)
  change (W * (Matrix.of fun a b => ∫ v,
    twoCopyConjugate v K a b ∂(normalizedUnitaryHaar (N := N))) * W.conjTranspose) i j =
      ∫ v, twoCopyConjugate v K i j ∂(normalizedUnitaryHaar (N := N))
  rw [← integral_sandwich_entry _ _ W W.conjTranspose (integrable_haar_twirl_entry K) i j]
  have hTranslate (v : Matrix.unitaryGroup N ℂ) :
      (W * twoCopyConjugate v K * W.conjTranspose) i j = twoCopyConjugate (u * v) K i j := by
    simp only [twoCopyConjugate, W]
    change _ = ((((u : Matrix N N ℂ) * (v : Matrix N N ℂ)) ⊗ₖ
      ((u : Matrix N N ℂ) * (v : Matrix N N ℂ))) * K *
      ((((u : Matrix N N ℂ) * (v : Matrix N N ℂ)) ⊗ₖ
        ((u : Matrix N N ℂ) * (v : Matrix N N ℂ)))).conjTranspose) i j
    simp only [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, mul_assoc]
  simp_rw [hTranslate]
  exact integral_mul_left_eq_self (μ := normalizedUnitaryHaar)
    (fun v : Matrix.unitaryGroup N ℂ => twoCopyConjugate v K i j) u

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem two_copy_conjugate_trace (u : Matrix.unitaryGroup N ℂ)
    (K : Matrix (N × N) (N × N) ℂ) :
    (twoCopyConjugate u K).trace = K.trace := by
  let W := (u : Matrix N N ℂ) ⊗ₖ (u : Matrix N N ℂ)
  have hW : W.conjTranspose * W = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.kronecker_mem_unitary u.property u.property)
  change (W * K * W.conjTranspose).trace = _
  rw [Matrix.trace_mul_comm, ← mul_assoc, hW, one_mul]

/-- Averaging the two-copy conjugation under normalized Haar preserves trace. -/
theorem normalized_haar_two_copy_trace (K : Matrix (N × N) (N × N) ℂ) :
    (twoCopyTwirlMeasure normalizedUnitaryHaar K).trace = K.trace := by
  change (∑ i, ∫ v, twoCopyConjugate v K i i ∂(normalizedUnitaryHaar (N := N))) = _
  rw [← integral_finsetSum Finset.univ (f := fun i v => twoCopyConjugate v K i i)
    (fun i _ => integrable_haar_twirl_entry K i i)]
  have h (v : Matrix.unitaryGroup N ℂ) : (∑ i, twoCopyConjugate v K i i) = K.trace :=
    two_copy_conjugate_trace v K
  simp_rw [h, integral_const, probReal_univ, one_smul]

omit [Fintype N] [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem copy_swap_permMatrix :
    (copySwap : Matrix (N × N) (N × N) ℂ) = (Equiv.prodComm N N).toPEquiv.toMatrix := by
  ext i j
  simp only [copySwap, Matrix.of_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.prodComm_apply, Option.mem_some]
  have hSwap : i = j.swap ↔ i.swap = j :=
    ⟨fun h => by simpa using congrArg Prod.swap h, fun h => by simpa using congrArg Prod.swap h⟩
  simp only [hSwap]

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem copy_swap_commutes (V : Matrix N N ℂ) :
    (copySwap : Matrix (N × N) (N × N) ℂ) * (V ⊗ₖ V) =
      (V ⊗ₖ V) * (copySwap : Matrix (N × N) (N × N) ℂ) := by
  rw [copy_swap_permMatrix]
  change ((Equiv.prodComm N N).toPEquiv.toMatrix : Matrix (N × N) (N × N) ℂ) *
      (V ⊗ₖ V) = (V ⊗ₖ V) * (Equiv.prodComm N N).toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, id_eq,
    Matrix.kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap]
  exact mul_comm _ _

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem trace_mul_copy_swap (T : Matrix (N × N) (N × N) ℂ) :
    (T * (copySwap : Matrix (N × N) (N × N) ℂ)).trace = ∑ i, T i i.swap := by
  rw [copy_swap_permMatrix]
  rw [PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, id_eq]

/-- The trace paired with the copy swap is also preserved by the Haar twirl.
This is the second invariant needed to recover its scalar coefficients. -/
theorem normalized_haar_two_copy_swap_trace (K : Matrix (N × N) (N × N) ℂ) :
    (twoCopyTwirlMeasure normalizedUnitaryHaar K * (copySwap : Matrix (N × N) (N × N) ℂ)).trace =
      (K * (copySwap : Matrix (N × N) (N × N) ℂ)).trace := by
  rw [trace_mul_copy_swap (twoCopyTwirlMeasure normalizedUnitaryHaar K)]
  change (∑ i, ∫ v, twoCopyConjugate v K i i.swap ∂(normalizedUnitaryHaar (N := N))) = _
  rw [← integral_finsetSum Finset.univ (f := fun i v => twoCopyConjugate v K i i.swap)
    (fun i _ => integrable_haar_twirl_entry K i i.swap)]
  let S := (copySwap : Matrix (N × N) (N × N) ℂ)
  have h (v : Matrix.unitaryGroup N ℂ) :
      (∑ i, twoCopyConjugate v K i i.swap) = (K * S).trace := by
    let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
    rw [← trace_mul_copy_swap]
    change ((W * K * W.conjTranspose) * S).trace = _
    calc
      _ = (S * (W * K * W.conjTranspose)).trace := Matrix.trace_mul_comm _ _
      _ = (W * (S * K) * W.conjTranspose).trace := by
        rw [← mul_assoc S (W * K) W.conjTranspose, ← mul_assoc S W K,
          copy_swap_commutes (v : Matrix N N ℂ), mul_assoc W S K]
      _ = (S * K).trace := two_copy_conjugate_trace v (S * K)
      _ = _ := Matrix.trace_mul_comm _ _
  simp_rw [h, integral_const, probReal_univ, one_smul]
  rfl

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem trace_copy_swap : (copySwap : Matrix (N × N) (N × N) ℂ).trace =
    (Fintype.card N : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, copySwap, Matrix.of_apply, Fintype.sum_prod_type]
  have hSwap (i j : N) : (i, j) = (i, j).swap ↔ j = i := by
    simp [Prod.ext_iff, eq_comm]
  simp_rw [hSwap]
  simp

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem copy_swap_square :
    (copySwap : Matrix (N × N) (N × N) ℂ) * copySwap = 1 := by
  let σ : Equiv.Perm (N × N) := Equiv.prodComm N N
  have hσ : σ * σ = 1 := by
    apply Equiv.ext
    intro i
    change i.swap.swap = i
    exact Prod.swap_swap i
  rw [copy_swap_permMatrix]
  change σ.permMatrix ℂ * σ.permMatrix ℂ = 1
  rw [← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one]

/-- Once the two-copy Haar twirl lies in the span of the identity and copy
swap, its coefficients are forced by preservation of the two traces. -/
theorem normalized_haar_two_copy_coefficients
    (hDim : 1 < Fintype.card N) (K : Matrix (N × N) (N × N) ℂ) (α β : ℂ)
    (hDecomposition : twoCopyTwirlMeasure normalizedUnitaryHaar K =
      α • 1 + β • (copySwap : Matrix (N × N) (N × N) ℂ)) :
    let d := (Fintype.card N : ℂ)
    let traceSwap := (K * (copySwap : Matrix (N × N) (N × N) ℂ)).trace
    α = (K.trace - traceSwap / d) / (d^2 - 1) ∧
      β = (traceSwap - K.trace / d) / (d^2 - 1) := by
  intro d traceSwap
  have hTrace : K.trace = d^2 * α + d * β := by
    have h := normalized_haar_two_copy_trace K
    rw [hDecomposition, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      trace_copy_swap, Fintype.card_prod, Nat.cast_mul, smul_eq_mul, smul_eq_mul] at h
    rw [← h]
    dsimp only [d]
    ring
  have hSwapTrace : traceSwap = d * α + d^2 * β := by
    have h := normalized_haar_two_copy_swap_trace K
    rw [hDecomposition, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, copy_swap_square,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, trace_copy_swap,
      Fintype.card_prod, Nat.cast_mul, smul_eq_mul, smul_eq_mul] at h
    unfold traceSwap
    rw [← h]
    dsimp only [d]
    ring
  have hd : d ≠ 0 := by
    change (Fintype.card N : ℂ) ≠ 0
    exact_mod_cast (show Fintype.card N ≠ 0 by omega)
  have hdSquare : d^2 - 1 ≠ 0 := by
    have hReal : (1 : ℝ) < Fintype.card N := by exact_mod_cast hDim
    intro hZero
    have hRe := congrArg Complex.re hZero
    simp [d, pow_two, Complex.mul_re] at hRe
    nlinarith only [hReal, hRe, sq_nonneg ((Fintype.card N : ℝ) - 1)]
  constructor
  · apply (eq_div_iff hdSquare).2
    rw [hTrace, hSwapTrace]
    field_simp
    ring
  · apply (eq_div_iff hdSquare).2
    rw [hTrace, hSwapTrace]
    field_simp
    ring

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
