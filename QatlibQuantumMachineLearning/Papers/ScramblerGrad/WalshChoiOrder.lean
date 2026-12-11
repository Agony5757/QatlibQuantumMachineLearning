module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.TwoQubitWalshEnsemble
import QuantumInfo.ForMathlib.Matrix

/-! The Choi order of the finite two-qubit moment comparison. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix Kronecker ComplexOrder

private abbrev PairIndex := Fin 4 × Fin 4

private def samePair (i j : PairIndex) : ℚ := if i = j then 1 else 0

private def swappedPair (i j : PairIndex) : ℚ := if i = j.swap then 1 else 0

private def repeatedQ : Matrix PairIndex PairIndex ℚ :=
  Matrix.of fun i j => if i.1 = i.2 then samePair i j else 0

private def symmetricDistinctQ : Matrix PairIndex PairIndex ℚ :=
  Matrix.of fun i j => if i.1 = i.2 then 0 else (samePair i j + swappedPair i j) / 2

private def alternatingQ : Matrix PairIndex PairIndex ℚ :=
  Matrix.of fun i j => (samePair i j - swappedPair i j) / 2

private noncomputable def complexMatrix {X : Type*} (M : Matrix X X ℚ) : Matrix X X ℂ :=
  M.map (Rat.castHom ℂ)

private theorem complex_projection_psd {X : Type*} [Fintype X] (M : Matrix X X ℚ)
    (hSym : ∀ i j, M j i = M i j) (hIdem : M * M = M) : (complexMatrix M).PosSemidef := by
  have hStar : (complexMatrix M).conjTranspose = complexMatrix M := by
    ext i j
    simp [complexMatrix, Matrix.conjTranspose_apply, hSym]
  have hMul : complexMatrix M * complexMatrix M = complexMatrix M := by
    unfold complexMatrix
    rw [← Matrix.map_mul (f := Rat.castHom ℂ), hIdem]
  simpa only [hStar, hMul] using Matrix.posSemidef_conjTranspose_mul_self (complexMatrix M)

private def decideRatMatrixEq (M N : Matrix PairIndex PairIndex ℚ) :
    Decidable (∀ i j, M i j = N i j) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j => instDecidableEqRat (M i j) (N i j)) _) _

set_option maxRecDepth 4096 in
private theorem checked_projection (M : Matrix PairIndex PairIndex ℚ)
    (hSym : @decide _ (decideRatMatrixEq Mᵀ M) = true)
    (hIdem : @decide _ (decideRatMatrixEq (M * M) M) = true) :
    (complexMatrix M).PosSemidef :=
  complex_projection_psd M
    (@of_decide_eq_true _ (decideRatMatrixEq Mᵀ M) hSym)
    (Matrix.ext (@of_decide_eq_true _ (decideRatMatrixEq (M * M) M) hIdem))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem repeated_psd : (complexMatrix repeatedQ).PosSemidef := by
  exact checked_projection repeatedQ (by with_unfolding_all rfl) (by with_unfolding_all rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem symmetric_distinct_psd : (complexMatrix symmetricDistinctQ).PosSemidef := by
  exact checked_projection symmetricDistinctQ (by with_unfolding_all rfl) (by with_unfolding_all rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem alternating_psd : (complexMatrix alternatingQ).PosSemidef := by
  exact checked_projection alternatingQ (by with_unfolding_all rfl) (by with_unfolding_all rfl)

private noncomputable def walshBlockMatrix : Matrix (PairIndex × PairIndex) (PairIndex × PairIndex) ℂ :=
  let R := complexMatrix repeatedQ
  let S := complexMatrix symmetricDistinctQ
  let A := complexMatrix alternatingQ
  (1 / 16 : ℂ) • (R ⊗ₖ R) + (1 / 8 : ℂ) • (R ⊗ₖ S) + (1 / 8 : ℂ) • (S ⊗ₖ R) +
    (1 / 12 : ℂ) • (S ⊗ₖ S) + (1 / 6 : ℂ) • (A ⊗ₖ A)

private noncomputable def haarBlockMatrix : Matrix (PairIndex × PairIndex) (PairIndex × PairIndex) ℂ :=
  let S := complexMatrix repeatedQ + complexMatrix symmetricDistinctQ
  let A := complexMatrix alternatingQ
  (1 / 10 : ℂ) • (S ⊗ₖ S) + (1 / 6 : ℂ) • (A ⊗ₖ A)

private theorem pair_swap_iff_of_repeated {i j : PairIndex} (hi : i.1 = i.2) :
    i = j.swap ↔ i = j := by
  have h : i.swap = i := Prod.ext hi.symm hi
  constructor
  · intro hij
    simpa [h] using congrArg Prod.swap hij
  · intro hij
    rw [← hij, h]

private theorem pair_distinct_swap {i j : PairIndex} (hi : i.1 ≠ i.2)
    (hij : i = j) : i ≠ j.swap := by
  subst j
  exact fun eq => hi (congrArg Prod.fst eq)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
private theorem walsh_block_entry (i j a b : PairIndex) :
    walshBlockMatrix (i, a) (j, b) =
      if (i = j ∨ i = j.swap) ∧ (a = b ∨ a = b.swap) then
        if i.1 = i.2 ∨ a.1 = a.2 ∨ (i, a) = (j, b) ∨ (i = j.swap ∧ a = b.swap)
          then 1 / 16 else -1 / 48
      else 0 := by
  by_cases hi : i.1 = i.2 <;> by_cases ha : a.1 = a.2 <;>
    by_cases hij : i = j <;> by_cases hab : a = b <;>
    by_cases hs : i = j.swap <;> by_cases ht : a = b.swap
  all_goals
    first
    | exact (pair_distinct_swap hi hij hs).elim
    | exact (pair_distinct_swap ha hab ht).elim
    | exact (hs ((pair_swap_iff_of_repeated hi).mpr hij)).elim
    | exact (hij ((pair_swap_iff_of_repeated hi).mp hs)).elim
    | exact (ht ((pair_swap_iff_of_repeated ha).mpr hab)).elim
    | exact (hab ((pair_swap_iff_of_repeated ha).mp ht)).elim
    | first | have h₁ := eq_false hi | have h₁ := eq_true hi
      first | have h₂ := eq_false ha | have h₂ := eq_true ha
      first | have h₃ := eq_false hij | have h₃ := eq_true hij
      first | have h₄ := eq_false hab | have h₄ := eq_true hab
      first | have h₅ := eq_false hs | have h₅ := eq_true hs
      first | have h₆ := eq_false ht | have h₆ := eq_true ht
      norm_num [walshBlockMatrix, complexMatrix, repeatedQ, symmetricDistinctQ, alternatingQ,
        samePair, swappedPair, Matrix.kroneckerMap_apply, Matrix.smul_apply, Prod.mk.injEq,
        h₁, h₂, h₃, h₄, h₅, h₆]

private theorem symmetric_entry (i j : PairIndex) :
    (complexMatrix repeatedQ + complexMatrix symmetricDistinctQ) i j =
      ((samePair i j : ℂ) + (swappedPair i j : ℂ)) / 2 := by
  by_cases h : i.1 = i.2
  · have hs : swappedPair i j = samePair i j := by
      simp only [swappedPair, samePair, pair_swap_iff_of_repeated h]
    simp [complexMatrix, repeatedQ, symmetricDistinctQ, h, hs]
  · simp [complexMatrix, repeatedQ, symmetricDistinctQ, h]

private theorem alternating_entry (i j : PairIndex) :
    complexMatrix alternatingQ i j = ((samePair i j : ℂ) - (swappedPair i j : ℂ)) / 2 := by
  simp [complexMatrix, alternatingQ]

private theorem haar_block_entry (i j a b : PairIndex) :
    haarBlockMatrix (i, a) (j, b) = haarSecondEntry i j a b := by
  have hOne (x y : PairIndex) : (1 : Matrix PairIndex PairIndex ℂ) x y = (samePair x y : ℂ) := by
    by_cases h : x = y <;> simp [Matrix.one_apply, samePair, h]
  have hSwap (x y : PairIndex) : copySwap (N := Fin 4) x y = (swappedPair x y : ℂ) := by
    by_cases h : x = y.swap <;> simp [copySwap, swappedPair, h]
  simp only [haarBlockMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, symmetric_entry, symmetric_entry]
  simp only [alternating_entry, haarSecondEntry,
    hOne, hSwap, Fintype.card_fin, Nat.cast_ofNat]
  ring

private theorem walsh_lower_gap :
    (walshBlockMatrix - (5 / 8 : ℂ) • haarBlockMatrix).PosSemidef := by
  have hRS := (repeated_psd.PosSemidef_kronecker symmetric_distinct_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  have hSR := (symmetric_distinct_psd.PosSemidef_kronecker repeated_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  have hSS := (symmetric_distinct_psd.PosSemidef_kronecker symmetric_distinct_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 48 by norm_num)
  have hAA := (alternating_psd.PosSemidef_kronecker alternating_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  convert ((hRS.add hSR).add hSS).add hAA using 1
  ext x y
  simp only [walshBlockMatrix, haarBlockMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

private theorem walsh_upper_gap :
    ((11 / 8 : ℂ) • haarBlockMatrix - walshBlockMatrix).PosSemidef := by
  have hRR := (repeated_psd.PosSemidef_kronecker repeated_psd).rsmul
    (show (0 : ℝ) ≤ 3 / 40 by norm_num)
  have hRS := (repeated_psd.PosSemidef_kronecker symmetric_distinct_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 80 by norm_num)
  have hSR := (symmetric_distinct_psd.PosSemidef_kronecker repeated_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 80 by norm_num)
  have hSS := (symmetric_distinct_psd.PosSemidef_kronecker symmetric_distinct_psd).rsmul
    (show (0 : ℝ) ≤ 13 / 240 by norm_num)
  have hAA := (alternating_psd.PosSemidef_kronecker alternating_psd).rsmul
    (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  convert (((hRR.add hRS).add hSR).add hSS).add hAA using 1
  ext x y
  simp only [walshBlockMatrix, haarBlockMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

section Haar

variable [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)]

/-- The physical normalized Haar two-copy moment in dimension four. -/
noncomputable def twoQubitHaarTwirl : MatrixMap (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  densityTwoCopyMap (fun _ => 1)

/-- The Haar reference map is the two-copy conjugation with normalized Haar measure. -/
theorem two_qubit_haar_twirl_measure (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    twoQubitHaarTwirl M = twoCopyTwirlMeasure normalizedUnitaryHaar M := by
  ext i j
  simp only [twoQubitHaarTwirl, density_two_copy_map_apply _ continuous_const, Complex.ofReal_one,
    one_mul, twoCopyTwirlMeasure, Matrix.of_apply]

private theorem haar_choi_matrix :
    MatrixMap.choi_matrix twoQubitHaarTwirl = haarBlockMatrix := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [haar_block_entry]
  change twoQubitHaarTwirl (Matrix.single a b 1) i j = _
  rw [two_qubit_haar_twirl_measure]
  have moments := normalized_haar_matches_second_moment (N := Fin 4) (by decide)
  rw [← (moments.2 i j a b).2]
  unfold twoCopyTwirlMeasure
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp [Matrix.mul_apply, Matrix.single, ite_and]

private theorem walsh_choi_matrix :
    MatrixMap.choi_matrix walshTwirl = walshBlockMatrix := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [walsh_choi_formula, walsh_block_entry]

/-- The concrete Walsh ensemble obeys the multiplicative CP sandwich (F2) with
epsilon three eighths relative to the normalized Haar two-copy map. -/
theorem walsh_completely_positive_sandwich :
    (walshTwirl - (5 / 8 : ℂ) • twoQubitHaarTwirl).IsCompletelyPositive ∧
      ((11 / 8 : ℂ) • twoQubitHaarTwirl - walshTwirl).IsCompletelyPositive := by
  constructor
  · rw [MatrixMap.choi_PSD_iff_CP_map]
    change (MatrixMap.choi_equiv (walshTwirl - (5 / 8 : ℂ) • twoQubitHaarTwirl)).PosSemidef
    rw [map_sub, map_smul]
    change (MatrixMap.choi_matrix walshTwirl -
      (5 / 8 : ℂ) • MatrixMap.choi_matrix twoQubitHaarTwirl).PosSemidef
    rw [haar_choi_matrix, walsh_choi_matrix]
    exact walsh_lower_gap
  · rw [MatrixMap.choi_PSD_iff_CP_map]
    change (MatrixMap.choi_equiv ((11 / 8 : ℂ) • twoQubitHaarTwirl - walshTwirl)).PosSemidef
    rw [map_sub, map_smul]
    change ((11 / 8 : ℂ) • MatrixMap.choi_matrix twoQubitHaarTwirl -
      MatrixMap.choi_matrix walshTwirl).PosSemidef
    rw [haar_choi_matrix, walsh_choi_matrix]
    exact walsh_upper_gap

/-- The Walsh ensemble and normalized Haar refute the dimension-four lower
variance comparison in Appendix F at epsilon three eighths. Each variance
uses its own gradient mean for the same physical two-qubit cost. -/
theorem two_qubit_walsh_variance_counterexample :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    let var := fun μ : Measure (Matrix.unitaryGroup (Fin 4) ℂ) =>
      (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2
    (walshTwirl - (5 / 8 : ℂ) • twoQubitHaarTwirl).IsCompletelyPositive ∧
      ((11 / 8 : ℂ) • twoQubitHaarTwirl - walshTwirl).IsCompletelyPositive ∧
      var walshEnsemble = 0 ∧ var normalizedUnitaryHaar = 1 / 10 ∧
      var walshEnsemble < (5 / 8 : ℝ) * var normalizedUnitaryHaar := by
  refine ⟨walsh_completely_positive_sandwich.1, walsh_completely_positive_sandwich.2,
    walsh_ensemble_variance_zero, two_qubit_flat_haar_variance, ?_⟩
  dsimp only
  rw [walsh_ensemble_variance_zero, two_qubit_flat_haar_variance]
  norm_num

end Haar

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
