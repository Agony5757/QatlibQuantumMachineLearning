module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment

open MeasureTheory QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix Kronecker

/-- The normalized Haar moment recovers the fourth moment of an individual
entry without any design hypothesis. -/
example {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (hDim : 1 < Fintype.card N) (i a : N) :
    (∫ v : Matrix.unitaryGroup N ℂ,
      (v : Matrix N N ℂ) i a ^ 2 * star ((v : Matrix N N ℂ) i a ^ 2)
      ∂(normalizedUnitaryHaar (N := N))) =
      2 / ((Fintype.card N : ℂ)^2 - 1) -
        2 / ((Fintype.card N : ℂ) * ((Fintype.card N : ℂ)^2 - 1)) := by
  have h := ((normalized_haar_matches_second_moment hDim).2 (i, i) (i, i) (a, a) (a, a)).2
  simpa [haarSecondEntry, copySwap, Matrix.kroneckerMap_apply, pow_two, one_add_one_eq_two] using h
