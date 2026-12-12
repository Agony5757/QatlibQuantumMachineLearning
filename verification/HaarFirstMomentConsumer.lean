module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarFirstMoment

open MeasureTheory QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix

/-- The normalized measure integrates the diagonal of a matrix
conjugation to the average diagonal entry. -/
example {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (H : Matrix N N ℂ) (i : N) :
    (∫ v : Matrix.unitaryGroup N ℂ, ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) i i
      ∂(normalizedUnitaryHaar (N := N))) = H.trace / Fintype.card N := by
  have h := (normalized_haar_matches_first_moment H i i).2
  simpa only [Matrix.one_apply_eq, mul_one] using h
