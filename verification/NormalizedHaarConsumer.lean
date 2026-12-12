module

import QatlibQuantumMachineLearning.Papers.ScramblerGrad.NormalizedHaar

open MeasureTheory QatlibQuantumMachineLearning.Papers.ScramblerGrad

/-- The public Haar measure uses the standard probability-measure interface. -/
example {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] :
    normalizedUnitaryHaar (N := N) Set.univ = 1 :=
  measure_univ

/-- The conjugation entries are integrable under the exported Haar measure. -/
example {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (H : Matrix N N ℂ) (i j : N) :
    Integrable (fun v : Matrix.unitaryGroup N ℂ =>
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) i j) normalizedUnitaryHaar :=
  integrable_haar_conjugation_entry H i j
