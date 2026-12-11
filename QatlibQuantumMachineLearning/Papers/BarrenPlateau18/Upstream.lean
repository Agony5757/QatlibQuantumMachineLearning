module

public import Qatlib.Papers.Trainability23.HaarAverages.HaarMeasure

set_option autoImplicit false

/-!
# Thin domain wrapper for BarrenPlateau18 (arXiv:1803.11173v1)

Public domain re-export of the pinned upstream `Qatlib` Haar-averaging theorem
bound to McClean et al., *Barren plateaus in quantum neural network training
landscapes* (Nature Communications 9, 4812, 2018; arXiv:1803.11173v1).
-/

namespace QatlibQuantumMachineLearning.Papers.BarrenPlateau18

/-- Appendix I Eq. (10): normalized unitary Haar entry-pair integral is zero for distinct
row indices and otherwise equals the matrix-unit trace divided by the dimension.
Delegated directly to `Qatlib.Papers.Trainability23.HaarAverages.haar_entryPair_eq`. -/
public theorem haar_entryPair_eq (n : Type*) [Fintype n] [DecidableEq n] (a b i j : n) :
    MeasureTheory.integral (Qatlib.Papers.Trainability23.HaarAverages.haarUnitaryGroup n)
      (fun V : Matrix.unitaryGroup n ℂ =>
        (V : Matrix n n ℂ) i a * star ((V : Matrix n n ℂ) j b)) =
      if i = j then (Matrix.single a b (1 : ℂ)).trace / (Fintype.card n : ℂ) else 0 :=
  Qatlib.Papers.Trainability23.HaarAverages.haar_entryPair_eq n a b i j

end QatlibQuantumMachineLearning.Papers.BarrenPlateau18
