module

import QatlibQuantumMachineLearning.Papers.BarrenPlateau18.Upstream

open Qatlib.Papers.Trainability23.HaarAverages
open QatlibQuantumMachineLearning.Papers.BarrenPlateau18

-- Ordinary consumer check: upstream Haar entry-pair first-moment identity via the QML wrapper.
example (a b i j : Fin 2) :
    ∫ V : Matrix.unitaryGroup (Fin 2) ℂ, (V : Matrix (Fin 2) (Fin 2) ℂ) i a *
        star ((V : Matrix (Fin 2) (Fin 2) ℂ) j b) ∂haarUnitaryGroup (Fin 2) =
      if i = j then (Matrix.single a b (1 : ℂ)).trace / (Fintype.card (Fin 2) : ℂ) else 0 :=
  QatlibQuantumMachineLearning.Papers.BarrenPlateau18.haar_entryPair_eq (Fin 2) a b i j
