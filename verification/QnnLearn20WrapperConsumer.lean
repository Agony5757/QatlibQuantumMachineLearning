module

import QatlibQuantumMachineLearning.Papers.QnnLearn20.Upstream

open Qatlib.Papers.RiemCircuit26.HessianGeometry
open Qatlib.Papers.RiemCircuit26.ShiftRules

-- Ordinary consumer check: parameter-shift rule for Hermitian involutory generators via the QML wrapper.
example {p : ℕ} (O ψ P : Mat p) (hHerm : Matrix.conjTranspose P = P) (hInv : P * P = 1) :
    HasDerivAt (gradientCost O ψ P)
      (1 / 2 * (gradientCost O ψ P (Real.pi / 2) - gradientCost O ψ P (-(Real.pi / 2)))) 0 :=
  QatlibQuantumMachineLearning.Papers.QnnLearn20.parameter_shift O ψ P hHerm hInv
