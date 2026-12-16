module

public import QatlibQuantumMachineLearning.Papers.RiemCircuit26.ShiftRules.GradientCoefficient

set_option autoImplicit false

/-!
# Thin domain wrapper for QnnLearn20 (arXiv:2007.12369v1)

Public domain re-export of the pinned upstream `Qatlib` parameter-shift rule
bound to Du et al., *On the learnability of quantum neural networks*
(PRX Quantum 2, 040337, 2021; arXiv:2007.12369v1).
-/

namespace QatlibQuantumMachineLearning.Papers.QnnLearn20

/-- Section 3 and Appendix C.1: for a Hermitian involution `P`, the derivative of the
single-generator cost at zero is one half of the difference between its values at
`π / 2` and `-π / 2`. Delegated directly to
`Qatlib.Papers.RiemCircuit26.ShiftRules.parameter_shift`. -/
public theorem parameter_shift {p : ℕ}
    (O ψ P : Qatlib.Papers.RiemCircuit26.HessianGeometry.Mat p)
    (hP : Matrix.conjTranspose P = P) (hP2 : P * P = 1) :
    HasDerivAt (Qatlib.Papers.RiemCircuit26.ShiftRules.gradientCost O ψ P)
      ((1 / 2 : ℂ) *
        (Qatlib.Papers.RiemCircuit26.ShiftRules.gradientCost O ψ P (Real.pi / 2) -
          Qatlib.Papers.RiemCircuit26.ShiftRules.gradientCost O ψ P (-(Real.pi / 2)))) 0 :=
  Qatlib.Papers.RiemCircuit26.ShiftRules.parameter_shift O ψ P hP hP2

end QatlibQuantumMachineLearning.Papers.QnnLearn20
