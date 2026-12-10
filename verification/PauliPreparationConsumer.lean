module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.QueryCounting

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21 (NonidentityPauli identityPauliLabel)
open QatlibQuantumMachineLearning.Papers.ProcessShadow23
open scoped RealInnerProductSpace

set_option autoImplicit false

private def pX : NonidentityPauli 1 :=
  ⟨fun _ => 1, by decide⟩

private def pY : NonidentityPauli 1 :=
  ⟨fun _ => 2, by decide⟩

/-- A prepared Y alternative gives no X signal on a qubit, even
when its input is an arbitrary mixed state. -/
example (input : MState (Reg 1)) :
    inner ℝ (pauliObservable pX.val)
      ((CPTPMap.replacement (pauliPreparation pY (1/12) (by constructor <;> norm_num))) input).M = 0 := by
  exact (pauli_preparation_expectation pX pY (1/12) (by constructor <;> norm_num) input).trans
    (ite_eq_right (by decide : pX ≠ pY))
