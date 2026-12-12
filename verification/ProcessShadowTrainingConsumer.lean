module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.StabilizerTrainingQueries

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ProcessShadow23
open scoped RealInnerProductSpace

/-- The constant observable coefficient is the unattenuated mean output
response in the zero-qubit case, where the sample space has one point. -/
example (E : CPTPMap (Reg 0) (Reg 0)) (O : HermitianMat (Reg 0) ℂ) :
    (∑ sample : StabilizerDraw 0, inner ℝ (pauliObservable (fun i => Fin.elim0 i))
      (stabilizerTrainingState sample).M * inner ℝ O (E (stabilizerTrainingState sample)).M) =
    processPauliCoefficient E O (fun i => Fin.elim0 i) := by
  simpa using stabilizer_channel_recovers_pauli_coefficient E O (fun i => Fin.elim0 i)
