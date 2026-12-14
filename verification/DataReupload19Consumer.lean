module

import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
import QatlibQuantumMachineLearning.Papers.DataReupload19.BackpropShift
import QatlibQuantumMachineLearning.Papers.DataReupload19.UniversalApprox
import QatlibQuantumMachineLearning.Papers.DataReupload19.CoordinatewiseAndMultiQubit

/-! Ordinary consumer for `DataReupload19` (`arXiv:1907.02085v3`), with concrete term-level
applications to both the single-qubit coordinatewise architecture and the multi-qubit entangling
classifier. -/

namespace DataReupload19Consumer

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.DataReupload19

example : (compileRotZAffine (m := 4) (fun _ => 1) 0).length = 5 :=
  (coordinatewise_compilation_and_uat.1 (fun _ : Fin 4 => (1 : ℝ)) 0).1

example (terms : List (ℝ × (Fin 3 → ℝ) × ℝ)) (r : ℕ) (x : Fin 3 → ℝ) :
    evalCoordCircuit (compileTrotterCircuit terms r) x =
      evalAffineCircuit (trotterReuploadCircuit terms r) x :=
  ((coordinatewise_compilation_and_uat.2.1 terms r).2 x).2

example (m : ℕ) (f : UnitCube m → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ gates : List (CoordUploadGate m),
      ∀ x : UnitCube m,
        |pureFidelity ((evalCoordCircuit gates (fun i => (x i : ℝ))).mulVec ket0) ket0 - f x| < ε :=
  coordinatewise_compilation_and_uat.2.2.1 m f hf h0 h1 hε

example : czGateᴴ * czGate = 1 ∧ cz4Evenᴴ * cz4Even = 1 ∧ cz4Oddᴴ * cz4Odd = 1 :=
  multi_qubit_entangling_readout_and_counting.1

example : multiQubitParamCount 2 2 4 = 40 :=
  multi_qubit_entangling_readout_and_counting.2.2.2.2.2.1

example (N : ℕ) (hN : 1 ≤ N) : exactCircuitDepth true N = 2 * N - 1 ∧ czCount4Qubit N = 2 * (N - 1) :=
  ⟨(multi_qubit_entangling_readout_and_counting.2.2.2.2.2.2 N hN).2.1,
   (multi_qubit_entangling_readout_and_counting.2.2.2.2.2.2 N hN).2.2.2.2⟩

#check @su2Euler_eq_prod
#check @eq12_unhalved_discrepancy
#check @single_upload_cannot_separate_bloch_xor
#check @reuploadCircuit_fidelity_parameter_shift
#check @single_qubit_reupload_uat_unit_interval
#check @single_qubit_reupload_uat_real

end DataReupload19Consumer
