module

import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
import QatlibQuantumMachineLearning.Papers.DataReupload19.BackpropShift
import QatlibQuantumMachineLearning.Papers.DataReupload19.UniversalApprox

open QatlibQuantumMachineLearning.Papers.DataReupload19

#check @su2Euler_eq_prod
#check @su2Euler_mem_unitaryGroup
#check @su2Euler_det_eq_one
#check @su2EulerExp_pauli_expansion
#check @eq12_unhalved_discrepancy
#check @pureFidelity_eq_bloch_dot
#check @single_upload_no_antipodal_xor
#check @single_upload_cannot_separate_bloch_xor
#check @tetraLabelState_norm
#check @tetraLabelState_fidelity_ne
#check @octaLabelState_norm
#check @fidelityCost_nonneg
#check @fidelityCost_eq_zero_iff
#check @weightedFidelityCost_nonneg
#check @weightedFidelityCost_eq_zero_iff
#check @reuploadCircuit_mem_unitaryGroup
#check @reuploadCircuit_split
#check @hasDerivAt_su2Euler_phi1
#check @hasDerivAt_su2Euler_phi2
#check @hasDerivAt_su2Euler_phi3
#check @su2Euler_shift_phi1
#check @su2Euler_shift_phi2
#check @su2Euler_shift_phi3
#check @hasDerivAt_fidelity_parameter_shift_phi1
#check @hasDerivAt_fidelity_parameter_shift_phi2
#check @hasDerivAt_fidelity_parameter_shift_phi3
#check @reuploadCircuit_fidelity_parameter_shift
#check @affine_fidelity_loss_hasDerivAt_weight
#check @frobNorm_pairedCosBlock_sub_rotX
#check @frobNorm_trotterReuploadCircuit_sub_rotX
#check @hornik_cosine_uat
#check @single_qubit_reupload_uat_unit_interval
#check @single_qubit_reupload_uat_real
