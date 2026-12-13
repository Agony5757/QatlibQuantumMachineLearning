module

import QatlibQuantumMachineLearning.Papers.CongQCNN19.ClusterQCNNAndQEC

/-! Ordinary consumer for `CongQCNN19` (`arXiv:1810.03787v2`). -/

set_option autoImplicit false

namespace CongQCNN19Consumer

open QatlibQuantumMachineLearning.Papers.CongQCNN19
open scoped BigOperators Matrix

example {α : Type*} [Fintype α] [DecidableEq α] (S : ClusterStencil α) (hS : S.Valid) :
    (clusterUCP S)ᴴ * S.X2 * clusterUCP S = S.X0 * S.X2 * S.X4 ∧
      (clusterUCP S)ᴴ * S.Z2 * clusterUCP S =
        (1 / 2 : ℂ) • (S.Z2 + S.Z0 * S.X1 + S.X3 * S.Z4 - S.Z0 * S.X1 * S.Z2 * S.X3 * S.Z4) ∧
      correctedEq9Mult 1 1 ≠ printedEq9Mult 1 1 :=
  ⟨(eq8_eq9_cluster_qcnn_heisenberg_and_erratum_e001 S hS).1,
   (eq8_eq9_cluster_qcnn_heisenberg_and_erratum_e001 S hS).2.1,
   (eq8_eq9_cluster_qcnn_heisenberg_and_erratum_e001 S hS).2.2.2.2.2⟩

example (px py pz : ℝ) :
    (3 / 2 : ℂ) * (1 - (1 / 6 : ℂ) *
      (∑ k : Fin 6, Matrix.trace (pauliEigenRho k * pauliChannel px py pz (pauliEigenRho k)))) =
      ((px + py + pz : ℝ) : ℂ) :=
  (eq5_eq15_pauli_channel_overlap_and_logical_error px py pz).2.2.2.2.2.2.2

example (N : ℝ) (hN : 0 < N) (d : ℕ) (hd : 2 ≤ d) :
    (∑ k ∈ Finset.range (d - 1), rydbergLayerGatesCorrected N k) + N / (3 : ℝ) ^ (d - 1) ≤
      (9 / 2 : ℝ) * N ∧
    (7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1)) <
      ∑ k ∈ Finset.range (d - 1), rydbergLayerGatesPrinted N k ∧
    2 * (4 ^ 3 - 1 : ℕ) = 126 :=
  let h := rydberg_gate_counts_erratum_e002_and_qcnn_params N hN d (by omega)
  ⟨h.2.2.2.1, h.2.2.1 hd, h.2.2.2.2⟩

end CongQCNN19Consumer
