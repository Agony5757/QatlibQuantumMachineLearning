module

import QatlibQuantumMachineLearning.Papers.QCNNArbDim24.ArbitraryDimQCNNResources

/-! Ordinary consumer for `QCNNArbDim24` (`arXiv:2403.19099v1`). -/

set_option autoImplicit false

namespace QCNNArbDim24Consumer

open QatlibQuantumMachineLearning.Papers.QCNNArbDim24
open scoped Matrix

example (K m : ℕ) (hm : 1 ≤ m) (hlo : 2 ^ (m - 1) < K) (hhi : K ≤ 2 ^ m) :
    layerwiseAncillas K m ≤ classicalAncillas K m ∧ (layerwiseAncillas K m = 0 ↔ K = 2 ^ m) :=
  let h := ceiling_halving_and_binary_ancilla_identities K m hm hlo hhi
  ⟨h.2.2.2.1, h.2.2.2.2.2.1⟩

example (K m pConv pPool : ℕ) (hm : 0 < m) (hlo : 2 ^ (m - 1) < K) (hhi : K ≤ 2 ^ m)
    (l : Fin m → ℕ) :
    skipParamsOff hm K pConv pPool l ≤ qubitPadParamsOff hm K pConv pPool l ∧
    qubitPadParamsOff hm K pConv pPool l ≤ classicalParamsOff hm pConv pPool l :=
  let h := resource_comparisons_and_table3_reconstruction.1 K m pConv pPool hm hlo hhi l
  ⟨h.2.1, h.2.2⟩

example :
    let ket0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let ket1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let ρ1 := swap2Q * prodRho ket1 ket0 * swap2Qᵀ
    traceAncilla (swap2Q * prodRho (traceAncilla ρ1) ket0 * swap2Qᵀ) ≠
      traceAncilla (swap2Q * prodRho (traceAncilla ρ1) (traceData ρ1) * swap2Qᵀ) :=
  ancilla_reuse_channel_nonequivalence.2.2.2.2.2.1

end QCNNArbDim24Consumer
