module

import QatlibQuantumMachineLearning.Papers.QmlDataPower20.Upstream

open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder

-- Ordinary consumer check: tensor-Pauli classical shadow unbiased reconstruction and partial trace positivity via the QML wrapper.
example (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) :
    ∑ o, ((tensorPauliLaw n ρ hρ).prob o : ℂ) • tensorPauliSnapshot n o = ρ :=
  QatlibQuantumMachineLearning.Papers.QmlDataPower20.tensor_pauli_snapshot_reconstructs_entangled_input
    n ρ hρ

example {D E : ℕ} {A : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hPos : A.PosSemidef) (hTr : A.trace = 1) :
    IsDensityOperator (PartialTrace A) :=
  QatlibQuantumMachineLearning.Papers.QmlDataPower20.isDensityOperator_partialTrace hPos hTr

example (n L K : ℕ) (ω : Fin K → Fin L → Fin n → Fin 3 × Bool) :
    tensorPauliFreshResourceCounts n L K ω = (K * L, 2 * n * (K * L), n * (K * L), 0) :=
  QatlibQuantumMachineLearning.Papers.QmlDataPower20.tensorPauliFreshResourceCounts_spec n L K ω
