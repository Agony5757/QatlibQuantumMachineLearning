module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliRecords
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

set_option autoImplicit false

/-!
# Thin domain wrapper for QmlDataPower20 (arXiv:2011.01938v2)

Public domain re-export of the pinned upstream `Qatlib` tensor-Pauli classical
shadow and partial-trace density-operator theorems bound to Huang et al.,
*Power of data in quantum machine learning* (Nature Communications 12, 2631,
2021; arXiv:2011.01938v2).
-/

namespace QatlibQuantumMachineLearning.Papers.QmlDataPower20

open scoped ComplexOrder

/-- Appendix J local Pauli measurement branch word: well-formed with `2^n` leaves bijective
with sign records, exact scaled Kraus operators, zero queries, `2*n` gates, and `n`
measurements. Delegated directly to
`Qatlib.Concepts.ShadowModels.ShadowChannel.tensor_pauli_actual_local_program`. -/
public theorem tensor_pauli_actual_local_program (n : ℕ) (a : Fin n → Fin 3) :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.observedWellFormed
        (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliProgram n a) ∧
      Qatlib.Concepts.ShadowModels.ShadowChannel.observedLeafCount
            (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliProgram n a) =
          2 ^ n ∧
        Function.Bijective (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLeaf n a) ∧
          ∀ (b : Qatlib.Foundations.PureStateMath.Reg n),
            have leaf :=
              Qatlib.Concepts.ShadowModels.ShadowChannel.observedLeaf 1
                (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliProgram n a)
                (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLeaf n a b);
            (leaf.operator =
                (Real.sqrt (3 ^ n) : ℂ) •
                  Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliKraus n fun i =>
                    (a i, b i)) ∧
              leaf.queries = 0 ∧ leaf.gates = 2 * n ∧ leaf.measurements = n ∧
                leaf.accepted = true :=
  Qatlib.Concepts.ShadowModels.ShadowChannel.tensor_pauli_actual_local_program n a

/-- Appendix J Born record law: tensor-Pauli record probabilities match both the instrument
law and `3^(-n)` times the branch trace, with uniform basis marginal `1 / 3^n`. Delegated
directly to `Qatlib.Concepts.ShadowModels.ShadowChannel.tensor_pauli_born_record_law`. -/
public theorem tensor_pauli_born_record_law (n : ℕ)
    (ρ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n))
    (hρ : Qatlib.Foundations.PureStateMath.IsDensityOperator ρ) (o : Fin n → Fin 3 × Bool) :
    (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLaw n ρ hρ).prob o =
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
          (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliInstrument n) ρ o ∧
      (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLaw n ρ hρ).prob o =
          (3 : ℝ) ^ (-(n : ℤ)) *
            ((Qatlib.Concepts.ShadowModels.ShadowChannel.observedLeaf 1
                        (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliProgram n fun i =>
                          (o i).1)
                        (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLeaf n
                          (fun i => (o i).1) fun i => (o i).2)).operator *
                    ρ *
                  Matrix.conjTranspose
                    (Qatlib.Concepts.ShadowModels.ShadowChannel.observedLeaf 1
                        (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliProgram n fun i =>
                          (o i).1)
                        (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLeaf n
                          (fun i => (o i).1) fun i => (o i).2)).operator).trace.re ∧
        ∀ (a : Fin n → Fin 3),
          (∑ b : Fin n → Bool, (Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLaw n ρ hρ).prob
            fun i => (a i, b i)) = 1 / 3 ^ n :=
  Qatlib.Concepts.ShadowModels.ShadowChannel.tensor_pauli_born_record_law n ρ hρ o

/-- Appendix J Eq. (J4) snapshot reconstruction: the weighted tensor-Pauli snapshot average
reconstructs any density operator, including entangled inputs. Delegated directly to
`Qatlib.Concepts.ShadowModels.ShadowChannel.tensor_pauli_snapshot_reconstructs_entangled_input`. -/
public theorem tensor_pauli_snapshot_reconstructs_entangled_input (n : ℕ)
    (ρ : Qatlib.Foundations.PureStateMath.Operator (2 ^ n))
    (hρ : Qatlib.Foundations.PureStateMath.IsDensityOperator ρ) :
    ∑ o,
        ((Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliLaw n ρ hρ).prob o : ℂ) •
          Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliSnapshot n o = ρ :=
  Qatlib.Concepts.ShadowModels.ShadowChannel.tensor_pauli_snapshot_reconstructs_entangled_input
    n ρ hρ

/-- Appendix J Eqs. (J8)–(J9) fresh-bundle resource accounting: `K * L` leaves,
`2 * n * (K * L)` gates, `n * (K * L)` single-site measurements, and zero queries. Delegated
directly to `Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliFreshResourceCounts_spec`. -/
public theorem tensorPauliFreshResourceCounts_spec (n L K : ℕ)
    (ω : Fin K → Fin L → Fin n → Fin 3 × Bool) :
    Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliFreshResourceCounts n L K ω =
      (K * L, 2 * n * (K * L), n * (K * L), 0) :=
  Qatlib.Concepts.ShadowModels.ShadowChannel.tensorPauliFreshResourceCounts_spec n L K ω

/-- Partial trace of a positive semidefinite trace-one operator is a density operator,
supplying the reduced-state premise for Eq. (J4). Delegated directly to
`Qatlib.Foundations.PureStateMath.isDensityOperator_partialTrace`. -/
public theorem isDensityOperator_partialTrace {D E : ℕ}
    {A : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hPos : A.PosSemidef) (hTr : A.trace = 1) :
    Qatlib.Foundations.PureStateMath.IsDensityOperator
      (Qatlib.Foundations.PureStateMath.PartialTrace A) :=
  Qatlib.Foundations.PureStateMath.isDensityOperator_partialTrace hPos hTr

end QatlibQuantumMachineLearning.Papers.QmlDataPower20
