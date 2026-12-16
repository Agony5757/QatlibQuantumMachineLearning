module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.GraphReadout
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

/-!
# The TNN iterate under coherent preparation access

For arXiv:2309.00561v1, Eqs. (7)–(10) and (18), transport the reflection on
the original graph through the current hypothesis and account for the forward
and inverse preparation accesses. The graph preparation below is an explicit
realization using the stronger membership oracle of Definition 2.1.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.StaticLchs

variable {n : ℕ}

/-- All-zero state label of the graph register. -/
def graphSeed (n : ℕ) : Reg n × Bool := (ZeroStr n, false)

/-- One membership call after a uniformizing Hadamard layer. -/
noncomputable def graphPrep (c : Reg n → Bool) : Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  tnnGate c * LiftGate (HadamardN n)

/-- The coherent preparation of the target graph is unitary. -/
theorem graphPrep_unitary (c : Reg n → Bool) :
    graphPrep c ∈ Matrix.unitaryGroup (Reg n × Bool) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (tnnGate_unitary c) (liftGate_unitary (hadamardN_unitary n))

/-- The target membership gate prepares exactly the state of Definition 2.2. -/
theorem graphPrep_state (c : Reg n → Bool) :
    preparedAAState (graphPrep c) (graphSeed n) = uniformExample c := by
  rw [preparedAAState, graphPrep, graphSeed, applyGate_mul, ← tensorState_ket_ket,
    applyGate_liftGate, applyGate_hadamardN_ket_zero]
  have hz : TensorState (Uniform (Reg n)) (Ket false) =
      uniformExample (fun _ : Reg n => false) := by
    funext ⟨x, b⟩
    cases b <;> simp [TensorState, Uniform, Ket, uniformExample, MarkedVector]
  rw [hz, tnn_readout_graph]
  simp

/-- Coherent preparation followed by the current hypothesis. -/
noncomputable def residualPrep (c h : Reg n → Bool) : Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  tnnGate h * graphPrep c

/-- The residual preparation is unitary. -/
theorem residualPrep_unitary (c h : Reg n → Bool) :
    residualPrep c h ∈ Matrix.unitaryGroup (Reg n × Bool) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (tnnGate_unitary h) (graphPrep_unitary c)

/-- State prepared before amplification, in the form of Eq. (4). -/
theorem residualPrep_state (c h : Reg n → Bool) :
    preparedAAState (residualPrep c h) (graphSeed n) = ApplyGate (tnnGate h) (uniformExample c) := by
  rw [preparedAAState, residualPrep, applyGate_mul]
  exact congrArg (ApplyGate (tnnGate h)) (graphPrep_state c)

/-- Eq. (7), with the sign convention of the source. -/
noncomputable def exampleFlip {I : Type} [Fintype I] [DecidableEq I] (c : I → Bool) :
    Matrix (I × Bool) (I × Bool) ℂ :=
  1 - (2 : ℂ) • outerProduct (uniformExample c)

/-- The label phase of Eq. (9) is the marking operation on the flagged outcomes. -/
theorem tnn_label_phase (n : ℕ) :
    TensorGate (1 : Matrix (Reg n) (Reg n) ℂ) PauliZ = preparedMark (labelOne (Reg n)) := by
  ext ⟨x, b⟩ ⟨y, d⟩
  by_cases h : x = y <;> cases b <;> cases d <;>
    simp [tensorGate_apply, preparedMark, Projector, labelOne, PauliZ, h]
  norm_num

/-- Eq. (10) on the labeled register, in right-to-left order of application. -/
noncomputable def tnnIterate (c h : Reg n → Bool) : Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  -(tnnGate h * exampleFlip c * (tnnGate h)ᴴ) * TensorGate 1 PauliZ

/-- Conjugate the reflection on the original graph by the hypothesis. -/
theorem tnn_iterate_prepared (c h : Reg n → Bool) :
    tnnIterate c h = preparedAAIterate (residualPrep c h) (graphSeed n) (labelOne (Reg n)) := by
  have hr := (prepared_aa_reflection_and_access (graphPrep c) (graphSeed n)
    (labelOne (Reg n)) (graphPrep_unitary c)).2.2.1
  rw [graphPrep_state] at hr
  have he : exampleFlip c = -ReflectionAbout (outerProduct (uniformExample c)) := by
    rw [exampleFlip, ReflectionAbout, neg_sub]
  rw [tnnIterate, tnn_label_phase, he, ← hr, preparedAAIterate, residualPrep, Matrix.conjTranspose_mul]
  simp only [mul_neg, neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]

/-- State of the original iterate after exactly m steps, including the unamplified case. -/
noncomputable def tnnRound (c h : Reg n → Bool) (m : ℕ) : QState (Reg n × Bool) :=
  ApplyGate (tnnIterate c h ^ m) (ApplyGate (tnnGate h) (uniformExample c))

/-- The explicit circuit gives the original amplified state, with no residual phase. -/
theorem tnn_circuit_eq (c h : Reg n → Bool) (m : ℕ) :
    Run (preparedMark (labelOne (Reg n)))
      (preparedAACircuit (residualPrep c h) (graphSeed n) m) (Ket (graphSeed n)) = tnnRound c h m := by
  rw [(prepared_aa_actual_circuit _ _ _ _ (residualPrep_unitary c h)).2.2.2,
    tnnRound, tnn_iterate_prepared, residualPrep_state]

/-- A valid prepared word, with m known marks, 2m+1 forward/inverse preparations
and m fixed seed reflections, realizes the exact state in the amplified scan. -/
theorem tnn_round_access (c h : Reg n → Bool) (m : ℕ) :
    let w := preparedAAWord (graphSeed n) m
    PreparedCircuitValid w ∧ preparedDataQueries w = m ∧
      preparedInputQueries w = 2*m + 1 ∧ preparedFixedGates w = m ∧
      ApplyGate (evaluatePrepared (preparedMark (labelOne (Reg n))) (residualPrep c h) w)
        (Ket (graphSeed n)) = tnnRound c h m := by
  obtain ⟨hv,hd,hi,hf,_,hw⟩ := prepared_aa_separate_access_word (residualPrep c h) (graphSeed n)
    (labelOne (Reg n)) m (residualPrep_unitary c h)
  exact ⟨hv, hd, hi, hf, hw.trans (tnn_circuit_eq c h m)⟩

/-- Unitarity of the coherent circuit preserves normalization at every iteration. -/
theorem tnn_round_normalized (c h : Reg n → Bool) (m : ℕ) : Normalized (tnnRound c h m) := by
  have hu := (prepared_aa_reflection_and_access (residualPrep c h) (graphSeed n)
    (labelOne (Reg n)) (residualPrep_unitary c h)).2.2.2
  rw [tnnRound, tnn_iterate_prepared]
  exact normalized_applyGate ((Matrix.unitaryGroup _ ℂ).pow_mem hu m)
    (normalized_applyGate (tnnGate_unitary h) (uniformExample_normalized c))

/-- Eq. (18) for the exact original iterate and each interior error angle. -/
theorem tnn_round_born (c h : Reg n → Bool) (θ : ℝ) (m : ℕ)
    (hθ : 0 < θ) (hπ : θ < Real.pi / 2)
    (hp : ((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n = Real.sin θ ^ 2) :
    MeasureProb (tnnRound c h m) (labelOne (Reg n)) = Real.sin ((2 * m + 1) * θ) ^ 2 := by
  rw [← tnn_circuit_eq]
  apply prepared_aa_born_success _ _ _ θ m (residualPrep_unitary c h) hθ hπ
  rw [residualPrep_state, tnn_bitstring_error_probability, hp]

/-- At zero error all rounds return the same unflagged graph state. -/
theorem tnn_round_correct (c : Reg n → Bool) (m : ℕ) :
    tnnRound c c m = ApplyGate (tnnGate c) (uniformExample c) := by
  rw [← tnn_circuit_eq, ← residualPrep_state]
  apply (prepared_aa_endpoint_states _ _ _ _ (residualPrep_unitary c c)).1
  rw [residualPrep_state, tnn_bitstring_error_probability]
  simp [tnnErrors]

end QatlibQuantumMachineLearning.Papers.ExactTNN23
