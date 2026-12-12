module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.RefinedFlip

/-!
# A joint-state repair for the refined TNN iterate

In arXiv:2309.00561v1, the ancilla rotation scales the initial two-flag mass
as in Eq. (57). Replacing the graph-only reflection tensored with the identity
in Eq. (60) by the reflection on the joint clean input restores the rotation
behind Eq. (72). The example uses coherent preparation and its inverse.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Matrix Finset Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.MatrixGeometry.BranchUnitary (controlled_apply)
open Qatlib.Concepts.QueryComplexity.PrepQueries (rotation)

variable {n : ℕ}

/-- The fresh extra ancilla precedes the graph register. -/
def jointSeed (n : ℕ) : RefinedBasis n := (false, graphSeed n)

/-- Eqs. (56)–(57) with a coherent implementation of the initial graph. -/
noncomputable def jointPrep (c h : Reg n → Bool) (θ : ℝ) :
    Matrix (RefinedBasis n) (RefinedBasis n) ℂ :=
  refinePrep h θ * TensorGate 1 (graphPrep c)

/-- The full refined preparation preserves inner products. -/
theorem jointPrep_unitary (c h : Reg n → Bool) (θ : ℝ) :
    jointPrep c h θ ∈ Matrix.unitaryGroup (RefinedBasis n) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (refinePrep_unitary h θ)
    (tensorGate_unitary (Submonoid.one_mem _) (graphPrep_unitary c))

/-- The selected basis outcomes on which both ancillas report one. -/
def jointFlags (n : ℕ) : Finset (RefinedBasis n) := {true} ×ˢ labelOne (Reg n)

/-- The marker from Eq. (62) observes just the newly introduced ancilla. -/
def extraFlags (n : ℕ) : Finset (RefinedBasis n) := {true} ×ˢ univ

/-- Before the first iterate the corrected circuit and the original circuit coincide. -/
theorem jointPrep_input (c h : Reg n → Bool) (θ : ℝ) :
    preparedAAState (jointPrep c h θ) (jointSeed n) =
      ApplyGate (refinePrep h θ) (TensorState (Ket false) (uniformExample c)) := by
  rw [preparedAAState, jointPrep, jointSeed, applyGate_mul, ← tensorState_ket_ket,
    applyGate_tensorGate, applyGate_one]
  exact congrArg (fun ψ => ApplyGate (refinePrep h θ) (TensorState (Ket false) ψ))
    (graphPrep_state c)

/-- The new flag amplitude is sine times the original error amplitude on a
readout-one branch, and vanishes on every readout-zero branch. -/
theorem jointPrep_flag_amplitude (c h : Reg n → Bool) (θ : ℝ) (z : Reg n × Bool) :
    preparedAAState (jointPrep c h θ) (jointSeed n) (true,z) =
      if z.2 then (Real.sin θ : ℂ) * ApplyGate (tnnGate h) (uniformExample c) z else 0 := by
  rw [jointPrep_input, refinePrep, applyGate_mul, applyGate_tensorGate, applyGate_one,
    ApplyGate, controlled_apply]
  cases hz : z.2 <;> simp [refineRot, rotation, Matrix.mulVec, dotProduct, TensorState, Ket, ApplyGate]

/-- Original Eq. (57)–(59) mass for arbitrary targets, hypotheses and angles. -/
theorem refine_initial_mass (c h : Reg n → Bool) (θ : ℝ) :
    MeasureProb (refineRound c h θ 0) (jointFlags n) =
      Real.sin θ ^ 2 * (((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n) := by
  rw [refineRound, pow_zero, applyGate_one, ← jointPrep_input, ← tnn_bitstring_error_probability,
    MeasureProb, jointFlags, sum_product, sum_singleton, MeasureProb, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hb := (mem_filter.mp hz).2
  rw [BornProb, jointPrep_flag_amplitude, ite_eq_left hb, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, BornProb]

/-- The new-flag phase operator is the original Pauli-Z operation. -/
theorem extraFlags_phase (n : ℕ) :
    preparedMark (extraFlags n) = TensorGate PauliZ 1 := by
  ext ⟨b, z⟩ ⟨d, w⟩
  by_cases h : z = w <;> cases b <;> cases d <;>
    simp [preparedMark, Projector, extraFlags, tensorGate_apply, PauliZ, h]
  have hw : ∃ a, (a, false) = w ∨ (a, true) = w := by
    obtain ⟨x,b⟩ := w
    exact ⟨x, by cases b <;> simp⟩
  norm_num [hw]

/-- The repaired iteration uses the rank-one joint input projector, including the clean
extra ancilla. The phase on the new flag agrees with Eq. (62). -/
noncomputable def jointStep (c h : Reg n → Bool) (θ : ℝ) :
    Matrix (RefinedBasis n) (RefinedBasis n) ℂ :=
  let ψ := TensorState (Ket false) (uniformExample c)
  let U := refinePrep h θ
  U * ReflectionAbout (outerProduct ψ) * Uᴴ * TensorGate PauliZ 1

/-- The repaired step is a standard coherent prepared amplitude-amplification iterate. -/
theorem jointStep_prepared (c h : Reg n → Bool) (θ : ℝ) :
    jointStep c h θ = preparedAAIterate (jointPrep c h θ) (jointSeed n) (extraFlags n) := by
  let B := TensorGate (1 : Matrix Bool Bool ℂ) (graphPrep c)
  have hB : B ∈ Matrix.unitaryGroup (RefinedBasis n) ℂ :=
    tensorGate_unitary (Submonoid.one_mem _) (graphPrep_unitary c)
  have hr := (prepared_aa_reflection_and_access B (jointSeed n) (extraFlags n) hB).2.2.1
  have he : preparedAAState B (jointSeed n) = TensorState (Ket false) (uniformExample c) := by
    rw [preparedAAState, jointSeed, ← tensorState_ket_ket, show B = TensorGate (1 : Matrix Bool Bool ℂ) (graphPrep c) from rfl,
      applyGate_tensorGate, applyGate_one]
    exact congrArg (TensorState (Ket false)) (graphPrep_state c)
  rw [he] at hr
  unfold jointStep
  dsimp only
  rw [← hr, preparedAAIterate, extraFlags_phase, jointPrep, Matrix.conjTranspose_mul]
  simp only [B, Matrix.mul_assoc]

/-- The actual executed circuit under the corrected joint reflection. -/
noncomputable def jointRound (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) : QState (RefinedBasis n) :=
  Run (preparedMark (extraFlags n))
    (preparedAACircuit (jointPrep c h θ) (jointSeed n) m) (Ket (jointSeed n))

/-- Circuit output as the m-th power of the explicit rank-one repair. -/
theorem jointRound_eq (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    jointRound c h θ m =
      ApplyGate (jointStep c h θ ^ m) (preparedAAState (jointPrep c h θ) (jointSeed n)) := by
  rw [jointRound, jointStep_prepared,
    (prepared_aa_actual_circuit _ _ _ _ (jointPrep_unitary c h θ)).2.2.2]

/-- The repaired circuit yields a normalized state at every depth. -/
theorem jointRound_normalized (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    Normalized (jointRound c h θ m) := by
  obtain ⟨_, hn, _, hu⟩ := prepared_aa_reflection_and_access (jointPrep c h θ)
    (jointSeed n) (extraFlags n) (jointPrep_unitary c h θ)
  rw [jointRound_eq, jointStep_prepared]
  exact normalized_applyGate ((Matrix.unitaryGroup _ ℂ).pow_mem hu m) hn

/-- The rank-one corrected iterate preserves every zero-amplitude coordinate. -/
theorem jointRound_zero (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) (z : RefinedBasis n)
    (hz : preparedAAState (jointPrep c h θ) (jointSeed n) z = 0) :
    jointRound c h θ m z = 0 := by
  have hstep : jointStep c h θ =
      ReflectionAbout (outerProduct (preparedAAState (jointPrep c h θ) (jointSeed n))) *
        preparedMark (extraFlags n) := by
    rw [jointStep_prepared, preparedAAIterate,
      (prepared_aa_reflection_and_access _ _ (extraFlags n) (jointPrep_unitary c h θ)).2.2.1]
  induction m with
  | zero => rw [jointRound_eq, pow_zero, applyGate_one]; exact hz
  | succ m ih =>
    have hadd : jointRound c h θ (m + 1) = ApplyGate (jointStep c h θ) (jointRound c h θ m) := by
      rw [jointRound_eq, jointRound_eq, pow_succ', applyGate_mul]
    rw [hadd, hstep, applyGate_mul, applyGate_reflectionAbout]
    simp only [ApplyGate, outerProduct_mulVec, Pi.sub_apply, Pi.smul_apply, hz, smul_zero,
      preparedMark, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Projector,
      Matrix.mulVec_diagonal, ih, mul_zero, sub_zero]

/-- The phased outcomes outside the joint flag have zero mass after every step. -/
theorem jointRound_mass_eq (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    MeasureProb (jointRound c h θ m) (jointFlags n) =
      MeasureProb (jointRound c h θ m) (extraFlags n) := by
  apply sum_subset
  · exact product_subset_product (Subset.refl _) (subset_univ _)
  intro z hz hn
  rcases z with ⟨b,x,d⟩
  have hb : b = true := mem_singleton.mp (mem_product.mp hz).1
  subst b
  have hd : d = false := by cases d <;> simp_all [jointFlags, labelOne]
  subst d
  rw [BornProb, jointRound_zero _ _ _ _ _ (by rw [jointPrep_flag_amplitude]; rfl)]
  simp

/-- The corrected circuit has the exact BHMT sine law at the two-flag event. -/
theorem jointRound_born (c h : Reg n → Bool) (θ α : ℝ) (m : ℕ) (ha : 0 < α)
    (hu : α < π / 2)
    (hp : Real.sin θ ^ 2 * (((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n) = Real.sin α ^ 2) :
    MeasureProb (jointRound c h θ m) (jointFlags n) = Real.sin ((2 * m + 1) * α) ^ 2 := by
  rw [jointRound_mass_eq, jointRound]
  apply prepared_aa_born_success _ _ _ α m (jointPrep_unitary c h θ) ha hu
  have h₀ := jointRound_mass_eq c h θ 0
  rw [jointRound_eq, pow_zero, applyGate_one] at h₀
  rw [← h₀, jointPrep_input]
  have hstart := refine_initial_mass c h θ
  rw [refineRound, pow_zero, applyGate_one] at hstart
  exact hstart.trans hp

/-- The corrected circuit charges the coherent target preparation in both directions. -/
theorem jointRound_access (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    let w := preparedAAWord (jointSeed n) m
    PreparedCircuitValid w ∧ preparedDataQueries w = m ∧
      preparedInputQueries w = 2 * m + 1 ∧ preparedFixedGates w = m ∧
      ApplyGate (evaluatePrepared (preparedMark (extraFlags n)) (jointPrep c h θ) w)
        (Ket (jointSeed n)) = jointRound c h θ m := by
  obtain ⟨hv,hd,hi,hf,_,hw⟩ := prepared_aa_separate_access_word (jointPrep c h θ) (jointSeed n)
    (extraFlags n) m (jointPrep_unitary c h θ)
  exact ⟨hv,hd,hi,hf,hw⟩

end QatlibQuantumMachineLearning.Papers.ExactTNN23
