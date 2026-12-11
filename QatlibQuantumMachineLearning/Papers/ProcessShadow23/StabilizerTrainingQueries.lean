module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.EmpiricalConcentration
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.StabilizerTrainingState
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Sampling guarantees for the actual queries of the stabilizer learner. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (word_unitary)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-- One complete draw of a product stabilizer state on the register. -/
abbrev StabilizerDraw (n : ℕ) := Fin n → Fin 3 × Bool

variable {n : ℕ} [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]

/-- The uniform measure over the six independent choices at each qubit. -/
noncomputable def stabilizerDrawLaw (n : ℕ) [MeasurableSpace (StabilizerDraw n)] :
    Measure (StabilizerDraw n) :=
  ((6 : ℝ≥0∞)^n)⁻¹ • Measure.count

/-- The uniform stabilizer draw has total mass one for every register size. -/
instance : IsProbabilityMeasure (stabilizerDrawLaw n) := by
  constructor
  have hSize : (6 : ℝ≥0∞)^n ≠ 0 := by positivity
  have hFinite : (6 : ℝ≥0∞)^n ≠ ⊤ := by finiteness
  simpa [stabilizerDrawLaw] using ENNReal.inv_mul_cancel hSize hFinite

/-- The expectation with respect to one stabilizer draw is its finite
uniform average. -/
theorem integral_stabilizer_draw (f : StabilizerDraw n → ℝ) :
    (∫ sample, f sample ∂(stabilizerDrawLaw n)) = (∑ sample, f sample) / (6 : ℝ)^n := by
  simp [stabilizerDrawLaw, integral_smul_measure, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

omit [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)] in
/-- Every Pauli word, considered as a Hermitian observable, has operator
norm at most one. -/
theorem pauli_observable_opNorm_le {p : Fin n → Fin 4} :
    ‖(pauliObservable p).mat‖ ≤ 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (word_unitary p)
  rw [Matrix.star_eq_conjTranspose] at h
  have hSq : ‖(pauliObservable p).mat‖ * ‖(pauliObservable p).mat‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    change ‖(pauliObservable p).mat.conjTranspose * (pauliObservable p).mat‖ = _
    rw [show (pauliObservable p).mat.conjTranspose * (pauliObservable p).mat = 1 from h]
    simp
  nlinarith [norm_nonneg (pauliObservable p).mat]

/-- One query of Algorithm 1 uses the physical stabilizer draw, the fixed
output observable, and the advertised tolerance. -/
noncomputable def stabilizerProcessQuery (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (sample : StabilizerDraw n) : ProcessQuery (Reg n) :=
  ⟨stabilizerTrainingState sample, O, hO, τ, hτ⟩

/-- Using actual independently sampled stabilizer inputs, the estimator
simultaneously approximates all selected attenuated Pauli coefficients.
Each reply only needs to satisfy the stated QPStat tolerance. -/
theorem stabilizer_training_failure_le {S L : Type*} [Fintype S] [Nonempty S] [Fintype L]
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (p : L → Fin n → Fin 4) (reply : (S → StabilizerDraw n) → S → ℝ)
    (accuracy τ : ℝ) (hτ : 0 ≤ τ) (hMargin : 0 ≤ accuracy - τ)
    (hReply : ∀ ω s, (stabilizerProcessQuery O hO τ hτ (ω s)).accepts E (reply ω s)) :
    let μ := Measure.pi (fun _ : S => stabilizerDrawLaw n)
    let feature := fun l ω s => stabilizerWordFeature (p l) (ω s)
    let coefficient := fun l => processPauliCoefficient E O (p l) *
      (1 / 3 : ℝ) ^ (Finset.univ.filter fun i => p l i ≠ 0).card
    μ.real {ω | ∃ l, accuracy < |coefficient l - empiricalReply (feature l ω) (reply ω)|} ≤
      (Fintype.card L : ℝ) * (2 * Real.exp (-(Fintype.card S : ℝ) * (accuracy - τ)^2 / 2)) := by
  intro μ feature coefficient
  let q (ω : S → StabilizerDraw n) (s : S) := stabilizerProcessQuery O hO τ hτ (ω s)
  let statistic l (sample : StabilizerDraw n) :=
    inner ℝ (pauliObservable (p l)) (stabilizerTrainingState sample).M *
    inner ℝ O (E (stabilizerTrainingState sample)).M
  have hMeas (l : L) : Measurable (statistic l) := Measurable.of_discrete
  have hIndep (l : L) : iIndepFun (fun (s : S) ω => statistic l (ω s)) μ :=
    iIndepFun_pi (fun _ : S => (hMeas l).aemeasurable)
  have hTarget (l : L) (s : S) :
      (∫ ω : S → StabilizerDraw n, statistic l (ω s) ∂μ) = coefficient l := by
    rw [integral_comp_eval (i := s) (hMeas l).aestronglyMeasurable, integral_stabilizer_draw]
    exact stabilizer_channel_recovers_pauli_coefficient E O (p l)
  have h := empirical_observable_reply_failure_le μ E q
    (fun l => pauliObservable (p l)) reply (fun _ => pauli_observable_opNorm_le)
    accuracy τ hMargin (fun _ _ => le_rfl) hReply hIndep
    (fun l s => ((hMeas l).comp (measurable_pi_apply s)).aemeasurable)
  have hAvg (l : L) :
      (∑ s : S, ∫ ω : S → StabilizerDraw n, statistic l (ω s) ∂μ) / Fintype.card S =
        coefficient l := by
    have hCard : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp_rw [hTarget]
    simp [hCard]
  change μ.real {ω | ∃ l, accuracy <
    |(∑ s : S, ∫ w : S → StabilizerDraw n, statistic l (w s) ∂μ) / Fintype.card S -
    empiricalReply (fun s => inner ℝ (pauliObservable (p l)) (stabilizerTrainingState (ω s)).M)
      (reply ω)|} ≤ _ at h
  simpa only [hAvg, stabilizer_training_state_feature] using h

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
