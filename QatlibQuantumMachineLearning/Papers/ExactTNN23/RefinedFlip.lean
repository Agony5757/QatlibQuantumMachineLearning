module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.CoherentSweep
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.HalfWindow
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.PrepQueries.NativeOracle

/-!
# A counterexample to the refined amplification bound

In arXiv:2309.00561v1, Eqs. (60)–(63) reflect the graph register tensored
with the identity on the new ancilla. When all labels are wrong, the entire
two-dimensional ancilla sector survives conjugation. In that sector a round
changes only the sign of the new flag. The register order below places this
new ancilla first, followed by the input and the original readout bit.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Matrix Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.MatrixGeometry.BranchUnitary (controlled controlled_unitary controlled_apply)
open Qatlib.Concepts.QueryComplexity.PrepQueries (rotation rotation_unitary)

variable {n : ℕ}

/-- The newly added qubit is first in this basis. -/
abbrev RefinedBasis (n : ℕ) := Bool × Reg n × Bool

/-- The unconditional rotation of Eq. (56) on a flagged branch. -/
noncomputable def refineRot (θ : ℝ) := rotation (Real.cos θ) (Real.sin θ)

/-- The controlled rotation after the hypothesis gate, Eq. (61). -/
noncomputable def refinePrep (h : Reg n → Bool) (θ : ℝ) :
    Matrix (RefinedBasis n) (RefinedBasis n) ℂ :=
  controlled (fun z : Reg n × Bool => if z.2 then refineRot θ else 1) *
    TensorGate 1 (tnnGate h)

/-- The two-ancilla iteration of Eq. (63), with the identity extension of Eq. (60). -/
noncomputable def refineStep (c h : Reg n → Bool) (θ : ℝ) :
    Matrix (RefinedBasis n) (RefinedBasis n) ℂ :=
  -(refinePrep h θ * TensorGate 1 (exampleFlip c) * (refinePrep h θ)ᴴ) *
    TensorGate PauliZ 1

/-- A refined experiment starts with an extra clean qubit and the target example. -/
noncomputable def refineRound (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) : QState (RefinedBasis n) :=
  ApplyGate (refineStep c h θ ^ m)
    (ApplyGate (refinePrep h θ) (TensorState (Ket false) (uniformExample c)))

/-- The controlled rotation and hypothesis gate form a unitary. -/
theorem refinePrep_unitary (h : Reg n → Bool) (θ : ℝ) :
    refinePrep h θ ∈ Matrix.unitaryGroup (RefinedBasis n) ℂ := by
  apply (Matrix.unitaryGroup _ ℂ).mul_mem _ (tensorGate_unitary (Submonoid.one_mem _) (tnnGate_unitary h))
  apply controlled_unitary
  intro z
  split
  · exact rotation_unitary _ _ (Real.cos_sq_add_sin_sq θ)
  · exact Submonoid.one_mem _

/-- The all-wrong hypothesis is admissible for the generic Boolean concept class. -/
def opposite (c : Reg n → Bool) : Reg n → Bool := fun x => !(c x)

/-- Every residual label is one, so the controlled rotation acts on the entire extra qubit. -/
theorem refinePrep_opposite (c : Reg n → Bool) (θ : ℝ) (v : QState Bool) :
    ApplyGate (refinePrep (opposite c) θ) (TensorState v (uniformExample c)) =
      TensorState (ApplyGate (refineRot θ) v) (uniformExample (fun _ => true)) := by
  rw [refinePrep, applyGate_mul, applyGate_tensorGate, applyGate_one, tnn_readout_graph]
  have he : (fun x => Bool.xor (c x) (opposite c x)) = (fun _ => true) := by
    funext x; simp [opposite]
  rw [he]
  funext ⟨b, x, d⟩
  rw [ApplyGate, controlled_apply]
  cases d
  · simp [TensorState, uniformExample, MarkedVector]
  · simp only [ite_true, tensorState_apply]
    change (refineRot θ *ᵥ (fun i => v i * _)) b = (refineRot θ *ᵥ v) b * _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The example phase changes the sign of its own normalized graph state. -/
private theorem flip_on_graph (c : Reg n → Bool) :
    ApplyGate (exampleFlip c) (uniformExample c) = -uniformExample c := by
  rw [exampleFlip, ApplyGate, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    outerProduct_mulVec, inner_self_eq_one (uniformExample_normalized c), one_smul]
  module

/-- The conjugated reflection fixes every ancilla vector in the all-wrong sector. -/
private theorem refine_fix_sector (c : Reg n → Bool) (θ : ℝ) (v : QState Bool) :
    let U := refinePrep (opposite c) θ
    ApplyGate (-(U * TensorGate 1 (exampleFlip c) * Uᴴ))
      (TensorState v (uniformExample (fun _ => true))) =
        TensorState v (uniformExample (fun _ => true)) := by
  intro U
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (refinePrep_unitary _ _)
  let R := refineRot θ
  have hR : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (rotation_unitary _ _ (Real.cos_sq_add_sin_sq θ))
  let w := ApplyGate Rᴴ v
  have hprep : ApplyGate U (TensorState w (uniformExample c)) =
      TensorState v (uniformExample (fun _ => true)) := by
    rw [show U = refinePrep (opposite c) θ from rfl, refinePrep_opposite]
    change TensorState (ApplyGate R (ApplyGate Rᴴ v)) _ = _
    rw [← applyGate_mul, hR, applyGate_one]
  have hh : ApplyGate (TensorGate (1 : Matrix Bool Bool ℂ) (exampleFlip c))
      (TensorState w (uniformExample c)) = -TensorState w (uniformExample c) := by
    rw [applyGate_tensorGate, applyGate_one, flip_on_graph]
    funext z
    simp [TensorState]
  rw [← hprep, ← applyGate_mul, neg_mul, Matrix.mul_assoc _ Uᴴ U, hU, mul_one,
    ApplyGate, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  change -(U *ᵥ ApplyGate _ _) = _
  rw [hh, Matrix.mulVec_neg, neg_neg]
  rfl

/-- Each step acts as Pauli Z alone on the extra qubit of the all-wrong sector. -/
theorem refineStep_opposite (c : Reg n → Bool) (θ : ℝ) (v : QState Bool) :
    ApplyGate (refineStep c (opposite c) θ)
      (TensorState v (uniformExample (fun _ => true))) =
        TensorState (ApplyGate PauliZ v) (uniformExample (fun _ => true)) := by
  rw [refineStep, applyGate_mul, applyGate_tensorGate, applyGate_one]
  exact refine_fix_sector c θ (ApplyGate PauliZ v)

/-- All m iterations leave the flag distribution unchanged for this hypothesis. -/
theorem refineRound_opposite (c : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    refineRound c (opposite c) θ m =
      TensorState (ApplyGate (PauliZ ^ m) (ApplyGate (refineRot θ) (Ket false)))
        (uniformExample (fun _ => true)) := by
  induction m with
  | zero => rw [refineRound, pow_zero, pow_zero, applyGate_one, applyGate_one, refinePrep_opposite]
  | succ m ih =>
    rw [refineRound] at ih
    rw [refineRound, pow_succ', applyGate_mul, ih, refineStep_opposite, pow_succ', applyGate_mul]

/-- The exact Eq. (72) readout for the all-wrong case is the initial two-flag probability. -/
theorem refineRound_flag_mass (c : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    MeasureProb (refineRound c (opposite c) θ m) ({true} ×ˢ labelOne (Reg n)) =
      Real.sin θ ^ 2 := by
  rw [refineRound_opposite, measureProb_tensorState_prod, uniformExample_labelOne]
  have hm : (((univ.filter (fun _ : Reg n => true = true)).card : ℝ) / Fintype.card (Reg n)) = 1 := by
    simp
  rw [hm, mul_one]
  let v := ApplyGate (refineRot θ) (Ket false)
  have hz (k : ℕ) : BornProb (ApplyGate (PauliZ ^ k) v) true = BornProb v true := by
    induction k with
    | zero => rw [pow_zero, applyGate_one]
    | succ k ih =>
      rw [pow_succ', applyGate_mul, ← ih]
      simp [BornProb, PauliZ, ApplyGate, Matrix.mulVec_diagonal]
  rw [MeasureProb, sum_singleton, hz]
  simp [v, BornProb, ApplyGate, Matrix.mulVec, dotProduct, refineRot, rotation, Ket]
  rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For the paper's choice m₀ = 2, the angle lies in the m = 2 interval of Eq. (67),
yet the two-flag probability is strictly smaller than the lower edge in Eq. (72). -/
theorem refine_eq72_counterexample (c : Reg n → Bool) :
    let θ := π / 10
    let p := fun m => MeasureProb (refineRound c (opposite c) θ m) ({true} ×ˢ labelOne (Reg n))
    let α := Real.arcsin (Real.sqrt (p 0))
    π / 14 < α ∧ α ≤ π / 10 ∧ p 2 < Real.sin (5 * π / 14) ^ 2 := by
  intro θ p α
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ π / 2 := by unfold θ; linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have ha : α = θ := by
    unfold α p
    rw [refineRound_flag_mass, Real.sqrt_sq hs.le,
      Real.arcsin_sin (by linarith [Real.pi_pos]) hθ']
  rw [ha]
  refine ⟨by unfold θ; linarith [Real.pi_pos], le_rfl, ?_⟩
  unfold p
  rw [refineRound_flag_mass]
  have hh := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(π / 2) ≤ θ)
    (by linarith [Real.pi_pos] : 5 * π / 14 ≤ π / 2)
    (by unfold θ; linarith [Real.pi_pos])
  exact pow_lt_pow_left₀ hh hs.le (by decide)

end QatlibQuantumMachineLearning.Papers.ExactTNN23
