module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.StabilizerFeatures
public import QuantumInfo.Channels.Dual

/-! Physical tensor products for the stabilizer training distribution. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord pauliCoefficient word_expansion)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
open scoped RealInnerProductSpace Kronecker

/-- Split the leading qubit from a computational-basis register index. -/
def splitTrainingRegister (n : ℕ) : Reg (n + 1) ≃ Reg 1 × Reg n where
  toFun x := (fun _ => x 0, fun i => x i.succ)
  invFun y := Fin.cons (y.1 0) y.2
  left_inv x := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv y := by
    apply Prod.ext
    · funext i
      exact congrArg y.1 (Subsingleton.elim 0 i)
    · funext i
      rfl

/-- The physical product of the sampled one-qubit density matrices. The
empty sample gives the normalized state on the one-dimensional register. -/
noncomputable def stabilizerTrainingState :
    ∀ {n : ℕ}, (Fin n → Fin 3 × Bool) → MState (Reg n)
  | 0, _ => depolarizingOutput 0
  | n + 1, sample =>
      ((singleQubitStabilizer (sample 0).1 (sample 0).2).prod
        (stabilizerTrainingState (fun i : Fin n => sample i.succ))).relabel
          (splitTrainingRegister n)

/-- Each computational-basis entry of the training state is the product of
the respective one-qubit density-matrix entries. -/
theorem stabilizer_training_state_entry {n : ℕ} (sample : Fin n → Fin 3 × Bool) (x y : Reg n) :
    (stabilizerTrainingState sample).m x y =
      ∏ i, (singleQubitStabilizer (sample i).1 (sample i).2).m (fun _ => x i) (fun _ => y i) := by
  induction n with
  | zero =>
      change pauliNullState 0 x y = _
      have hxy : x = y := Subsingleton.elim _ _
      subst y
      simp [pauliNullState]
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      change ((singleQubitStabilizer (sample 0).1 (sample 0).2).m (fun _ => x 0) (fun _ => y 0)) *
          (stabilizerTrainingState (fun i : Fin n => sample i.succ)).m
            (fun i => x i.succ) (fun i => y i.succ) = _
      rw [ih]

/-- The Born expectation of a Pauli word on a physical stabilizer training
state is the product of its local features. -/
theorem stabilizer_training_state_feature {n : ℕ}
    (p : Fin n → Fin 4) (sample : Fin n → Fin 3 × Bool) :
    inner ℝ (pauliObservable p) (stabilizerTrainingState sample).M =
      stabilizerWordFeature p sample := by
  let ρ i := (singleQubitStabilizer (sample i).1 (sample i).2).M
  have localTrace (i : Fin n) :
      (pauliWord (localPauli (p i)) * (ρ i).mat).trace =
        ∑ x : Bool, ∑ y : Bool,
          pauliBool (p i) x y * (ρ i).mat (fun _ => y) (fun _ => x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliWord,
      Fin.prod_univ_one, localPauli]
    let e : Reg 1 ≃ Bool :=
      { toFun := fun x => x 0
        invFun := fun b _ => b
        left_inv := fun x => funext (fun j => congrArg x (Subsingleton.elim 0 j))
        right_inv := fun _ => rfl }
    apply Fintype.sum_equiv e
    intro x
    apply Fintype.sum_equiv e
    intro y
    have hx : (fun _ : Fin 1 => x 0) = x := funext (fun j => congrArg x (Subsingleton.elim 0 j))
    have hy : (fun _ : Fin 1 => y 0) = y := funext (fun j => congrArg y (Subsingleton.elim 0 j))
    change _ = pauliBool (p i) (x 0) (y 0) * (ρ i).mat (fun _ => y 0) (fun _ => x 0)
    rw [hx, hy]
  apply Complex.ofReal_injective
  rw [stabilizerWordFeature, Complex.ofReal_prod]
  simp only [← RCLike.ofReal_eq_complex_ofReal, HermitianMat.inner_eq_trace_rc]
  change (pauliWord p * (stabilizerTrainingState sample).m).trace =
    ∏ i, (pauliWord (localPauli (p i)) * (ρ i).mat).trace
  simp_rw [localTrace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliWord,
    stabilizer_training_state_entry, ← Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum]
  rfl

/-- The real Pauli coefficient of the Heisenberg-evolved output observable. -/
noncomputable def processPauliCoefficient {n : ℕ} (E : CPTPMap (Reg n) (Reg n))
    (O : HermitianMat (Reg n) ℂ) (p : Fin n → Fin 4) : ℝ :=
  (1 / 2 : ℝ)^n * inner ℝ (pauliObservable p) (E.dual O)

private theorem process_pauli_coefficient_as_complex {n : ℕ}
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (p : Fin n → Fin 4) :
    (processPauliCoefficient E O p : ℂ) = pauliCoefficient (E.dual O).mat p := by
  simp only [processPauliCoefficient, pauliCoefficient, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [← RCLike.ofReal_eq_complex_ofReal, HermitianMat.inner_eq_trace_rc]
  rfl

/-- The output expectation of an actual channel can be evaluated from the
Pauli coefficients of the Heisenberg-evolved observable and the input state. -/
theorem channel_expectation_pauli_expansion {n : ℕ} (E : CPTPMap (Reg n) (Reg n))
    (O : HermitianMat (Reg n) ℂ) (ρ : MState (Reg n)) :
    inner ℝ O (E ρ).M = ∑ p, processPauliCoefficient E O p * inner ℝ (pauliObservable p) ρ.M := by
  have hDual : inner ℝ O (E ρ).M = inner ℝ (E.dual O) ρ.M := by
    calc
      _ = (E ρ).exp_val O := real_inner_comm _ _
      _ = ρ.exp_val (E.dual O) := CPTPMap.exp_val_Dual E ρ O
      _ = _ := real_inner_comm _ _
  rw [hDual]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, process_pauli_coefficient_as_complex]
  simp only [← RCLike.ofReal_eq_complex_ofReal, HermitianMat.inner_eq_trace_rc]
  change ((E.dual O).mat * ρ.m).trace =
    ∑ p, pauliCoefficient (E.dual O).mat p * (pauliWord p * ρ.m).trace
  nth_rw 1 [word_expansion (E.dual O).mat]
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The actual channel output expectation on a training state is the Pauli
expansion of the evolved observable against the physical product features. -/
theorem training_channel_expectation_eq {n : ℕ} (E : CPTPMap (Reg n) (Reg n))
    (O : HermitianMat (Reg n) ℂ) (sample : Fin n → Fin 3 × Bool) :
    inner ℝ O (E (stabilizerTrainingState sample)).M =
      ∑ p, processPauliCoefficient E O p * stabilizerWordFeature p sample := by
  simpa only [stabilizer_training_state_feature] using
    channel_expectation_pauli_expansion E O (stabilizerTrainingState sample)

/-- Equation (45) for the actual channel and the uniform product of six
local stabilizer states. The expected product of the Pauli feature and
the output response equals the attenuated Heisenberg coefficient. -/
theorem stabilizer_channel_recovers_pauli_coefficient {n : ℕ} (E : CPTPMap (Reg n) (Reg n))
    (O : HermitianMat (Reg n) ℂ) (p : Fin n → Fin 4) :
    (∑ sample : Fin n → Fin 3 × Bool,
      inner ℝ (pauliObservable p) (stabilizerTrainingState sample).M *
      inner ℝ O (E (stabilizerTrainingState sample)).M) / (6 : ℝ)^n =
    processPauliCoefficient E O p * (1 / 3 : ℝ) ^ (Finset.univ.filter fun i => p i ≠ 0).card := by
  simp_rw [stabilizer_training_state_feature, training_channel_expectation_eq]
  exact product_stabilizer_recovers_coefficient (processPauliCoefficient E O) p

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
