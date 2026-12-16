module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.LocalPauliSymmetry
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

/-! A local Clifford cycle on the three nonidentity Pauli labels. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg Hadamard hadamard_unitary hadamard_conjTranspose
  hadamard_mul_self sqrt2_sq PauliX PauliZ permMatrix)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool phaseS phaseS_unitary
  hadamard_x_conjugation hadamard_z_conjugation)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates (wireGate wireGate_unitary wireGate_apply
  wireGate_conjTranspose)
open MeasureTheory
open scoped RealInnerProductSpace

/-- The Pauli-label permutation induced by the adjoint action of the
single-qubit Clifford S H. -/
def pauliAxisCycle (p : Fin 4) : Fin 4 :=
  if p = 0 then 0 else if p = 1 then 2 else if p = 2 then 3 else 1

/-- Apply the Clifford S H at a single register site. -/
noncomputable def singleSiteAxisCycle {n : ℕ} (site : Fin n) : Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨wireGate n site (phaseS * Hadamard),
    wireGate_unitary n site _ (mul_mem phaseS_unitary hadamard_unitary)⟩

private theorem phase_conjugates_x : phaseS.conjTranspose * PauliX * phaseS = -pauliYBool := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseS, PauliX, pauliYBool, permMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem phase_conjugates_y : phaseS.conjTranspose * pauliYBool * phaseS = PauliX := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseS, PauliX, pauliYBool, permMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
      Complex.I_mul_I]

private theorem phase_conjugates_z : phaseS.conjTranspose * PauliZ * phaseS = PauliZ := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseS, PauliZ, Matrix.mul_apply, Matrix.diagonal_apply, Complex.I_mul_I]

private theorem hadamard_conjugates_y : Hadamard * pauliYBool * Hadamard = -pauliYBool := by
  ext i j
  cases i <;> cases j <;>
    simp only [Hadamard, pauliYBool, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_bool,
      Matrix.neg_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    ring_nf <;> norm_num [sqrt2_sq]
  all_goals ring

/-- Forwarding a Pauli observable through the dual of the Clifford S H
cycles X to Y, Y to Z, and Z to X. -/
theorem pauli_axis_cycle_conjugation (p : Fin 4) :
    (phaseS * Hadamard).conjTranspose * pauliBool p * (phaseS * Hadamard) =
      pauliBool (pauliAxisCycle p) := by
  have h (P : Matrix Bool Bool ℂ) :
      (phaseS * Hadamard).conjTranspose * P * (phaseS * Hadamard) =
        Hadamard * (phaseS.conjTranspose * P * phaseS) * Hadamard := by
    simp only [Matrix.conjTranspose_mul, hadamard_conjTranspose, mul_assoc]
  rw [h]
  fin_cases p
  · have hS := Matrix.mem_unitaryGroup_iff'.mp phaseS_unitary
    rw [Matrix.star_eq_conjTranspose] at hS
    simp [pauliBool, pauliAxisCycle, hS, hadamard_mul_self]
  · simp [pauliBool, pauliAxisCycle, phase_conjugates_x, hadamard_conjugates_y, mul_neg, neg_mul]
  · simp [pauliBool, pauliAxisCycle, phase_conjugates_y, hadamard_x_conjugation]
  · simp [pauliBool, pauliAxisCycle, phase_conjugates_z, hadamard_z_conjugation]

private theorem wire_gate_tensor_entries {n : ℕ} (site : Fin n) (U : Matrix Bool Bool ℂ) :
    wireGate n site U = Matrix.of (fun x y : Reg n =>
      ∏ i, (if i = site then U else (1 : Matrix Bool Bool ℂ)) (x i) (y i)) := by
  ext x y
  rw [wireGate_apply, Matrix.of_apply]
  by_cases h : ∀ i : Fin n, i ≠ site → x i = y i
  · rw [ite_eq_left h, Finset.prod_eq_single site]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi, Matrix.one_apply, ite_eq_left (h i hi)]
    · simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hxy⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, Matrix.one_apply_ne hxy]

/-- Cycling one site replaces only its own Pauli label in the Heisenberg
observable. -/
theorem pauli_word_axis_cycle {n : ℕ} (site : Fin n) (p : Fin n → Fin 4) :
    (singleSiteAxisCycle site : Matrix (Reg n) (Reg n) ℂ).conjTranspose * pauliWord p *
      (singleSiteAxisCycle site : Matrix (Reg n) (Reg n) ℂ) =
    pauliWord (Function.update p site (pauliAxisCycle (p site))) := by
  ext x y
  change ((wireGate n site (phaseS * Hadamard)).conjTranspose * pauliWord p *
      wireGate n site (phaseS * Hadamard)) x y = _
  rw [wireGate_conjTranspose, wire_gate_tensor_entries, wire_gate_tensor_entries]
  have hWord : pauliWord p = Matrix.of (fun u v : Reg n => ∏ i, pauliBool (p i) (u i) (v i)) := rfl
  rw [hWord, tensor_product_matrices_triple_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = site
  · subst i
    simpa only [↓reduceIte, Function.update_self] using
      congrArg (fun M : Matrix Bool Bool ℂ => M (x site) (y site))
        (pauli_axis_cycle_conjugation (p site))
  · simp [hi]

/-- A locally invariant state distribution gives the same second moment
to a Pauli word and to its axis-cycled version. -/
theorem pauli_moment_axis_cycle_eq {n : ℕ} [MeasurableSpace (MState (Reg n))]
    (μ : Measure (MState (Reg n))) (site : Fin n)
    (hInvariant : MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) μ μ)
    (p : Fin n → Fin 4) (hMeas : AEMeasurable (pauliStateFeature p) μ) :
    (∫ ρ, (pauliStateFeature (Function.update p site (pauliAxisCycle (p site))) ρ)^2 ∂μ) =
      ∫ ρ, (pauliStateFeature p ρ)^2 ∂μ := by
  let U : Matrix (Reg n) (Reg n) ℂ := singleSiteAxisCycle site
  have hFeature (ρ : MState (Reg n)) :
      pauliStateFeature p (ρ.uConj (singleSiteAxisCycle site)) =
        pauliStateFeature (Function.update p site (pauliAxisCycle (p site))) ρ := by
    simp only [pauliStateFeature, HermitianMat.inner_eq_re_trace]
    change (pauliWord p * (U * ρ.m * U.conjTranspose)).trace.re =
      (pauliWord (Function.update p site (pauliAxisCycle (p site))) * ρ.m).trace.re
    rw [← mul_assoc (pauliWord p) (U * ρ.m) U.conjTranspose, Matrix.trace_mul_comm]
    rw [← pauli_word_axis_cycle site p]
    change _ = (U.conjTranspose * pauliWord p * U * ρ.m).trace.re
    simp only [mul_assoc]
  let f := fun ρ => (pauliStateFeature p ρ)^2
  have h := integral_map (μ := μ) hInvariant.measurable.aemeasurable (f := f) (by
    rw [hInvariant.map_eq]
    exact (hMeas.pow_const 2).aestronglyMeasurable)
  rw [hInvariant.map_eq] at h
  simpa only [f, hFeature] using h.symm

/-- All Pauli words with a common support have the same feature second
moment under invariance by the local Clifford axis cycles. -/
theorem pauli_moment_same_support {n : ℕ} [MeasurableSpace (MState (Reg n))]
    (μ : Measure (MState (Reg n)))
    (hInvariant : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) μ μ)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) μ)
    (p q : Fin n → Fin 4) (hSupport : ∀ i, p i = 0 ↔ q i = 0) :
    (∫ ρ, (pauliStateFeature p ρ)^2 ∂μ) = ∫ ρ, (pauliStateFeature q ρ)^2 ∂μ := by
  let M := fun z : Fin n → Fin 4 => ∫ ρ, (pauliStateFeature z ρ)^2 ∂μ
  have hCycle (i : Fin n) (r : Fin n → Fin 4) :
      M (Function.update r i (pauliAxisCycle (r i))) = M r :=
    pauli_moment_axis_cycle_eq μ i (hInvariant i) r (hMeas r)
  have hOrbit : ∀ a c : Fin 4, (a = 0 ↔ c = 0) →
      c = a ∨ c = pauliAxisCycle a ∨ c = pauliAxisCycle (pauliAxisCycle a) := by decide
  have hUpdate (i : Fin n) (r : Fin n → Fin 4) (z : Fin 4) (hz : r i = 0 ↔ z = 0) :
      M (Function.update r i z) = M r := by
    rcases hOrbit (r i) z hz with hz | hz | hz
    · rw [hz, Function.update_eq_self]
    · rw [hz, hCycle]
    · have h := hCycle i (Function.update r i (pauliAxisCycle (r i)))
      rw [Function.update_self, Function.update_idem, hCycle] at h
      simpa only [hz] using h
  let replace (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then q i else p i
  have hReplace (s : Finset (Fin n)) : M (replace s) = M p := by
    induction s using Finset.induction_on with
    | empty => simp [replace]
    | insert i s hi ih =>
        have hEq : replace (insert i s) = Function.update (replace s) i (q i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [replace]
          · simp [replace, hj]
        rw [hEq, hUpdate, ih]
        simpa [replace, hi] using hSupport i
  have hAll : replace Finset.univ = q := by funext i; simp [replace]
  change M p = M q
  rw [← hAll, hReplace]

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
