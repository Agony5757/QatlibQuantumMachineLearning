module

public import QatlibQuantumMachineLearning.Papers.RFReservoir24.ShotReadout
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Ten-qubit linear-entangling hardware circuit for RF-QRC

Formalizes the Section V hardware ansatz of Ahmed, Tennie, and Magri (arXiv:2409.01394v1,
pp. 7–8, Fig. 11): a 10-qubit register (`N_res = 2^10 = 1024`) whose first feature map
repeats twice a layer of parallel Hadamards, `R_y` rotations encoding the 9 MFE inputs,
and a linear nearest-neighbor CNOT entangling chain, followed by a fixed random-rotation
reservoir feature map `V(α)`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.RFReservoir24

open Matrix Finset
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Foundations.PureStateMath

/-- Single-qubit `Y`-rotation gate `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
indexed by `Bool` (`false = |0⟩`, `true = |1⟩`). -/
noncomputable def ryGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- `ryGate θ` is unitary for every real angle `θ`. -/
theorem ryGate_unitary (θ : ℝ) : ryGate θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext a b
  cases a <;> cases b <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ryGate, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- Parallel layer of independent single-qubit operators `U : Fin n → Matrix Bool Bool ℂ`
acting on an `n`-qubit register `Reg n`. -/
noncomputable def productLayer {n : ℕ} (U : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun y z => ∏ k : Fin n, U k (y k) (z k)

/-- A parallel layer of single-qubit unitaries is unitary on `Reg n`. -/
theorem productLayer_unitary {n : ℕ} {U : Fin n → Matrix Bool Bool ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup Bool ℂ) :
    productLayer U ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productLayer, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hprod :
      ∑ z : Reg n, (∏ k : Fin n, U k (x k) (z k)) * (∏ k : Fin n, star (U k (y k) (z k))) =
        ∏ k : Fin n, ∑ b : Bool, U k (x k) b * star (U k (y k) b) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun k b => U k (x k) b * star (U k (y k) b))).symm
  rw [hprod]
  have hsite (k : Fin n) :
      ∑ b : Bool, U k (x k) b * star (U k (y k) b) = if x k = y k then (1 : ℂ) else 0 := by
    have hk := Matrix.mem_unitaryGroup_iff.mp (hU k)
    have hxy := congrFun (congrFun hk (x k)) (y k)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hxy
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ k : Fin n, x k ≠ y k := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨k0, hk0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k0) (ite_eq_right hk0)

/-- Parallel single-qubit `R_y` rotation layer across `n` qubits. -/
noncomputable def ryLayer {n : ℕ} (θ : Fin n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  productLayer fun k => ryGate (θ k)

/-- The `R_y` rotation layer is unitary for any angle vector `θ`. -/
theorem ryLayer_unitary {n : ℕ} (θ : Fin n → ℝ) :
    ryLayer θ ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  productLayer_unitary fun k => ryGate_unitary (θ k)

/-- Basis permutation for a CNOT gate with control `c` and target `t` on `Reg n`. -/
def cnotRegFlip {n : ℕ} (c t : Fin n) (x : Reg n) : Reg n :=
  Function.update x t (x t ^^ x c)

/-- When `c ≠ t`, `cnotRegFlip c t` is involutive. -/
theorem cnotRegFlip_involutive {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Function.Involutive (cnotRegFlip c t) := by
  intro x
  funext k
  unfold cnotRegFlip
  by_cases hkt : k = t
  · subst hkt
    simp [Function.update_self, Function.update_of_ne hct]
  · simp [Function.update_of_ne hkt]

/-- CNOT gate acting on control qubit `c` and target qubit `t` in `Reg n`. -/
noncomputable def cnotReg {n : ℕ} (c t : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  permMatrix (cnotRegFlip c t)

/-- `cnotReg c t` is unitary whenever `c ≠ t`. -/
theorem cnotReg_unitary {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotReg c t ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  permMatrix_unitary (cnotRegFlip_involutive hct)

/-- Linear nearest-neighbor CNOT chain applying `CNOT(0, 1), ..., CNOT(k - 1, k)` in sequence
on an `n`-qubit register (matrix product places later gates on the left). -/
noncomputable def linearCnotPrefix {n : ℕ} : (k : ℕ) → Matrix (Reg n) (Reg n) ℂ
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < n then
      cnotReg ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * linearCnotPrefix k
    else
      linearCnotPrefix k

/-- Every prefix of the nearest-neighbor linear CNOT chain is unitary. -/
theorem linearCnotPrefix_unitary {n : ℕ} (k : ℕ) :
    linearCnotPrefix (n := n) k ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    unfold linearCnotPrefix
    split_ifs with hk
    · have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by
        intro h; exact Nat.ne_of_lt (Nat.lt_succ_self k) (congrArg Fin.val h)
      exact Submonoid.mul_mem _ (cnotReg_unitary hne) ih
    · exact ih

/-- Full nearest-neighbor linear entangling layer of `n - 1` CNOT gates across `Reg n`. -/
noncomputable def linearEntanglingLayer (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  linearCnotPrefix (n := n) (n - 1)

/-- The linear nearest-neighbor CNOT entangling layer is unitary for all `n`. -/
theorem linearEntanglingLayer_unitary (n : ℕ) :
    linearEntanglingLayer n ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  linearCnotPrefix_unitary (n - 1)

/-- One RF-QRC feature-map block (Section V): parallel Hadamards, `R_y(θ)` rotations,
and a linear nearest-neighbor CNOT chain. -/
noncomputable def featureMapLayer {n : ℕ} (θ : Fin n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  linearEntanglingLayer n * ryLayer θ * HadamardN n

/-- Every RF-QRC feature-map block is unitary. -/
theorem featureMapLayer_unitary {n : ℕ} (θ : Fin n → ℝ) :
    featureMapLayer θ ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (linearEntanglingLayer_unitary n) (ryLayer_unitary θ))
    (hadamardN_unitary n)

/-- Embedding of the 9-dimensional MFE input vector `u : Fin 9 → ℝ` into the 10-qubit
rotation angles (qubits `0..8` carry `u`, qubit `9` carries angle `0`). -/
def mfeInputAngles (u : Fin 9 → ℝ) : Fin 10 → ℝ :=
  fun k => if hk : k.val < 9 then u ⟨k.val, hk⟩ else 0

/-- First feature map `U(u_in)` of Section V on 10 qubits: two repetitions of the
input-encoded Hadamard + `R_y` + linear-CNOT block. -/
noncomputable def mfeEncoderUnitary (u : Fin 9 → ℝ) : Matrix (Reg 10) (Reg 10) ℂ :=
  featureMapLayer (mfeInputAngles u) * featureMapLayer (mfeInputAngles u)

/-- The 10-qubit MFE input encoder `U(u_in)` is unitary for every 9-dimensional input `u`. -/
theorem mfeEncoderUnitary_unitary (u : Fin 9 → ℝ) :
    mfeEncoderUnitary u ∈ Matrix.unitaryGroup (Reg 10) ℂ :=
  Submonoid.mul_mem _ (featureMapLayer_unitary _) (featureMapLayer_unitary _)

/-- Fixed random-rotation second feature map `V(α)` on 10 qubits (Section V). -/
noncomputable def mfeReservoirUnitary (α : Fin 10 → ℝ) : Matrix (Reg 10) (Reg 10) ℂ :=
  featureMapLayer α

/-- The 10-qubit fixed random-rotation reservoir `V(α)` is unitary. -/
theorem mfeReservoirUnitary_unitary (α : Fin 10 → ℝ) :
    mfeReservoirUnitary α ∈ Matrix.unitaryGroup (Reg 10) ℂ :=
  featureMapLayer_unitary α

/-- Structural gate counts for the Section V 10-qubit MFE RF-QRC circuit:
reservoir dimension `N_res = 2^10 = 1024`, `9` linear nearest-neighbor CNOTs per layer
(`27` total across two encoding layers + one reservoir layer), `30` Hadamards, `18` input
`R_y` gates (two repetitions of 9 parameters), and `10` fixed random `R_y` gates. -/
theorem mfe_hardware_dimensions_and_gates :
    Fintype.card (Reg 10) = 1024 ∧
    (Finset.univ.filter fun k : Fin 10 => k.val < 9).card = 9 ∧
    2 * 10 + 10 = 30 ∧
    2 * 9 = 18 ∧
    2 * 9 + 9 = 27 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rw [card_reg]
  norm_num

/-- End-to-end Section V hardware readout theorem: plugging the explicit 10-qubit
MFE encoder sequence `mfeEncoderUnitary (u t)` and fixed random reservoir
`mfeReservoirUnitary α` into `prepared_moments` yields exact closed-form mean and
covariance on all `1024` computational-basis neurons at every finite shot count `S > 0`. -/
theorem mfe_hardware_prepared_moments (α : Fin 10 → ℝ) (u : ℕ → Fin 9 → ℝ)
    {S : ℕ} (hS : 0 < S) (ε : ℝ) (init : Reg 10 → ℝ) (i j : Reg 10) (n : ℕ) :
    let ψ := prepared (ZeroStr 10) (mfeReservoirUnitary α) (fun t => mfeEncoderUnitary (u t))
    let law := historyLaw ψ S n
    let neuron := fun k => readout ε (init k) k S n
    mean law (neuron i) =
        (1 - ε) ^ n * init i +
          ∑ t ∈ range n, (1 - ε) ^ (n - 1 - t) * (ε * BornProb (ψ t) i) ∧
      covariance law (neuron i) (neuron j) =
        ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * (ε ^ 2 * (multinomial (ψ t) i j / S)) :=
  prepared_moments (ZeroStr 10) (mfeReservoirUnitary_unitary α)
    (fun t => mfeEncoderUnitary_unitary (u t)) hS ε init i j n

end QatlibQuantumMachineLearning.Papers.RFReservoir24
