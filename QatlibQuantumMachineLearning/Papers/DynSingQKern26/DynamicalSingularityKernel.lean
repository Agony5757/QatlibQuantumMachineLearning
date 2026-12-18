module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.TraceForm
public import QuantumInfo.States.Mixed.MState
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quantum kernels for classifying dynamical singularities (`DynSingQKern26`)

Formalizes exact kernel and rate-function statements from D. Tancara, J. Fredes,
and A. Norambuena (`arXiv:2310.04300v3`):

* Section 4, Eqs. (3)–(5): linear overlap Gram positivity on multiqubit registers,
  the pure-state squared-overlap identity, and purity diagonals;
* Section 4, Eq. (4): the RBF diagonal formula, unit diagonal on pure states,
  and the two-dimensional maximally mixed counterexample `e001` to universal normalization;
* Section 2, Eq. (2): the degenerate-ground-state rate as the negative scaled log of
  the larger population, including the equal-population crossing identity.

A complete PSD closure proof for the RBF transform, derivative nonanalyticity, and
finite-window classification accuracy remain open. Empirical noise and scaling results
are outside the theorem scope.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate RealInnerProductSpace InnerProductSpace
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
open Qatlib.Foundations.PureStateMath (Reg)
open MState

namespace QatlibQuantumMachineLearning.Papers.DynSingQKern26

noncomputable section

/-- The linear overlap kernel `I(A,B) = Re Tr(A B)`. -/
def dynamicalLinearKernel {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) : ℝ := traceFeature A B

/-- Every finite linear-overlap Gram matrix on the multiqubit register is PSD. -/
theorem dynamicalLinearKernel_gram_posSemidef {n m : ℕ}
    (ρ : Fin m → MState (Reg n)) :
    Matrix.PosSemidef (fun i j => dynamicalLinearKernel (ρ i).M (ρ j).M) := by
  change Matrix.PosSemidef (Matrix.of fun i j => dynamicalLinearKernel (ρ i).M (ρ j).M)
  have h := weightedTraceGram_posSemidef pauliObs (fun _ => (1 / 2 : ℝ) ^ n)
    (fun _ => by positivity) (fun i => (ρ i).M)
  simpa only [dynamicalLinearKernel, traceFeature_eq_pauli] using h

/-- For pure states, the linear overlap is exactly the squared Hilbert-space overlap. -/
theorem dynamicalLinearKernel_pure {n : ℕ} (ψ φ : Ket (Reg n)) :
    dynamicalLinearKernel (MState.pure ψ).M (MState.pure φ).M =
      ‖Braket.dot ψ φ‖ ^ 2 := by
  change inner ℝ (MState.pure ψ).M (MState.pure φ).M = _
  have hval : (⟪MState.pure ψ, MState.pure φ⟫_Prob : ℝ) =
      inner ℝ (MState.pure ψ).M (MState.pure φ).M := MState.val_inner _ _
  exact hval.symm.trans (MState.pure_inner ψ φ)

/-- On a diagonal input, the linear overlap is the state's purity. -/
theorem dynamicalLinearKernel_diagonal {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : dynamicalLinearKernel ρ.M ρ.M = ρ.purity := by
  rfl

/-- Pure-state linear kernels have unit diagonal. -/
theorem dynamicalLinearKernel_pure_diagonal {n : ℕ} (ψ : Ket (Reg n)) :
    dynamicalLinearKernel (MState.pure ψ).M (MState.pure ψ).M = 1 := by
  rw [dynamicalLinearKernel_diagonal]
  have h := (MState.pure_iff_purity_one _).mp ⟨ψ, rfl⟩
  norm_num [h]

/-- The purity of the two-dimensional maximally mixed state is `1/2`. -/
theorem uniform_bool_purity : ((MState.uniform : MState Bool).purity : ℝ) = 1 / 2 := by
  change (((MState.uniform : MState Bool).M.mat *
    (MState.uniform : MState Bool).M.mat).trace.re) = 1 / 2
  simp [MState.uniform, MState.coe_ofClassical, Matrix.trace_diagonal]

/-- The maximally mixed qubit also refutes unit diagonal normalization for the linear kernel. -/
theorem dynamicalLinearKernel_mixed_not_unit :
    dynamicalLinearKernel (MState.uniform : MState Bool).M (MState.uniform : MState Bool).M ≠ 1 := by
  rw [dynamicalLinearKernel_diagonal, uniform_bool_purity]
  norm_num

/-- The paper's quantum RBF transform `exp(-γ (1 - sqrt(I)))`. -/
def dynamicalRbfKernel {d : Type*} [Fintype d] [DecidableEq d]
    (γ : ℝ) (A B : HermitianMat d ℂ) : ℝ :=
  Real.exp (-γ * (1 - Real.sqrt (dynamicalLinearKernel A B)))

/-- The RBF diagonal is determined by purity. -/
theorem dynamicalRbfKernel_diagonal {d : Type*} [Fintype d] [DecidableEq d]
    (γ : ℝ) (ρ : MState d) :
    dynamicalRbfKernel γ ρ.M ρ.M =
      Real.exp (-γ * (1 - Real.sqrt ρ.purity)) := by
  rw [dynamicalRbfKernel, dynamicalLinearKernel_diagonal]

/-- Pure-state RBF kernels have unit diagonal. -/
theorem dynamicalRbfKernel_pure_diagonal {n : ℕ} (γ : ℝ) (ψ : Ket (Reg n)) :
    dynamicalRbfKernel γ (MState.pure ψ).M (MState.pure ψ).M = 1 := by
  rw [dynamicalRbfKernel_diagonal, (MState.pure_iff_purity_one _).mp ⟨ψ, rfl⟩]
  simp

/-- The maximally mixed qubit gives an RBF diagonal strictly below one (`e001`). -/
theorem dynamicalRbfKernel_mixed_not_unit :
    dynamicalRbfKernel 1 (MState.uniform : MState Bool).M (MState.uniform : MState Bool).M ≠ 1 := by
  have hsqrt : Real.sqrt (1 / 2 : ℝ) < 1 := by
    conv_rhs => rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply (Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    norm_num
  have hlt : dynamicalRbfKernel 1 (MState.uniform : MState Bool).M
      (MState.uniform : MState Bool).M < 1 := by
    rw [dynamicalRbfKernel_diagonal, uniform_bool_purity]
    apply Real.exp_lt_one_iff.mpr
    nlinarith [hsqrt]
  exact (ne_of_lt hlt)

/-- The degenerate-ground-state rate function in Eq. (2). -/
def degenerateRate (scale : ℝ) (a b : ℝ) : ℝ :=
  min (-scale * Real.log a) (-scale * Real.log b)

/-- The minimum of the two log rates is the negative log of the larger population. -/
theorem degenerateRate_eq_max_log {scale a b : ℝ} (hscale : 0 ≤ scale)
    (ha : 0 < a) (hb : 0 < b) :
    degenerateRate scale a b = -scale * Real.log (max a b) := by
  unfold degenerateRate
  by_cases h : a ≤ b
  · have hlog := Real.log_le_log ha h
    have hmul := mul_le_mul_of_nonneg_left hlog hscale
    rw [min_eq_right (by nlinarith [hmul]), max_eq_right h]
  · have hba : b ≤ a := le_of_not_ge h
    have hlog := Real.log_le_log hb hba
    have hmul := mul_le_mul_of_nonneg_left hlog hscale
    rw [min_eq_left (by nlinarith [hmul]), max_eq_left hba]

/-- At equal ground-state populations, both rates and their minimum coincide. -/
theorem degenerateRate_equal {scale a : ℝ} :
    degenerateRate scale a a = -scale * Real.log a := by
  simp [degenerateRate]

end

end QatlibQuantumMachineLearning.Papers.DynSingQKern26
