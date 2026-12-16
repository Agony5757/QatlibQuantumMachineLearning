/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Pauli snapshot moments and trace-norm errors

[ManyBodyLearn21], Appendix A (fixed arXiv v4, p. 13), uses the actual
single-qubit inverse-channel snapshot and its matrix second moment in
(A10)–(A11). For the maximally mixed input the exact uncentered and
centered second moments have operator norms 5/2 and 9/4. The operator norm
is induced by the Euclidean vector norm.

For (A12), the trace-norm failure event transfers to a dimension-scaled
operator-norm failure event. This transfer concerns the finite sample
events. The concentration estimate for the full tensor snapshot is a
separate probabilistic step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

/-- The matrix average over a fresh uniform Pauli axis and its conditional Born outcome. -/
def qubitBornAverage (ρ : Operator 2) (A : Fin 3 → Bool → Operator 2) : Operator 2 :=
  (1/3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
    ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • A a b

/-- Each single-qubit inverse-channel snapshot satisfies (X^2=X+2I). -/
theorem qubit_snapshot_sq (a : Fin 3) (b : Bool) :
    PauliShadow b a ^ 2 = PauliShadow b a + (2 : ℕ) • (1 : Operator 2) := by
  have h : PauliShadow b a = (3 : ℂ) • PauliProjector a b - 1 := by
    unfold PauliShadow
    module
  rw [pow_two, h]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    pauliProjector_mul_self]
  module

/-- A functional which is constant on every physical record has that constant as its average. -/
theorem qubit_born_avg_const (ρ : Operator 2) (hρ : IsDensityOperator ρ) (A : Operator 2) :
    qubitBornAverage ρ (fun _ _ => A) = A := by
  have h (a : Fin 3) :
      ∑ b : Bool, ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.sum_mul, pauliProjector_sum, one_mul, hρ.2]
    norm_num
  simp only [qubitBornAverage, ← Finset.sum_smul, h, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  module

/-- Averaging the square of the actual inverse-channel snapshot gives (
ho+2I). -/
theorem qubit_snapshot_avg_sq (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    qubitBornAverage ρ (fun a b => PauliShadow b a ^ 2) =
      ρ + (2 : ℕ) • (1 : Operator 2) := by
  simp only [qubit_snapshot_sq, qubitBornAverage, smul_add, Finset.sum_add_distrib]
  rw [pauliShadow_unbiased ρ hρ]
  exact congrArg (ρ + ·) (qubit_born_avg_const ρ hρ _)

/-- The maximally mixed single-qubit input. -/
def mixedQubit : Operator 2 := (1/2 : ℂ) • (1 : Operator 2)

/-- The maximally mixed single-qubit input is a density operator. -/
theorem mixed_qubit_density : IsDensityOperator mixedQubit := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num [Complex.nonneg_iff]), ?_⟩
  norm_num [mixedQubit, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

/-- At the maximally mixed input, every record has the same centered square. -/
theorem mixed_qubit_centered_sq (a : Fin 3) (b : Bool) :
    (PauliShadow b a - mixedQubit)^2 = (9/4 : ℂ) • (1 : Operator 2) := by
  simp only [pow_two, mixedQubit, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  rw [← pow_two, qubit_snapshot_sq]
  module

/-- The two candidate second moment parameters in the one-qubit example differ from three. -/
theorem mixed_qubit_born_second_moments :
    ‖qubitBornAverage mixedQubit (fun a b => PauliShadow b a ^ 2)‖ = 5/2 ∧
    ‖qubitBornAverage mixedQubit (fun a b => (PauliShadow b a - mixedQubit)^2)‖ = 9/4 := by
  have h : mixedQubit + (2 : ℕ) • (1 : Operator 2) = (5/2 : ℂ) • (1 : Operator 2) := by
    unfold mixedQubit
    module
  rw [qubit_snapshot_avg_sq _ mixed_qubit_density, h]
  simp only [mixed_qubit_centered_sq, qubit_born_avg_const _ mixed_qubit_density]
  constructor
  · have q : (5/2 : ℂ) = ((5/2 : ℝ) : ℂ) := by norm_num
    rw [q, Complex.coe_smul, norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]
  · have q : (9/4 : ℂ) = ((9/4 : ℝ) : ℂ) := by norm_num
    rw [q, Complex.coe_smul, norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]

/-- The trace norm is at most the dimension times the Euclidean operator norm. -/
theorem traceNorm_le_dim_opNorm {d : ℕ} (A : Operator d) :
    A.traceNorm ≤ (d : ℝ) * ‖A‖ := by
  have h : (1 : Operator d).traceNorm = (d : ℝ) := by
    have h₁ := congrArg Complex.re ((Matrix.PosSemidef.one : (1 : Operator d).PosSemidef).traceNorm_eq_trace)
    simpa [Matrix.trace_one] using h₁
  simpa only [Matrix.mul_one, h, mul_comm] using
    Matrix.traceNorm_mul_le_opNorm_traceNorm A (1 : Operator d)

/-- The trace-norm failure event at tolerance `ε` is contained in the
operator-norm failure event at tolerance `ε/d`, the direction needed in
[ManyBodyLearn21], Eq. (A12). -/
theorem trace_failure_operator_threshold {d : ℕ} (hd : 0 < d) (A : Operator d) (ε : ℝ)
    (h : ε ≤ A.traceNorm) : ε / (d : ℝ) ≤ ‖A‖ :=
  (div_le_iff₀ (by exact_mod_cast hd)).2
    (by simpa only [mul_comm] using h.trans (traceNorm_le_dim_opNorm A))

/-- Under any nonnegative record weights, the sum of trace-norm failures is
bounded by the sum of operator-norm failures at the dimension-scaled threshold. -/
theorem trace_failure_mass_le_operator {Ω : Type*} [Fintype Ω] {d : ℕ} (hd : 0 < d)
    (A : Ω → Operator d) (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (ε : ℝ) :
    (∑ o ∈ Finset.univ.filter (fun o => ε ≤ (A o).traceNorm), p o) ≤
      ∑ o ∈ Finset.univ.filter (fun o => ε / (d : ℝ) ≤ ‖A o‖), p o := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ o,
      trace_failure_operator_threshold hd (A o) ε (Finset.mem_filter.mp ho).2⟩
  · intro o _ _
    exact hp o

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
