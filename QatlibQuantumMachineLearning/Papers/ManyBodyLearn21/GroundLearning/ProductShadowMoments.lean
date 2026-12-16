/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.ShadowMomentBounds
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tensor Pauli second moments and snapshot bounds

[ManyBodyLearn21], Appendix A, Eqs. (A10)–(A11), uses a uniform bound on the
uncentered matrix second moment of a local Pauli snapshot. For a physical
product input its exact second moment factors into local matrices
`ρᵢ + 2I`. Euclidean operator norms multiply across tensor factors and
give the stated second-moment upper bound in this class of input densities.
The pointwise bound on the centered snapshot holds for every physical
input density.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped Matrix.Norms.L2Operator ComplexOrder Classical Kronecker

/-- The operator formed by the product of local density operators is a density operator. -/
theorem tensor_product_density (n : ℕ) (ρ : Fin n → Operator 2)
    (hρ : ∀ i, IsDensityOperator (ρ i)) : IsDensityOperator (tensorPauliProduct n ρ) := by
  have hp := pauliProductDensity_isDensity ρ hρ
  refine ⟨?_, ?_⟩
  · change ((pauliProductDensity ρ).submatrix (bitVecEquiv n).symm (bitVecEquiv n).symm).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv _).2 hp.1
  · rw [tensorPauliProduct_trace]
    simp [fun i => (hρ i).2]

/-- A Hermitian Pauli effect paired with a Hermitian density has real trace. -/
private theorem trace_pauli_pair_real (a : Fin 3) (b : Bool) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) :
    ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) = Matrix.trace (PauliProjector a b * ρ) := by
  have hstar : star (Matrix.trace (PauliProjector a b * ρ)) =
      Matrix.trace (PauliProjector a b * ρ) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliProjector_conjTranspose,
      hρ.1.isHermitian.eq, Matrix.trace_mul_comm]
  have hIm := congrArg Complex.im hstar
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im]
    have h : -(Matrix.trace (PauliProjector a b * ρ)).im =
        (Matrix.trace (PauliProjector a b * ρ)).im := hIm
    linarith

/-- The local trace weights paired with squared snapshots give the single-qubit second moment. -/
private theorem sum_local_snapshot_sq (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    (∑ o : Fin 3 × Bool, Matrix.trace (((1/3 : ℂ) • PauliProjector o.1 o.2) * ρ) •
      PauliShadow o.2 o.1 ^ 2) = ρ + (2 : ℕ) • (1 : Operator 2) := by
  rw [← qubit_snapshot_avg_sq ρ hρ]
  rw [Fintype.sum_prod_type]
  simp only [qubitBornAverage, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul,
    trace_pauli_pair_real a b ρ hρ]

/-- At a product input, the exact uncentered tensor Born second moment
is the tensor product of the local second moments. -/
theorem product_input_snapshot_second_moment (n : ℕ) (ρ : Fin n → Operator 2)
    (hρ : ∀ i, IsDensityOperator (ρ i)) :
    (∑ o : Fin n → Fin 3 × Bool, ((tensorPauliLaw n (tensorPauliProduct n ρ)
      (tensor_product_density n ρ hρ)).prob o : ℂ) • tensorPauliSnapshot n o ^ 2) =
      tensorPauliProduct n (fun i => ρ i + (2 : ℕ) • (1 : Operator 2)) := by
  have h (o : Fin n → Fin 3 × Bool) :
      ((tensorPauliLaw n (tensorPauliProduct n ρ) (tensor_product_density n ρ hρ)).prob o : ℂ)
        • tensorPauliSnapshot n o ^ 2 =
      tensorPauliProduct n (fun i =>
        Matrix.trace (((1/3 : ℂ) • PauliProjector (o i).1 (o i).2) * ρ i) •
          PauliShadow (o i).2 (o i).1 ^ 2) := by
    rw [tensorPauliLaw_complex_mass, tensorPauliKraus_effect, tensorPauliProduct_mul,
      tensorPauliProduct_trace, tensorPauliSnapshot, pow_two, tensorPauliProduct_mul,
      tensorPauliProduct_smul]
    simp only [pow_two]
  let localMoment (i : Fin n) (o : Fin 3 × Bool) : Operator 2 :=
    Matrix.trace (((1/3 : ℂ) • PauliProjector o.1 o.2) * ρ i) • PauliShadow o.2 o.1 ^ 2
  rw [Finset.sum_congr rfl (fun o _ => h o)]
  change (∑ o : Fin n → Fin 3 × Bool, tensorPauliProduct n (fun i => localMoment i (o i))) = _
  rw [tensorPauliProduct_sum n localMoment]
  congr 1
  funext i
  exact sum_local_snapshot_sq (ρ i) (hρ i)

/-- The Euclidean operator norm is multiplicative on the actual tensor product. -/
private theorem pauli_product_norm (n : ℕ) (M : Fin n → Operator 2) :
    ‖pauliProductDensity M‖ = ∏ i, ‖M i‖ := by
  induction n with
  | zero =>
    have hn : ‖pauliProductDensity M‖ = ‖tensorPauliProduct 0 M‖ := by
      rw [tensorPauliProduct, l2_norm_relabelGate]
    rw [hn, show M = fun _ => (1 : Operator 2) from Subsingleton.elim _ _,
      tensorPauliProduct_one, norm_one]
    simp
  | succ n ih =>
    rw [pauliProductDensity_succ]
    change ‖relabelGate (regProdEquiv n).symm
      (pauliProductDensity (fun i => M (Fin.castAdd 1 i)) ⊗ₖ M (Fin.natAdd n 0))‖ = _
    rw [l2_norm_relabelGate, l2_norm_kronecker, ih, Fin.prod_univ_add, Fin.prod_univ_one]

/-- A normalized positive operator has Euclidean operator norm at most one. -/
theorem density_operator_norm_le_one {d : ℕ} (hd : 0 < d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) : ‖ρ‖ ≤ 1 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let herm := hρ.1.isHermitian
  have mass : ∑ i, herm.eigenvalues i = 1 := by
    have h := congrArg Complex.re herm.sum_eigenvalues_eq_trace
    simpa [Complex.re_sum, hρ.2] using h
  have bound (i : Fin d) : herm.eigenvalues i ≤ 1 := by
    rw [← mass]
    exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  let D : Operator d := Matrix.diagonal (Complex.ofReal ∘ herm.eigenvalues)
  let U : Operator d := herm.eigenvectorUnitary.val
  have hU : ‖U‖ = 1 := l2_norm_unitary_eq_one herm.eigenvectorUnitary.prop
  have hD : ‖D‖ ≤ 1 := by
    dsimp only [D]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    simpa [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (hρ.1.eigenvalues_nonneg i)]
      using bound i
  have rep : ρ = U * D * Uᴴ := by
    simpa [D, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using herm.spectral_theorem
  rw [rep]
  calc
    ‖U * D * Uᴴ‖ ≤ ‖U * D‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose, hU, one_mul, mul_one] using hD

/-- The uncentered second moment has operator norm at most `3^n` for every product input
and the actual uniformly randomized local Pauli measurement law. -/
theorem product_input_snapshot_moment_le (n : ℕ) (ρ : Fin n → Operator 2)
    (hρ : ∀ i, IsDensityOperator (ρ i)) :
    ‖∑ o : Fin n → Fin 3 × Bool, ((tensorPauliLaw n (tensorPauliProduct n ρ)
      (tensor_product_density n ρ hρ)).prob o : ℂ) • tensorPauliSnapshot n o ^ 2‖ ≤ (3 : ℝ)^n := by
  rw [product_input_snapshot_second_moment n ρ hρ, tensorPauliProduct, l2_norm_relabelGate, pauli_product_norm]
  have h (i : Fin n) : ‖ρ i + (2 : ℕ) • (1 : Operator 2)‖ ≤ (3 : ℝ) := by
    calc
      ‖ρ i + (2 : ℕ) • (1 : Operator 2)‖ ≤ ‖ρ i‖ + ‖(2 : ℕ) • (1 : Operator 2)‖ := norm_add_le _ _
      _ ≤ 1 + 2 := add_le_add (density_operator_norm_le_one (by norm_num) (ρ i) (hρ i)) (by
        have h2 : ‖(2 : ℕ) • (1 : Operator 2)‖ ≤ ((2 : ℕ) : ℝ) * ‖(1 : Operator 2)‖ :=
          norm_nsmul_le
        simpa only [norm_one, mul_one, Nat.cast_ofNat] using h2)
      _ = 3 := by norm_num
  calc
    (∏ i : Fin n, ‖ρ i + (2 : ℕ) • (1 : Operator 2)‖) ≤ ∏ _ : Fin n, (3 : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h i)
    _ = (3 : ℝ)^n := by simp

/-- Every actual qubit Pauli snapshot has Euclidean operator norm at most two. -/
theorem qubit_snapshot_norm_le_two (a : Fin 3) (b : Bool) : ‖PauliShadow b a‖ ≤ 2 := by
  let P := PauliProjector a b
  let X := PauliShadow b a
  have Pself : Pᴴ = P := pauliProjector_conjTranspose a b
  have Pidem : P * P = P := pauliProjector_mul_self a b
  have Ppositive : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [Pself, Pidem] at h
  have Ptrace : P.trace = 1 := by
    change (PauliProjector a b).trace = 1
    rw [PauliProjector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, trace_pauliMatrix]
    norm_num [Matrix.trace_one]
  have Pnorm : ‖P‖ ≤ 1 := density_operator_norm_le_one (by norm_num) P ⟨Ppositive, Ptrace⟩
  have Xformula : X = (3 : ℂ) • P - 1 := by
    change PauliShadow b a = (3 : ℂ) • PauliProjector a b - 1
    rw [PauliShadow]
    module
  have Xself : Xᴴ = X := by
    rw [Xformula, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Pself,
      Matrix.conjTranspose_one]
    norm_num
  have Xsq : X * X = (3 : ℂ) • P + 1 := by
    rw [← pow_two, show X^2 = X + (2 : ℕ) • (1 : Operator 2)
      from qubit_snapshot_sq a b, Xformula]
    module
  have hsq : ‖X‖^2 ≤ (2 : ℝ)^2 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, Xself, Xsq]
    calc
      _ ≤ ‖(3 : ℂ) • P‖ + ‖(1 : Operator 2)‖ := norm_add_le _ _
      _ ≤ (2 : ℝ)^2 := by
        rw [norm_smul, norm_one]
        norm_num
        linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Every tensor Pauli snapshot has operator norm at most two to the
number of qubits, uniformly over the physical measurement records. -/
theorem tensor_snapshot_norm_le (n : ℕ) (o : Fin n → Fin 3 × Bool) :
    ‖tensorPauliSnapshot n o‖ ≤ (2 : ℝ)^n := by
  rw [tensorPauliSnapshot, tensorPauliProduct, l2_norm_relabelGate, pauli_product_norm]
  calc
    (∏ i : Fin n, ‖PauliShadow (o i).2 (o i).1‖) ≤ ∏ _ : Fin n, (2 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => qubit_snapshot_norm_le_two _ _)
    _ = 2^n := by simp

/-- The centered physical tensor snapshot has the pointwise radius
required in Eq. (A10), for every input density including entangled states. -/
theorem tensor_snapshot_centered_radius (n : ℕ) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (o : Fin n → Fin 3 × Bool) :
    ‖tensorPauliSnapshot n o - ρ‖ ≤ (2 : ℝ)^n + 1 :=
  (norm_sub_le _ _).trans <|
    add_le_add (tensor_snapshot_norm_le n o) (density_operator_norm_le_one (Nat.two_pow_pos n) ρ hρ)

/-- The tensor Pauli snapshot centered at its actual Born-law expectation
satisfies the same pointwise radius, including for entangled inputs. -/
theorem tensor_born_snapshot_centered_radius (n : ℕ) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (o : Fin n → Fin 3 × Bool) :
    ‖tensorPauliSnapshot n o -
      (∑ w : Fin n → Fin 3 × Bool, ((tensorPauliLaw n ρ hρ).prob w : ℂ) •
        tensorPauliSnapshot n w)‖ ≤ (2 : ℝ)^n + 1 := by
  rw [tensor_pauli_snapshot_reconstructs_entangled_input]
  exact tensor_snapshot_centered_radius n ρ hρ o

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
