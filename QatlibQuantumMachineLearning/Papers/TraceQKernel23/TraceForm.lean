module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
public import QuantumInfo.States.Mixed.MState
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite trace-induced quantum kernels

The finite Gram matrix of Eq. (26) in arXiv:2311.13552v1 is positive semidefinite.
The global fidelity and fixed-subsystem linear projected kernels are the
uniform and subsystem-supported choices of coefficients in Proposition 1.
-/

@[expose] public section
namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

open Matrix
open scoped BigOperators Kronecker
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_expansion pauliCoefficient)

noncomputable section

/-- The real trace pairing of two Hermitian operators. -/
def traceFeature {d : Type*} [Fintype d] (A B : HermitianMat d ℂ) : ℝ :=
  (Matrix.trace (A.mat * B.mat)).re

/-- The finite kernel built from trace features with effective weights, including any
dimension factor from the choice of observable normalization. -/
def weightedTraceKernel {d κ : Type*} [Fintype d] [Fintype κ]
    (O : κ → HermitianMat d ℂ) (w : κ → ℝ) (A B : HermitianMat d ℂ) : ℝ :=
  ∑ a, w a * traceFeature (O a) A * traceFeature (O a) B

/-- The finite Gram matrix from Eq. (26), using orthonormal observables and multiplying the
paper's weights by the dimension of the quantum register. -/
def traceGram {d κ l : Type*} [Fintype d] [Fintype κ]
    (O : κ → HermitianMat d ℂ) (w : κ → ℝ) (ρ : l → HermitianMat d ℂ) : Matrix l l ℝ :=
  Matrix.of fun i j => weightedTraceKernel O (fun a => (Fintype.card d : ℝ) * w a) (ρ i) (ρ j)

/-- The Gram matrix of nonnegative weighted real trace features is positive semidefinite,
even when some coordinates are absent. -/
theorem weightedTraceGram_posSemidef {d κ l : Type*} [Fintype d] [Fintype κ] [Finite l]
    (O : κ → HermitianMat d ℂ) (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a)
    (ρ : l → HermitianMat d ℂ) :
    (Matrix.of fun i j => weightedTraceKernel O w (ρ i) (ρ j)).PosSemidef := by
  let F : Matrix κ l ℝ := Matrix.of fun a i => Real.sqrt (w a) * traceFeature (O a) (ρ i)
  have h : (Matrix.of fun i j => weightedTraceKernel O w (ρ i) (ρ j)) = Fᴴ * F := by
    ext i j
    change (∑ a, w a * traceFeature (O a) (ρ i) * traceFeature (O a) (ρ j)) =
      ∑ a, (Real.sqrt (w a) * traceFeature (O a) (ρ i)) *
        (Real.sqrt (w a) * traceFeature (O a) (ρ j))
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (Real.sqrt (w a) * Real.sqrt (w a)) * traceFeature (O a) (ρ i) *
          traceFeature (O a) (ρ j) := by rw [Real.mul_self_sqrt (hw a)]
      _ = _ := by ring
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self F

/-- Eq. (26) gives a positive semidefinite Gram matrix on any finite sample of quantum
states using nonnegative weights. Its probabilistic normalization is unnecessary here. -/
theorem traceGram_posSemidef {d κ l : Type*} [Fintype d] [Fintype κ] [Finite l]
    (O : κ → HermitianMat d ℂ) (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a)
    (ρ : l → HermitianMat d ℂ) : (traceGram O w ρ).PosSemidef :=
  weightedTraceGram_posSemidef O _ (fun a => mul_nonneg (Nat.cast_nonneg _) (hw a)) ρ

/-- With unit effective weights, an arbitrary real orthonormal Hermitian basis gives
the Hilbert–Schmidt overlap in Proposition 1, Eq. (C1). -/
theorem weightedTraceKernel_orthonormal {d κ : Type*} [Fintype d] [Fintype κ]
    (O : OrthonormalBasis κ ℝ (HermitianMat d ℂ)) (A B : HermitianMat d ℂ) :
    weightedTraceKernel O (fun _ => 1) A B = traceFeature A B := by
  change (∑ a, 1 * inner ℝ (O a) A * inner ℝ (O a) B) = inner ℝ A B
  calc
    _ = ∑ a, inner ℝ A (O a) * inner ℝ (O a) B :=
      Finset.sum_congr rfl fun a _ => by rw [one_mul, real_inner_comm (O a) A]
    _ = _ := O.sum_inner_mul_inner A B

/-- The paper's uniform weights `1 / dim` recover the global fidelity kernel entry
`Tr(ρ(x) ρ(y))` from Eq. (26). -/
theorem traceGram_uniform_eq_fidelity {d κ l : Type*}
    [Fintype d] [Nonempty d] [Fintype κ] [DecidableEq d]
    (O : OrthonormalBasis κ ℝ (HermitianMat d ℂ)) (ρ : l → MState d) (i j : l) :
    traceGram O (fun _ => (Fintype.card d : ℝ)⁻¹) (fun x => (ρ x).M) i j =
      ((ρ i).M.mat * (ρ j).M.mat).trace.re := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card d ≠ 0)
  simpa only [traceGram, Matrix.of_apply, mul_inv_cancel₀ hd, traceFeature] using
    weightedTraceKernel_orthonormal O (ρ i).M (ρ j).M

/-- The Hermitian operator represented by an unnormalized Pauli word. -/
def pauliObs {n : ℕ} (a : Fin n → Fin 4) : HermitianMat (Reg n) ℂ :=
  ⟨pauliWord a, Matrix.isHermitian_iff_isSelfAdjoint.mp (word_adjoint a)⟩

private theorem pauliObs_zero (n : ℕ) : pauliObs (0 : Fin n → Fin 4) = 1 := by
  classical
  apply HermitianMat.ext
  ext x y
  change pauliWord (0 : Fin n → Fin 4) x y = (1 : Matrix (Reg n) (Reg n) ℂ) x y
  simp only [pauliWord, Pi.zero_apply, pauliBool, Fin.val_zero, ite_true,
    Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private theorem pauliTrace_eq {n : ℕ} (a : Fin n → Fin 4) (A : HermitianMat (Reg n) ℂ) :
    (pauliWord a * A.mat).trace = (traceFeature (pauliObs a) A : ℂ) := by
  exact (HermitianMat.inner_eq_trace_rc (pauliObs a) A).symm

/-- The bilinear Pauli expansion of the Hilbert–Schmidt overlap, with the
`2⁻ⁿ` coefficient required when the Pauli words themselves are unnormalized. -/
theorem traceFeature_eq_pauli {n : ℕ} (A B : HermitianMat (Reg n) ℂ) :
    traceFeature A B = weightedTraceKernel pauliObs (fun _ => (1 / 2 : ℝ) ^ n) A B := by
  have hexpand : (A.mat * B.mat).trace =
      ∑ a : Fin n → Fin 4,
        ((1 / 2 : ℂ) ^ n * (pauliWord a * A.mat).trace) * (pauliWord a * B.mat).trace := by
    conv_lhs => rw [word_expansion A.mat]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      pauliCoefficient]
  unfold traceFeature
  unfold weightedTraceKernel
  change (A.mat * B.mat).trace.re = _
  rw [hexpand, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [pauliTrace_eq a A, pauliTrace_eq a B]
  have h : (↑((1 / 2 : ℝ) ^ n * traceFeature (pauliObs a) A *
      traceFeature (pauliObs a) B) : ℂ) =
      (1 / 2 : ℂ) ^ n * (traceFeature (pauliObs a) A : ℂ) *
        (traceFeature (pauliObs a) B : ℂ) := by push_cast; rfl
  rw [← h, Complex.ofReal_re]

/-- Lifting an observable by tensoring with identity preserves its expectation
under reduction to the retained subsystem. -/
theorem traceFeature_kronecker_one {d e : Type*}
    [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
    (O : HermitianMat d ℂ) (A : HermitianMat (d × e) ℂ) :
    traceFeature (O.kronecker (1 : HermitianMat e ℂ)) A = traceFeature O A.traceRight := by
  simp only [traceFeature, HermitianMat.kronecker_mat, HermitianMat.mat_one,
    HermitianMat.traceRight_mat]
  rw [Matrix.trace_mul_comm _ A.mat, Matrix.trace_mul_kron_one_right,
    Matrix.trace_mul_comm A.mat.traceRight]

/-- The linear projected kernel of Eq. (21) compares reduced density matrices of
the retained subsystem. -/
def projectedTraceKernel {d e : Type*}
    [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
    (ρ σ : MState (d × e)) : ℝ :=
  traceFeature ρ.traceRight.M σ.traceRight.M

/-- The fixed-subsystem LPQK is the GTQK with effective weight `2⁻ⁿ` on Pauli labels
whose complementary word is the identity, and zero on the other labels (Eq. (C4)). -/
theorem projectedTraceKernel_eq_pauli {n m : ℕ} (ρ σ : MState (Reg n × Reg m)) :
    projectedTraceKernel ρ σ =
      weightedTraceKernel
        (fun a : (Fin n → Fin 4) × (Fin m → Fin 4) =>
          (pauliObs a.1).kronecker (pauliObs a.2))
        (fun a => if a.2 = 0 then (1 / 2 : ℝ) ^ n else 0) ρ.M σ.M := by
  classical
  unfold projectedTraceKernel
  rw [traceFeature_eq_pauli]
  simp only [weightedTraceKernel, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, pauliObs_zero, traceFeature_kronecker_one,
    MState.traceRight_M]

/-- A normalized equal-weight combination of size-`n`) partial-trace kernels is the
corresponding sum over all lifted Pauli features, before grouping duplicate coordinates
in Eq. (C7). Each bipartite state can be a different view of the same full state. -/
theorem projectedTraceKernel_sum_eq_pauli {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    {n : ℕ} (ρ σ : s → MState (Reg n × e)) :
    (Real.sqrt (Fintype.card s : ℝ))⁻¹ * ∑ i, projectedTraceKernel (ρ i) (σ i) =
      (Real.sqrt (Fintype.card s : ℝ))⁻¹ *
        ∑ i, weightedTraceKernel
          (fun a => (pauliObs a).kronecker (1 : HermitianMat e ℂ))
          (fun _ => (1 / 2 : ℝ) ^ n) (ρ i).M (σ i).M := by
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [projectedTraceKernel, traceFeature_eq_pauli]
  simp only [weightedTraceKernel, traceFeature_kronecker_one, MState.traceRight_M]

/-- The squared Frobenius distance is the scaled sum of the squared differences of
the real Pauli trace coordinates. -/
theorem frobeniusDistance_eq_pauli {n : ℕ} (A B : HermitianMat (Reg n) ℂ) :
    ‖A - B‖ ^ 2 =
      ∑ a : Fin n → Fin 4, (1 / 2 : ℝ) ^ n *
        (traceFeature (pauliObs a) A - traceFeature (pauliObs a) B) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
  change traceFeature (A - B) (A - B) = _
  rw [traceFeature_eq_pauli]
  simp only [weightedTraceKernel, traceFeature, HermitianMat.mat_sub, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, pow_two, mul_assoc]

/-- The finite projected Gaussian kernel applied to an array of reduced states.
This uses the Frobenius norm on Hermitian matrices, as in arXiv:2309.14419v2, Eq. (D24). -/
def projectedGaussianKernel {s d e : Type*} [Fintype s] [Fintype d] [Fintype e]
    [DecidableEq d] [DecidableEq e] (γ : ℝ) (ρ σ : s → MState (d × e)) : ℝ :=
  Real.exp (-γ * ∑ i, ‖(ρ i).traceRight.M - (σ i).traceRight.M‖ ^ 2)

/-- The projected Gaussian kernel of arXiv:2309.14419v2 uses the same lifted trace
coordinates as the linear projected kernel. The Gaussian is applied to the squared
distance between coordinate arrays, as in Eqs. (D24)–(D26). -/
theorem projectedGaussianKernel_eq_pauli {s e : Type*}
    [Fintype s] [Fintype e] [DecidableEq e] {n : ℕ}
    (γ : ℝ) (ρ σ : s → MState (Reg n × e)) :
    projectedGaussianKernel γ ρ σ =
      Real.exp (-γ * ∑ i, ∑ a : Fin n → Fin 4, (1 / 2 : ℝ) ^ n *
        (traceFeature ((pauliObs a).kronecker (1 : HermitianMat e ℂ)) (ρ i).M -
         traceFeature ((pauliObs a).kronecker (1 : HermitianMat e ℂ)) (σ i).M) ^ 2) := by
  simp only [projectedGaussianKernel, frobeniusDistance_eq_pauli, traceFeature_kronecker_one,
    MState.traceRight_M]

end
end QatlibQuantumMachineLearning.Papers.TraceQKernel23
