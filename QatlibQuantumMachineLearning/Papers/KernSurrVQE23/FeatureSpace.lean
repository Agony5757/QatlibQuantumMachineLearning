module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.TraceForm
public import QatlibQuantumMachineLearning.Papers.UnitaryLearn09.MainResults.ChoiFidelity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum-kernel surrogate models for variational algorithms (`KernSurrVQE23`)

Formalizes exact feature-space statements from A. W. R. Smith, A. J. Paige, and
M. S. Kim (`arXiv:2211.01134v2`):

* Appendix B, Eq. (B1), and Appendix A, Eqs. (A4)–(A5): the single Pauli-rotation
  conjugation identity and the expansion of the ansatz-prepared density operator into
  the tensor product of `(1, sin, cos)` Fourier coordinates;
* Section III A, Eqs. (7)–(8): the state kernel as a Gram form `v(θ')ᵀ S v(θ)`;
* Section III B, Eq. (11): the exact energy as a linear functional of the same coordinates;
* Section VI: rank upper bounds `min(3^p, d²)` and `d⁴` for the two feature Gram matrices.

The vectorized `U ⊗ U*` form of the unitary-kernel feature operators, the refined
linear-independence recursions of Appendices B and C, and the real-amplitude ansatz
count remain open. Empirical Bayesian-VQE performance is outside the theorem scope.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
open Qatlib.Foundations.PureStateMath (Reg)

namespace QatlibQuantumMachineLearning.Papers.KernSurrVQE23

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Pauli rotation `e^{-iPt/2} = cos(t/2) • 1 - i sin(t/2) • P`. -/
def pauliRot (P : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  ((Real.cos (t / 2) : ℂ)) • 1 - Complex.I • ((Real.sin (t / 2) : ℂ)) • P

/-- Conjugation `A ↦ W A W†`, which preserves Hermitian operators for every `W`. -/
def conjMat (W : Matrix d d ℂ) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨W * A.mat * Wᴴ, by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
    show (W * (A : Matrix d d ℂ) * Wᴴ)ᴴ = W * (A : Matrix d d ℂ) * Wᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, A.H,
      Matrix.mul_assoc]⟩

/-- The commuting branch `A + P A P` of a Pauli rotation. -/
def branchPlus (P : Matrix d d ℂ) (hP : Pᴴ = P) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨A.mat + P * A.mat * P, by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
    show ((A : Matrix d d ℂ) + P * (A : Matrix d d ℂ) * P)ᴴ = (A : Matrix d d ℂ) + P * (A : Matrix d d ℂ) * P
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, A.H, hP,
      Matrix.mul_assoc]⟩

/-- The anticommuting branch `A - P A P` of a Pauli rotation. -/
def branchMinus (P : Matrix d d ℂ) (hP : Pᴴ = P) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨A.mat - P * A.mat * P, by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
    show ((A : Matrix d d ℂ) - P * (A : Matrix d d ℂ) * P)ᴴ = (A : Matrix d d ℂ) - P * (A : Matrix d d ℂ) * P
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, A.H, hP,
      Matrix.mul_assoc]⟩

/-- The cross branch `i (A P - P A)` of a Pauli rotation. -/
def branchCross (P : Matrix d d ℂ) (hP : Pᴴ = P) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨Complex.I • (A.mat * P - P * A.mat), by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
    show (Complex.I • ((A : Matrix d d ℂ) * P - P * (A : Matrix d d ℂ)))ᴴ = Complex.I • ((A : Matrix d d ℂ) * P - P * (A : Matrix d d ℂ))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, A.H, hP]
    rw [show star (Complex.I : ℂ) = -Complex.I from RCLike.conj_I (K := ℂ)]
    module⟩

omit [Fintype d] in
theorem pauliRot_conjTranspose {P : Matrix d d ℂ} (hP : Pᴴ = P) (t : ℝ) :
    (pauliRot P t)ᴴ = ((Real.cos (t / 2) : ℝ) : ℂ) • 1 + Complex.I • ((Real.sin (t / 2) : ℝ) : ℂ) • P := by
  rw [pauliRot, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hP]
  rw [show star ((Real.cos (t / 2) : ℝ) : ℂ) = ((Real.cos (t / 2) : ℝ) : ℂ) from RCLike.conj_ofReal _,
    show star ((Real.sin (t / 2) : ℝ) : ℂ) = ((Real.sin (t / 2) : ℝ) : ℂ) from RCLike.conj_ofReal _,
    show star (Complex.I : ℂ) = -Complex.I from RCLike.conj_I (K := ℂ)]
  module

theorem pauliRot_expand (c s : ℂ) (P M : Matrix d d ℂ) :
    (c • (1 : Matrix d d ℂ) - Complex.I • s • P) * M * (c • (1 : Matrix d d ℂ) + Complex.I • s • P) =
      (c * c) • M + (Complex.I * c * s) • (M * P - P * M) + (s * s) • (P * M * P) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
    mul_one]
  match_scalars
  · ring
  · ring
  · ring
  · calc Complex.I * s * -(Complex.I * s) = -(Complex.I * Complex.I) * (s * s) := by ring
      _ = s * s := by rw [Complex.I_mul_I]; ring

theorem pauliRot_mul_conjTranspose_explicit (c s : ℂ) (P : Matrix d d ℂ) :
    (c • (1 : Matrix d d ℂ) + Complex.I • s • P) * (c • (1 : Matrix d d ℂ) - Complex.I • s • P) =
      (c * c) • (1 : Matrix d d ℂ) + (s * s) • (P * P) := by
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
    mul_one]
  match_scalars
  · ring
  · ring
  · calc -(Complex.I * s * (Complex.I * s)) = -(Complex.I * Complex.I) * (s * s) := by ring
      _ = s * s := by rw [Complex.I_mul_I]; ring

/-- Eq. (B1): conjugation by a Pauli rotation splits a Hermitian operator into the
commuting, cross, and anticommuting branches weighted by `1`, `sin t`, `cos t`. -/
theorem conjMat_pauliRot {P : Matrix d d ℂ} (hP : Pᴴ = P) (t : ℝ) (A : HermitianMat d ℂ) :
    conjMat (pauliRot P t) A = (1 / 2 : ℝ) •
      (branchPlus P hP A + Real.sin t • branchCross P hP A +
        Real.cos t • branchMinus P hP A) := by
  have htwo : (2 : ℝ) * (t / 2) = t := by ring
  have hcos : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    conv_lhs => rw [← htwo, Real.cos_two_mul']
  have hsin : Real.sin t = 2 * Real.cos (t / 2) * Real.sin (t / 2) := by
    conv_lhs => rw [← htwo, Real.sin_two_mul]
    ring
  have hpyth : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc2 : Real.cos (t / 2) * Real.cos (t / 2) =
      (1 + (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2)) / 2 := by nlinarith [hpyth]
  have hs2 : Real.sin (t / 2) * Real.sin (t / 2) =
      (1 - (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2)) / 2 := by nlinarith [hpyth]
  have hc2' : ((Real.cos (t / 2) : ℝ) : ℂ) * ((Real.cos (t / 2) : ℝ) : ℂ) =
      (1 + ((Real.cos t : ℝ) : ℂ)) / 2 := by
    rw [hcos]
    exact_mod_cast hc2
  have hs2' : ((Real.sin (t / 2) : ℝ) : ℂ) * ((Real.sin (t / 2) : ℝ) : ℂ) =
      (1 - ((Real.cos t : ℝ) : ℂ)) / 2 := by
    rw [hcos]
    exact_mod_cast hs2
  have hsmul : ∀ (r : ℝ) (M : Matrix d d ℂ), r • M = ((r : ℝ) : ℂ) • M := fun r M => by simp
  apply HermitianMat.ext
  show (pauliRot P t * (A : Matrix d d ℂ) * (pauliRot P t)ᴴ : Matrix d d ℂ) = (1 / 2 : ℝ) •
      (((A : Matrix d d ℂ) + P * (A : Matrix d d ℂ) * P) +
        Real.sin t • (Complex.I • ((A : Matrix d d ℂ) * P - P * (A : Matrix d d ℂ))) +
        Real.cos t • ((A : Matrix d d ℂ) - P * (A : Matrix d d ℂ) * P))
  rw [pauliRot_conjTranspose hP t]
  simp only [pauliRot]
  rw [pauliRot_expand, hc2', hs2', hsin]
  simp only [hsmul, smul_add, smul_smul]
  module

/-- Branch dispatch of one Pauli rotation on a Hermitian operator. -/
def branchOp (P : Matrix d d ℂ) (hP : Pᴴ = P) : Fin 3 → HermitianMat d ℂ → HermitianMat d ℂ
  | 0, A => branchPlus P hP A
  | 1, A => branchCross P hP A
  | 2, A => branchMinus P hP A

/-- Fourier coordinate of one Pauli rotation: `1`, `sin t`, or `cos t`. -/
def branchCoord : Fin 3 → ℝ → ℝ
  | 0, _ => 1
  | 1, t => Real.sin t
  | 2, t => Real.cos t

/-- Eq. (B1) in summed form: conjugation by a Pauli rotation is the branch average. -/
theorem conjMat_pauliRot_sum {P : Matrix d d ℂ} (hP : Pᴴ = P) (t : ℝ) (A : HermitianMat d ℂ) :
    conjMat (pauliRot P t) A = (1 / 2 : ℝ) • ∑ k, branchCoord k t • branchOp P hP k A := by
  rw [conjMat_pauliRot hP t A]
  simp [branchOp, branchCoord, Fin.sum_univ_three]

omit [DecidableEq d] in
theorem conjMat_mat (W : Matrix d d ℂ) (A : HermitianMat d ℂ) :
    (conjMat W A).mat = W * A.mat * Wᴴ := rfl

omit [DecidableEq d] in
theorem branchPlus_mat (P : Matrix d d ℂ) (hP : Pᴴ = P) (A : HermitianMat d ℂ) :
    (branchPlus P hP A).mat = A.mat + P * A.mat * P := rfl

omit [DecidableEq d] in
theorem branchCross_mat (P : Matrix d d ℂ) (hP : Pᴴ = P) (A : HermitianMat d ℂ) :
    (branchCross P hP A).mat = Complex.I • (A.mat * P - P * A.mat) := rfl

omit [DecidableEq d] in
theorem branchMinus_mat (P : Matrix d d ℂ) (hP : Pᴴ = P) (A : HermitianMat d ℂ) :
    (branchMinus P hP A).mat = A.mat - P * A.mat * P := rfl

omit [DecidableEq d] in
/-- Conjugation by a product is the composition of the conjugations. -/
theorem conjMat_mul (W V : Matrix d d ℂ) (A : HermitianMat d ℂ) :
    conjMat (W * V) A = conjMat W (conjMat V A) := by
  apply HermitianMat.ext
  simp only [conjMat_mat, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjMat_one (A : HermitianMat d ℂ) : conjMat 1 A = A := by
  apply HermitianMat.ext
  simp [conjMat_mat]

theorem conjMat_add (W : Matrix d d ℂ) (A B : HermitianMat d ℂ) :
    conjMat W (A + B) = conjMat W A + conjMat W B := by
  apply HermitianMat.ext
  simp only [conjMat_mat, HermitianMat.mat_add, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq d] in
theorem conjMat_smul (W : Matrix d d ℂ) (c : ℝ) (A : HermitianMat d ℂ) :
    conjMat W (c • A) = c • conjMat W A := by
  apply HermitianMat.ext
  simp only [conjMat_mat, HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem conjMat_sum (W : Matrix d d ℂ) {ι : Type*} [Fintype ι] (f : ι → HermitianMat d ℂ) :
    conjMat W (∑ i, f i) = ∑ i, conjMat W (f i) := by
  apply HermitianMat.ext
  simp only [conjMat_mat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul]

/-- The Kronecker product `v(θ) = ⊗_q (1, sin θ_q, cos θ_q)` of Eq. (6). -/
def featureCoord {p : ℕ} (θ : Fin p → ℝ) (σ : Fin p → Fin 3) : ℝ :=
  ∏ q, branchCoord (σ q) (θ q)

/-- The inner ansatz `W(θ) = ∏_{q=p-1}^{0} e^{-iP_q θ_q/2} R_q` of Eq. (4); the final fixed
unitary `R_{p+1}` is left outside because it cancels in the kernel. -/
def ansatzUnitary : (p : ℕ) → (Fin p → Matrix d d ℂ) → (Fin p → Matrix d d ℂ) →
    (Fin p → ℝ) → Matrix d d ℂ
  | 0, _, _, _ => 1
  | p + 1, P, R, θ =>
    pauliRot (P (Fin.last p)) (θ (Fin.last p)) * R (Fin.last p) *
      ansatzUnitary p (fun q => P q.castSucc) (fun q => R q.castSucc) (fun q => θ q.castSucc)

/-- The ansatz-prepared operator `W(θ) ρ0 W(θ)†`. -/
def ansatzState {p : ℕ} (P : Fin p → Matrix d d ℂ) (R : Fin p → Matrix d d ℂ) (θ : Fin p → ℝ)
    (ρ0 : HermitianMat d ℂ) : HermitianMat d ℂ := conjMat (ansatzUnitary p P R θ) ρ0

/-- The fixed Hermitian feature operators `O_σ = s_{σ_p} ⋯ s_{σ_1} ρ0` of Eq. (5). -/
def featureOps : (p : ℕ) → (P : Fin p → Matrix d d ℂ) → (hP : ∀ q, (P q)ᴴ = P q) →
    (R : Fin p → Matrix d d ℂ) → HermitianMat d ℂ → (Fin p → Fin 3) → HermitianMat d ℂ
  | 0, _, _, _, ρ0, _ => ρ0
  | p + 1, P, hP, R, ρ0, σ =>
    branchOp (P (Fin.last p)) (hP (Fin.last p)) (σ (Fin.last p)) (conjMat (R (Fin.last p))
      (featureOps p (fun q => P q.castSucc) (fun q => hP q.castSucc) (fun q => R q.castSucc) ρ0
        (fun q => σ q.castSucc)))

omit [DecidableEq d] in
theorem branchOp_smul (P : Matrix d d ℂ) (hP : Pᴴ = P) (k : Fin 3) (c : ℝ)
    (A : HermitianMat d ℂ) : branchOp P hP k (c • A) = c • branchOp P hP k A := by
  apply HermitianMat.ext
  fin_cases k
  · simp [branchOp, branchPlus_mat, HermitianMat.mat_smul, smul_add]
  · simp only [branchOp, branchCross_mat, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub]
    rw [smul_comm Complex.I c ((A : Matrix d d ℂ) * P), smul_comm Complex.I c (P * (A : Matrix d d ℂ))]
  · simp [branchOp, branchMinus_mat, HermitianMat.mat_smul, smul_sub]

theorem branchOp_sum (P : Matrix d d ℂ) (hP : Pᴴ = P) (k : Fin 3) {ι : Type*} [Fintype ι]
    (f : ι → HermitianMat d ℂ) :
    branchOp P hP k (∑ i, f i) = ∑ i, branchOp P hP k (f i) := by
  apply HermitianMat.ext
  fin_cases k
  · simp [branchOp, branchPlus_mat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul,
    Finset.sum_add_distrib]
  · simp [branchOp, branchCross_mat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul,
    smul_sub, Finset.smul_sum]
  · simp [branchOp, branchMinus_mat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul,
    Finset.sum_sub_distrib]

theorem featureCoord_snoc {p : ℕ} (θ : Fin (p + 1) → ℝ) (σ : Fin p → Fin 3) (k : Fin 3) :
    featureCoord θ (Fin.snoc σ k) =
      featureCoord (fun q => θ q.castSucc) σ * branchCoord k (θ (Fin.last p)) := by
  simp only [featureCoord, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem sum_snoc_three {p : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (p + 1) → Fin 3) → M) :
    ∑ σ, f σ = ∑ σ : Fin p → Fin 3, ∑ k : Fin 3, f (Fin.snoc σ k) := by
  rw [Finset.sum_comm]
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin 3)) (fun x => f (Fin.snoc x.2 x.1)) f
    (fun _ => rfl)).symm.trans (Fintype.sum_prod_type' (fun k σ => f (Fin.snoc σ k)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Eqs. (A5) and (B1): the ansatz-prepared operator expands as
`2^{-p} Σ_σ v_σ(θ) O_σ`, a product of Fourier coordinates and fixed feature operators. -/
theorem ansatzState_eq_feature_sum {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (θ : Fin p → ℝ) (ρ0 : HermitianMat d ℂ) :
    (ansatzState P R θ ρ0 : HermitianMat d ℂ) =
      ((1 / 2 : ℝ) ^ p • ∑ σ, featureCoord θ σ • featureOps p P hP R ρ0 σ : HermitianMat d ℂ) := by
  induction p with
  | zero =>
    have h0 : ansatzUnitary 0 P R θ = 1 := rfl
    rw [show ansatzState P R θ ρ0 = ρ0 by
      show conjMat (ansatzUnitary 0 P R θ) ρ0 = ρ0
      rw [h0, conjMat_one]]
    simp [featureCoord, featureOps]
  | succ p ih =>
    have hstep : ansatzState P R θ ρ0 =
        conjMat (pauliRot (P (Fin.last p)) (θ (Fin.last p))) (conjMat (R (Fin.last p))
          (ansatzState (fun q => P q.castSucc) (fun q => R q.castSucc) (fun q => θ q.castSucc)
            ρ0)) := by
      simp [ansatzState, ansatzUnitary, conjMat_mul]
    rw [hstep, ih (fun q => P q.castSucc) (fun q => hP q.castSucc) (fun q => R q.castSucc)
      (fun q => θ q.castSucc)]
    rw [sum_snoc_three]
    simp only [conjMat_smul, conjMat_sum, conjMat_pauliRot_sum (hP (Fin.last p)), pow_succ,
      smul_smul, Finset.smul_sum, branchOp_smul, branchOp_sum, featureCoord_snoc, featureOps,
      Fin.snoc_last, Fin.snoc_castSucc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    ring

omit [DecidableEq d] in
theorem traceFeature_eq_inner (A B : HermitianMat d ℂ) : traceFeature A B = (inner ℝ A B : ℝ) :=
  HermitianMat.inner_eq_re_trace A B

omit [DecidableEq d] in
/-- Cyclic invariance of the trace pairing under unitary conjugation. -/
theorem traceFeature_conjMat (H : HermitianMat d ℂ) (W : Matrix d d ℂ) (A : HermitianMat d ℂ) :
    traceFeature H (conjMat W A) = traceFeature (conjMat Wᴴ H) A := by
  simp only [traceFeature, conjMat_mat]
  congr 1
  calc (H * (W * (A : Matrix d d ℂ) * Wᴴ)).trace = ((H * W * (A : Matrix d d ℂ)) * Wᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Wᴴ * (H * W * (A : Matrix d d ℂ))).trace := Matrix.trace_mul_comm _ _
    _ = (Wᴴ * H * Wᴴᴴ * (A : Matrix d d ℂ)).trace := by
        simp only [Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose]

/-- The state kernel `k_s(θ, θ') = Tr{ρ(θ')ρ(θ)}` of Eq. (2). -/
def stateKernel {p : ℕ} (P : Fin p → Matrix d d ℂ) (R : Fin p → Matrix d d ℂ)
    (ρ0 : HermitianMat d ℂ) (θ θ' : Fin p → ℝ) : ℝ :=
  traceFeature (ansatzState P R θ' ρ0) (ansatzState P R θ ρ0)

/-- The feature Gram matrix `S_στ = 2^{-2p} Tr(O_σ O_τ)` of Eq. (7). -/
def stateFeatureGram {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) :
    Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ :=
  Matrix.of fun σ τ =>
    (1 / 2 : ℝ) ^ (2 * p) * traceFeature (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ)

omit [DecidableEq d] in
theorem stateFeatureGram_eq_smul_gram {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) :
    stateFeatureGram P hP R ρ0 = ((1 / 2 : ℝ) ^ (2 * p)) • Matrix.gram ℝ (featureOps p P hP R ρ0) := by
  ext σ τ
  simp [stateFeatureGram, traceFeature_eq_inner]

/-- Eq. (7): the state kernel is the Gram form `v(θ')ᵀ S v(θ)`. -/
theorem stateKernel_eq_mulVec {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) (θ θ' : Fin p → ℝ) :
    stateKernel P R ρ0 θ θ' =
      featureCoord θ' ⬝ᵥ (stateFeatureGram P hP R ρ0 *ᵥ featureCoord θ) := by
  rw [stateKernel, ansatzState_eq_feature_sum P hP R θ' ρ0, ansatzState_eq_feature_sum P hP R θ ρ0]
  simp only [traceFeature_eq_inner, real_inner_smul_left, real_inner_smul_right, inner_sum,
    sum_inner, stateFeatureGram, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, pow_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [real_inner_comm, ← pow_mul]
  have hpow : ((1 / 2 : ℝ)) ^ (2 * p) = ((1 / 2 : ℝ)) ^ p * ((1 / 2 : ℝ)) ^ p := by
    rw [two_mul, pow_add]
  rw [hpow]
  ring

theorem stateKernel_eq_sum {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) (θ θ' : Fin p → ℝ) :
    stateKernel P R ρ0 θ θ' =
      ∑ σ, ∑ τ, featureCoord θ' σ * stateFeatureGram P hP R ρ0 σ τ * featureCoord θ τ := by
  rw [stateKernel_eq_mulVec P hP R ρ0]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  ring

omit [DecidableEq d] in
theorem stateFeatureGram_symm {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) (σ τ : Fin p → Fin 3) :
    stateFeatureGram P hP R ρ0 σ τ = stateFeatureGram P hP R ρ0 τ σ := by
  simp [stateFeatureGram, traceFeature_eq_inner, real_inner_comm]

omit [DecidableEq d] in
/-- Eq. (7): `S` is a positive-semidefinite Gram matrix of Hermitian operators. -/
theorem stateFeatureGram_posSemidef {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) :
    (stateFeatureGram P hP R ρ0).PosSemidef := by
  rw [stateFeatureGram_eq_smul_gram]
  exact Matrix.PosSemidef.smul (Matrix.posSemidef_gram ℝ _) (by positivity)

/-- Every finite Gram matrix of the state kernel is positive semidefinite. -/
theorem stateKernel_gram_posSemidef {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) {l : Type*} [Fintype l]
    (pts : l → Fin p → ℝ) :
    (Matrix.of fun i j => stateKernel P R ρ0 (pts i) (pts j)).PosSemidef := by
  have hM : (Matrix.of fun i j => stateKernel P R ρ0 (pts i) (pts j)) =
      (Matrix.of fun (σ : Fin p → Fin 3) (i : l) => featureCoord (pts i) σ)ᴴ *
        stateFeatureGram P hP R ρ0 *
        Matrix.of fun (σ : Fin p → Fin 3) (i : l) => featureCoord (pts i) σ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply,
      stateKernel_eq_mulVec P hP R ρ0 (pts i) (pts j), Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      star_trivial]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro x _
    rw [stateFeatureGram_symm]
    ring
  rw [hM, stateFeatureGram_eq_smul_gram]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  exact Matrix.PosSemidef.smul
    (Matrix.PosSemidef.conjTranspose_mul_mul_same (Matrix.posSemidef_gram ℝ _) _) (by positivity)

/-- A Pauli rotation by a Hermitian involution is unitary. -/
theorem pauliRot_unitary {P : Matrix d d ℂ} (hP : Pᴴ = P) (hP2 : P * P = 1) (t : ℝ) :
    (pauliRot P t)ᴴ * pauliRot P t = 1 := by
  have hpyth : (((Real.cos (t / 2) : ℝ) : ℂ)) ^ 2 + (((Real.sin (t / 2) : ℝ) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq _
  rw [pauliRot_conjTranspose hP t]
  simp only [pauliRot]
  rw [pauliRot_mul_conjTranspose_explicit, hP2, ← add_smul, ← pow_two, ← pow_two, hpyth, one_smul]

/-- The inner ansatz of Eq. (4) is unitary when every rotation is by a Hermitian involution
and every fixed gate is unitary. -/
theorem ansatzUnitary_unitary {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (hP2 : ∀ q, (P q) * (P q) = 1) (R : Fin p → Matrix d d ℂ)
    (hR : ∀ q, (R q)ᴴ * (R q) = 1) (θ : Fin p → ℝ) :
    (ansatzUnitary p P R θ)ᴴ * ansatzUnitary p P R θ = 1 := by
  induction p with
  | zero => simp [ansatzUnitary]
  | succ p ih =>
    have hmul : ∀ W V : Matrix d d ℂ, Wᴴ * W = 1 → Vᴴ * V = 1 → (W * V)ᴴ * (W * V) = 1 := by
      intro W V hW hV
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W V, hW, Matrix.one_mul, hV]
    rw [ansatzUnitary]
    exact hmul _ _ (hmul _ _ (pauliRot_unitary (hP _) (hP2 _) _) (hR _))
      (ih (fun q => P q.castSucc) (fun q => hP q.castSucc) (fun q => hP2 q.castSucc)
        (fun q => R q.castSucc) (fun q => hR q.castSucc) (fun q => θ q.castSucc))

/-- On an idempotent trace-one input the state kernel has unit diagonal. -/
theorem stateKernel_self_eq_one {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (hP2 : ∀ q, (P q) * (P q) = 1) (R : Fin p → Matrix d d ℂ) (hR : ∀ q, (R q)ᴴ * (R q) = 1)
    (θ : Fin p → ℝ) {ρ0 : HermitianMat d ℂ} (hρ : ρ0.mat * ρ0.mat = ρ0.mat)
    (htr : ρ0.mat.trace = 1) : stateKernel P R ρ0 θ θ = 1 := by
  have hW := ansatzUnitary_unitary P hP hP2 R hR θ
  rw [stateKernel, traceFeature, ansatzState, conjMat_mat]
  calc (ansatzUnitary p P R θ * ρ0.mat * (ansatzUnitary p P R θ)ᴴ *
        (ansatzUnitary p P R θ * ρ0.mat * (ansatzUnitary p P R θ)ᴴ)).trace.re =
      (ansatzUnitary p P R θ *
        (ρ0.mat * ((ansatzUnitary p P R θ)ᴴ * ansatzUnitary p P R θ) *
          (ρ0.mat * (ansatzUnitary p P R θ)ᴴ))).trace.re := by simp only [Matrix.mul_assoc]
    _ = (ansatzUnitary p P R θ * (ρ0.mat * (ansatzUnitary p P R θ)ᴴ)).trace.re := by
          rw [hW, Matrix.mul_one, ← Matrix.mul_assoc ρ0.mat ρ0.mat
            ((ansatzUnitary p P R θ)ᴴ : Matrix d d ℂ), hρ]
    _ = (ρ0.mat * ((ansatzUnitary p P R θ)ᴴ * ansatzUnitary p P R θ)).trace.re := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc ρ0.mat
            ((ansatzUnitary p P R θ)ᴴ : Matrix d d ℂ) (ansatzUnitary p P R θ)]
    _ = 1 := by rw [hW, Matrix.mul_one, htr]; rfl

/-- The energy weights `h_σ = 2^{-p} Tr((R_{p+1}† H R_{p+1}) O_σ)` of Eq. (11). -/
def energyWeights {p : ℕ} (H : HermitianMat d ℂ) (Rlast : Matrix d d ℂ) (P : Fin p → Matrix d d ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) :
    (Fin p → Fin 3) → ℝ :=
  fun σ => (1 / 2 : ℝ) ^ p * traceFeature (conjMat Rlastᴴ H) (featureOps p P hP R ρ0 σ)

/-- Eq. (11): the exact energy `Tr(H ρ(θ))` is linear in the state-kernel feature coordinates. -/
theorem energy_eq_feature_linear {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) (H : HermitianMat d ℂ) (Rlast : Matrix d d ℂ)
    (θ : Fin p → ℝ) :
    traceFeature H (conjMat Rlast (ansatzState P R θ ρ0)) =
      ∑ σ, energyWeights H Rlast P hP R ρ0 σ * featureCoord θ σ := by
  rw [ansatzState_eq_feature_sum P hP R θ ρ0, conjMat_smul, conjMat_sum, traceFeature_eq_inner,
    real_inner_smul_right, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [conjMat_smul, real_inner_smul_right, ← traceFeature_eq_inner, traceFeature_conjMat,
    energyWeights]
  ring

omit [DecidableEq d] in
/-- Section VI: the state-kernel feature space has dimension at most `3^p`, the number of
Fourier coordinates. -/
theorem stateFeatureGram_rank_le_three_pow {p : ℕ} (P : Fin p → Matrix d d ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) :
    (stateFeatureGram P hP R ρ0).rank ≤ 3 ^ p := by
  have h : Fintype.card (Fin p → Fin 3) = 3 ^ p := by simp
  rw [← h]
  exact Matrix.rank_le_card_height _

/-- Section VI and the Pauli expansion of the trace pairing: on an `n`-qubit register the
state-kernel feature space has dimension at most `4^n`, the number of Hermitian coordinates. -/
theorem stateFeatureGram_rank_le_four_pow {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ) (ρ0 : HermitianMat (Reg n) ℂ) :
    (stateFeatureGram P hP R ρ0).rank ≤ 4 ^ n := by
  have hS : stateFeatureGram P hP R ρ0 =
      (Matrix.of fun (_σ : Fin p → Fin 3) (a : Fin n → Fin 4) =>
        ((1 / 2 : ℝ) ^ (2 * p) * (1 / 2 : ℝ) ^ n) *
          traceFeature (pauliObs a) (featureOps p P hP R ρ0 _σ)) *
      Matrix.of fun (a : Fin n → Fin 4) (σ : Fin p → Fin 3) =>
        traceFeature (pauliObs a) (featureOps p P hP R ρ0 σ) := by
    ext σ τ
    simp only [stateFeatureGram, Matrix.of_apply, Matrix.mul_apply]
    rw [traceFeature_eq_pauli (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ)]
    simp only [weightedTraceKernel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hS]
  refine le_trans (Matrix.rank_mul_le _ _) ?_
  have h4 : Fintype.card (Fin n → Fin 4) = 4 ^ n := by simp
  rw [← h4]
  exact (min_le_right _ _).trans (Matrix.rank_le_card_height _)

open Qatlib.Papers.UnitaryLearn09.MainResults in
/-- The unitary kernel `k_u(U, V) = |Tr{U†V}/d|²` of Eq. (3), as the unitary channel fidelity. -/
def unitaryKernel (U V : Matrix d d ℂ) : ℝ := unitaryChannelFidelity U V

/-- Column-stacking flattening of a matrix as a complex Euclidean vector. -/
def flatVec (A : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 fun p => A p.2 p.1

omit [Fintype d] [DecidableEq d] in
theorem flatVec_apply (A : Matrix d d ℂ) (p : d × d) : (flatVec A).ofLp p = A p.2 p.1 := rfl

omit [DecidableEq d] in
theorem inner_flatVec (A B : Matrix d d ℂ) :
    (inner ℂ (flatVec A) (flatVec B)) = (Aᴴ * B).trace := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, flatVec_apply, Pi.star_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.conjTranspose_apply]
  ring

/-- The rank-one feature vector `u ⊗ ū` of the unitary kernel. -/
def unitaryFeature (U : Matrix d d ℂ) : EuclideanSpace ℂ ((d × d) × (d × d)) :=
  WithLp.toLp 2 fun p => (flatVec U).ofLp p.1 * star ((flatVec U).ofLp p.2)

omit [Fintype d] [DecidableEq d] in
theorem unitaryFeature_apply (U : Matrix d d ℂ) (p : (d × d) × (d × d)) :
    (unitaryFeature U).ofLp p = (flatVec U).ofLp p.1 * star ((flatVec U).ofLp p.2) := rfl

omit [DecidableEq d] in
theorem inner_unitaryFeature (U V : Matrix d d ℂ) :
    (inner ℂ (unitaryFeature U) (unitaryFeature V)) =
      (inner ℂ (flatVec U) (flatVec V)) * star ((inner ℂ (flatVec U) (flatVec V)) : ℂ) := by
  have hconj : (star ((inner ℂ (flatVec U) (flatVec V)) : ℂ)) =
      ∑ q, (flatVec U).ofLp q * star ((flatVec V).ofLp q) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Pi.star_apply, star_mul, star_star, mul_comm]
  rw [hconj]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, unitaryFeature_apply,
    star_mul, star_star]
  rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

open Qatlib.Papers.UnitaryLearn09.MainResults in
omit [DecidableEq d] in
theorem unitaryKernel_eq (U V : Matrix d d ℂ) :
    unitaryKernel U V =
      (‖((inner ℂ (flatVec U) (flatVec V)) : ℂ)‖ ^ 2) / (Fintype.card d : ℝ) ^ 2 := by
  rw [unitaryKernel, unitaryChannelFidelity, ← inner_flatVec]

omit [DecidableEq d] in
theorem unitaryKernel_eq_re (U V : Matrix d d ℂ) :
    unitaryKernel U V =
      (Complex.re (inner ℂ (unitaryFeature U) (unitaryFeature V))) / (Fintype.card d : ℝ) ^ 2 := by
  rw [unitaryKernel_eq, inner_unitaryFeature, RCLike.star_def]
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.norm_sq_eq_def,
    RCLike.re_to_complex, RCLike.im_to_complex, mul_neg, sub_neg_eq_add]

theorem inner_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {l : Type*}
    [Fintype l] (a b : l → ℂ) (ψ : l → E) :
    (inner ℂ (∑ i, a i • ψ i) (∑ j, b j • ψ j)) =
      ∑ j, ∑ i, b j * (star (a i)) * (inner ℂ (ψ i) (ψ j)) := by
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [RCLike.star_def, mul_comm, mul_left_comm]

omit [DecidableEq d] in
/-- Eq. (3): every finite Gram matrix of the unitary kernel is positive semidefinite. -/
theorem unitaryKernel_gram_posSemidef {l : Type*} [Fintype l] (U : l → Matrix d d ℂ) :
    (Matrix.of fun i j => unitaryKernel (U i) (U j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact Qatlib.Papers.UnitaryLearn09.MainResults.unitaryChannelFidelity_symm (U j) (U i)
  · set w : EuclideanSpace ℂ ((d × d) × (d × d)) :=
      ∑ i, ((x i : ℝ) : ℂ) • unitaryFeature (U i) with hw
    have h1 : (inner ℂ w w) =
        ∑ j, ∑ i, ((x j : ℝ) : ℂ) * ((x i : ℝ) : ℂ) *
          (inner ℂ (unitaryFeature (U i)) (unitaryFeature (U j))) := by
      rw [hw, inner_sum_smul]
      simp only [RCLike.star_def, Complex.conj_ofReal]
    have h2 : Complex.re (inner ℂ w w) =
        ∑ j, ∑ i, x j * x i * Complex.re (inner ℂ (unitaryFeature (U i)) (unitaryFeature (U j))) := by
      rw [h1]
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        mul_zero, sub_zero, zero_mul, add_zero]
    have h3 : (star x ⬝ᵥ (Matrix.of fun i j => unitaryKernel (U i) (U j)) *ᵥ x) =
        Complex.re (inner ℂ w w) / (Fintype.card d : ℝ) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial, unitaryKernel_eq_re]
      have hi : ∀ i : l, (x i) * ∑ j, (Complex.re (inner ℂ (unitaryFeature (U i)) (unitaryFeature (U j))) /
            (Fintype.card d : ℝ) ^ 2) * x j =
          (∑ j, x i * x j * Complex.re (inner ℂ (unitaryFeature (U i)) (unitaryFeature (U j)))) /
            (Fintype.card d : ℝ) ^ 2 := by
        intro i
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [Finset.sum_congr rfl (fun i _ => hi i), ← Finset.sum_div, h2, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h3]
    have hn := inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [RCLike.re_to_complex] at hn
    rw [hn]
    positivity

open Qatlib.Papers.UnitaryLearn09.MainResults in
/-- A unitary ansatz has unit unitary-kernel diagonal. -/
theorem unitaryKernel_self_eq_one {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (hd : 0 < Fintype.card d) : unitaryKernel U U = 1 :=
  unitaryChannelFidelity_self hU hd

/-- The outer fixed unitary `R_{p+1}` cancels in the state kernel, matching Appendix A, p. 26. -/
theorem stateKernel_conj_invariant {p : ℕ} (P : Fin p → Matrix d d ℂ) (R : Fin p → Matrix d d ℂ)
    (ρ0 : HermitianMat d ℂ) {Rlast : Matrix d d ℂ} (hRlast : Rlastᴴ * Rlast = 1)
    (θ θ' : Fin p → ℝ) :
    traceFeature (conjMat Rlast (ansatzState P R θ' ρ0))
      (conjMat Rlast (ansatzState P R θ ρ0)) =
      stateKernel P R ρ0 θ θ' := by
  rw [traceFeature_conjMat, ← conjMat_mul, hRlast, conjMat_one]
  rfl

omit [Fintype d] [DecidableEq d] in
/-- The rank-one Hermitian outer product `|ψ⟩⟨ψ|` of a state vector `ψ : d → ℂ`. -/
def pureDensity (ψ : d → ℂ) : HermitianMat d ℂ :=
  ⟨Matrix.of fun i j => ψ i * star (ψ j), by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
    ext i j
    simp [mul_comm]⟩

omit [Fintype d] [DecidableEq d] in
theorem pureDensity_apply (ψ : d → ℂ) (i j : d) :
    (pureDensity ψ).mat i j = ψ i * star (ψ j) := rfl

/-- Eq. (2): for a pure initial state `ρ0 = |ψ⟩⟨ψ|`, the state kernel equals the squared state
overlap `|⟨ψ|U(θ')†U(θ)|ψ⟩|²`. -/
theorem stateKernel_eq_pure_overlap {p : ℕ} (P : Fin p → Matrix d d ℂ) (R : Fin p → Matrix d d ℂ)
    (ψ : d → ℂ) (θ θ' : Fin p → ℝ) :
    stateKernel P R (pureDensity ψ) θ θ' =
      ‖(star (ansatzUnitary p P R θ' *ᵥ ψ)) ⬝ᵥ (ansatzUnitary p P R θ *ᵥ ψ)‖ ^ 2 := by
  set u : d → ℂ := ansatzUnitary p P R θ' *ᵥ ψ
  set v : d → ℂ := ansatzUnitary p P R θ *ᵥ ψ
  have hconj : ∀ (W : Matrix d d ℂ),
      (conjMat W (pureDensity ψ)).mat = Matrix.of fun i j => (W *ᵥ ψ) i * star ((W *ᵥ ψ) j) := by
    intro W
    ext i j
    simp only [conjMat_mat, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pureDensity_apply, Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have htr : ((conjMat (ansatzUnitary p P R θ') (pureDensity ψ)).mat *
      (conjMat (ansatzUnitary p P R θ) (pureDensity ψ)).mat).trace =
      (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
    rw [hconj, hconj]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
      Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [u, v]
    ring
  rw [stateKernel, traceFeature, ansatzState, ansatzState, htr]
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    RCLike.norm_sq_eq_def, RCLike.re_to_complex, RCLike.im_to_complex, mul_neg, sub_neg_eq_add]

omit [DecidableEq d] in
/-- Eq. (1): for a pure initial state `ρ0 = |ψ⟩⟨ψ|`, the trace energy `Tr(H U ρ0 U†)` equals the
ket expectation value `Re ⟨U ψ| H |U ψ⟩`. -/
theorem energy_eq_pure_expectation (H : HermitianMat d ℂ) (U : Matrix d d ℂ) (ψ : d → ℂ) :
    traceFeature H (conjMat U (pureDensity ψ)) =
      Complex.re (star (U *ᵥ ψ) ⬝ᵥ (H.mat *ᵥ (U *ᵥ ψ))) := by
  rw [traceFeature, conjMat_mat]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pureDensity_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Eq. (8): any matrix factor `Q` satisfying `Qᵀ Q = S` gives an explicit state-kernel feature
map `φ_s(θ) = Q v(θ)` whose Euclidean inner product reproduces `k_s(θ, θ')`. -/
theorem stateKernel_eq_featureMap {p : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ)
    (Q : Matrix ι (Fin p → Fin 3) ℝ) (hQ : Qᵀ * Q = stateFeatureGram P hP R ρ0)
    (θ θ' : Fin p → ℝ) :
    stateKernel P R ρ0 θ θ' = (Q *ᵥ featureCoord θ') ⬝ᵥ (Q *ᵥ featureCoord θ) := by
  rw [stateKernel_eq_mulVec P hP R ρ0, ← hQ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Eq. (8): because `S` is real symmetric positive semidefinite, a square matrix factor `Q` with
`Qᵀ Q = S` and feature map `φ_s(θ) = Q v(θ)` always exists. -/
theorem exists_stateFeatureMap {p : ℕ} (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) :
    ∃ Q : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ,
      Qᵀ * Q = stateFeatureGram P hP R ρ0 ∧
      ∀ θ θ', stateKernel P R ρ0 θ θ' = (Q *ᵥ featureCoord θ') ⬝ᵥ (Q *ᵥ featureCoord θ) := by
  classical
  have hS : (stateFeatureGram P hP R ρ0).PosSemidef := stateFeatureGram_posSemidef P hP R ρ0
  have hnn : (0 : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ) ≤ stateFeatureGram P hP R ρ0 :=
    hS.nonneg
  let Q : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ := CFC.sqrt (stateFeatureGram P hP R ρ0)
  have hQnn : (0 : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ) ≤ Q := CFC.sqrt_nonneg _
  have hQsymm : Qᵀ = Q := by
    have hsub : Q.IsSymm := by simpa using hQnn.1
    exact hsub.eq
  have hQmul : Qᵀ * Q = stateFeatureGram P hP R ρ0 := by
    rw [hQsymm]
    exact CFC.sqrt_mul_sqrt_self _ hnn
  exact ⟨Q, hQmul, fun θ θ' => stateKernel_eq_featureMap P hP R ρ0 Q hQmul θ θ'⟩

/-- Section III B: when `Q` is left-invertible (`Qinv * Q = 1`), the exact VQE energy satisfies
`E(θ) = hᵀ Q⁻¹ φ_s(θ)`. -/
theorem energy_eq_featureMap_inv {p : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) (H : HermitianMat d ℂ) (Rlast : Matrix d d ℂ)
    (Q : Matrix ι (Fin p → Fin 3) ℝ) (Qinv : Matrix (Fin p → Fin 3) ι ℝ) (hinv : Qinv * Q = 1)
    (θ : Fin p → ℝ) :
    traceFeature H (conjMat Rlast (ansatzState P R θ ρ0)) =
      energyWeights H Rlast P hP R ρ0 ⬝ᵥ (Qinv *ᵥ (Q *ᵥ featureCoord θ)) := by
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, energy_eq_feature_linear P hP R ρ0 H Rlast θ]
  rfl

/-- Section III B: even when `S` is rank-deficient and `Q` is not invertible, for any factor `Q`
with `Qᵀ Q = S` the exact VQE energy `E(θ)` is a linear functional of `φ_s(θ) = Q v(θ)`. -/
theorem energy_eq_featureMap_linear {p : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ) (H : HermitianMat d ℂ) (Rlast : Matrix d d ℂ)
    (Q : Matrix ι (Fin p → Fin 3) ℝ) (hQ : Qᵀ * Q = stateFeatureGram P hP R ρ0) :
    ∃ w : ι → ℝ, ∀ θ : Fin p → ℝ,
      traceFeature H (conjMat Rlast (ansatzState P R θ ρ0)) =
        w ⬝ᵥ (Q *ᵥ featureCoord θ) := by
  classical
  let K : Submodule ℝ (HermitianMat d ℂ) :=
    Submodule.span ℝ (Set.range (featureOps p P hP R ρ0))
  let Hproj : K := K.orthogonalProjectionOnto (conjMat Rlastᴴ H)
  have hmem : (Hproj : HermitianMat d ℂ) ∈ Submodule.span ℝ (Set.range (featureOps p P hP R ρ0)) :=
    Hproj.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  let u : (Fin p → Fin 3) → ℝ := fun τ => (2 : ℝ) ^ p * c τ
  refine ⟨Q *ᵥ u, fun θ => ?_⟩
  rw [energy_eq_feature_linear P hP R ρ0 H Rlast θ, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ]
  change ∑ σ, energyWeights H Rlast P hP R ρ0 σ * featureCoord θ σ =
    ∑ σ, (stateFeatureGram P hP R ρ0 *ᵥ u) σ * featureCoord θ σ
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  have hproj_eq : traceFeature (conjMat Rlastᴴ H) (featureOps p P hP R ρ0 σ) =
      traceFeature (Hproj : HermitianMat d ℂ) (featureOps p P hP R ρ0 σ) := by
    rw [traceFeature_eq_inner, traceFeature_eq_inner,
      real_inner_comm (featureOps p P hP R ρ0 σ) (conjMat Rlastᴴ H),
      real_inner_comm (featureOps p P hP R ρ0 σ) (Hproj : HermitianMat d ℂ)]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
      (⟨featureOps p P hP R ρ0 σ, Submodule.subset_span ⟨σ, rfl⟩⟩ : K) (conjMat Rlastᴴ H)).symm
  rw [energyWeights, hproj_eq, ← hc, traceFeature_eq_inner, sum_inner]
  simp only [real_inner_smul_left, Matrix.mulVec, dotProduct, stateFeatureGram, Matrix.of_apply, u,
    traceFeature_eq_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hcomm : inner ℝ (featureOps p P hP R ρ0 τ) (featureOps p P hP R ρ0 σ) =
      inner ℝ (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ) :=
    real_inner_comm _ _
  rw [hcomm]
  have hpow : (1 / 2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ p = (1 / 2 : ℝ) ^ p := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow]
    norm_num
  calc (1 / 2 : ℝ) ^ p * (c τ * inner ℝ (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ))
      = ((1 / 2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ p) *
          (c τ * inner ℝ (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ)) := by rw [hpow]
    _ = (1 / 2 : ℝ) ^ (2 * p) *
          inner ℝ (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ) *
          ((2 : ℝ) ^ p * c τ) := by ring

end

end QatlibQuantumMachineLearning.Papers.KernSurrVQE23
