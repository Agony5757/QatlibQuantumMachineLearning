module

public import QatlibQuantumMachineLearning.Papers.KernSurrVQE23.FeatureSpace
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary-kernel feature map and feature-space dimension bounds (`KernSurrVQE23`)

Completes the exact feature-space theory of A. W. R. Smith, A. J. Paige, and
M. S. Kim (`arXiv:2211.01134v2`):

* Section III A, Eqs. (3), (9)–(10), and Appendix A, Eqs. (A9)–(A10): expresses the
  unitary kernel as a Gram form `v(θ')ᵀ T v(θ)` with positive-semidefinite Gram matrix
  `T` and explicit feature map `φ_u(θ) = B v(θ)`, `Bᵀ B = T`.
* Section VI, Eq. (18), and Appendix B, Eq. (B3): proves the refined state-kernel
  feature-space dimension recursion
  `d_s(n, p) = min(4^n, 3 d_s(n, p-1), 4^n / 2 + d_s(n, p-1))`.
* Section VI, p. 17: proves the real-amplitude ansatz dimension bound
  `∑_{j=0}^{⌊n/2⌋} C(n, 2j) 3^{n - 2j} = (4^n + 2^n) / 2` (and `136` at `n = 4`).
* Section VI, Eq. (19), and Appendix C, Eqs. (C2)–(C4): proves the unitary-kernel
  feature-space dimension upper bound `min(4^(2n) - 2(4^n - 1), 3^p)`.
* Appendix A, p. 27, and Section VIII A, p. 19: records the trace normalization
  identity `Tr(H (I / 2^n)) = Tr(H) / 2^n` refuting the printed omission of `1 / 2^n`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.GateVocabulary.GateVocab
  (pauliBool pauliYBool pauliProductIndex)
open Qatlib.Concepts.PauliClifford.PauliBasis
  (pauliWord word_adjoint word_unitary word_resolution word_expansion pauliCoefficient)

namespace QatlibQuantumMachineLearning.Papers.KernSurrVQE23

noncomputable section

/-! ### Pauli-basis identities for trace, commutation, and unitary-channel overlap -/

private theorem pauliObs_mat {n : ℕ} (a : Fin n → Fin 4) :
    (pauliObs a).mat = pauliWord a := rfl

private theorem pauliWord_zero_eq_one (n : ℕ) :
    pauliWord (0 : Fin n → Fin 4) = 1 := by
  classical
  ext x y
  simp only [pauliWord, Pi.zero_apply, pauliBool, Fin.val_zero, ite_true,
    Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private theorem pauliObs_zero_eq_one (n : ℕ) :
    pauliObs (0 : Fin n → Fin 4) = 1 := by
  apply HermitianMat.ext
  exact pauliWord_zero_eq_one n

private theorem pauliWord_mul_self {n : ℕ} (a : Fin n → Fin 4) :
    pauliWord a * pauliWord a = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (word_unitary a)
  simpa only [Matrix.star_eq_conjTranspose, word_adjoint] using hu

private theorem pauliBool_trace_zero {c : Fin 4} (hc : c ≠ 0) :
    ∑ b : Bool, pauliBool c b b = 0 := by
  fin_cases c
  · contradiction
  · simp [pauliBool, Qatlib.Foundations.PureStateMath.PauliX,
      Qatlib.Foundations.PureStateMath.permMatrix]
  · simp [pauliBool, pauliYBool]
  · simp [pauliBool, Qatlib.Foundations.PureStateMath.PauliZ]

private theorem pauliWord_trace_zero {n : ℕ} {a : Fin n → Fin 4} (ha : a ≠ 0) :
    (pauliWord a).trace = 0 := by
  have hex : ∃ j : Fin n, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨j0, hj0⟩ := hex
  simp only [Matrix.trace, Matrix.diag_apply, pauliWord]
  rw [← Fintype.prod_sum (fun j b => pauliBool (a j) b b)]
  exact Finset.prod_eq_zero (Finset.mem_univ j0) (pauliBool_trace_zero hj0)

private theorem traceFeature_pauliObs_one {n : ℕ} {a : Fin n → Fin 4} (ha : a ≠ 0) :
    traceFeature (pauliObs a) (1 : HermitianMat (Reg n) ℂ) = 0 := by
  rw [traceFeature, pauliObs_mat, HermitianMat.mat_one, Matrix.mul_one,
    pauliWord_trace_zero ha, Complex.zero_re]

/-- Pauli-basis completeness yields the Hilbert-Schmidt overlap identity
`2⁻ⁿ ∑_a Tr((V P_a V†)(U P_a U†)) = |Tr(V† U)|²`. -/
theorem pauliObs_conj_sum_eq_norm_sq {n : ℕ} (U V : Matrix (Reg n) (Reg n) ℂ) :
    ((1 / 2 : ℝ) ^ n) *
        ∑ a : Fin n → Fin 4,
          traceFeature (conjMat V (pauliObs a)) (conjMat U (pauliObs a)) =
      ‖(Vᴴ * U).trace‖ ^ 2 := by
  have hcmplx :
      ∑ a : Fin n → Fin 4,
          ((1 / 2 : ℂ) ^ n) *
            ((V * pauliWord a * Vᴴ) * (U * pauliWord a * Uᴴ)).trace =
        (Uᴴ * V).trace * (Vᴴ * U).trace := by
    set A : Matrix (Reg n) (Reg n) ℂ := Uᴴ * V
    set B : Matrix (Reg n) (Reg n) ℂ := Vᴴ * U
    have hstep : ∀ a : Fin n → Fin 4,
        ((V * pauliWord a * Vᴴ) * (U * pauliWord a * Uᴴ)).trace =
          (A * pauliWord a * B * pauliWord a).trace := by
      intro a
      calc ((V * pauliWord a * Vᴴ) * (U * pauliWord a * Uᴴ)).trace
          = ((V * pauliWord a * Vᴴ * U * pauliWord a) * Uᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (V * pauliWord a * Vᴴ * U * pauliWord a)).trace := Matrix.trace_mul_comm _ _
        _ = (A * pauliWord a * B * pauliWord a).trace := by
              simp only [A, B, Matrix.mul_assoc]
    simp_rw [hstep]
    calc ∑ a : Fin n → Fin 4,
            ((1 / 2 : ℂ) ^ n) * (A * pauliWord a * B * pauliWord a).trace
        = ∑ x : Reg n, ∑ w : Reg n, ∑ z : Reg n, ∑ y : Reg n,
            A x y * B z w *
              (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n * pauliWord a y z * pauliWord a w x) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro a _
            ring
      _ = ∑ x : Reg n, ∑ w : Reg n, A x x * B w w := by
            simp_rw [word_resolution]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro w _
            simp [mul_ite]
      _ = A.trace * B.trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
  have hre :
      ((1 / 2 : ℝ) ^ n) *
          ∑ a : Fin n → Fin 4,
            traceFeature (conjMat V (pauliObs a)) (conjMat U (pauliObs a)) =
        Complex.re ((Uᴴ * V).trace * (Vᴴ * U).trace) := by
    rw [← hcmplx, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hc : ((1 / 2 : ℂ) ^ n) = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]
    rfl
  rw [hre]
  have hstar : (Uᴴ * V).trace = star ((Vᴴ * U).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hstar, RCLike.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Unitary kernel Gram matrix and feature map (Section III A, Eqs. (3), (9), (10)) -/

/-- The unitary-kernel Gram matrix `T_στ = Tr(s_σ† s_τ) / 4^n` of Eqs. (9) and (A10),
evaluated in the orthonormal Pauli operator basis `{2^{-n/2} P_a}`. -/
def unitaryFeatureGram {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ :=
  Matrix.of fun σ τ =>
    ((1 / 2 : ℝ) ^ (2 * p) / ((4 : ℝ) ^ n * (2 : ℝ) ^ n)) *
      ∑ a : Fin n → Fin 4,
        traceFeature (featureOps p P hP R (pauliObs a) σ)
          (featureOps p P hP R (pauliObs a) τ)

/-- Eq. (9): `T` is a positive-semidefinite Gram matrix. -/
theorem unitaryFeatureGram_posSemidef {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ) :
    (unitaryFeatureGram P hP R).PosSemidef := by
  have hT : unitaryFeatureGram P hP R =
      ((1 / 2 : ℝ) ^ (2 * p) / ((4 : ℝ) ^ n * (2 : ℝ) ^ n)) •
        ∑ a : Fin n → Fin 4, Matrix.gram ℝ (featureOps p P hP R (pauliObs a)) := by
    ext σ τ
    simp [unitaryFeatureGram, Matrix.sum_apply, traceFeature_eq_inner]
  rw [hT]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Finset.sum_induction (fun a : Fin n → Fin 4 => Matrix.gram ℝ (featureOps p P hP R (pauliObs a)))
    (fun M : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ => M.PosSemidef)
    (fun _ _ h1 h2 => Matrix.PosSemidef.add h1 h2) Matrix.PosSemidef.zero
    (fun a _ => Matrix.posSemidef_gram ℝ _)

/-- Left multiplication by a fixed unitary `R_{p+1}` cancels in the unitary kernel. -/
theorem unitaryKernel_mul_left_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {Rlast : Matrix d d ℂ} (hRlast : Rlastᴴ * Rlast = 1) (U V : Matrix d d ℂ) :
    unitaryKernel (Rlast * V) (Rlast * U) = unitaryKernel V U := by
  simp only [unitaryKernel, Qatlib.Papers.UnitaryLearn09.MainResults.unitaryChannelFidelity,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rlastᴴ Rlast U, hRlast,
    Matrix.one_mul]

/-- Eqs. (9) and (A10): the unitary kernel of the Pauli-rotation ansatz equals the quadratic
Gram form `v(θ')ᵀ T v(θ)`. -/
theorem unitaryKernel_eq_mulVec {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (θ θ' : Fin p → ℝ) :
    unitaryKernel (ansatzUnitary p P R θ') (ansatzUnitary p P R θ) =
      featureCoord θ' ⬝ᵥ (unitaryFeatureGram P hP R *ᵥ featureCoord θ) := by
  have hcard : (Fintype.card (Reg n) : ℝ) ^ 2 = (4 : ℝ) ^ n := by
    have h1 : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
    rw [h1]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [unitaryKernel, Qatlib.Papers.UnitaryLearn09.MainResults.unitaryChannelFidelity, hcard,
    ← pauliObs_conj_sum_eq_norm_sq]
  have hsum : ∑ a : Fin n → Fin 4,
        traceFeature (conjMat (ansatzUnitary p P R θ') (pauliObs a))
          (conjMat (ansatzUnitary p P R θ) (pauliObs a)) =
      ∑ a : Fin n → Fin 4,
        ∑ σ : Fin p → Fin 3, ∑ τ : Fin p → Fin 3,
          featureCoord θ' σ * stateFeatureGram P hP R (pauliObs a) σ τ * featureCoord θ τ := by
    apply Finset.sum_congr rfl
    intro a _
    exact stateKernel_eq_sum P hP R (pauliObs a) θ θ'
  rw [hsum]
  calc ((1 / 2 : ℝ) ^ n *
          ∑ a : Fin n → Fin 4, ∑ σ : Fin p → Fin 3, ∑ τ : Fin p → Fin 3,
            featureCoord θ' σ * stateFeatureGram P hP R (pauliObs a) σ τ * featureCoord θ τ) /
        (4 : ℝ) ^ n
      = ∑ σ : Fin p → Fin 3, ∑ τ : Fin p → Fin 3, ∑ a : Fin n → Fin 4,
          ((1 / 2 : ℝ) ^ n *
            (featureCoord θ' σ * stateFeatureGram P hP R (pauliObs a) σ τ * featureCoord θ τ)) /
          (4 : ℝ) ^ n := by
          simp only [Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.sum_comm]
    _ = ∑ σ : Fin p → Fin 3, featureCoord θ' σ *
          ∑ τ : Fin p → Fin 3, unitaryFeatureGram P hP R σ τ * featureCoord θ τ := by
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro τ _
          simp only [unitaryFeatureGram, stateFeatureGram, Matrix.of_apply, Finset.mul_sum,
            Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          have h2 : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
          rw [h2]
          ring
    _ = featureCoord θ' ⬝ᵥ (unitaryFeatureGram P hP R *ᵥ featureCoord θ) := rfl

/-- Eqs. (9)–(10): with an outer fixed unitary `R_{p+1}`, the full ansatz unitary kernel
still equals `v(θ')ᵀ T v(θ)`. -/
theorem unitaryKernel_full_eq_mulVec {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ)
    {Rlast : Matrix (Reg n) (Reg n) ℂ} (hRlast : Rlastᴴ * Rlast = 1) (θ θ' : Fin p → ℝ) :
    unitaryKernel (Rlast * ansatzUnitary p P R θ') (Rlast * ansatzUnitary p P R θ) =
      featureCoord θ' ⬝ᵥ (unitaryFeatureGram P hP R *ᵥ featureCoord θ) := by
  rw [unitaryKernel_mul_left_unitary hRlast, unitaryKernel_eq_mulVec P hP R θ θ']

/-- Eq. (10): any matrix factor `B` satisfying `Bᵀ B = T` gives a unitary-kernel feature
map `φ_u(θ) = B v(θ)` reproducing `k_u(θ, θ')`. -/
theorem unitaryKernel_eq_featureMap {n p : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin p → Matrix (Reg n) (Reg n) ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (B : Matrix ι (Fin p → Fin 3) ℝ) (hB : Bᵀ * B = unitaryFeatureGram P hP R)
    (θ θ' : Fin p → ℝ) :
    unitaryKernel (ansatzUnitary p P R θ') (ansatzUnitary p P R θ) =
      (B *ᵥ featureCoord θ') ⬝ᵥ (B *ᵥ featureCoord θ) := by
  rw [unitaryKernel_eq_mulVec P hP R, ← hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Eq. (10): because `T` is real symmetric positive semidefinite, a square matrix factor
`B` with `Bᵀ B = T` and feature map `φ_u(θ) = B v(θ)` always exists. -/
theorem exists_unitaryFeatureMap {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ) :
    ∃ B : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ,
      Bᵀ * B = unitaryFeatureGram P hP R ∧
      ∀ θ θ', unitaryKernel (ansatzUnitary p P R θ') (ansatzUnitary p P R θ) =
        (B *ᵥ featureCoord θ') ⬝ᵥ (B *ᵥ featureCoord θ) := by
  classical
  have hT : (unitaryFeatureGram P hP R).PosSemidef := unitaryFeatureGram_posSemidef P hP R
  have hnn : (0 : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ) ≤ unitaryFeatureGram P hP R :=
    hT.nonneg
  let B : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ := CFC.sqrt (unitaryFeatureGram P hP R)
  have hBnn : (0 : Matrix (Fin p → Fin 3) (Fin p → Fin 3) ℝ) ≤ B := CFC.sqrt_nonneg _
  have hBsymm : Bᵀ = B := by
    have hsub : B.IsSymm := by simpa using hBnn.1
    exact hsub.eq
  have hBmul : Bᵀ * B = unitaryFeatureGram P hP R := by
    rw [hBsymm]
    exact CFC.sqrt_mul_sqrt_self _ hnn
  exact ⟨B, hBmul, fun θ θ' => unitaryKernel_eq_featureMap P hP R B hBmul θ θ'⟩

/-! ### Unitary-kernel dimension upper bound (Section VI Eq. (19), Appendix C) -/

private theorem featureOps_one_scalar {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (hP2 : ∀ q, P q * P q = 1)
    (R : Fin p → Matrix (Reg n) (Reg n) ℂ) (hR : ∀ q, R q * (R q)ᴴ = 1)
    (σ : Fin p → Fin 3) :
    ∃ c : ℝ, featureOps p P hP R (1 : HermitianMat (Reg n) ℂ) σ =
      c • (1 : HermitianMat (Reg n) ℂ) := by
  induction p with
  | zero => exact ⟨1, by simp [featureOps]⟩
  | succ p ih =>
    obtain ⟨c, hc⟩ := ih (fun q => P q.castSucc) (fun q => hP q.castSucc)
      (fun q => hP2 q.castSucc) (fun q => R q.castSucc) (fun q => hR q.castSucc)
      (fun q => σ q.castSucc)
    rw [featureOps, hc, conjMat_smul, branchOp_smul]
    have hconj1 : conjMat (R (Fin.last p)) (1 : HermitianMat (Reg n) ℂ) = 1 := by
      apply HermitianMat.ext
      simp [conjMat_mat, hR (Fin.last p)]
    rw [hconj1]
    generalize hk : σ (Fin.last p) = k
    fin_cases k
    · refine ⟨c * 2, ?_⟩
      apply HermitianMat.ext
      simp only [branchOp, branchPlus_mat, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.mul_one, hP2 (Fin.last p)]
      have h2 : (1 : Matrix (Reg n) (Reg n) ℂ) + 1 = (2 : ℝ) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
        rw [two_smul]
      rw [h2, smul_smul]
    · refine ⟨0, ?_⟩
      apply HermitianMat.ext
      simp [branchOp, branchCross_mat]
    · refine ⟨0, ?_⟩
      apply HermitianMat.ext
      simp [branchOp, branchMinus_mat, hP2 (Fin.last p)]

private theorem featureOps_trace_zero {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (hP2 : ∀ q, P q * P q = 1)
    (R : Fin p → Matrix (Reg n) (Reg n) ℂ) (hR : ∀ q, (R q)ᴴ * R q = 1)
    {A : HermitianMat (Reg n) ℂ} (hA : A.mat.trace = 0) (σ : Fin p → Fin 3) :
    (featureOps p P hP R A σ).mat.trace = 0 := by
  induction p with
  | zero => simpa [featureOps] using hA
  | succ p ih =>
    have hprev := ih (fun q => P q.castSucc) (fun q => hP q.castSucc)
      (fun q => hP2 q.castSucc) (fun q => R q.castSucc) (fun q => hR q.castSucc)
      (fun q => σ q.castSucc)
    set B := conjMat (R (Fin.last p))
      (featureOps p (fun q => P q.castSucc) (fun q => hP q.castSucc)
        (fun q => R q.castSucc) A (fun q => σ q.castSucc))
    have hB : B.mat.trace = 0 := by
      simp only [B, conjMat_mat]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR (Fin.last p), Matrix.one_mul, hprev]
    rw [featureOps]
    generalize hk : σ (Fin.last p) = k
    fin_cases k
    · simp only [branchOp, branchPlus_mat, Matrix.trace_add]
      have hPBP : (P (Fin.last p) * B.mat * P (Fin.last p)).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP2 (Fin.last p), Matrix.one_mul, hB]
      rw [hB, hPBP, add_zero]
    · change (Complex.I • (B.mat * P (Fin.last p) - P (Fin.last p) * B.mat)).trace = 0
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm B.mat (P (Fin.last p)),
        sub_self, smul_zero]
    · simp only [branchOp, branchMinus_mat, Matrix.trace_sub]
      have hPBP : (P (Fin.last p) * B.mat * P (Fin.last p)).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP2 (Fin.last p), Matrix.one_mul, hB]
      rw [hB, hPBP, sub_self]

/-- The non-vanishing `(input, output)` Pauli index pairs for unitary-channel superoperators:
either both are identity `(0, 0)` or both are traceless (`a ≠ 0 ∧ b ≠ 0`). -/
abbrev unitarySupportIdx (n : ℕ) : Type :=
  {ab : (Fin n → Fin 4) × (Fin n → Fin 4) // (ab.1 = 0 ∧ ab.2 = 0) ∨ (ab.1 ≠ 0 ∧ ab.2 ≠ 0)}

theorem card_unitarySupportIdx (n : ℕ) :
    Fintype.card (unitarySupportIdx n) = 4 ^ (2 * n) - 2 * (4 ^ n - 1) := by
  classical
  let s1 : Finset ((Fin n → Fin 4) × (Fin n → Fin 4)) := {(0, 0)}
  let s2 : Finset ((Fin n → Fin 4) × (Fin n → Fin 4)) :=
    (Finset.univ.erase (0 : Fin n → Fin 4)) ×ˢ (Finset.univ.erase (0 : Fin n → Fin 4))
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_singleton_left]
    simp [s2]
  have heq : (Finset.univ.filter (fun ab : (Fin n → Fin 4) × (Fin n → Fin 4) =>
      (ab.1 = 0 ∧ ab.2 = 0) ∨ (ab.1 ≠ 0 ∧ ab.2 ≠ 0))) = s1 ∪ s2 := by
    ext ⟨a, b⟩
    simp [s1, s2]
  have hcard : Fintype.card (unitarySupportIdx n) = (s1 ∪ s2).card := by
    rw [Fintype.card_subtype, heq]
  rw [hcard, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h4 : Fintype.card (Fin n → Fin 4) = 4 ^ n := by simp
  rw [h4]
  set m : ℕ := 4 ^ n
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have hsq : 4 ^ (2 * n) = m * m := by rw [two_mul, pow_add]
  rw [hsq]
  have hle : 2 * (m - 1) ≤ m * m := by
    have hsq' : (m - 1) * (m - 1) + 2 * (m - 1) + 1 = m * m := by
      zify [hm]; ring
    omega
  zify [hm, hle]
  ring

/-- Section VI, Eq. (19), and Appendix C, Eqs. (C2)–(C4): the unitary-kernel feature space
dimension is bounded by `min(4^(2n) - 2(4^n - 1), 3^p)`. -/
theorem unitaryFeatureGram_rank_le {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (hP2 : ∀ q, P q * P q = 1)
    (R : Fin p → Matrix (Reg n) (Reg n) ℂ) (hR : ∀ q, (R q)ᴴ * R q = 1)
    (hR' : ∀ q, R q * (R q)ᴴ = 1) :
    (unitaryFeatureGram P hP R).rank ≤ min (4 ^ (2 * n) - 2 * (4 ^ n - 1)) (3 ^ p) := by
  classical
  refine le_min ?_ ?_
  · let M : Matrix (unitarySupportIdx n) (Fin p → Fin 3) ℝ :=
      Matrix.of fun ab σ =>
        ((1 / 2 : ℝ) ^ p / (4 : ℝ) ^ n) *
          traceFeature (pauliObs ab.1.2) (featureOps p P hP R (pauliObs ab.1.1) σ)
    have hzero : ∀ (a b : Fin n → Fin 4) (σ : Fin p → Fin 3),
        ¬((a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0)) →
        traceFeature (pauliObs b) (featureOps p P hP R (pauliObs a) σ) = 0 := by
      intro a b σ hnot
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb0 => hnot (Or.inl ⟨ha, hb0⟩)
        rw [ha, pauliObs_zero_eq_one]
        obtain ⟨c, hc⟩ := featureOps_one_scalar P hP hP2 R hR' σ
        rw [hc, traceFeature_eq_inner, real_inner_smul_right, ← traceFeature_eq_inner,
          traceFeature_pauliObs_one hb, mul_zero]
      · have hb : b = 0 := by
          by_contra hbn
          exact hnot (Or.inr ⟨ha, hbn⟩)
        rw [hb, pauliObs_zero_eq_one]
        have hpa : (pauliObs a).mat.trace = 0 := pauliWord_trace_zero ha
        have htr := featureOps_trace_zero P hP hP2 R hR hpa σ
        simp only [traceFeature, HermitianMat.mat_one, Matrix.one_mul, htr, Complex.zero_re]
    have hfac : unitaryFeatureGram P hP R = Mᵀ * M := by
      ext σ τ
      simp only [unitaryFeatureGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M]
      simp_rw [traceFeature_eq_pauli (featureOps p P hP R (pauliObs _) σ), weightedTraceKernel]
      have hscale : ∀ (x y : ℝ),
          ((1 / 2 : ℝ) ^ (2 * p) / ((4 : ℝ) ^ n * (2 : ℝ) ^ n)) *
            ((1 / 2 : ℝ) ^ n * x * y) =
          (((1 / 2 : ℝ) ^ p / (4 : ℝ) ^ n) * x) * (((1 / 2 : ℝ) ^ p / (4 : ℝ) ^ n) * y) := by
        intro x y
        have hpow2 : (1 / 2 : ℝ) ^ (2 * p) = (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
          rw [two_mul, pow_add]
        have h24 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        have hinv : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
        rw [hpow2, hinv, ← h24]
        field_simp
      rw [Finset.mul_sum]
      let f : (Fin n → Fin 4) × (Fin n → Fin 4) → ℝ := fun ab =>
        (((1 / 2 : ℝ) ^ p / (4 : ℝ) ^ n) *
          traceFeature (pauliObs ab.2) (featureOps p P hP R (pauliObs ab.1) σ)) *
        (((1 / 2 : ℝ) ^ p / (4 : ℝ) ^ n) *
          traceFeature (pauliObs ab.2) (featureOps p P hP R (pauliObs ab.1) τ))
      calc ∑ a : Fin n → Fin 4,
              ((1 / 2 : ℝ) ^ (2 * p) / ((4 : ℝ) ^ n * (2 : ℝ) ^ n)) *
                ∑ b : Fin n → Fin 4,
                  (1 / 2 : ℝ) ^ n *
                    traceFeature (pauliObs b) (featureOps p P hP R (pauliObs a) σ) *
                    traceFeature (pauliObs b) (featureOps p P hP R (pauliObs a) τ)
          = ∑ ab : (Fin n → Fin 4) × (Fin n → Fin 4), f ab := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            exact hscale _ _
        _ = ∑ ab : unitarySupportIdx n, f ab.1 := by
            let s : Finset ((Fin n → Fin 4) × (Fin n → Fin 4)) :=
              Finset.univ.filter fun ab => (ab.1 = 0 ∧ ab.2 = 0) ∨ (ab.1 ≠ 0 ∧ ab.2 ≠ 0)
            have hsub : ∑ ab : unitarySupportIdx n, f ab.1 = ∑ ab ∈ s, f ab := by
              let e : unitarySupportIdx n ≃ ↥s :=
                { toFun := fun ab => ⟨ab.1, by simp [s, ab.2]⟩
                  invFun := fun ab => ⟨ab.1, (Finset.mem_filter.mp ab.2).2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact (Fintype.sum_equiv e (fun ab => f ab.1) (fun ab => f ab.1) (fun _ => rfl)).trans
                (Finset.sum_coe_sort s f)
            rw [hsub, Finset.sum_filter]
            symm
            apply Finset.sum_congr rfl; intro ab _
            split_ifs with h
            · rfl
            · simp only [f, hzero ab.1 ab.2 σ h, mul_zero, zero_mul]
    rw [hfac, ← card_unitarySupportIdx n]
    exact (Matrix.rank_mul_le _ _).trans ((min_le_right _ _).trans (Matrix.rank_le_card_height M))
  · have h3 : Fintype.card (Fin p → Fin 3) = 3 ^ p := by simp
    rw [← h3]
    exact Matrix.rank_le_card_height _

/-! ### General submodule rank bound for the state-kernel Gram matrix -/

/-- If every feature operator `featureOps p P hP R ρ0 σ` belongs to a real submodule `V`,
then the state-kernel Gram matrix `S` has rank at most `Module.finrank ℝ V`. -/
theorem stateFeatureGram_rank_le_finrank {d : Type*} [Fintype d] [DecidableEq d] {p : ℕ}
    (P : Fin p → Matrix d d ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (R : Fin p → Matrix d d ℂ) (ρ0 : HermitianMat d ℂ)
    (V : Submodule ℝ (HermitianMat d ℂ))
    (hV : ∀ σ, featureOps p P hP R ρ0 σ ∈ V) :
    (stateFeatureGram P hP R ρ0).rank ≤ Module.finrank ℝ V := by
  classical
  let e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  let M : Matrix (Fin (Module.finrank ℝ V)) (Fin p → Fin 3) ℝ :=
    Matrix.of fun k σ =>
      (1 / 2 : ℝ) ^ p * inner ℝ (e k) ⟨featureOps p P hP R ρ0 σ, hV σ⟩
  have hfac : stateFeatureGram P hP R ρ0 = Mᵀ * M := by
    ext σ τ
    simp only [stateFeatureGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M]
    have hinner : traceFeature (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ) =
        ∑ k : Fin (Module.finrank ℝ V),
          inner ℝ (e k) ⟨featureOps p P hP R ρ0 σ, hV σ⟩ *
            inner ℝ (e k) ⟨featureOps p P hP R ρ0 τ, hV τ⟩ := by
      have h1 : traceFeature (featureOps p P hP R ρ0 σ) (featureOps p P hP R ρ0 τ) =
          inner ℝ (⟨featureOps p P hP R ρ0 σ, hV σ⟩ : V) (⟨featureOps p P hP R ρ0 τ, hV τ⟩ : V) :=
        traceFeature_eq_inner _ _
      rw [h1, ← e.sum_inner_mul_inner]
      apply Finset.sum_congr rfl; intro k _
      rw [real_inner_comm (e k)]
    rw [hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have hpow : (1 / 2 : ℝ) ^ (2 * p) = (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
      rw [two_mul, pow_add]
    rw [hpow]
    ring
  rw [hfac]
  calc (Mᵀ * M).rank ≤ min Mᵀ.rank M.rank := Matrix.rank_mul_le _ _
    _ ≤ M.rank := min_le_right _ _
    _ ≤ Fintype.card (Fin (Module.finrank ℝ V)) := Matrix.rank_le_card_height M
    _ = Module.finrank ℝ V := Fintype.card_fin _

/-- Basic Section VI bound: `rank S ≤ min(3^p, 4^n)`. -/
theorem stateFeatureGram_rank_le_min {n p : ℕ} (P : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (hP : ∀ q, (P q)ᴴ = P q) (R : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (ρ0 : HermitianMat (Reg n) ℂ) :
    (stateFeatureGram P hP R ρ0).rank ≤ min (3 ^ p) (4 ^ n) :=
  le_min (stateFeatureGram_rank_le_three_pow P hP R ρ0)
    (stateFeatureGram_rank_le_four_pow P hP R ρ0)

/-! ### Refined state-kernel dimension recursion (Section VI Eq. (18), Appendix B Eq. (B3)) -/

/-- The refined upper-bound recursion `d_s^{(n, p)}` of Eq. (18) / Eq. (B3). -/
def stateDimBound (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => min (4 ^ n) (min (3 * stateDimBound n p) (4 ^ n / 2 + stateDimBound n p))

private def pauliBoolCommutes (a b : Fin 4) : Bool :=
  a == 0 || b == 0 || a == b

private theorem pauliBool_mul_comm_or_anticomm (a b : Fin 4) :
    pauliBool a * pauliBool b =
      (if pauliBoolCommutes a b then (1 : ℂ) else -1) • (pauliBool b * pauliBool a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> cases i <;> cases j <;>
    norm_num [pauliBoolCommutes, pauliBool, pauliYBool,
      Qatlib.Foundations.PureStateMath.PauliX, Qatlib.Foundations.PureStateMath.PauliZ,
      Qatlib.Foundations.PureStateMath.permMatrix, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.smul_apply, Matrix.one_apply]

private def pauliWordAntiCount {n : ℕ} (a b : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun j => !pauliBoolCommutes (a j) (b j)).card

private theorem pauliWord_mul_comm_sign {n : ℕ} (a b : Fin n → Fin 4) :
    pauliWord a * pauliWord b =
      ((-1 : ℂ) ^ pauliWordAntiCount a b) • (pauliWord b * pauliWord a) := by
  have hmul : ∀ (u v : Fin n → Fin 4) (x y : Reg n),
      (pauliWord u * pauliWord v) x y =
        ∏ j : Fin n, (pauliBool (u j) * pauliBool (v j)) (x j) (y j) := by
    intro u v x y
    simp only [Matrix.mul_apply, pauliWord]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j b => pauliBool (u j) (x j) b * pauliBool (v j) b (y j))]
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, hmul a b x y, hmul b a x y]
  have hpt : ∀ j : Fin n,
      (pauliBool (a j) * pauliBool (b j)) (x j) (y j) =
        (if pauliBoolCommutes (a j) (b j) then (1 : ℂ) else -1) *
          (pauliBool (b j) * pauliBool (a j)) (x j) (y j) := fun j => by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix Bool Bool ℂ => M (x j) (y j))
        (pauliBool_mul_comm_or_anticomm (a j) (b j))
  simp_rw [hpt, Finset.prod_mul_distrib]
  congr 1
  rw [pauliWordAntiCount]
  have hprod : ∏ j : Fin n, (if pauliBoolCommutes (a j) (b j) then (1 : ℂ) else -1) =
      ∏ j ∈ Finset.univ.filter (fun j => !pauliBoolCommutes (a j) (b j)), (-1 : ℂ) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl; intro j _
    cases pauliBoolCommutes (a j) (b j) <;> simp
  rw [hprod, Finset.prod_const]

private def pauliOtherNonzero (c : Fin 4) : Fin 4 :=
  if c == 1 then 2 else 1

private theorem pauliBoolCommutes_flip {b : Fin 4} (hb : b ≠ 0) (a : Fin 4) :
    pauliBoolCommutes (pauliProductIndex a (pauliOtherNonzero b)) b =
      !pauliBoolCommutes a b := by
  fin_cases b
  · contradiction
  all_goals fin_cases a <;> decide

private theorem pauliProductIndex_invol (a c : Fin 4) :
    pauliProductIndex (pauliProductIndex a c) c = a := by
  fin_cases a <;> fin_cases c <;> decide

private theorem card_anticommuting_paulis {n : ℕ} {b : Fin n → Fin 4} (hb : b ≠ 0) :
    (Finset.univ.filter fun a : Fin n → Fin 4 => Odd (pauliWordAntiCount a b)).card =
      4 ^ n / 2 := by
  classical
  have hex : ∃ j0 : Fin n, b j0 ≠ 0 := by
    by_contra h; push Not at h; exact hb (funext h)
  obtain ⟨j0, hj0⟩ := hex
  let flip : (Fin n → Fin 4) → (Fin n → Fin 4) :=
    fun a => Function.update a j0 (pauliProductIndex (a j0) (pauliOtherNonzero (b j0)))
  have hflip_invol : ∀ a, flip (flip a) = a := by
    intro a; ext j
    by_cases hj : j = j0
    · subst hj; simp [flip, pauliProductIndex_invol]
    · simp [flip, hj]
  have hflip_parity : ∀ a, Odd (pauliWordAntiCount (flip a) b) ↔ ¬Odd (pauliWordAntiCount a b) := by
    intro a
    have hdiff : ∀ j ≠ j0, pauliBoolCommutes (flip a j) (b j) = pauliBoolCommutes (a j) (b j) := by
      intro j hj; simp [flip, hj]
    have h0 : pauliBoolCommutes (flip a j0) (b j0) = !pauliBoolCommutes (a j0) (b j0) := by
      simp [flip, pauliBoolCommutes_flip hj0]
    let rest := (Finset.univ.erase j0).filter (fun j => !pauliBoolCommutes (a j) (b j))
    have hrest_flip : (Finset.univ.erase j0).filter (fun j => !pauliBoolCommutes (flip a j) (b j)) =
        rest := by
      ext j
      simp only [rest, Finset.mem_filter, Finset.mem_erase]
      constructor <;> rintro ⟨⟨hne, hu⟩, hc⟩
      · exact ⟨⟨hne, hu⟩, by rwa [← hdiff j hne]⟩
      · exact ⟨⟨hne, hu⟩, by rwa [hdiff j hne]⟩
    have hsplit : ∀ (f : Fin n → Bool),
        (Finset.univ.filter fun j => f j = true).card =
          ((Finset.univ.erase j0).filter fun j => f j = true).card + if f j0 then 1 else 0 := by
      intro f
      have hu : Finset.univ = insert j0 (Finset.univ.erase j0) :=
        (Finset.insert_erase (Finset.mem_univ j0)).symm
      conv_lhs => rw [hu, Finset.filter_insert]
      split_ifs with hf
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have ha_card : pauliWordAntiCount a b =
        rest.card + if !pauliBoolCommutes (a j0) (b j0) then 1 else 0 :=
      hsplit (fun j => !pauliBoolCommutes (a j) (b j))
    have hfa_card : pauliWordAntiCount (flip a) b =
        rest.card + if !pauliBoolCommutes (flip a j0) (b j0) then 1 else 0 := by
      rw [← hrest_flip]
      exact hsplit (fun j => !pauliBoolCommutes (flip a j) (b j))
    rw [ha_card, hfa_card, h0]
    cases pauliBoolCommutes (a j0) (b j0) <;> simp [Nat.odd_add]
  let S := Finset.univ.filter fun a : Fin n → Fin 4 => Odd (pauliWordAntiCount a b)
  let T := Finset.univ.filter fun a : Fin n → Fin 4 => ¬Odd (pauliWordAntiCount a b)
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun a _ => flip a) ?_ ?_ ?_
    · intro a ha
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact fun h => (hflip_parity a).mp h ha
    · intro a1 _ a2 _ h
      have := congrArg flip h
      simpa [hflip_invol] using this
    · intro y hy
      refine ⟨flip y, ?_, hflip_invol y⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hflip_parity y).mpr hy
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hb'
    simp only [S, T, Finset.mem_filter] at ha hb'
    exact hb'.2 ha.2
  have hunion : S ∪ T = Finset.univ := by
    ext a
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have htot : S.card + T.card = 4 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp
  change S.card = 4 ^ n / 2
  omega

private theorem hermitian_eq_pauli_sum {n : ℕ} (A : HermitianMat (Reg n) ℂ) :
    A = ∑ a : Fin n → Fin 4, ((1 / 2 : ℝ) ^ n * traceFeature (pauliObs a) A) • pauliObs a := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  conv_lhs => rw [word_expansion A.mat]
  apply Finset.sum_congr rfl; intro a _
  rw [HermitianMat.mat_smul, pauliCoefficient]
  have htr : (pauliWord a * A.mat).trace = (traceFeature (pauliObs a) A : ℂ) :=
    (HermitianMat.inner_eq_trace_rc (pauliObs a) A).symm
  rw [htr]
  have hc : ((1 / 2 : ℂ) ^ n * (traceFeature (pauliObs a) A : ℂ)) =
      (((1 / 2 : ℝ) ^ n * traceFeature (pauliObs a) A : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  rfl

private def conjMatLin {d : Type*} [Fintype d] [DecidableEq d] (W : Matrix d d ℂ) :
    HermitianMat d ℂ →ₗ[ℝ] HermitianMat d ℂ where
  toFun := conjMat W
  map_add' := conjMat_add W
  map_smul' := fun c A => conjMat_smul W c A

private def branchOpLin {d : Type*} [Fintype d] [DecidableEq d] (P : Matrix d d ℂ)
    (hP : Pᴴ = P) (k : Fin 3) : HermitianMat d ℂ →ₗ[ℝ] HermitianMat d ℂ where
  toFun := branchOp P hP k
  map_add' := fun A B => by
    apply HermitianMat.ext
    fin_cases k
    · simp [branchOp, branchPlus_mat, HermitianMat.mat_add, Matrix.mul_add, Matrix.add_mul]
      abel
    · simp only [branchOp, branchCross_mat, HermitianMat.mat_add, Matrix.mul_add, Matrix.add_mul]
      module
    · simp only [branchOp, branchMinus_mat, HermitianMat.mat_add, Matrix.mul_add, Matrix.add_mul]
      abel
  map_smul' := fun c A => branchOp_smul P hP k c A

private def antiSubspace {n : ℕ} (P : Matrix (Reg n) (Reg n) ℂ) :
    Submodule ℝ (HermitianMat (Reg n) ℂ) where
  carrier := {A | P * A.mat + A.mat * P = 0}
  add_mem' := fun {A B} hA hB => by
    change P * (A.mat + B.mat) + (A.mat + B.mat) * P = 0
    rw [Matrix.mul_add, Matrix.add_mul]
    calc P * A.mat + P * B.mat + (A.mat * P + B.mat * P)
        = (P * A.mat + A.mat * P) + (P * B.mat + B.mat * P) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c A hA => by
    change P * (c • A.mat) + (c • A.mat) * P = 0
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hA, smul_zero]

private theorem finrank_antiSubspace_le {n : ℕ} (b : Fin n → Fin 4) :
    Module.finrank ℝ (antiSubspace (pauliWord b)) ≤ 4 ^ n / 2 := by
  classical
  by_cases hb : b = 0
  · subst hb
    have hbot : antiSubspace (pauliWord (0 : Fin n → Fin 4)) = ⊥ := by
      rw [eq_bot_iff]
      intro A hA
      change pauliWord 0 * A.mat + A.mat * pauliWord 0 = 0 at hA
      rw [pauliWord_zero_eq_one, Matrix.one_mul, Matrix.mul_one] at hA
      apply HermitianMat.ext
      ext x y
      have hxy := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M x y) hA
      simp only [Matrix.add_apply, Matrix.zero_apply] at hxy
      change A.mat x y = 0
      have h2 : (2 : ℂ) * A.mat x y = 0 := by linear_combination hxy
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  · let S : Finset (Fin n → Fin 4) :=
      Finset.univ.filter fun a => Odd (pauliWordAntiCount a b)
    have hle : antiSubspace (pauliWord b) ≤
        Submodule.span ℝ (pauliObs '' (S : Set (Fin n → Fin 4))) := by
      intro A hA
      change pauliWord b * A.mat + A.mat * pauliWord b = 0 at hA
      have hanti : pauliWord b * A.mat * pauliWord b = -A.mat := by
        have h1 : pauliWord b * A.mat = -(A.mat * pauliWord b) := eq_neg_of_add_eq_zero_left hA
        rw [h1, neg_mul, Matrix.mul_assoc, pauliWord_mul_self, Matrix.mul_one]
      rw [hermitian_eq_pauli_sum A]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : a ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
      · have heven : Even (pauliWordAntiCount a b) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at ha
          exact ha
        have hcomm : pauliWord a * pauliWord b = pauliWord b * pauliWord a := by
          rw [pauliWord_mul_comm_sign, heven.neg_one_pow, one_smul]
        have htr0 : (pauliWord a * A.mat).trace = 0 := by
          have hneg : (pauliWord a * A.mat).trace = -(pauliWord a * A.mat).trace := by
            calc (pauliWord a * A.mat).trace
                = (pauliWord a * (pauliWord b * pauliWord b) * A.mat).trace := by
                    rw [pauliWord_mul_self, Matrix.mul_one]
              _ = ((pauliWord b * pauliWord a) * (pauliWord b * A.mat)).trace := by
                    rw [← hcomm]; simp only [Matrix.mul_assoc]
              _ = (pauliWord a * (pauliWord b * A.mat * pauliWord b)).trace := by
                    rw [Matrix.mul_assoc (pauliWord b), Matrix.trace_mul_comm (pauliWord b)]
                    simp only [Matrix.mul_assoc]
              _ = -(pauliWord a * A.mat).trace := by
                    rw [hanti, Matrix.mul_neg, Matrix.trace_neg]
          have h2 : (2 : ℂ) * (pauliWord a * A.mat).trace = 0 := by linear_combination hneg
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        have htf0 : traceFeature (pauliObs a) A = 0 := by
          rw [traceFeature, pauliObs_mat, htr0, Complex.zero_re]
        rw [htf0, mul_zero, zero_smul]
        exact Submodule.zero_mem _
    have hcard : (pauliObs '' (S : Set (Fin n → Fin 4))).toFinset.card ≤ S.card := by
      have h1 : (pauliObs '' (S : Set (Fin n → Fin 4))).toFinset = S.image pauliObs := by
        ext x; simp
      rw [h1]
      exact Finset.card_image_le
    calc Module.finrank ℝ (antiSubspace (pauliWord b))
        ≤ Module.finrank ℝ (Submodule.span ℝ (pauliObs '' (S : Set (Fin n → Fin 4)))) :=
          Submodule.finrank_mono hle
      _ ≤ (pauliObs '' (S : Set (Fin n → Fin 4))).toFinset.card := finrank_span_le_card _
      _ ≤ S.card := hcard
      _ = 4 ^ n / 2 := card_anticommuting_paulis hb

private theorem finrank_hermitian_reg (n : ℕ) :
    Module.finrank ℝ (HermitianMat (Reg n) ℂ) ≤ 4 ^ n := by
  classical
  have htop : (⊤ : Submodule ℝ (HermitianMat (Reg n) ℂ)) ≤
      Submodule.span ℝ (Set.range (pauliObs (n := n))) := by
    intro A _
    rw [hermitian_eq_pauli_sum A]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hcard : (Set.range (pauliObs (n := n))).toFinset.card ≤ Fintype.card (Fin n → Fin 4) := by
    rw [Set.toFinset_card]
    exact Fintype.card_range_le (pauliObs (n := n))
  calc Module.finrank ℝ (HermitianMat (Reg n) ℂ)
      = Module.finrank ℝ (⊤ : Submodule ℝ (HermitianMat (Reg n) ℂ)) :=
        (finrank_top ℝ _).symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (pauliObs (n := n)))) :=
        Submodule.finrank_mono htop
    _ ≤ (Set.range (pauliObs (n := n))).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin n → Fin 4) := hcard
    _ = 4 ^ n := by simp

private theorem finrank_featureSpan_le_stateDimBound {n : ℕ} :
    ∀ {p : ℕ} (w : Fin p → (Fin n → Fin 4)) (R : Fin p → Matrix (Reg n) (Reg n) ℂ)
      (ρ0 : HermitianMat (Reg n) ℂ),
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range (featureOps p (fun q => pauliWord (w q)) (fun q => word_adjoint (w q)) R ρ0))) ≤
        stateDimBound n p
  | 0, w, R, ρ0 => by
    classical
    have hcard : (Set.range (featureOps 0 (fun q => pauliWord (w q))
        (fun q => word_adjoint (w q)) R ρ0)).toFinset.card ≤ Fintype.card (Fin 0 → Fin 3) := by
      rw [Set.toFinset_card]
      exact Fintype.card_range_le _
    calc Module.finrank ℝ _
        ≤ (Set.range (featureOps 0 (fun q => pauliWord (w q))
            (fun q => word_adjoint (w q)) R ρ0)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin 0 → Fin 3) := hcard
      _ = 1 := by simp
  | p + 1, w, R, ρ0 => by
    classical
    let W : Submodule ℝ (HermitianMat (Reg n) ℂ) :=
      Submodule.span ℝ (Set.range (featureOps p
        (fun q => pauliWord (w q.castSucc)) (fun q => word_adjoint (w q.castSucc))
        (fun q => R q.castSucc) ρ0))
    have hW : Module.finrank ℝ W ≤ stateDimBound n p :=
      finrank_featureSpan_le_stateDimBound (fun q => w q.castSucc) (fun q => R q.castSucc) ρ0
    let W' : Submodule ℝ (HermitianMat (Reg n) ℂ) := W.map (conjMatLin (R (Fin.last p)))
    have hW' : Module.finrank ℝ W' ≤ stateDimBound n p :=
      (Submodule.finrank_map_le _ _).trans hW
    let b := w (Fin.last p)
    let P := pauliWord b
    have hP : Pᴴ = P := word_adjoint b
    have hP2 : P * P = 1 := pauliWord_mul_self b
    let S0 := W'.map (branchOpLin P hP 0)
    let S1 := W'.map (branchOpLin P hP 1)
    let S2 := W'.map (branchOpLin P hP 2)
    let Next := Submodule.span ℝ (Set.range (featureOps (p + 1)
      (fun q => pauliWord (w q)) (fun q => word_adjoint (w q)) R ρ0))
    have hNext_le : Next ≤ S0 ⊔ (S1 ⊔ S2) := by
      rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      have hmemW' : conjMat (R (Fin.last p))
          (featureOps p (fun q => pauliWord (w q.castSucc)) (fun q => word_adjoint (w q.castSucc))
            (fun q => R q.castSucc) ρ0 (fun q => σ q.castSucc)) ∈ W' :=
        ⟨_, Submodule.subset_span ⟨fun q => σ q.castSucc, rfl⟩, rfl⟩
      rw [featureOps]
      generalize hk : σ (Fin.last p) = k
      fin_cases k
      · exact Submodule.mem_sup_left ⟨_, hmemW', rfl⟩
      · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨_, hmemW', rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_sup_right ⟨_, hmemW', rfl⟩)
    have hS1_anti : S1 ≤ antiSubspace P := by
      rintro _ ⟨A, _, rfl⟩
      change P * (Complex.I • (A.mat * P - P * A.mat)) +
        (Complex.I • (A.mat * P - P * A.mat)) * P = 0
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        ← Matrix.mul_assoc P P, Matrix.mul_assoc A.mat P P, hP2, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc P A.mat P]
      simp
    have hS2_anti : S2 ≤ antiSubspace P := by
      rintro _ ⟨A, _, rfl⟩
      change P * (A.mat - P * A.mat * P) + (A.mat - P * A.mat * P) * P = 0
      have h1 : P * (P * A.mat * P) = A.mat * P := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
      have h2 : (P * A.mat * P) * P = P * A.mat := by
        rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
      abel
    have hsup_le : ∀ A B : Submodule ℝ (HermitianMat (Reg n) ℂ),
        Module.finrank ℝ (A ⊔ B : Submodule ℝ (HermitianMat (Reg n) ℂ)) ≤
          Module.finrank ℝ A + Module.finrank ℝ B := fun A B => by
      have h := Submodule.finrank_sup_add_finrank_inf_eq A B
      omega
    rw [stateDimBound]
    refine le_min ?_ (le_min ?_ ?_)
    · exact (Submodule.finrank_le Next).trans (finrank_hermitian_reg n)
    · calc Module.finrank ℝ Next
          ≤ Module.finrank ℝ (S0 ⊔ (S1 ⊔ S2) : Submodule ℝ (HermitianMat (Reg n) ℂ)) :=
            Submodule.finrank_mono hNext_le
        _ ≤ Module.finrank ℝ S0 + Module.finrank ℝ (S1 ⊔ S2 : Submodule ℝ (HermitianMat (Reg n) ℂ)) :=
            hsup_le _ _
        _ ≤ Module.finrank ℝ S0 + (Module.finrank ℝ S1 + Module.finrank ℝ S2) :=
            Nat.add_le_add_left (hsup_le _ _) _
        _ ≤ Module.finrank ℝ W' + (Module.finrank ℝ W' + Module.finrank ℝ W') :=
            Nat.add_le_add (Submodule.finrank_map_le _ _)
              (Nat.add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _))
        _ ≤ 3 * stateDimBound n p := by omega
    · have hle_anti : Next ≤ S0 ⊔ antiSubspace P :=
        hNext_le.trans (sup_le_sup_left (sup_le hS1_anti hS2_anti) S0)
      calc Module.finrank ℝ Next
          ≤ Module.finrank ℝ (S0 ⊔ antiSubspace P : Submodule ℝ (HermitianMat (Reg n) ℂ)) :=
            Submodule.finrank_mono hle_anti
        _ ≤ Module.finrank ℝ S0 + Module.finrank ℝ (antiSubspace P) := hsup_le _ _
        _ ≤ Module.finrank ℝ W' + 4 ^ n / 2 :=
            Nat.add_le_add (Submodule.finrank_map_le _ _) (finrank_antiSubspace_le b)
        _ ≤ 4 ^ n / 2 + stateDimBound n p := by omega

/-- Section VI, Eq. (18), and Appendix B, Eq. (B3): for an `n`-qubit ansatz with `p`
parameterized Pauli rotations `P_q = pauliWord (w q)`, the rank of the state-kernel Gram
matrix satisfies the refined recursion upper bound `d_s^{(n, p)}`. -/
theorem stateFeatureGram_rank_le_stateDimBound {n p : ℕ}
    (w : Fin p → (Fin n → Fin 4)) (R : Fin p → Matrix (Reg n) (Reg n) ℂ)
    (ρ0 : HermitianMat (Reg n) ℂ) :
    (stateFeatureGram (fun q => pauliWord (w q)) (fun q => word_adjoint (w q)) R ρ0).rank ≤
      stateDimBound n p := by
  let V : Submodule ℝ (HermitianMat (Reg n) ℂ) :=
    Submodule.span ℝ (Set.range (featureOps p (fun q => pauliWord (w q))
      (fun q => word_adjoint (w q)) R ρ0))
  exact (stateFeatureGram_rank_le_finrank _ _ R ρ0 V fun σ =>
    Submodule.subset_span ⟨σ, rfl⟩).trans (finrank_featureSpan_le_stateDimBound w R ρ0)

/-! ### Real-amplitude ansatz dimension bound (Section VI, p. 17) -/

/-- The count of `n`-qubit Pauli strings with an even number of `Y` factors equals
`∑_{j=0}^{⌊n/2⌋} C(n, 2j) 3^{n - 2j} = (4^n + 2^n) / 2`. -/
theorem realPauliCount_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * 3 ^ (n - 2 * j) =
      (4 ^ n + 2 ^ n) / 2 := by
  have hplus : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * 3 ^ (n - k)) = 4 ^ n := by
    have h := add_pow (1 : ℤ) (3 : ℤ) n
    norm_num at h
    simpa [mul_comm] using h.symm
  have hminus :
      (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * 3 ^ (n - k)) = 2 ^ n := by
    have h2 : ((-1 : ℤ) + 3) ^ n = (2 : ℤ) ^ n := by norm_num
    rw [← h2, add_pow]
    apply Finset.sum_congr rfl; intro k _
    ring
  have hsum :
      (2 : ℤ) * (∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * j) : ℤ) * 3 ^ (n - 2 * j)) =
      (4 : ℤ) ^ n + (2 : ℤ) ^ n := by
    rw [← hplus, ← hminus, ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℤ) * 3 ^ (n - k) +
          (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * 3 ^ (n - k) =
        if Even k then 2 * ((Nat.choose n k : ℤ) * 3 ^ (n - k)) else 0 := by
      intro k _
      by_cases hk : Even k
      · simp [hk, hk.neg_one_pow]; ring
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        simp [hk, hodd.neg_one_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      exact ⟨by omega, ⟨j, by omega⟩⟩
    · intro j1 _ j2 _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨j, rfl⟩ := hk.2
      exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  have hnat : 2 * (∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * 3 ^ (n - 2 * j)) =
      4 ^ n + 2 ^ n := by
    exact_mod_cast hsum
  omega

/-- Section VI, p. 17: for `n = 4` qubits, the real-amplitude upper bound is `136`. -/
theorem realPauliCount_four :
    ∑ j ∈ Finset.range (4 / 2 + 1), Nat.choose 4 (2 * j) * 3 ^ (4 - 2 * j) = 136 := by
  rw [realPauliCount_eq 4]
  norm_num

private def yCount {n : ℕ} (a : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun j => a j = 2).card

private theorem card_even_yCount (n : ℕ) :
    (Finset.univ.filter fun a : Fin n → Fin 4 => Even (yCount a)).card = (4 ^ n + 2 ^ n) / 2 := by
  classical
  have hpart : ∀ k ∈ Finset.range (n + 1),
      (Finset.univ.filter fun a : Fin n → Fin 4 => yCount a = k).card =
        Nat.choose n k * 3 ^ (n - k) := by
    intro k _
    let mapSub : (Fin n → Fin 4) → Finset (Fin n) := fun a => Finset.univ.filter fun j => a j = 2
    have hfib : (Finset.univ.filter fun a : Fin n → Fin 4 => yCount a = k).card =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter fun a : Fin n → Fin 4 => mapSub a = S).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a
        constructor
        · intro ha
          have hk : (Finset.univ.filter fun j => a j = 2).card = k := (Finset.mem_filter.mp ha).2
          exact Finset.mem_biUnion.mpr ⟨Finset.univ.filter fun j => a j = 2,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        · intro ha
          obtain ⟨S, hS, haS⟩ := Finset.mem_biUnion.mp ha
          have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
          have heq : mapSub a = S := (Finset.mem_filter.mp haS).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change (mapSub a).card = k; rw [heq]; exact hcard⟩
      · intro S1 _ S2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2
        exact hne (ha1.2.symm.trans ha2.2)
    rw [hfib]
    have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun a : Fin n → Fin 4 => mapSub a = S).card = 3 ^ (n - k) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let e : {a : Fin n → Fin 4 // mapSub a = S} ≃ ({j : Fin n // j ∉ S} → {c : Fin 4 // c ≠ 2}) :=
        { toFun := fun a j => ⟨a.1 j.1, fun h2 => by
            have hm : j.1 ∈ mapSub a.1 := by simp [mapSub, h2]
            rw [a.2] at hm
            exact j.2 hm⟩
          invFun := fun f =>
            ⟨fun j => if hj : j ∈ S then 2 else (f ⟨j, hj⟩).1, by
              ext j
              simp only [mapSub, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with hj
              · simp [hj]
              · exact iff_of_false (f ⟨j, hj⟩).2 hj⟩
          left_inv := fun a => by
            ext j
            by_cases hj : j ∈ S
            · have ha2 : a.1 j = 2 := by
                have hm : j ∈ mapSub a.1 := a.2.symm ▸ hj
                simpa [mapSub] using hm
              simp [hj, ha2]
            · simp [hj]
          right_inv := fun f => by
            ext j
            simp [j.2] }
      have h1 := Fintype.card_congr e
      rw [Fintype.card_subtype] at h1
      rw [h1, Fintype.card_fun]
      have hc3 : Fintype.card {c : Fin 4 // c ≠ 2} = 3 := by decide
      have hcS : Fintype.card {j : Fin n // j ∉ S} = n - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
      rw [hc3, hcS]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbi : (Finset.univ.filter fun a : Fin n → Fin 4 => Even (yCount a)) =
      (Finset.range (n / 2 + 1)).biUnion
        (fun j => Finset.univ.filter fun a : Fin n → Fin 4 => yCount a = 2 * j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      have hle : yCount a ≤ n := by
        simpa [yCount] using Finset.card_le_univ (Finset.univ.filter fun i => a i = 2)
      exact ⟨j, by omega, by omega⟩
    · rintro ⟨j, _, hj⟩
      exact ⟨j, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun j hj => hpart (2 * j) (by simp only [Finset.mem_range] at hj ⊢; omega)]
    exact realPauliCount_eq n
  · intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter] at ha1 ha2
    omega

/-- The real submodule of Hermitian matrices with purely real entries (`Im = 0`). -/
def realHermitianSubmodule (n : ℕ) : Submodule ℝ (HermitianMat (Reg n) ℂ) where
  carrier := {A | ∀ x y, (A.mat x y).im = 0}
  add_mem' := fun {A B} hA hB x y => by
    have h1 : (A.mat x y).im = 0 := hA x y
    have h2 : (B.mat x y).im = 0 := hB x y
    change (A.mat x y + B.mat x y).im = 0
    rw [Complex.add_im, h1, h2, add_zero]
  zero_mem' := fun x y => by simp
  smul_mem' := fun c A hA x y => by
    have h1 : (A.mat x y).im = 0 := hA x y
    change ((c : ℂ) * A.mat x y).im = 0
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h1]
    ring

private theorem pauliBool_conj_entry (c : Fin 4) (x y : Bool) :
    star (pauliBool c x y) = (if c = 2 then (-1 : ℂ) else 1) * pauliBool c x y := by
  fin_cases c <;> cases x <;> cases y <;>
    simp [pauliBool, pauliYBool, Qatlib.Foundations.PureStateMath.PauliX,
      Qatlib.Foundations.PureStateMath.PauliZ, Qatlib.Foundations.PureStateMath.permMatrix]

private theorem pauliWord_conj_entry {n : ℕ} (a : Fin n → Fin 4) (x y : Reg n) :
    star (pauliWord a x y) = ((-1 : ℂ) ^ yCount a) * pauliWord a x y := by
  simp only [pauliWord, star_prod, pauliBool_conj_entry, Finset.prod_mul_distrib]
  congr 1
  rw [yCount, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private theorem finrank_realHermitianSubmodule_le (n : ℕ) :
    Module.finrank ℝ (realHermitianSubmodule n) ≤ (4 ^ n + 2 ^ n) / 2 := by
  classical
  let S : Finset (Fin n → Fin 4) := Finset.univ.filter fun a => Even (yCount a)
  have hle : realHermitianSubmodule n ≤
      Submodule.span ℝ (pauliObs '' (S : Set (Fin n → Fin 4))) := by
    intro A hA
    rw [hermitian_eq_pauli_sum A]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : a ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · have hodd : Odd (yCount a) := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd] at ha
        exact ha
      have hre0 : traceFeature (pauliObs a) A = 0 := by
        have hconj : star ((pauliWord a * A.mat).trace) = -(pauliWord a * A.mat).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul,
            pauliWord_conj_entry, hodd.neg_one_pow, neg_one_mul, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          have hAy : star (A.mat y x) = A.mat y x := by
            rw [RCLike.star_def, Complex.conj_eq_iff_im]
            exact hA y x
          rw [hAy]
          ring
        have hre_neg : ((pauliWord a * A.mat).trace).re = -((pauliWord a * A.mat).trace).re := by
          have := congrArg Complex.re hconj
          simpa [RCLike.star_def] using this
        change ((pauliWord a * A.mat).trace).re = 0
        linarith
      rw [hre0, mul_zero, zero_smul]
      exact Submodule.zero_mem _
  have hcard : (pauliObs '' (S : Set (Fin n → Fin 4))).toFinset.card ≤ S.card := by
    have h1 : (pauliObs '' (S : Set (Fin n → Fin 4))).toFinset = S.image pauliObs := by
      ext x; simp
    rw [h1]
    exact Finset.card_image_le
  calc Module.finrank ℝ (realHermitianSubmodule n)
      ≤ Module.finrank ℝ (Submodule.span ℝ (pauliObs '' (S : Set (Fin n → Fin 4)))) :=
        Submodule.finrank_mono hle
    _ ≤ (pauliObs '' (S : Set (Fin n → Fin 4))).toFinset.card := finrank_span_le_card _
    _ ≤ S.card := hcard
    _ = (4 ^ n + 2 ^ n) / 2 := card_even_yCount n

private theorem featureOps_mem_realHermitian {n p : ℕ}
    (P : Fin p → Matrix (Reg n) (Reg n) ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (hP_imag : ∀ q x y, (P q x y).re = 0)
    (R : Fin p → Matrix (Reg n) (Reg n) ℂ) (hR_real : ∀ q x y, (R q x y).im = 0)
    {ρ0 : HermitianMat (Reg n) ℂ} (hρ_real : ρ0 ∈ realHermitianSubmodule n)
    (σ : Fin p → Fin 3) :
    featureOps p P hP R ρ0 σ ∈ realHermitianSubmodule n := by
  induction p with
  | zero => simpa [featureOps] using hρ_real
  | succ p ih =>
    have hprev := ih (fun q => P q.castSucc) (fun q => hP q.castSucc)
      (fun q => hP_imag q.castSucc) (fun q => R q.castSucc) (fun q => hR_real q.castSucc)
      (fun q => σ q.castSucc)
    set B := conjMat (R (Fin.last p))
      (featureOps p (fun q => P q.castSucc) (fun q => hP q.castSucc)
        (fun q => R q.castSucc) ρ0 (fun q => σ q.castSucc))
    have hB : B ∈ realHermitianSubmodule n := by
      intro x y
      simp only [B, conjMat_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum,
        Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      apply Finset.sum_eq_zero; intro a _
      have hRa := hR_real (Fin.last p) y a
      rw [hRa, neg_zero, mul_zero, zero_add]
      have h1 : (∑ x_1,
          ((R (Fin.last p) x x_1).re *
            ((featureOps p (fun q => P q.castSucc) (fun q => hP q.castSucc)
              (fun q => R q.castSucc) ρ0 (fun q => σ q.castSucc)).mat x_1 a).im +
          (R (Fin.last p) x x_1).im *
            ((featureOps p (fun q => P q.castSucc) (fun q => hP q.castSucc)
              (fun q => R q.castSucc) ρ0 (fun q => σ q.castSucc)).mat x_1 a).re)) = 0 := by
        apply Finset.sum_eq_zero; intro c _
        rw [hR_real (Fin.last p) x c, hprev c a]
        ring
      rw [h1, zero_mul]
    rw [featureOps]
    have hPBP : ∀ x y, ((P (Fin.last p) * B.mat * P (Fin.last p)) x y).im = 0 := by
      intro x y
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im]
      apply Finset.sum_eq_zero; intro a _
      rw [hP_imag (Fin.last p) a y, mul_zero, add_zero]
      have h1 : (∑ c, P (Fin.last p) x c * B.mat c a).re = 0 := by
        rw [Complex.re_sum]
        apply Finset.sum_eq_zero; intro c _
        rw [Complex.mul_re, hP_imag (Fin.last p) x c, hB c a]
        ring
      rw [h1, zero_mul]
    generalize hk : σ (Fin.last p) = k
    fin_cases k
    · intro x y
      change ((B.mat + P (Fin.last p) * B.mat * P (Fin.last p)) x y).im = 0
      rw [Matrix.add_apply, Complex.add_im, hB x y, hPBP x y, add_zero]
    · intro x y
      change ((Complex.I • (B.mat * P (Fin.last p) - P (Fin.last p) * B.mat)) x y).im = 0
      rw [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, zero_add, one_mul, Matrix.sub_apply, Complex.sub_re]
      have hBP : ((B.mat * P (Fin.last p)) x y).re = 0 := by
        rw [Matrix.mul_apply, Complex.re_sum]
        apply Finset.sum_eq_zero; intro c _
        rw [Complex.mul_re, hB x c, hP_imag (Fin.last p) c y]
        ring
      have hPB : ((P (Fin.last p) * B.mat) x y).re = 0 := by
        rw [Matrix.mul_apply, Complex.re_sum]
        apply Finset.sum_eq_zero; intro c _
        rw [Complex.mul_re, hP_imag (Fin.last p) x c, hB c y]
        ring
      rw [hBP, hPB, sub_self]
    · intro x y
      change ((B.mat - P (Fin.last p) * B.mat * P (Fin.last p)) x y).im = 0
      rw [Matrix.sub_apply, Complex.sub_im, hB x y, hPBP x y, sub_self]

/-- Section VI, p. 17: for a real-amplitude ansatz (real initial state `ρ0`, real fixed
unitaries `R_q`, and purely imaginary Hermitian generators `P_q` such as `R_Y` rotations),
the state-kernel feature-space dimension is bounded by `(4^n + 2^n) / 2`. -/
theorem stateFeatureGram_rank_le_real_bound {n p : ℕ}
    (P : Fin p → Matrix (Reg n) (Reg n) ℂ) (hP : ∀ q, (P q)ᴴ = P q)
    (hP_imag : ∀ q x y, (P q x y).re = 0)
    (R : Fin p → Matrix (Reg n) (Reg n) ℂ) (hR_real : ∀ q x y, (R q x y).im = 0)
    {ρ0 : HermitianMat (Reg n) ℂ} (hρ_real : ρ0 ∈ realHermitianSubmodule n) :
    (stateFeatureGram P hP R ρ0).rank ≤ (4 ^ n + 2 ^ n) / 2 :=
  (stateFeatureGram_rank_le_finrank P hP R ρ0 (realHermitianSubmodule n)
    (featureOps_mem_realHermitian P hP hP_imag R hR_real hρ_real)).trans
    (finrank_realHermitianSubmodule_le n)

/-! ### Appendix A / Section VIII A mean-energy trace normalization audit (`e001`) -/

/-- Appendix A, p. 27, and Section VIII A, p. 19: `Tr(R† H R (I / 2^n)) = Tr(H) / 2^n`,
and at `n = 1, H = I` this equals `1 ≠ 2 = Tr(I)`, witnessing the omitted `1 / 2^n`
factor in the printed equations `Tr(R† H R I / 2^n) = Tr(H)` and `H' = H - Tr(H) I`. -/
theorem mean_energy_trace_normalization_audit {n : ℕ}
    (H : Matrix (Reg n) (Reg n) ℂ) {Rlast : Matrix (Reg n) (Reg n) ℂ}
    (hRlast : Rlast * Rlastᴴ = 1) :
    (Rlastᴴ * H * Rlast * (((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ))).trace =
      H.trace / (2 : ℂ) ^ n ∧
    ((1 : Matrix (Reg 1) (Reg 1) ℂ) * (((1 / 2 : ℂ) ^ 1) • (1 : Matrix (Reg 1) (Reg 1) ℂ))).trace ≠
      (1 : Matrix (Reg 1) (Reg 1) ℂ).trace := by
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc Rlastᴴ, Matrix.trace_mul_comm Rlastᴴ, Matrix.mul_assoc H Rlast Rlastᴴ,
      hRlast, Matrix.mul_one, one_div, inv_pow, div_eq_inv_mul]
  · simp [Matrix.trace, Matrix.diag_apply, Reg]

end

end QatlibQuantumMachineLearning.Papers.KernSurrVQE23
