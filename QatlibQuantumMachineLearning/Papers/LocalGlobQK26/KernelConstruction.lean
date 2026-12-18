module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.TraceForm
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local–Global Quantum Kernel Construction (`LocalGlobQK26`, Part 1)

Formalizes Section 3.1–3.3 (Definition 3.1, Eqs. (4)–(10)) and Appendix G (Eqs. (37)–(44)) of
Joachim Tomasi, Sandrine Anthoine, and Hachem Kadri,
*Benign Overfitting with Quantum Kernels* (`arXiv:2503.17020v2`):

* Definition 3.1 & Eqs. (4)–(6): Local, global, and weighted Local–Global quantum kernels from
  partial-trace initialization `ρ_init^L = L_s ⊗ (2^{-(t-s)} I_{t-s})`, with the exact partial-trace
  readout identity `k_L(x, z) = 2^{-(t-s)} Tr(σ̃_{x,z} L_s)`.
* Section 3.2 & Eqs. (7)–(8): Separable global encoding `U(x) = V_s(x)^{⊗ q}` (`t = q s`),
  proving `k_L(x, z) = 2^{-(t-s)} k_B(x, z)`, `k_G(x, z) = k_B(x, z)^q`,
  `k_LG(x, z) = (w_L / 2^{t-s}) k_B(x, z) + w_G k_B(x, z)^q`, and positive semidefiniteness of the
  induced Gram matrices.
* Section 3.3 & Eqs. (9)–(10): Fully quantum `(q s)`-qubit observable realization
  `Tr(σ̃_{x,z}^{⊗ q} O_LG) = k_LG(x, z)` and exact equivalence with the `s`-qubit hybrid protocol
  plus classical polynomial postprocessing, establishing the qubit reduction from `q s` to `s`.
* Appendix G & Eqs. (37)–(44): Enlarged `(t + 1)`-qubit control-register embedding
  `W(x) = I_2 ⊗ U(x)`, `ρ_init^{LG} = √w_L |0⟩⟨0| ⊗ ρ_init^L + √w_G |1⟩⟨1| ⊗ ρ_init^G` realizing
  `k_LG` as a single unitary quantum embedding kernel `Tr(ρ_x^{LG} ρ_z^{LG})`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23 (traceFeature)

namespace QatlibQuantumMachineLearning.Papers.LocalGlobQK26

noncomputable section

/-! ## Section 1: Tensor Powers of Matrices, Hermitian Operators, and Quantum States -/

/-- The `q`-fold tensor power `A^{⊗ q}` acting on `(Fin q → d)`. -/
def tensorPowMat {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (A : Matrix d d ℂ) : Matrix (Fin q → d) (Fin q → d) ℂ :=
  Matrix.of fun x y => ∏ i : Fin q, A (x i) (y i)

private lemma tensorPowMat_apply {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (A : Matrix d d ℂ) (x y : Fin q → d) :
    tensorPowMat q A x y = ∏ i : Fin q, A (x i) (y i) := rfl

private lemma tensorPowMat_one {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ) :
    tensorPowMat q (1 : Matrix d d ℂ) = 1 := by
  ext x y
  simp only [tensorPowMat_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private lemma tensorPowMat_conjTranspose {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (A : Matrix d d ℂ) :
    (tensorPowMat q A)ᴴ = tensorPowMat q Aᴴ := by
  ext x y
  simp [tensorPowMat_apply, Matrix.conjTranspose_apply]

private lemma tensorPowMat_mul {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (A B : Matrix d d ℂ) :
    tensorPowMat q A * tensorPowMat q B = tensorPowMat q (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, tensorPowMat_apply]
  calc
    ∑ z : Fin q → d, (∏ i : Fin q, A (x i) (z i)) * ∏ i : Fin q, B (z i) (y i)
      = ∑ z : Fin q → d, ∏ i : Fin q, (A (x i) (z i) * B (z i) (y i)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin q, ∑ u : d, A (x i) u * B u (y i) := by
          exact (Fintype.prod_sum (fun (i : Fin q) (u : d) => A (x i) u * B u (y i))).symm

private lemma tensorPowMat_trace {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (A : Matrix d d ℂ) :
    (tensorPowMat q A).trace = A.trace ^ q := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPowMat_apply]
  calc
    ∑ x : Fin q → d, ∏ i : Fin q, A (x i) (x i)
      = ∏ _i : Fin q, ∑ u : d, A u u :=
          (Fintype.prod_sum (fun (_i : Fin q) (u : d) => A u u)).symm
    _ = (∑ u : d, A u u) ^ q := by simp

private lemma tensorPowMat_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    tensorPowMat q U ∈ Matrix.unitaryGroup (Fin q → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  change Uᴴ * U = 1 at hU
  change (tensorPowMat q U)ᴴ * tensorPowMat q U = 1
  rw [tensorPowMat_conjTranspose, tensorPowMat_mul, hU, tensorPowMat_one]

/-- The `q`-fold tensor power of a Hermitian operator. -/
def tensorPowHerm {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (A : HermitianMat d ℂ) : HermitianMat (Fin q → d) ℂ :=
  ⟨tensorPowMat q A.mat, by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mp ?_
    ext x y
    simp only [Matrix.conjTranspose_apply, tensorPowMat, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := congrArg (fun M : Matrix d d ℂ => M (x i) (y i)) A.H
    simpa [Matrix.conjTranspose_apply] using h⟩

/-- The `q`-fold tensor power of a density matrix `ρ^{⊗ q}`. -/
def tensorPowState {d : Type*} [Fintype d] [DecidableEq d] (q : ℕ)
    (ρ : MState d) : MState (Fin q → d) where
  M := tensorPowHerm q ρ.M
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr ?_
    change (tensorPowMat q ρ.m).PosSemidef
    induction q with
    | zero =>
        have h1 : tensorPowMat 0 ρ.m = (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) := by
          ext x y
          have hxy : x = y := Subsingleton.elim x y
          subst hxy
          simp [tensorPowMat]
        rw [h1]
        exact Matrix.PosSemidef.one
    | succ k ih =>
        let e : (Fin (k + 1) → d) → d × (Fin k → d) := fun f => (f 0, fun i => f i.succ)
        have hsub : tensorPowMat (k + 1) ρ.m = (ρ.m ⊗ₖ tensorPowMat k ρ.m).submatrix e e := by
          ext x y
          simp only [tensorPowMat, Matrix.of_apply, Matrix.submatrix_apply,
            Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
        rw [hsub]
        exact (ρ.psd.kronecker ih).submatrix e
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (tensorPowMat q ρ.m).trace.re = 1
    have htr : (tensorPowMat q ρ.m).trace = ρ.m.trace ^ q := by
      simp only [Matrix.trace, Matrix.diag_apply, tensorPowMat, Matrix.of_apply]
      calc
        ∑ x : Fin q → d, ∏ i : Fin q, ρ.m (x i) (x i)
          = ∏ _i : Fin q, ∑ u : d, ρ.m u u :=
              (Fintype.prod_sum (fun (_i : Fin q) (u : d) => ρ.m u u)).symm
        _ = (∑ u : d, ρ.m u u) ^ q := by simp
    rw [htr, ρ.tr', one_pow, Complex.one_re]

/-- Unitary conjugation `ρ ↦ U ρ U†` preserving `MState`. -/
def unitaryEncode {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) : MState d where
  M := (⟨U * ρ.m * Uᴴ, by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mp ?_
    change (U * ρ.m * Uᴴ)ᴴ = U * ρ.m * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ρ.Hermitian, Matrix.mul_assoc]⟩ : HermitianMat d ℂ)
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr ?_
    change (U * ρ.m * Uᴴ).PosSemidef
    exact ρ.psd.mul_mul_conjTranspose_same U
  tr := by
    change (U * ρ.m * Uᴴ).trace.re = 1
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    calc
      (U * ρ.m * Uᴴ).trace.re = (Uᴴ * (U * ρ.m)).trace.re := by rw [Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * ρ.m).trace.re := by rw [Matrix.mul_assoc]
      _ = ρ.m.trace.re := by rw [hU', Matrix.one_mul]
      _ = 1 := by rw [ρ.tr', Complex.one_re]

private lemma unitaryEncode_m {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) :
    (unitaryEncode U hU ρ).m = U * ρ.m * Uᴴ := rfl

private lemma trace_kron_mul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (A C : Matrix d₁ d₁ ℂ) (B D : Matrix d₂ d₂ ℂ) :
    ((A ⊗ₖ B) * (C ⊗ₖ D)).trace = (A * C).trace * (B * D).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private lemma traceFeature_mState_eq_re {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) :
    traceFeature ρ.M σ.M = (ρ.m * σ.m).trace.re := rfl

private lemma trace_mul_self_real {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) :
    (A.mat * B.mat).trace = (traceFeature A B : ℂ) :=
  (HermitianMat.inner_eq_trace_rc A B).symm

private lemma traceFeature_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) : 0 ≤ traceFeature ρ.M σ.M := by
  have h := MState.exp_val_nonneg ρ σ.nonneg
  simpa [MState.exp_val, traceFeature, HermitianMat.inner_eq_re_trace] using h

private lemma traceFeature_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) : traceFeature ρ.M σ.M ≤ 1 := by
  have h := MState.exp_val_le_one ρ σ.le_one
  simpa [MState.exp_val, traceFeature, HermitianMat.inner_eq_re_trace] using h

private lemma kron_mem_unitaryGroup {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {U₁ : Matrix d₁ d₁ ℂ} {U₂ : Matrix d₂ d₂ ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup d₁ ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup d₂ ℂ) :
    U₁ ⊗ₖ U₂ ∈ Matrix.unitaryGroup (d₁ × d₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU₁ hU₂ ⊢
  change U₁ᴴ * U₁ = 1 at hU₁
  change U₂ᴴ * U₂ = 1 at hU₂
  change (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁, hU₂,
    Matrix.one_kronecker_one]

private lemma unitaryEncode_kron_prod {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {U₁ : Matrix d₁ d₁ ℂ} {U₂ : Matrix d₂ d₂ ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup d₁ ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup d₂ ℂ)
    (ρ₁ : MState d₁) (ρ₂ : MState d₂) :
    unitaryEncode (U₁ ⊗ₖ U₂) (kron_mem_unitaryGroup hU₁ hU₂) (ρ₁ ⊗ᴹ ρ₂) =
      (unitaryEncode U₁ hU₁ ρ₁) ⊗ᴹ (unitaryEncode U₂ hU₂ ρ₂) := by
  apply MState.ext_m
  change (U₁ ⊗ₖ U₂) * (ρ₁.m ⊗ₖ ρ₂.m) * (U₁ ⊗ₖ U₂)ᴴ =
    (U₁ * ρ₁.m * U₁ᴴ) ⊗ₖ (U₂ * ρ₂.m * U₂ᴴ)
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private lemma uniform_m_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    (MState.uniform : MState d).m = ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) := by
  ext i j
  have hdiag : (MState.uniform : MState d).m i j =
      Matrix.diagonal (fun k : d => ((ProbDistribution.uniform k : ℝ) : ℂ)) i j := rfl
  rw [hdiag, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one]
    have hval : (ProbDistribution.uniform i : ℝ) = (Fintype.card d : ℝ)⁻¹ := by
      change (1 : ℝ) / (Fintype.card d : ℝ) = _
      rw [one_div]
    rw [hval, Complex.ofReal_inv, Complex.ofReal_natCast]
  · simp [hij]

private lemma unitaryEncode_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    unitaryEncode U hU (MState.uniform : MState d) = MState.uniform := by
  apply MState.ext_m
  rw [unitaryEncode_m, uniform_m_eq]
  have hU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  calc
    U * ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) * Uᴴ
      = (Fintype.card d : ℂ)⁻¹ • (U * 1 * Uᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (Fintype.card d : ℂ)⁻¹ • (U * Uᴴ) := by rw [Matrix.mul_one]
    _ = (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ) := by rw [hU']

private lemma trace_uniform_mul_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    traceFeature (MState.uniform : MState d).M (MState.uniform : MState d).M =
      (Fintype.card d : ℝ)⁻¹ := by
  rw [traceFeature_mState_eq_re, uniform_m_eq]
  have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr : (((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) *
      ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ))).trace = (Fintype.card d : ℂ)⁻¹ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    field_simp [hcard]
  rw [htr]
  simp

private lemma trace_mul_kron_one {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (σ : MState (d₁ × d₂)) (A : Matrix d₁ d₁ ℂ) :
    (σ.m * (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ))).trace = (σ.traceRight.m * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  change ∑ x : d₁, ∑ y : d₂, ∑ a : d₁, ∑ b : d₂,
      σ.m (x, y) (a, b) * (A a x * if b = y then (1 : ℂ) else 0) =
    ∑ x : d₁, ∑ a : d₁, (∑ y : d₂, σ.m (x, y) (a, y)) * A a x
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    ∑ y : d₂, ∑ a : d₁, ∑ b : d₂,
        σ.m (x, y) (a, b) * (A a x * if b = y then (1 : ℂ) else 0)
      = ∑ y : d₂, ∑ a : d₁, σ.m (x, y) (a, y) * A a x := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
          simp
    _ = ∑ a : d₁, ∑ y : d₂, σ.m (x, y) (a, y) * A a x := Finset.sum_comm
    _ = ∑ a : d₁, (∑ y : d₂, σ.m (x, y) (a, y)) * A a x := by
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul ..).symm

/-! ## Section 2: Definition 3.1 & Eqs. (4)–(6) — Local, Global, and Local–Global Kernels -/

/-- Local initial state `ρ_init^L = L_s ⊗ (1 / dim_R) I_R` (Eq. (5)). -/
def localInitState {dL dR : Type*} [Fintype dL] [Fintype dR] [DecidableEq dL] [DecidableEq dR]
    [Nonempty dR] (L : MState dL) : MState (dL × dR) :=
  L ⊗ᴹ (MState.uniform : MState dR)

/-- The local quantum feature map `ρ_x^L = U(x) (L_s ⊗ (1 / dim_R) I_R) U(x)†` (Def. 3.1). -/
def localFeatureState {ι dL dR : Type*} [Fintype dL] [Fintype dR] [DecidableEq dL] [DecidableEq dR]
    [Nonempty dR] (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ) (L : MState dL) (x : ι) :
    MState (dL × dR) :=
  unitaryEncode (U x) (hU x) (localInitState L)

/-- The global quantum feature map `ρ_x^G = U(x) G_t U(x)†` (Def. 3.1). -/
def globalFeatureState {ι d : Type*} [Fintype d] [DecidableEq d]
    (U : ι → Matrix d d ℂ) (hU : ∀ x, U x ∈ Matrix.unitaryGroup d ℂ) (G : MState d) (x : ι) :
    MState d :=
  unitaryEncode (U x) (hU x) G

/-- The local quantum kernel `k_L(x, z) = Tr(ρ_x^L ρ_z^L)` (Def. 3.1). -/
def localKernel {ι dL dR : Type*} [Fintype dL] [Fintype dR] [DecidableEq dL] [DecidableEq dR]
    [Nonempty dR] (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ) (L : MState dL) (x z : ι) : ℝ :=
  traceFeature (localFeatureState U hU L x).M (localFeatureState U hU L z).M

/-- The global quantum kernel `k_G(x, z) = Tr(ρ_x^G ρ_z^G)` (Def. 3.1). -/
def globalKernel {ι d : Type*} [Fintype d] [DecidableEq d]
    (U : ι → Matrix d d ℂ) (hU : ∀ x, U x ∈ Matrix.unitaryGroup d ℂ) (G : MState d)
    (x z : ι) : ℝ :=
  traceFeature (globalFeatureState U hU G x).M (globalFeatureState U hU G z).M

/-- The Local–Global quantum kernel `k_LG(x, z) = w_L k_L(x, z) + w_G k_G(x, z)` (Eq. (4)). -/
def localGlobalKernel {ι dL dR : Type*} [Fintype dL] [Fintype dR] [DecidableEq dL] [DecidableEq dR]
    [Nonempty dR] (wL wG : ℝ) (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ)
    (L : MState dL) (G : MState (dL × dR)) (x z : ι) : ℝ :=
  wL * localKernel U hU L x z + wG * globalKernel U hU G x z

/-- The inversion-test state `σ_{x,z} = U(z)† U(x) ρ_init^L U(x)† U(z)` used in Eq. (6). -/
def inversionLocalState {ι dL dR : Type*} [Fintype dL] [Fintype dR] [DecidableEq dL] [DecidableEq dR]
    [Nonempty dR] (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ) (L : MState dL) (x z : ι) :
    MState (dL × dR) :=
  unitaryEncode ((U z)ᴴ * U x)
    (Submonoid.mul_mem _ (by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hU z)) (hU x))
    (localInitState L)

/-- **Eq. (6)**: Cyclicity of trace and partial-trace duality express the local kernel as
`k_L(x, z) = (dim_R)⁻¹ Tr(Tr_R(σ_{x,z}) L_s)` (for `dR = Reg (t - s)`, `(dim_R)⁻¹ = 2^{-(t-s)}`). -/
theorem localKernel_eq_partialTrace {ι dL dR : Type*} [Fintype dL] [Fintype dR]
    [DecidableEq dL] [DecidableEq dR] [Nonempty dR]
    (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ) (L : MState dL) (x z : ι) :
    localKernel U hU L x z =
      (Fintype.card dR : ℝ)⁻¹ * traceFeature (inversionLocalState U hU L x z).traceRight.M L.M := by
  have hcyc : ((localFeatureState U hU L x).m * (localFeatureState U hU L z).m).trace =
      ((inversionLocalState U hU L x z).m * (localInitState L).m).trace := by
    change (U x * (localInitState L).m * (U x)ᴴ * (U z * (localInitState L).m * (U z)ᴴ)).trace =
      (((U z)ᴴ * U x) * (localInitState L).m * ((U z)ᴴ * U x)ᴴ * (localInitState L).m).trace
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (U x * (localInitState L).m * (U x)ᴴ * (U z * (localInitState L).m * (U z)ᴴ)).trace
        = ((U x * (localInitState L).m * (U x)ᴴ * U z * (localInitState L).m) * (U z)ᴴ).trace := by
            simp [Matrix.mul_assoc]
      _ = ((U z)ᴴ * (U x * (localInitState L).m * (U x)ᴴ * U z * (localInitState L).m)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((U z)ᴴ * U x * (localInitState L).m * ((U x)ᴴ * U z) * (localInitState L).m).trace := by
            simp [Matrix.mul_assoc]
  have hinit : (localInitState L).m = ((Fintype.card dR : ℂ)⁻¹) • (L.m ⊗ₖ (1 : Matrix dR dR ℂ)) := by
    change L.m ⊗ₖ (MState.uniform : MState dR).m = _
    rw [uniform_m_eq]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply]
    ring
  have hptr : ((inversionLocalState U hU L x z).m * (localInitState L).m).trace =
      ((Fintype.card dR : ℂ)⁻¹) * ((inversionLocalState U hU L x z).traceRight.m * L.m).trace := by
    rw [hinit, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_kron_one]
  change ((localFeatureState U hU L x).m * (localFeatureState U hU L z).m).trace.re = _
  rw [hcyc, hptr, Complex.mul_re]
  have hre : ((Fintype.card dR : ℂ)⁻¹).re = (Fintype.card dR : ℝ)⁻¹ := by simp
  have him : ((Fintype.card dR : ℂ)⁻¹).im = 0 := by simp
  rw [hre, him, zero_mul, sub_zero]
  rfl

/-- **Eq. (6) on qubit registers (`Reg s × Reg r`)**: the scaling factor is `2^{-r}`. -/
theorem localKernel_eq_partialTrace_reg {ι : Type*} {s r : ℕ}
    (U : ι → Matrix (Reg s × Reg r) (Reg s × Reg r) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg s × Reg r) ℂ) (L : MState (Reg s)) (x z : ι) :
    localKernel U hU L x z =
      ((2 : ℝ) ^ r)⁻¹ * traceFeature (inversionLocalState U hU L x z).traceRight.M L.M := by
  simpa [Reg, Fintype.card_pi, Fintype.card_bool] using localKernel_eq_partialTrace U hU L x z

/-! ## Section 3: Section 3.2 & Eqs. (7)–(8) — Separable Global Encoding -/

/-- Base quantum kernel on `s` qubits: `k_B(x, z) = Tr(ρ̃_x^L ρ̃_z^L)` (Eq. (7)). -/
def baseKernel {ι d : Type*} [Fintype d] [DecidableEq d]
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (L : MState d)
    (x z : ι) : ℝ :=
  traceFeature (unitaryEncode (V x) (hV x) L).M (unitaryEncode (V z) (hV z) L).M

/-- **Eq. (7)**: For a pure base state `L = |ψ⟩⟨ψ|`, the base kernel equals the squared fidelity
`|⟨ψ|V(z)† V(x)|ψ⟩|²`. -/
theorem baseKernel_pure_eq_fidelity {ι d : Type*} [Fintype d] [DecidableEq d]
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (ψ : Ket d) (x z : ι) :
    baseKernel V hV (MState.pure ψ) x z =
      ‖star (V z *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ)‖ ^ 2 := by
  have hmul : ∀ (W : Matrix d d ℂ) (i j : d),
      (W * (MState.pure ψ).m * Wᴴ) i j = (W *ᵥ ψ) i * star ((W *ᵥ ψ) j) := by
    intro W i j
    simp only [Matrix.mul_apply, MState.pure_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    calc
      ∑ a : d, (∑ b : d, W i b * (ψ b * star (ψ a))) * star (W j a)
        = ∑ a : d, ∑ b : d, W i b * ψ b * (star (W j a) * star (ψ a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : d, ∑ a : d, W i b * ψ b * (star (W j a) * star (ψ a)) := Finset.sum_comm
      _ = ∑ b : d, W i b * ψ b * ∑ a : d, star (W j a) * star (ψ a) := by
            refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
      _ = (∑ b : d, W i b * ψ b) * ∑ a : d, star (W j a) * star (ψ a) := (Finset.sum_mul ..).symm
  have htr : ((unitaryEncode (V x) (hV x) (MState.pure ψ)).m *
      (unitaryEncode (V z) (hV z) (MState.pure ψ)).m).trace =
      ((star (V z *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ)) * star (star (V z *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ))) := by
    rw [unitaryEncode_m, unitaryEncode_m]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hmul]
    calc
      ∑ i : d, ∑ k : d, ((V x *ᵥ ψ) i * star ((V x *ᵥ ψ) k)) *
          ((V z *ᵥ ψ) k * star ((V z *ᵥ ψ) i))
        = (∑ i : d, star ((V z *ᵥ ψ) i) * (V x *ᵥ ψ) i) *
            ∑ k : d, star ((V x *ᵥ ψ) k) * (V z *ᵥ ψ) k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (star (V z *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ)) * star (star (V z *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ)) := by
            congr 1
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  change ((unitaryEncode (V x) (hV x) (MState.pure ψ)).m *
      (unitaryEncode (V z) (hV z) (MState.pure ψ)).m).trace.re = _
  rw [htr]
  have hre : ∀ c : ℂ, (c * star c).re = ‖c‖ ^ 2 := fun c => by
    change (c * (starRingEnd ℂ) c).re = ‖c‖ ^ 2
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hre _

/-- Base kernel values lie in `[0, 1]`, and equal `1` on the diagonal for pure states. -/
theorem baseKernel_bounds_and_pure_diag {ι d : Type*} [Fintype d] [DecidableEq d]
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (L : MState d) :
    (∀ x z, 0 ≤ baseKernel V hV L x z ∧ baseKernel V hV L x z ≤ 1) ∧
    (∀ (ψ : Ket d) (x : ι), baseKernel V hV (MState.pure ψ) x x = 1) := by
  refine ⟨fun x z => ⟨traceFeature_nonneg _ _, traceFeature_le_one _ _⟩, fun ψ x => ?_⟩
  rw [baseKernel_pure_eq_fidelity]
  have hnorm : star (V x *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ) = (1 : ℂ) := by
    have hU : (V x)ᴴ * V x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hV x)
    have hdot : star (V x *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ) = star ψ ⬝ᵥ ((V x)ᴴ *ᵥ (V x *ᵥ ψ)) := by
      let u : d → ℂ := V x *ᵥ ψ
      change star (V x *ᵥ ψ) ⬝ᵥ u = star ψ ⬝ᵥ ((V x)ᴴ *ᵥ u)
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
        star_sum, star_mul']
      calc
        ∑ i : d, (∑ a : d, star (V x i a) * star (ψ a)) * u i
          = ∑ i : d, ∑ a : d, star (ψ a) * (star (V x i a) * u i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : d, ∑ i : d, star (ψ a) * (star (V x i a) * u i) := Finset.sum_comm
        _ = ∑ a : d, star (ψ a) * ∑ i : d, star (V x i a) * u i := by
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    calc
      star (V x *ᵥ ψ) ⬝ᵥ (V x *ᵥ ψ)
        = star ψ ⬝ᵥ ((V x)ᴴ *ᵥ (V x *ᵥ ψ)) := hdot
      _ = star ψ ⬝ᵥ (((V x)ᴴ * V x) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
      _ = star ψ ⬝ᵥ ψ := by rw [hU, Matrix.one_mulVec]
      _ = ∑ i : d, (star (ψ i)) * ψ i := rfl
      _ = ∑ i : d, (Complex.normSq (ψ i) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            change (starRingEnd ℂ) (ψ i) * ψ i = _
            rw [mul_comm, Complex.mul_conj]
      _ = ((∑ i : d, Complex.normSq (ψ i) : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = (1 : ℂ) := by
            have h1 : ∑ i : d, Complex.normSq (ψ i) = 1 := ψ.normalized
            rw [h1, Complex.ofReal_one]
  rw [hnorm]
  norm_num

/-- Separable global encoding unitary `V(x) ⊗ V(x)^{⊗ q'}` acting on `q = q' + 1` blocks of `d`. -/
def separableUnitary {ι d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ)
    (V : ι → Matrix d d ℂ) (x : ι) :
    Matrix (d × (Fin q' → d)) (d × (Fin q' → d)) ℂ :=
  V x ⊗ₖ tensorPowMat q' (V x)

/-- Unitarity of the separable global encoding unitary `V(x) ⊗ V(x)^{⊗ q'}`. -/
theorem separableUnitary_mem {ι d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ)
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (x : ι) :
    separableUnitary q' V x ∈ Matrix.unitaryGroup (d × (Fin q' → d)) ℂ := by
  have hVx : (V x)ᴴ * V x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hV x)
  have hpow : (tensorPowMat q' (V x))ᴴ * tensorPowMat q' (V x) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorPowMat, Matrix.of_apply,
      Matrix.one_apply]
    calc
      ∑ c : Fin q' → d, star (∏ i : Fin q', V x (c i) (a i)) * ∏ i : Fin q', V x (c i) (b i)
        = ∑ c : Fin q' → d, ∏ i : Fin q', star (V x (c i) (a i)) * V x (c i) (b i) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ i : Fin q', ∑ u : d, star (V x u (a i)) * V x u (b i) :=
            (Fintype.prod_sum (fun (i : Fin q') (u : d) => star (V x u (a i)) * V x u (b i))).symm
      _ = ∏ i : Fin q', (1 : Matrix d d ℂ) (a i) (b i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hij := congrArg (fun M : Matrix d d ℂ => M (a i) (b i)) hVx
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hij
      _ = if a = b then 1 else 0 := by
            simp only [Matrix.one_apply, Fintype.prod_boole, funext_iff]
            split_ifs <;> rfl
  rw [Matrix.mem_unitaryGroup_iff']
  change (V x ⊗ₖ tensorPowMat q' (V x))ᴴ * (V x ⊗ₖ tensorPowMat q' (V x)) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVx, hpow,
    Matrix.one_kronecker_one]

/-- Global initial state `L ⊗ L^{⊗ q'}` for separable global encoding of `q = q' + 1` blocks. -/
def separableGlobalInit {d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ) (L : MState d) :
    MState (d × (Fin q' → d)) :=
  L ⊗ᴹ tensorPowState q' L

/-- **Section 3.2 (local reduction)**: Under separable global encoding `U(x) = V(x)^{⊗ (q' + 1)}`,
the local kernel reduces to `(dim d)^{-q'} k_B(x, z)`. For `d = Reg s`, `(dim d)^{-q'} = 2^{-(t - s)}`
with `t = (q' + 1) s`. -/
theorem separable_localKernel_eq {ι d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] (q' : ℕ)
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (L : MState d) (x z : ι) :
    localKernel (separableUnitary q' V) (separableUnitary_mem q' V hV) L x z =
      ((Fintype.card d : ℝ) ^ q')⁻¹ * baseKernel V hV L x z := by
  have henc : ∀ y, localFeatureState (separableUnitary q' V)
      (separableUnitary_mem q' V hV) L y =
      (unitaryEncode (V y) (hV y) L) ⊗ᴹ (MState.uniform : MState (Fin q' → d)) := by
    intro y
    unfold localFeatureState localInitState separableUnitary
    rw [unitaryEncode_kron_prod (hV y) (tensorPowMat_mem_unitaryGroup q' (hV y)),
      unitaryEncode_uniform]
  unfold localKernel
  rw [henc x, henc z]
  have hprod : traceFeature ((unitaryEncode (V x) (hV x) L) ⊗ᴹ (MState.uniform : MState (Fin q' → d))).M
      ((unitaryEncode (V z) (hV z) L) ⊗ᴹ (MState.uniform : MState (Fin q' → d))).M =
      baseKernel V hV L x z *
        traceFeature (MState.uniform : MState (Fin q' → d)).M
          (MState.uniform : MState (Fin q' → d)).M := by
    have htr : (((unitaryEncode (V x) (hV x) L).m ⊗ₖ (MState.uniform : MState (Fin q' → d)).m) *
        ((unitaryEncode (V z) (hV z) L).m ⊗ₖ (MState.uniform : MState (Fin q' → d)).m)).trace =
        ((unitaryEncode (V x) (hV x) L).m * (unitaryEncode (V z) (hV z) L).m).trace *
          ((MState.uniform : MState (Fin q' → d)).m * (MState.uniform : MState (Fin q' → d)).m).trace :=
      trace_kron_mul _ _ _ _
    change (((unitaryEncode (V x) (hV x) L).m ⊗ₖ (MState.uniform : MState (Fin q' → d)).m) *
        ((unitaryEncode (V z) (hV z) L).m ⊗ₖ (MState.uniform : MState (Fin q' → d)).m)).trace.re = _
    rw [htr]
    simp only [MState.m]
    rw [trace_mul_self_real (unitaryEncode (V x) (hV x) L).M (unitaryEncode (V z) (hV z) L).M,
      trace_mul_self_real (MState.uniform : MState (Fin q' → d)).M
        (MState.uniform : MState (Fin q' → d)).M,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [hprod, trace_uniform_mul_uniform, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
    Nat.cast_pow, mul_comm]

/-- **Section 3.2 (global tensor power)**: Under separable global encoding `U(x) = V(x)^{⊗ (q' + 1)}`,
the global kernel factorizes as `k_G(x, z) = k_B(x, z)^{q' + 1}`. -/
theorem separable_globalKernel_eq {ι d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ)
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (L : MState d) (x z : ι) :
    globalKernel (separableUnitary q' V) (separableUnitary_mem q' V hV)
      (separableGlobalInit q' L) x z =
      (baseKernel V hV L x z) ^ (q' + 1) := by
  have hpow_enc : ∀ y, unitaryEncode (tensorPowMat q' (V y))
      (tensorPowMat_mem_unitaryGroup q' (hV y)) (tensorPowState q' L) =
      tensorPowState q' (unitaryEncode (V y) (hV y) L) := by
    intro y
    apply MState.ext_m
    change tensorPowMat q' (V y) * tensorPowMat q' L.m * (tensorPowMat q' (V y))ᴴ =
      tensorPowMat q' (V y * L.m * (V y)ᴴ)
    rw [tensorPowMat_conjTranspose, tensorPowMat_mul, tensorPowMat_mul]
  have henc : ∀ y, globalFeatureState (separableUnitary q' V)
      (separableUnitary_mem q' V hV) (separableGlobalInit q' L) y =
      (unitaryEncode (V y) (hV y) L) ⊗ᴹ tensorPowState q' (unitaryEncode (V y) (hV y) L) := by
    intro y
    unfold globalFeatureState separableGlobalInit separableUnitary
    rw [unitaryEncode_kron_prod (hV y) (tensorPowMat_mem_unitaryGroup q' (hV y)), hpow_enc]
  have hpow_tr : traceFeature (tensorPowState q' (unitaryEncode (V x) (hV x) L)).M
      (tensorPowState q' (unitaryEncode (V z) (hV z) L)).M =
      (baseKernel V hV L x z) ^ q' := by
    change (tensorPowMat q' (unitaryEncode (V x) (hV x) L).m *
      tensorPowMat q' (unitaryEncode (V z) (hV z) L).m).trace.re = _
    rw [tensorPowMat_mul, tensorPowMat_trace]
    have hreal : ((unitaryEncode (V x) (hV x) L).m * (unitaryEncode (V z) (hV z) L).m).trace =
        (baseKernel V hV L x z : ℂ) := trace_mul_self_real _ _
    rw [hreal, ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold globalKernel
  rw [henc x, henc z]
  have hprod : traceFeature
      ((unitaryEncode (V x) (hV x) L) ⊗ᴹ tensorPowState q' (unitaryEncode (V x) (hV x) L)).M
      ((unitaryEncode (V z) (hV z) L) ⊗ᴹ tensorPowState q' (unitaryEncode (V z) (hV z) L)).M =
      baseKernel V hV L x z *
        traceFeature (tensorPowState q' (unitaryEncode (V x) (hV x) L)).M
          (tensorPowState q' (unitaryEncode (V z) (hV z) L)).M := by
    have htr := trace_kron_mul (unitaryEncode (V x) (hV x) L).m (unitaryEncode (V z) (hV z) L).m
      (tensorPowState q' (unitaryEncode (V x) (hV x) L)).m
      (tensorPowState q' (unitaryEncode (V z) (hV z) L)).m
    change (((unitaryEncode (V x) (hV x) L).m ⊗ₖ (tensorPowState q' (unitaryEncode (V x) (hV x) L)).m) *
      ((unitaryEncode (V z) (hV z) L).m ⊗ₖ (tensorPowState q' (unitaryEncode (V z) (hV z) L)).m)).trace.re = _
    rw [htr]
    simp only [MState.m]
    rw [trace_mul_self_real (unitaryEncode (V x) (hV x) L).M (unitaryEncode (V z) (hV z) L).M,
      trace_mul_self_real (tensorPowState q' (unitaryEncode (V x) (hV x) L)).M
        (tensorPowState q' (unitaryEncode (V z) (hV z) L)).M,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [hprod, hpow_tr, pow_succ']

/-- **Eq. (8) on qubit registers (`Reg s`)**: With `t = (q' + 1) s` (`t - s = q' s`) and
`w̃_L = w_L / 2^{q' s}`, the separable Local–Global kernel equals
`w̃_L k_B(x, z) + w_G k_B(x, z)^{q' + 1}`. -/
theorem separable_localGlobalKernel_eq {ι : Type*} {s : ℕ} (q' : ℕ) (wL wG : ℝ)
    (V : ι → Matrix (Reg s) (Reg s) ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg s) ℂ)
    (L : MState (Reg s)) (x z : ι) :
    localGlobalKernel wL wG (separableUnitary q' V)
      (separableUnitary_mem q' V hV) L (separableGlobalInit q' L) x z =
      (wL / (2 : ℝ) ^ (q' * s)) * baseKernel V hV L x z +
        wG * (baseKernel V hV L x z) ^ (q' + 1) := by
  unfold localGlobalKernel
  rw [separable_localKernel_eq q' V hV, separable_globalKernel_eq q' V hV]
  have hcard : (Fintype.card (Reg s) : ℝ) ^ q' = (2 : ℝ) ^ (q' * s) := by
    simp [Reg, Fintype.card_pi, Fintype.card_bool, ← pow_mul, mul_comm]
  rw [hcard, div_eq_mul_inv]
  ring

private lemma traceFeature_gram_posSemidef {d n : Type*} [Fintype d] [DecidableEq d] [Finite n]
    (A : n → HermitianMat d ℂ) :
    (Matrix.of fun i j => traceFeature (A i) (A j)).PosSemidef := by
  let F : Matrix (d × d × Fin 2) n ℝ := Matrix.of fun p i =>
    match p.2.2 with
    | ⟨0, _⟩ => ((A i).mat p.1 p.2.1).re
    | ⟨1, _⟩ => ((A i).mat p.1 p.2.1).im
  have h : (Matrix.of fun i j => traceFeature (A i) (A j)) = Fᴴ * F := by
    ext i j
    change ((A i).mat * (A j).mat).trace.re =
      ∑ p : d × d × Fin 2, F p i * F p j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Fintype.sum_prod_type, Fin.sum_univ_two, F, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hH : (A j).mat b a = star ((A j).mat a b) := by
      have := congrArg (fun M : Matrix d d ℂ => M b a) (A j).H
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hH, Complex.mul_re]
    simp [sub_neg_eq_add]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self F

/-- Every finite Gram matrix of the Local–Global quantum kernel with `w_L, w_G ≥ 0` is positive
semidefinite. -/
theorem localGlobalKernel_gram_posSemidef {ι dL dR n : Type*} [Fintype dL] [Fintype dR]
    [DecidableEq dL] [DecidableEq dR] [Nonempty dR] [Finite n]
    {wL wG : ℝ} (hwL : 0 ≤ wL) (hwG : 0 ≤ wG)
    (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ)
    (L : MState dL) (G : MState (dL × dR)) (X : n → ι) :
    (Matrix.of fun i j => localGlobalKernel wL wG U hU L G (X i) (X j)).PosSemidef := by
  have hL := traceFeature_gram_posSemidef (fun i => (localFeatureState U hU L (X i)).M)
  have hG := traceFeature_gram_posSemidef (fun i => (globalFeatureState U hU G (X i)).M)
  have hEq : (Matrix.of fun i j => localGlobalKernel wL wG U hU L G (X i) (X j)) =
      wL • (Matrix.of fun i j => localKernel U hU L (X i) (X j)) +
        wG • (Matrix.of fun i j => globalKernel U hU G (X i) (X j)) := by
    ext i j
    rfl
  rw [hEq]
  exact (hL.smul hwL).add (hG.smul hwG)

/-! ## Section 4: Section 3.3 & Eqs. (9)–(10) — Fully Quantum Observable & Hybrid Qubit Reduction -/

/-- The single-block inversion state `σ̃_{x,z} = V_s(z)† V_s(x) L_s V_s(x)† V_s(z)` (Eq. (9)). -/
def reducedBlockInversionState {ι d : Type*} [Fintype d] [DecidableEq d]
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ)
    (L : MState d) (x z : ι) : MState d :=
  unitaryEncode ((V z)ᴴ * V x)
    (Submonoid.mul_mem _ (by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hV z)) (hV x))
    L

/-- Local observable `O_L = L_s ⊗ I_{s(q-1)}` on `q = q' + 1` blocks (Fig. 3 / Eq. (10)). -/
def localObservable {d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ) (L : MState d) :
    HermitianMat (d × (Fin q' → d)) ℂ :=
  ⟨L.m ⊗ₖ (1 : Matrix (Fin q' → d) (Fin q' → d) ℂ), by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mp ?_
    change (L.m ⊗ₖ (1 : Matrix (Fin q' → d) (Fin q' → d) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, L.Hermitian, Matrix.conjTranspose_one]⟩

/-- Global observable `O_G = L_s ⊗ L_s^{⊗ q'}` on `q = q' + 1` blocks (Fig. 3 / Eq. (10)). -/
def globalObservable {d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ) (L : MState d) :
    HermitianMat (d × (Fin q' → d)) ℂ :=
  ⟨L.m ⊗ₖ (tensorPowHerm q' L.M).mat, by
    refine Matrix.isHermitian_iff_isSelfAdjoint.mp ?_
    change (L.m ⊗ₖ (tensorPowHerm q' L.M).mat)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, L.Hermitian, (tensorPowHerm q' L.M).H]⟩

/-- Combined Local–Global observable `O_LG = w̃_L O_L + w_G O_G` on `q = q' + 1` blocks (Eq. (10)). -/
def localGlobalObservable {d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ)
    (wtildeL wG : ℝ) (L : MState d) : HermitianMat (d × (Fin q' → d)) ℂ :=
  wtildeL • localObservable q' L + wG • globalObservable q' L

private lemma reducedBlockInversion_exp_val_eq_baseKernel {ι d : Type*} [Fintype d] [DecidableEq d]
    (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ) (L : MState d) (x z : ι) :
    (reducedBlockInversionState V hV L x z).exp_val L.M = baseKernel V hV L x z := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
  change (((V z)ᴴ * V x * L.m * ((V z)ᴴ * V x)ᴴ) * L.m).trace.re =
    ((V x * L.m * (V x)ᴴ) * (V z * L.m * (V z)ᴴ)).trace.re
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  calc
    ((V z)ᴴ * V x * L.m * ((V x)ᴴ * V z) * L.m).trace
      = ((V z)ᴴ * (V x * L.m * (V x)ᴴ * V z * L.m)).trace := by simp [Matrix.mul_assoc]
    _ = ((V x * L.m * (V x)ᴴ * V z * L.m) * (V z)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (V x * L.m * (V x)ᴴ * (V z * L.m * (V z)ᴴ)).trace := by simp [Matrix.mul_assoc]

/-- **Eq. (10)**: Evaluating the combined observable `O_LG = w̃_L O_L + w_G O_G` on the
`q = q' + 1`-block inversion state `σ̃_{x,z}^{⊗ q}` exactly reproduces
`w̃_L k_B(x, z) + w_G k_B(x, z)^{q' + 1}`. -/
theorem fullyQuantum_observable_eq {ι d : Type*} [Fintype d] [DecidableEq d] (q' : ℕ)
    (wtildeL wG : ℝ) (V : ι → Matrix d d ℂ) (hV : ∀ x, V x ∈ Matrix.unitaryGroup d ℂ)
    (L : MState d) (x z : ι) :
    let σ := reducedBlockInversionState V hV L x z
    (σ ⊗ᴹ tensorPowState q' σ).exp_val (localGlobalObservable q' wtildeL wG L) =
      wtildeL * baseKernel V hV L x z + wG * (baseKernel V hV L x z) ^ (q' + 1) := by
  intro σ
  unfold localGlobalObservable
  rw [MState.exp_val_add, MState.exp_val_smul, MState.exp_val_smul]
  have hL : (σ ⊗ᴹ tensorPowState q' σ).exp_val (localObservable q' L) = baseKernel V hV L x z := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    change (((σ.m ⊗ₖ tensorPowMat q' σ.m) * (L.m ⊗ₖ (1 : Matrix (Fin q' → d) (Fin q' → d) ℂ)))).trace.re = _
    rw [trace_kron_mul, Matrix.mul_one, tensorPowMat_trace, σ.tr', one_pow, mul_one]
    have hre := reducedBlockInversion_exp_val_eq_baseKernel V hV L x z
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace] at hre
    exact hre
  have hG : (σ ⊗ᴹ tensorPowState q' σ).exp_val (globalObservable q' L) =
      (baseKernel V hV L x z) ^ (q' + 1) := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    change (((σ.m ⊗ₖ tensorPowMat q' σ.m) * (L.m ⊗ₖ tensorPowMat q' L.m))).trace.re = _
    rw [trace_kron_mul, tensorPowMat_mul, tensorPowMat_trace]
    have hbase : (σ.m * L.m).trace = (baseKernel V hV L x z : ℂ) := by
      have hre := reducedBlockInversion_exp_val_eq_baseKernel V hV L x z
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace] at hre
      have hr := trace_mul_self_real σ.M L.M
      have htf : traceFeature σ.M L.M = baseKernel V hV L x z := hre
      simp only [MState.m]
      rw [hr, htf]
    rw [hbase, ← pow_succ', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hL, hG]

/-- **Section 3.3 (Hybrid vs. Fully Quantum Circuit & Qubit-Count Reduction)**:
Evaluating `k_B(x, z) = Tr(σ̃_{x,z} L_s)` on an `s`-qubit circuit `V_s(z)† V_s(x)` and classically
evaluating `u ↦ w̃_L u + w_G u^q` yields the exact same kernel value as measuring `O_LG` on the
`(q s)`-qubit circuit `V_s(z)†^{⊗ q} V_s(x)^{⊗ q}`, while reducing the required qubit count from
`t = q s` to `s` (saving `(q - 1) s` qubits, a strict reduction whenever `s ≥ 1` and `q ≥ 2`). -/
theorem hybrid_vs_quantum_qubit_reduction {ι : Type*} {s : ℕ} (q' : ℕ)
    (wtildeL wG : ℝ) (V : ι → Matrix (Reg s) (Reg s) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg s) ℂ) (L : MState (Reg s)) (x z : ι) :
    let q := q' + 1
    let t := q * s
    let σ := reducedBlockInversionState V hV L x z
    let hybridVal := wtildeL * (σ.exp_val L.M) + wG * (σ.exp_val L.M) ^ q
    (σ ⊗ᴹ tensorPowState q' σ).exp_val (localGlobalObservable q' wtildeL wG L) = hybridVal ∧
    s ≤ t ∧ t - s = q' * s ∧ (1 ≤ s → 1 ≤ q' → s < t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fullyQuantum_observable_eq, reducedBlockInversion_exp_val_eq_baseKernel]
  · exact Nat.le_mul_of_pos_left s (Nat.succ_pos q')
  · simp [Nat.add_mul]
  · intro hs hq
    have hq2 : 2 ≤ q' + 1 := Nat.succ_le_succ hq
    nlinarith

/-! ## Section 5: Appendix G & Eqs. (37)–(44) — Enlarged `(t + 1)`-Qubit Embedding Kernel -/

/-- Projector `|0⟩⟨0|` on the control qubit. -/
def ket0Proj : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = false ∧ j = false then 1 else 0

/-- Projector `|1⟩⟨1|` on the control qubit. -/
def ket1Proj : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = true ∧ j = true then 1 else 0

private lemma ket0Proj_herm : ket0Projᴴ = ket0Proj := by
  ext i j
  by_cases hi : i = false <;> by_cases hj : j = false <;>
    simp [ket0Proj, Matrix.conjTranspose_apply, hi, hj]

private lemma ket1Proj_herm : ket1Projᴴ = ket1Proj := by
  ext i j
  by_cases hi : i = true <;> by_cases hj : j = true <;>
    simp [ket1Proj, Matrix.conjTranspose_apply, hi, hj]

private lemma ket0Proj_mul_ket0Proj : ket0Proj * ket0Proj = ket0Proj := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, ket0Proj]

private lemma ket1Proj_mul_ket1Proj : ket1Proj * ket1Proj = ket1Proj := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, ket1Proj]

private lemma ket0Proj_mul_ket1Proj : ket0Proj * ket1Proj = 0 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, ket0Proj, ket1Proj]

private lemma ket1Proj_mul_ket0Proj : ket1Proj * ket0Proj = 0 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, ket0Proj, ket1Proj]

private lemma ket0Proj_trace : ket0Proj.trace = 1 := by
  simp [Matrix.trace, ket0Proj]

private lemma ket1Proj_trace : ket1Proj.trace = 1 := by
  simp [Matrix.trace, ket1Proj]

/-- Enlarged `(t + 1)`-qubit initial state
`ρ_init^{LG} = √w_L |0⟩⟨0| ⊗ ρ_init^L + √w_G |1⟩⟨1| ⊗ ρ_init^G` (Eq. (38)), valid whenever
`w_L, w_G ≥ 0` and `√w_L + √w_G = 1`. -/
def enlargedInitState {d : Type*} [Fintype d] [DecidableEq d]
    (wL wG : ℝ) (_hwL : 0 ≤ wL) (_hwG : 0 ≤ wG) (hsum : Real.sqrt wL + Real.sqrt wG = 1)
    (ρL ρG : MState d) : MState (Bool × d) where
  M := (⟨((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m) + (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m)), by
    have h0h : ket0Projᴴ = ket0Proj := by
      ext i j; cases i <;> cases j <;> simp [ket0Proj, Matrix.conjTranspose_apply]
    have h1h : ket1Projᴴ = ket1Proj := by
      ext i j; cases i <;> cases j <;> simp [ket1Proj, Matrix.conjTranspose_apply]
    refine Matrix.isHermitian_iff_isSelfAdjoint.mp ?_
    change (((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m) +
      (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m)))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      h0h, h1h, ρL.Hermitian, ρG.Hermitian]
    simp⟩ : HermitianMat (Bool × d) ℂ)
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr ?_
    change (((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m) +
      (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m))).PosSemidef
    have h0psd : ket0Proj.PosSemidef := by
      have hsq : ket0Proj = ket0Projᴴ * ket0Proj := by
        ext i j; cases i <;> cases j <;> simp [ket0Proj, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self ket0Proj
    have h1psd : ket1Proj.PosSemidef := by
      have hsq : ket1Proj = ket1Projᴴ * ket1Proj := by
        ext i j; cases i <;> cases j <;> simp [ket1Proj, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self ket1Proj
    have h1 : (ket0Proj ⊗ₖ ρL.m).PosSemidef := h0psd.kronecker ρL.psd
    have h2 : (ket1Proj ⊗ₖ ρG.m).PosSemidef := h1psd.kronecker ρG.psd
    have hs1 : ((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m)).PosSemidef := by
      have : (Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m) = (Real.sqrt wL) • (ket0Proj ⊗ₖ ρL.m) := by
        ext i j; simp [Complex.real_smul]
      rw [this]
      exact h1.smul (Real.sqrt_nonneg wL)
    have hs2 : ((Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m)).PosSemidef := by
      have : (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m) = (Real.sqrt wG) • (ket1Proj ⊗ₖ ρG.m) := by
        ext i j; simp [Complex.real_smul]
      rw [this]
      exact h2.smul (Real.sqrt_nonneg wG)
    exact hs1.add hs2
  tr := by
    have h0t : ket0Proj.trace = 1 := by simp [Matrix.trace, ket0Proj]
    have h1t : ket1Proj.trace = 1 := by simp [Matrix.trace, ket1Proj]
    change (((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m) +
      (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m))).trace.re = 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_kronecker,
      Matrix.trace_kronecker, h0t, h1t, ρL.tr', ρG.tr', mul_one, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← Complex.ofReal_add, hsum, Complex.ofReal_one, Complex.one_re]

/-- Enlarged `(t + 1)`-qubit unitary `W(x) = I_2 ⊗ U(x)` (Eq. (39)). -/
def enlargedUnitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) : Matrix (Bool × d) (Bool × d) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ U

/-- Enlarged quantum embedding `ρ_x^{LG} = W(x) ρ_init^{LG} W(x)†` (Eq. (40)). -/
def enlargedFeatureState {ι d : Type*} [Fintype d] [DecidableEq d]
    (wL wG : ℝ) (hwL : 0 ≤ wL) (hwG : 0 ≤ wG) (hsum : Real.sqrt wL + Real.sqrt wG = 1)
    (U : ι → Matrix d d ℂ) (hU : ∀ x, U x ∈ Matrix.unitaryGroup d ℂ)
    (ρL ρG : MState d) (x : ι) : MState (Bool × d) :=
  unitaryEncode (enlargedUnitary (U x))
    (by
      rw [Matrix.mem_unitaryGroup_iff']
      have hUx : (U x)ᴴ * U x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU x)
      change ((1 : Matrix Bool Bool ℂ) ⊗ₖ U x)ᴴ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U x) = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hUx, Matrix.one_kronecker_one])
    (enlargedInitState wL wG hwL hwG hsum ρL ρG)

/-- **Eq. (41)**: The enlarged unitary `W(x) = I_2 ⊗ U(x)` acts block-diagonally on the control
qubit, yielding `ρ_x^{LG} = √w_L |0⟩⟨0| ⊗ ρ_x^L + √w_G |1⟩⟨1| ⊗ ρ_x^G`. -/
theorem enlarged_embedding_state_eq {ι d : Type*} [Fintype d] [DecidableEq d]
    (wL wG : ℝ) (hwL : 0 ≤ wL) (hwG : 0 ≤ wG) (hsum : Real.sqrt wL + Real.sqrt wG = 1)
    (U : ι → Matrix d d ℂ) (hU : ∀ x, U x ∈ Matrix.unitaryGroup d ℂ)
    (ρL ρG : MState d) (x : ι) :
    (enlargedFeatureState wL wG hwL hwG hsum U hU ρL ρG x).m =
      (Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ (unitaryEncode (U x) (hU x) ρL).m) +
      (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ (unitaryEncode (U x) (hU x) ρG).m) := by
  change ((1 : Matrix Bool Bool ℂ) ⊗ₖ U x) *
      ((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρL.m) + (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρG.m)) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ U x)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rfl

/-- **Appendix G, Eqs. (42)–(44)**: The Hilbert–Schmidt overlap `Tr(ρ_x^{LG} ρ_z^{LG})` of the
enlarged `(t + 1)`-qubit single-unitary embedding equals `w_L k_L(x, z) + w_G k_G(x, z)`. -/
theorem enlarged_embedding_kernel_eq {ι dL dR : Type*} [Fintype dL] [Fintype dR]
    [DecidableEq dL] [DecidableEq dR] [Nonempty dR]
    (wL wG : ℝ) (hwL : 0 ≤ wL) (hwG : 0 ≤ wG) (hsum : Real.sqrt wL + Real.sqrt wG = 1)
    (U : ι → Matrix (dL × dR) (dL × dR) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (dL × dR) ℂ)
    (L : MState dL) (G : MState (dL × dR)) (x z : ι) :
    traceFeature
      (enlargedFeatureState wL wG hwL hwG hsum U hU (localInitState L) G x).M
      (enlargedFeatureState wL wG hwL hwG hsum U hU (localInitState L) G z).M =
      localGlobalKernel wL wG U hU L G x z := by
  let ρLx := localFeatureState U hU L x
  let ρLz := localFeatureState U hU L z
  let ρGx := globalFeatureState U hU G x
  let ρGz := globalFeatureState U hU G z
  have hx := enlarged_embedding_state_eq wL wG hwL hwG hsum U hU (localInitState L) G x
  have hz := enlarged_embedding_state_eq wL wG hwL hwG hsum U hU (localInitState L) G z
  have htr : ((enlargedFeatureState wL wG hwL hwG hsum U hU (localInitState L) G x).m *
      (enlargedFeatureState wL wG hwL hwG hsum U hU (localInitState L) G z).m).trace =
      (wL : ℂ) * (ρLx.m * ρLz.m).trace + (wG : ℂ) * (ρGx.m * ρGz.m).trace := by
    rw [hx, hz]
    change (((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρLx.m) + (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρGx.m)) *
      ((Real.sqrt wL : ℂ) • (ket0Proj ⊗ₖ ρLz.m) + (Real.sqrt wG : ℂ) • (ket1Proj ⊗ₖ ρGz.m))).trace = _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Matrix.mul_kronecker_mul, ket0Proj_mul_ket0Proj, ket1Proj_mul_ket1Proj,
      ket0Proj_mul_ket1Proj, ket1Proj_mul_ket0Proj, Matrix.zero_kronecker, Matrix.trace_zero,
      mul_zero, add_zero, zero_add, Matrix.trace_kronecker, ket0Proj_trace, ket1Proj_trace,
      one_mul]
    have hsL : (Real.sqrt wL : ℂ) * (Real.sqrt wL : ℂ) = (wL : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hwL]
    have hsG : (Real.sqrt wG : ℂ) * (Real.sqrt wG : ℂ) = (wG : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hwG]
    rw [hsL, hsG]
  change ((enlargedFeatureState wL wG hwL hwG hsum U hU (localInitState L) G x).m *
      (enlargedFeatureState wL wG hwL hwG hsum U hU (localInitState L) G z).m).trace.re = _
  rw [htr, Complex.add_re, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

end

end QatlibQuantumMachineLearning.Papers.LocalGlobQK26
