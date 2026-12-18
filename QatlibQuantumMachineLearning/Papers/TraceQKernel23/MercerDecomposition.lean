module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.TraceForm
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mercer Eigenbasis, Orthogonal Lego RKHSs, and Direct-Sum Decomposition (`TraceQKernel23`)

Formalizes Section III.D (Eq. (34), Proposition 2 Eq. (35), Corollary 1 Eqs. (36)–(37),
and expressivity hierarchy Eq. (38)) and Appendix D.1–D.2 (Eqs. (D1)–(D16)) of
Beng Yee Gan, Daniel Leykam, and Supanut Thanasilp,
*A Unified Framework for Trace-induced Quantum Kernels* (`arXiv:2311.13552v1`).

## Main results
* `featureCovMat_posSemidef`: The real feature covariance matrix
  `(C_μ)_{ij} = ∫ Tr(ρ(x) B_i) Tr(ρ(x) B_j) dμ(x)` is symmetric and positive semidefinite,
  with nonnegative spectral eigenvalues `γ_i ≥ 0`.
* `mercerBasis_orthonormal` & `mercerBasis_traceFeature_expansion`: Rotating any real
  orthonormal Hermitian basis `B` by `C_μ`'s orthogonal eigenvector matrix produces the
  orthonormal Mercer Hermitian basis `{A_i}` preserving `Tr(A C) = ∑_i Tr(A_i A) Tr(A_i C)`
  (Eq. (D9)).
* `mercer_feature_orthogonality` (**Eq. (34), Eqs. (D4)–(D8)**):
  `∫ Tr(ρ(x) A_i) Tr(ρ(x) A_j) dμ(x) = √(γ_i γ_j) δ_{ij} = γ_i δ_{ij}`.
* `prop2_lego_eigenfunction_and_orthogonality` (**Proposition 2, Eq. (35)**):
  Each Mercer Lego kernel `k_j(x, x') = Tr(ρ(x) A_j) Tr(ρ(x') A_j)` with `γ_j > 0` has
  orthonormal `L²(μ)` eigenfunction `φ_j(x) = Tr(ρ(x) A_j) / √γ_j` with eigenvalue `γ_j`,
  annihilates `φ_n` for `n ≠ j`, and distinct Lego RKHSs `H_m, H_n` (`m ≠ n`) are
  `L²(μ)`-orthogonal.
* `gtqk_postprocess_and_mercer_eigenvalues` (**Appendix D.2, Eqs. (D10)–(D16)**):
  The GTQK post-processing map `N(O) = ∑_k √c_k Tr(O A_k) A_k` satisfies
  `k_w(x, x') = Tr(N(ρ(x)) N(ρ(x')))` (Eq. (D12)) and the GTQK integral operator has
  eigenfunctions `φ_j` with rescaled eigenvalues `c_j γ_j` (`= 2^n w_j γ_j`, Eq. (D16)).
* `cor1_rkhs_reproducing_and_direct_sum` (**Corollary 1, Eq. (37) & Eq. (30)**):
  The finite-dimensional GTQK RKHS satisfies the exact reproducing property
  `⟨f, k_w(·, x)⟩ = f(x)`, decomposes as the pairwise orthogonal internal direct sum
  `H_G = ⨁_i H_i` of the 1D Mercer Lego RKHSs (both in the RKHS inner product and in `L²(μ)`),
  and satisfies the Parseval identity `‖f‖² = ∑_i ‖f_i‖²`.
* `gtqk_expressivity_hierarchy` (**Eq. (38)**):
  Monotone inclusion `H_G(S₁) ⊆ H_G(S₂)` for active weight supports `S₁ ⊆ S₂`, with strict
  containment `H_G(S₁) ⊂ H_G(S₂)` whenever `S₂ \ S₁` contains a direction with `γ_k > 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

noncomputable section

/-! ## Section 1: Feature Covariance Matrix and Mercer Operator Basis -/

/-- The finite-dimensional feature covariance matrix `(C_μ)_{ij} = ∫ Tr(ρ(x) B_i) Tr(ρ(x) B_j) dμ(x)`
associated with an orthonormal Hermitian basis `B` and state embedding `ρ : X → MState d`
(Appendix D.1). -/
def featureCovMat {X d ι : Type*} [MeasurableSpace X] [Fintype d] [DecidableEq d] [Fintype ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    ∫ x, traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M ∂μ

private lemma traceFeature_add_left {d : Type*} [Fintype d]
    (A₁ A₂ C : HermitianMat d ℂ) :
    traceFeature (A₁ + A₂) C = traceFeature A₁ C + traceFeature A₂ C := by
  simp only [traceFeature, HermitianMat.mat_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma traceFeature_smul_left {d : Type*} [Fintype d]
    (r : ℝ) (A C : HermitianMat d ℂ) :
    traceFeature (r • A) C = r * traceFeature A C := by
  simp only [traceFeature, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma traceFeature_sum_left {d κ : Type*} [Fintype d]
    (s : Finset κ) (f : κ → HermitianMat d ℂ) (C : HermitianMat d ℂ) :
    traceFeature (∑ k ∈ s, f k) C = ∑ k ∈ s, traceFeature (f k) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, traceFeature, HermitianMat.mat_zero, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, traceFeature_add_left, ih]

private lemma traceFeature_comm {d : Type*} [Fintype d] (A C : HermitianMat d ℂ) :
    traceFeature A C = traceFeature C A := by
  unfold traceFeature
  rw [Matrix.trace_mul_comm]

/-- The feature covariance matrix `C_μ` is symmetric and positive semidefinite, hence every
eigenvalue `γ_i` of `C_μ` is nonnegative. -/
theorem featureCovMat_posSemidef {X d ι : Type*} [MeasurableSpace X] [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hInt : ∀ i j : ι,
      Integrable (fun x => traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) μ) :
    (featureCovMat μ B ρ).PosSemidef ∧
    (∀ (hH : (featureCovMat μ B ρ).IsHermitian) (i : ι), 0 ≤ hH.eigenvalues i) := by
  have hHerm : (featureCovMat μ B ρ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, featureCovMat, Matrix.of_apply, star_trivial]
    congr 1; funext x; ring
  have hQuad : ∀ v : ι → ℝ, 0 ≤ star v ⬝ᵥ (featureCovMat μ B ρ *ᵥ v) := by
    intro v
    have hint_v : ∀ i : ι,
        Integrable (fun x => ∑ j : ι,
          (v i * v j) * (traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M)) μ :=
      fun i => integrable_finsetSum _ fun j _ => (hInt i j).const_mul (v i * v j)
    have hpt : ∀ x : X,
        (∑ i : ι, v i * traceFeature (B i) (ρ x).M) ^ 2 =
          ∑ i : ι, ∑ j : ι,
            (v i * v j) * (traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) := by
      intro x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hquad : star v ⬝ᵥ (featureCovMat μ B ρ *ᵥ v) =
        ∫ x, (∑ i : ι, v i * traceFeature (B i) (ρ x).M) ^ 2 ∂μ := by
      simp_rw [hpt]
      rw [integral_finsetSum _ fun i _ => hint_v i]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, featureCovMat,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hInt i j).const_mul (v i * v j),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      ring
    rw [hquad]
    exact integral_nonneg fun x => sq_nonneg _
  have hPSD : (featureCovMat μ B ρ).PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, hQuad⟩
  exact ⟨hPSD, fun _ i => hPSD.eigenvalues_nonneg i⟩

/-- The Mercer operator basis `{A_i}` obtained by rotating an orthonormal Hermitian basis `B`
using the orthogonal eigenvector matrix `U` of the symmetric covariance matrix `C_μ`
(Section III.D, Appendix D.1). -/
def mercerBasis {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ))
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (i : ι) : HermitianMat d ℂ :=
  ∑ k : ι, ((hC.eigenvectorUnitary : Matrix ι ι ℝ) k i) • B k

private lemma orthonormalBasis_traceFeature {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (i j : ι) :
    traceFeature (B i) (B j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp B.orthonormal i j
  simpa [HermitianMat.inner_eq_re_trace, traceFeature] using h

private lemma unitary_conjTranspose_mul_self_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (i j : ι) :
    ∑ k : ι, (U : Matrix ι ι ℝ) k i * (U : Matrix ι ι ℝ) k j = if i = j then 1 else 0 := by
  have hmul : (U : Matrix ι ι ℝ)ᴴ * (U : Matrix ι ι ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hent := congrArg (fun M : Matrix ι ι ℝ => M i j) hmul
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_trivial] using hent

private lemma unitary_mul_conjTranspose_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (k l : ι) :
    ∑ i : ι, (U : Matrix ι ι ℝ) k i * (U : Matrix ι ι ℝ) l i = if k = l then 1 else 0 := by
  have hmul : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hent := congrArg (fun M : Matrix ι ι ℝ => M k l) hmul
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_trivial] using hent

/-- The Mercer operator basis `{A_i}` is an orthonormal basis of `HermitianMat d ℂ` under the
Hilbert–Schmidt trace inner product. -/
theorem mercerBasis_orthonormal {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ))
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (i j : ι) :
    traceFeature (mercerBasis B hC i) (mercerBasis B hC j) = if i = j then 1 else 0 := by
  let U := hC.eigenvectorUnitary
  unfold mercerBasis
  rw [traceFeature_sum_left]
  calc
    ∑ k : ι, traceFeature (((U : Matrix ι ι ℝ) k i) • B k) (∑ l : ι, ((U : Matrix ι ι ℝ) l j) • B l)
      = ∑ k : ι, ((U : Matrix ι ι ℝ) k i) *
          ∑ l : ι, ((U : Matrix ι ι ℝ) l j) * traceFeature (B l) (B k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [traceFeature_smul_left, traceFeature_comm, traceFeature_sum_left]
          congr 1
          refine Finset.sum_congr rfl fun l _ => traceFeature_smul_left _ _ _
    _ = ∑ k : ι, (U : Matrix ι ι ℝ) k i * (U : Matrix ι ι ℝ) k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp only [orthonormalBasis_traceFeature, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = if i = j then 1 else 0 := unitary_conjTranspose_mul_self_entry U i j

/-- **Eq. (D9)**: The Mercer operator basis `{A_i}` reproduces the global Hilbert–Schmidt overlap
`Tr(A C) = ∑_i Tr(A_i A) Tr(A_i C)`. -/
theorem mercerBasis_traceFeature_expansion {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ))
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (A D : HermitianMat d ℂ) :
    weightedTraceKernel (mercerBasis B hC) (fun _ => 1) A D = traceFeature A D := by
  let U := hC.eigenvectorUnitary
  have hexp : ∀ M : HermitianMat d ℂ, ∀ i : ι,
      traceFeature (mercerBasis B hC i) M = ∑ k : ι, (U : Matrix ι ι ℝ) k i * traceFeature (B k) M := by
    intro M i
    unfold mercerBasis
    rw [traceFeature_sum_left]
    refine Finset.sum_congr rfl fun k _ => traceFeature_smul_left _ _ _
  calc
    weightedTraceKernel (mercerBasis B hC) (fun _ => 1) A D
      = ∑ i : ι, (∑ k : ι, (U : Matrix ι ι ℝ) k i * traceFeature (B k) A) *
          (∑ l : ι, (U : Matrix ι ι ℝ) l i * traceFeature (B l) D) := by
          unfold weightedTraceKernel
          refine Finset.sum_congr rfl fun i _ => by rw [one_mul, hexp A i, hexp D i]
    _ = ∑ k : ι, ∑ l : ι, (∑ i : ι, (U : Matrix ι ι ℝ) k i * (U : Matrix ι ι ℝ) l i) *
          (traceFeature (B k) A * traceFeature (B l) D) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ k : ι, 1 * traceFeature (B k) A * traceFeature (B k) D := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [unitary_mul_conjTranspose_entry, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = traceFeature A D := weightedTraceKernel_orthonormal B A D

/-- **Eq. (34) & Eqs. (D4)–(D8)**: In the Mercer basis `{A_i}` with eigenvalues `γ_i ≥ 0`, the
trace features `ψ_i(x) = Tr(ρ(x) A_i)` are `L²(μ)`-orthogonal with squared norms `γ_i`:
`∫ Tr(ρ(x) A_i) Tr(ρ(x) A_j) dμ(x) = (if i = j then γ_i else 0) = √(γ_i γ_j) δ_{ij}`. -/
theorem mercer_feature_orthogonality {X d ι : Type*} [MeasurableSpace X] [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hInt : ∀ i j : ι,
      Integrable (fun x => traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) μ)
    (hC : (featureCovMat μ B ρ).IsHermitian) (i j : ι) :
    (∫ x, traceFeature (mercerBasis B hC i) (ρ x).M *
        traceFeature (mercerBasis B hC j) (ρ x).M ∂μ) =
      (if i = j then hC.eigenvalues i else 0) ∧
    (∫ x, traceFeature (mercerBasis B hC i) (ρ x).M *
        traceFeature (mercerBasis B hC j) (ρ x).M ∂μ) =
      Real.sqrt (hC.eigenvalues i * hC.eigenvalues j) * (if i = j then 1 else 0) := by
  let C := featureCovMat μ B ρ
  let U : Matrix ι ι ℝ := hC.eigenvectorUnitary
  have hPSD : C.PosSemidef := (featureCovMat_posSemidef μ B ρ hInt).1
  have hγ_nn : ∀ k : ι, 0 ≤ hC.eigenvalues k := fun k => hPSD.eigenvalues_nonneg k
  have hspec : Uᴴ * C * U = Matrix.diagonal hC.eigenvalues := by
    have hs : C = U * Matrix.diagonal hC.eigenvalues * Uᴴ := by
      have hst := hC.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        Matrix.star_eq_conjTranspose] at hst
      simpa only [C, U, Matrix.mul_assoc] using hst
    have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hC.eigenvectorUnitary.2
    calc
      Uᴴ * C * U = Uᴴ * (U * Matrix.diagonal hC.eigenvalues * Uᴴ) * U := by rw [hs]
      _ = (Uᴴ * U) * Matrix.diagonal hC.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hC.eigenvalues := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hIntA : ∫ x, traceFeature (mercerBasis B hC i) (ρ x).M *
      traceFeature (mercerBasis B hC j) (ρ x).M ∂μ = (Uᴴ * C * U) i j := by
    have hpt : ∀ x : X,
        traceFeature (mercerBasis B hC i) (ρ x).M * traceFeature (mercerBasis B hC j) (ρ x).M =
          ∑ k : ι, ∑ l : ι,
            (U k i * U l j) * (traceFeature (B k) (ρ x).M * traceFeature (B l) (ρ x).M) := by
      intro x
      unfold mercerBasis
      rw [traceFeature_sum_left, traceFeature_sum_left]
      simp_rw [traceFeature_smul_left]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (hInt k l).const_mul (U k i * U l j)]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, C, featureCovMat,
      Matrix.of_apply]
    calc
      ∑ k : ι, ∫ x, ∑ l : ι, (U k i * U l j) * (traceFeature (B k) (ρ x).M * traceFeature (B l) (ρ x).M) ∂μ
        = ∑ k : ι, ∑ l : ι, (U k i * U l j) *
            ∫ x, traceFeature (B k) (ρ x).M * traceFeature (B l) (ρ x).M ∂μ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_finsetSum _ fun l _ => (hInt k l).const_mul (U k i * U l j)]
            refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      _ = ∑ l : ι, (∑ k : ι, U k i *
            ∫ x, traceFeature (B k) (ρ x).M * traceFeature (B l) (ρ x).M ∂μ) * U l j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
  have hdiag : (Uᴴ * C * U) i j = if i = j then hC.eigenvalues i else 0 := by
    rw [hspec, Matrix.diagonal_apply]
  have hEq1 : (∫ x, traceFeature (mercerBasis B hC i) (ρ x).M *
      traceFeature (mercerBasis B hC j) (ρ x).M ∂μ) = if i = j then hC.eigenvalues i else 0 :=
    hIntA.trans hdiag
  refine ⟨hEq1, ?_⟩
  rw [hEq1]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one, Real.sqrt_mul_self (hγ_nn i)]
  · simp [hij]

/-! ## Section 2: Proposition 2 (Lego Eigenfunctions & Orthogonality) and Appendix D.2 -/

/-- A single Lego kernel `k_A(x, x') = Tr(ρ(x) A) Tr(ρ(x') A)` (Proposition 2, Eq. (25)). -/
def legoKernel {X d : Type*} [Fintype d] [DecidableEq d] (A : HermitianMat d ℂ) (ρ : X → MState d)
    (x x' : X) : ℝ :=
  traceFeature A (ρ x).M * traceFeature A (ρ x').M

/-- Normalized Mercer eigenfunction `φ_j(x) = Tr(ρ(x) A_j) / √γ_j` (Proposition 2, Eq. (D4)). -/
def mercerEigenfn {X d ι : Type*} [MeasurableSpace X] [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hC : (featureCovMat μ B ρ).IsHermitian) (j : ι) (x : X) : ℝ :=
  traceFeature (mercerBasis B hC j) (ρ x).M / Real.sqrt (hC.eigenvalues j)

/-- **Proposition 2 (Eq. (35))**:
For any Mercer Lego kernel `k_j(x, x') = ψ_j(x) ψ_j(x')` with `γ_j > 0`:
1. The normalized functions `φ_i = ψ_i / √γ_i` are `L²(μ)`-orthonormal (`∫ φ_i φ_j dμ = δ_{ij}`),
2. `φ_j` is an eigenfunction of the integral operator `T_{k_j}` with eigenvalue `γ_j`,
   while `T_{k_j} φ_n = 0` for all `n ≠ j`,
3. Any function `f(x) = c_m ψ_m(x)` in the `m`-th Lego RKHS and `g(x) = c_n ψ_n(x)` in the
   `n`-th Lego RKHS (`m ≠ n`) are `L²(μ)`-orthogonal: `∫ f(x) g(x) dμ(x) = 0`. -/
theorem prop2_lego_eigenfunction_and_orthogonality {X d ι : Type*} [MeasurableSpace X]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hInt : ∀ i j : ι,
      Integrable (fun x => traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) μ)
    (hC : (featureCovMat μ B ρ).IsHermitian) :
    (∀ i j : ι, 0 < hC.eigenvalues i → 0 < hC.eigenvalues j →
      (∫ x, mercerEigenfn μ B ρ hC i x * mercerEigenfn μ B ρ hC j x ∂μ) =
        if i = j then 1 else 0) ∧
    (∀ j n : ι, 0 < hC.eigenvalues n → ∀ x : X,
      (∫ x', legoKernel (mercerBasis B hC j) ρ x x' * mercerEigenfn μ B ρ hC n x' ∂μ) =
        if j = n then hC.eigenvalues j * mercerEigenfn μ B ρ hC j x else 0) ∧
    (∀ m n : ι, m ≠ n → ∀ (cm cn : ℝ),
      (∫ x, (cm * traceFeature (mercerBasis B hC m) (ρ x).M) *
            (cn * traceFeature (mercerBasis B hC n) (ρ x).M) ∂μ) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    have hpt : ∀ x : X,
        mercerEigenfn μ B ρ hC i x * mercerEigenfn μ B ρ hC j x =
          (Real.sqrt (hC.eigenvalues i) * Real.sqrt (hC.eigenvalues j))⁻¹ *
            (traceFeature (mercerBasis B hC i) (ρ x).M *
              traceFeature (mercerBasis B hC j) (ρ x).M) := by
      intro x
      unfold mercerEigenfn
      ring
    simp_rw [hpt]
    rw [integral_const_mul, (mercer_feature_orthogonality μ B ρ hInt hC i j).1]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Real.mul_self_sqrt hi.le]
      exact inv_mul_cancel₀ hi.ne'
    · simp [hij]
  · intro j n hn x
    have hpt : ∀ x' : X,
        legoKernel (mercerBasis B hC j) ρ x x' * mercerEigenfn μ B ρ hC n x' =
          (traceFeature (mercerBasis B hC j) (ρ x).M / Real.sqrt (hC.eigenvalues n)) *
            (traceFeature (mercerBasis B hC j) (ρ x').M *
              traceFeature (mercerBasis B hC n) (ρ x').M) := by
      intro x'
      unfold legoKernel mercerEigenfn
      ring
    simp_rw [hpt]
    rw [integral_const_mul, (mercer_feature_orthogonality μ B ρ hInt hC j n).1]
    by_cases hjn : j = n
    · subst hjn
      simp only [ite_true, mercerEigenfn]
      ring
    · simp [hjn]
  · intro m n hmn cm cn
    have hpt : ∀ x : X,
        (cm * traceFeature (mercerBasis B hC m) (ρ x).M) *
          (cn * traceFeature (mercerBasis B hC n) (ρ x).M) =
          (cm * cn) * (traceFeature (mercerBasis B hC m) (ρ x).M *
            traceFeature (mercerBasis B hC n) (ρ x).M) := fun x => by ring
    simp_rw [hpt]
    rw [integral_const_mul, (mercer_feature_orthogonality μ B ρ hInt hC m n).1]
    simp [hmn]

/-- The GTQK post-processing linear operator `N(O) = ∑_k √(c_k) Tr(O A_k) A_k` (Appendix D.2,
Eq. (D11)), where `c_k = 2^n w_k ≥ 0` are the effective GTQK weights. -/
def gtqkPostProcess {d ι : Type*} [Fintype d] [Fintype ι]
    (A : ι → HermitianMat d ℂ) (c : ι → ℝ) (O : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ∑ k : ι, (Real.sqrt (c k) * traceFeature (A k) O) • A k

/-- **Appendix D.2 (Eqs. (D10)–(D16))**:
For effective nonnegative GTQK weights `c : ι → ℝ` (with `c k = 2^n w_k` for `d = Reg n`):
1. `k_w(x, x') = Tr(N(ρ(x)) N(ρ(x')))` (Eq. (D12)),
2. Every Mercer eigenfunction `φ_j` (with `γ_j > 0`) is an eigenfunction of the GTQK integral
   operator `T_{k_w}` with rescaled eigenvalue `c_j γ_j` (`= 2^n w_j γ_j`, Eq. (D16)). -/
theorem gtqk_postprocess_and_mercer_eigenvalues {X d ι : Type*} [MeasurableSpace X]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hInt : ∀ i j : ι,
      Integrable (fun x => traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) μ)
    (hC : (featureCovMat μ B ρ).IsHermitian)
    (c : ι → ℝ) (hc : ∀ k : ι, 0 ≤ c k) :
    (∀ x x' : X,
      weightedTraceKernel (mercerBasis B hC) c (ρ x).M (ρ x').M =
        traceFeature (gtqkPostProcess (mercerBasis B hC) c (ρ x).M)
          (gtqkPostProcess (mercerBasis B hC) c (ρ x').M)) ∧
    (∀ j : ι, 0 < hC.eigenvalues j → ∀ x : X,
      (∫ x', weightedTraceKernel (mercerBasis B hC) c (ρ x).M (ρ x').M *
          mercerEigenfn μ B ρ hC j x' ∂μ) =
        (c j * hC.eigenvalues j) * mercerEigenfn μ B ρ hC j x) := by
  let A := mercerBasis B hC
  have hIntA : ∀ k l : ι,
      Integrable (fun x => traceFeature (A k) (ρ x).M * traceFeature (A l) (ρ x).M) μ := by
    intro k l
    let U : Matrix ι ι ℝ := hC.eigenvectorUnitary
    have hpt : (fun x => traceFeature (A k) (ρ x).M * traceFeature (A l) (ρ x).M) =
        fun x => ∑ a : ι, ∑ b : ι,
          (U a k * U b l) * (traceFeature (B a) (ρ x).M * traceFeature (B b) (ρ x).M) := by
      funext x
      simp only [A, mercerBasis]
      rw [traceFeature_sum_left, traceFeature_sum_left]
      simp_rw [traceFeature_smul_left]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hpt]
    exact integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hInt a b).const_mul (U a k * U b l)
  refine ⟨?_, ?_⟩
  · intro x x'
    unfold gtqkPostProcess weightedTraceKernel
    rw [traceFeature_sum_left]
    calc
      ∑ k : ι, c k * traceFeature (A k) (ρ x).M * traceFeature (A k) (ρ x').M
        = ∑ k : ι, (Real.sqrt (c k) * traceFeature (A k) (ρ x).M) *
            (Real.sqrt (c k) * traceFeature (A k) (ρ x').M) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hs : Real.sqrt (c k) * Real.sqrt (c k) = c k := Real.mul_self_sqrt (hc k)
            calc
              c k * traceFeature (A k) (ρ x).M * traceFeature (A k) (ρ x').M
                = (Real.sqrt (c k) * Real.sqrt (c k)) * traceFeature (A k) (ρ x).M *
                    traceFeature (A k) (ρ x').M := by rw [hs]
              _ = _ := by ring
      _ = ∑ k : ι, (Real.sqrt (c k) * traceFeature (A k) (ρ x).M) *
            ∑ l : ι, (Real.sqrt (c l) * traceFeature (A l) (ρ x').M) * traceFeature (A l) (A k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            simp only [A, mercerBasis_orthonormal, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ∑ k : ι, traceFeature ((Real.sqrt (c k) * traceFeature (A k) (ρ x).M) • A k)
            (∑ l : ι, (Real.sqrt (c l) * traceFeature (A l) (ρ x').M) • A l) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [traceFeature_smul_left]
            congr 1
            rw [traceFeature_comm (A k), traceFeature_sum_left]
            refine Finset.sum_congr rfl fun l _ => (traceFeature_smul_left _ _ _).symm
  · intro j _hj x
    have hpt : ∀ x' : X,
        weightedTraceKernel (mercerBasis B hC) c (ρ x).M (ρ x').M * mercerEigenfn μ B ρ hC j x' =
          ∑ k : ι, (c k * traceFeature (A k) (ρ x).M / Real.sqrt (hC.eigenvalues j)) *
            (traceFeature (A k) (ρ x').M * traceFeature (A j) (ρ x').M) := by
      intro x'
      unfold weightedTraceKernel mercerEigenfn
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by simp only [A]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ => (hIntA k j).const_mul _]
    calc
      ∑ k : ι, ∫ x', (c k * traceFeature (A k) (ρ x).M / Real.sqrt (hC.eigenvalues j)) *
          (traceFeature (A k) (ρ x').M * traceFeature (A j) (ρ x').M) ∂μ
        = ∑ k : ι, (c k * traceFeature (A k) (ρ x).M / Real.sqrt (hC.eigenvalues j)) *
            (if k = j then hC.eigenvalues k else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_const_mul, (mercer_feature_orthogonality μ B ρ hInt hC k j).1]
      _ = (c j * hC.eigenvalues j) * mercerEigenfn μ B ρ hC j x := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
              mercerEigenfn, A]
            ring

/-! ## Section 3: Corollary 1 (Orthogonal RKHS Direct Sum) and Expressivity Hierarchy Eq. (38) -/

/-- Evaluation of an RKHS coordinate vector `α ∈ EuclideanSpace ℝ ι` at input `x` (Eq. (29)):
`f_α(x) = ∑_k α_k √(c_k) Tr(ρ(x) A_k)`. -/
def rkhsEval {X d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (A : ι → HermitianMat d ℂ) (c : ι → ℝ) (ρ : X → MState d)
    (α : EuclideanSpace ℝ ι) (x : X) : ℝ :=
  ∑ k : ι, α.ofLp k * Real.sqrt (c k) * traceFeature (A k) (ρ x).M

/-- The reproducing kernel representor `k_w(·, x)` in `EuclideanSpace ℝ ι`, whose `k`-th
coordinate is `√(c_k) Tr(ρ(x) A_k)`. -/
def rkhsKernelElem {X d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (A : ι → HermitianMat d ℂ) (c : ι → ℝ) (ρ : X → MState d)
    (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun k : ι => Real.sqrt (c k) * traceFeature (A k) (ρ x).M)

/-- Standard unit basis vector `e_k` in `EuclideanSpace ℝ ι`. -/
def rkhsBasisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j : ι => if j = k then (1 : ℝ) else 0)

/-- The 1-dimensional Lego RKHS subspace `H_k` spanned by the `k`-th Mercer coordinate. -/
def legoRKHS {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {rkhsBasisVec k}

/-- **Corollary 1 (Eq. (37) & Eq. (30))**:
For the GTQK RKHS `H_G ≅ EuclideanSpace ℝ ι` with effective nonnegative weights `c : ι → ℝ`:
1. **Reproducing property**: `⟨α, k_w(·, x)⟩ = f_α(x)` and
   `⟨k_w(·, x), k_w(·, x')⟩ = k_w(x, x')` (Eq. (36)), with `‖α‖² = ∑_k α_k²` (Eq. (30)),
2. **Pairwise orthogonality**: for `m ≠ n`, every `u ∈ H_m` and `v ∈ H_n` are orthogonal both
   in the RKHS inner product (`⟨u, v⟩ = 0`) and in `L²(μ)` (`∫ f_u(x) f_v(x) dμ(x) = 0`),
3. **Internal orthogonal direct sum (Eq. (37))**: `DirectSum.IsInternal (legoRKHS (ι := ι))`
   (i.e. `H_G = ⨁_k H_k`), and every `α ∈ H_G` decomposes into `α_k ∈ H_k` with
   `‖α‖² = ∑_k ‖α_k‖²`. -/
theorem cor1_rkhs_reproducing_and_direct_sum {X d ι : Type*} [MeasurableSpace X]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hInt : ∀ i j : ι,
      Integrable (fun x => traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) μ)
    (hC : (featureCovMat μ B ρ).IsHermitian)
    (c : ι → ℝ) (hc : ∀ k : ι, 0 ≤ c k) :
    (∀ (α : EuclideanSpace ℝ ι) (x : X),
      inner ℝ α (rkhsKernelElem (mercerBasis B hC) c ρ x) =
        rkhsEval (mercerBasis B hC) c ρ α x) ∧
    (∀ x x' : X,
      inner ℝ (rkhsKernelElem (mercerBasis B hC) c ρ x)
        (rkhsKernelElem (mercerBasis B hC) c ρ x') =
        weightedTraceKernel (mercerBasis B hC) c (ρ x).M (ρ x').M) ∧
    (∀ α : EuclideanSpace ℝ ι, ‖α‖ ^ 2 = ∑ k : ι, (α.ofLp k) ^ 2) ∧
    (∀ m n : ι, m ≠ n → ∀ u ∈ legoRKHS m, ∀ v ∈ legoRKHS n,
      inner ℝ u v = 0 ∧
      (∫ x, rkhsEval (mercerBasis B hC) c ρ u x *
            rkhsEval (mercerBasis B hC) c ρ v x ∂μ) = 0) ∧
    DirectSum.IsInternal (legoRKHS (ι := ι)) ∧
    (∀ α : EuclideanSpace ℝ ι,
      α = ∑ k : ι, (α.ofLp k) • rkhsBasisVec k ∧
      ‖α‖ ^ 2 = ∑ k : ι, ‖(α.ofLp k) • rkhsBasisVec k‖ ^ 2) := by
  let A := mercerBasis B hC
  have hsingle_apply : ∀ (k j : ι), (rkhsBasisVec k).ofLp j = if j = k then 1 else 0 := fun _ _ => rfl
  have hrepro : ∀ (α : EuclideanSpace ℝ ι) (x : X),
      inner ℝ α (rkhsKernelElem A c ρ x) = rkhsEval A c ρ α x := by
    intro α x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
      rkhsKernelElem, rkhsEval]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hkinner : ∀ x x' : X,
      inner ℝ (rkhsKernelElem A c ρ x) (rkhsKernelElem A c ρ x') =
        weightedTraceKernel A c (ρ x).M (ρ x').M := by
    intro x x'
    rw [hrepro]
    unfold rkhsEval rkhsKernelElem weightedTraceKernel
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : Real.sqrt (c k) * Real.sqrt (c k) = c k := Real.mul_self_sqrt (hc k)
    calc
      Real.sqrt (c k) * traceFeature (A k) (ρ x).M * Real.sqrt (c k) * traceFeature (A k) (ρ x').M
        = (Real.sqrt (c k) * Real.sqrt (c k)) * traceFeature (A k) (ρ x).M *
            traceFeature (A k) (ρ x').M := by ring
      _ = c k * traceFeature (A k) (ρ x).M * traceFeature (A k) (ρ x').M := by rw [hs]
  have hnorm_sq : ∀ α : EuclideanSpace ℝ ι, ‖α‖ ^ 2 = ∑ k : ι, (α.ofLp k) ^ 2 := by
    intro α
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have hsingle_norm : ∀ k : ι, ‖rkhsBasisVec k‖ = 1 := by
    intro k
    have hsq : ‖rkhsBasisVec k‖ ^ 2 = 1 := by
      rw [hnorm_sq]
      simp [hsingle_apply]
    have hnn : 0 ≤ ‖rkhsBasisVec k‖ := norm_nonneg _
    nlinarith
  have hdecomp : ∀ α : EuclideanSpace ℝ ι,
      α = ∑ k : ι, (α.ofLp k) • rkhsBasisVec k := by
    intro α
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hsingle_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have horth : ∀ m n : ι, m ≠ n → ∀ u ∈ legoRKHS m, ∀ v ∈ legoRKHS n,
      inner ℝ u v = 0 ∧
      (∫ x, rkhsEval A c ρ u x * rkhsEval A c ρ v x ∂μ) = 0 := by
    intro m n hmn u hu v hv
    rw [legoRKHS, Submodule.mem_span_singleton] at hu hv
    rcases hu with ⟨au, rfl⟩
    rcases hv with ⟨av, rfl⟩
    constructor
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsingle_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkm : k = m
      · subst hkm; simp [hmn]
      · simp [hkm]
    · have hev_u : ∀ x : X,
          rkhsEval A c ρ (au • rkhsBasisVec m) x =
            (au * Real.sqrt (c m)) * traceFeature (A m) (ρ x).M := by
        intro x
        unfold rkhsEval
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsingle_apply, mul_ite,
          mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hev_v : ∀ x : X,
          rkhsEval A c ρ (av • rkhsBasisVec n) x =
            (av * Real.sqrt (c n)) * traceFeature (A n) (ρ x).M := by
        intro x
        unfold rkhsEval
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsingle_apply, mul_ite,
          mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hev_u, hev_v]
      exact (prop2_lego_eigenfunction_and_orthogonality μ B ρ hInt hC).2.2 m n hmn _ _
  have hInternal : DirectSum.IsInternal (legoRKHS (ι := ι)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro k
      rw [Submodule.disjoint_def]
      intro u huk hu_rest
      rw [legoRKHS, Submodule.mem_span_singleton] at huk
      rcases huk with ⟨a, rfl⟩
      let kerK : Submodule ℝ (EuclideanSpace ℝ ι) :=
        { carrier := {v | v.ofLp k = 0}
          add_mem' := fun {x y} hx hy => by
            show x.ofLp k + y.ofLp k = 0
            rw [Set.mem_ofPred_eq] at hx hy
            rw [hx, hy, add_zero]
          zero_mem' := rfl
          smul_mem' := fun r {x} hx => by
            show r * x.ofLp k = 0
            rw [Set.mem_ofPred_eq] at hx
            rw [hx, mul_zero] }
      have hle : (⨆ (j : ι) (_ : j ≠ k), legoRKHS j) ≤ kerK := by
        refine iSup₂_le fun j hjk => ?_
        rw [legoRKHS, Submodule.span_le]
        rintro v rfl
        show (rkhsBasisVec j).ofLp k = 0
        simp [hsingle_apply, Ne.symm hjk]
      have hk0 : (a • rkhsBasisVec k).ofLp k = 0 := hle hu_rest
      simp [hsingle_apply] at hk0
      rw [hk0, zero_smul]
    · rw [eq_top_iff]
      intro α _
      rw [hdecomp α]
      refine Submodule.sum_mem _ fun k _ => ?_
      refine Submodule.mem_iSup_of_mem k ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨hrepro, hkinner, hnorm_sq, horth, hInternal, ?_⟩
  intro α
  refine ⟨hdecomp α, ?_⟩
  rw [hnorm_sq α]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, hsingle_norm k, mul_one, Real.norm_eq_abs, sq_abs]

/-- The function class `H_G(S)` generated by active Mercer directions `S ⊆ ι` (Eq. (38)). -/
def rkhsFunClass {X d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (A : ι → HermitianMat d ℂ) (ρ : X → MState d) (S : Finset ι) : Set (X → ℝ) :=
  {f | ∃ β : ι → ℝ, (∀ k, k ∉ S → β k = 0) ∧ ∀ x, f x = ∑ k ∈ S, β k * traceFeature (A k) (ρ x).M}

/-- **Expressivity Hierarchy (Eq. (38))**:
Increasing the support `S₁ ⊆ S₂` of active Mercer Lego kernels yields nested RKHS function classes
`H_G(S₁) ⊆ H_G(S₂)`. Whenever `S₂ \ S₁` contains a direction `k` with nonzero covariance
eigenvalue `γ_k > 0`, the inclusion is **strict** (`H_G(S₁) ⊂ H_G(S₂)`), witnessed by the
Mercer feature `ψ_k(x) = Tr(ρ(x) A_k)`. -/
theorem gtqk_expressivity_hierarchy {X d ι : Type*} [MeasurableSpace X]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (B : OrthonormalBasis ι ℝ (HermitianMat d ℂ)) (ρ : X → MState d)
    (hInt : ∀ i j : ι,
      Integrable (fun x => traceFeature (B i) (ρ x).M * traceFeature (B j) (ρ x).M) μ)
    (hC : (featureCovMat μ B ρ).IsHermitian)
    {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) :
    rkhsFunClass (mercerBasis B hC) ρ S₁ ⊆ rkhsFunClass (mercerBasis B hC) ρ S₂ ∧
    ((∃ k ∈ S₂, k ∉ S₁ ∧ 0 < hC.eigenvalues k) →
      rkhsFunClass (mercerBasis B hC) ρ S₁ ⊂ rkhsFunClass (mercerBasis B hC) ρ S₂) := by
  let A := mercerBasis B hC
  have hmono : rkhsFunClass A ρ S₁ ⊆ rkhsFunClass A ρ S₂ := by
    rintro f ⟨β, hβ0, hf⟩
    refine ⟨β, fun k hk => hβ0 k (fun hk1 => hk (hsub hk1)), fun x => ?_⟩
    rw [hf x]
    exact Finset.sum_subset hsub fun k _ hk1 => by rw [hβ0 k hk1, zero_mul]
  refine ⟨hmono, ?_⟩
  rintro ⟨k, hk2, hk1, hγk⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨hmono, ?_⟩
  intro heq
  let ψk : X → ℝ := fun x => traceFeature (A k) (ρ x).M
  have hmem2 : ψk ∈ rkhsFunClass A ρ S₂ := by
    refine ⟨fun j => if j = k then 1 else 0, fun j hj => by
      have : j ≠ k := fun h => hj (h ▸ hk2)
      simp [this], fun x => ?_⟩
    simp [ψk, hk2]
  have hmem1 : ψk ∈ rkhsFunClass A ρ S₁ := heq ▸ hmem2
  rcases hmem1 with ⟨β, _, hβeq⟩
  have hIntA : ∀ i j : ι,
      Integrable (fun x => traceFeature (A i) (ρ x).M * traceFeature (A j) (ρ x).M) μ := by
    intro i j
    let U : Matrix ι ι ℝ := hC.eigenvectorUnitary
    have hpt : (fun x => traceFeature (A i) (ρ x).M * traceFeature (A j) (ρ x).M) =
        fun x => ∑ a : ι, ∑ b : ι,
          (U a i * U b j) * (traceFeature (B a) (ρ x).M * traceFeature (B b) (ρ x).M) := by
      funext x
      simp only [A, mercerBasis]
      rw [traceFeature_sum_left, traceFeature_sum_left]
      simp_rw [traceFeature_smul_left]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hpt]
    exact integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hInt a b).const_mul (U a i * U b j)
  have hzero : ∫ x, ψk x * ψk x ∂μ = 0 := by
    have hpt : ∀ x, ψk x * ψk x = ∑ j ∈ S₁, β j * (traceFeature (A j) (ρ x).M * traceFeature (A k) (ρ x).M) := by
      intro x
      conv_lhs => arg 1; rw [hβeq x]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by simp only [ψk]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ => (hIntA j k).const_mul (β j)]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_const_mul, (mercer_feature_orthogonality μ B ρ hInt hC j k).1]
    have hjk : j ≠ k := fun h => hk1 (h ▸ hj)
    simp [hjk]
  have hpos : ∫ x, ψk x * ψk x ∂μ = hC.eigenvalues k := by
    simpa [ψk] using (mercer_feature_orthogonality μ B ρ hInt hC k k).1
  linarith

end

end QatlibQuantumMachineLearning.Papers.TraceQKernel23
