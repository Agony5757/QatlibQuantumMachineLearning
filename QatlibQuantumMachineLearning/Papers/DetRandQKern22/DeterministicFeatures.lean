module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.SubsystemPauli
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic quantum features, reduced-observable kernels, and scalability regimes

This module formalizes the exact deterministic quantum feature (DQF) representation of
reduced-density-matrix (RDM) inner-product kernels from arXiv:2209.01958v1
(Nakaji, Tezuka, Yamamoto, *Deterministic and random features for large-scale quantum kernel
machine*):

* **Theorem 1 & Eqs. (28)–(30)**: exact recovery of `Tr(ρ^(q)(x) ρ^(q)(x'))` from globally lifted
  Pauli expectations `Tr((P_j^(q) ⊗ I^(≠q)) Φ(ρ(x)))` with `1 / N_q` normalization (`N_q = 2^n_q`).
* **Definition 1 & Eqs. (11), (24)–(26)**: multi-subsystem weighted RDM inner-product kernels as
  inner products of concatenated DQF vectors, yielding positive semidefinite Gram matrices.
* **Section III.B, Eqs. (14)–(21)**: reduced-observable (RO) kernel identity for pure states,
  decomposition into diagonal RDM channels and off-diagonal cross terms, and exact reduction of
  the diagonal kernel `Q̃_RO` to a weighted RDM inner-product kernel.
* **Section IV.C & Fig. 1**: exact time/storage complexity crossovers (`N_q < √M`) and asymptotic
  advantage ratio of linear regression with DQF over exact kernel ridge regression.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DetRandQKern22

open Matrix Filter Topology
open scoped BigOperators Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_unitary)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState subsystemWordExtension
   subsystemTraceFeature_eq_global subsystemTraceKernel_eq_pauli traceFeature_eq_pauli)

noncomputable section

/-- Hilbert-space dimension `N_q = 2^{|q|}` of the reduced density matrix on subsystem `q`. -/
def subsystemDim {n : ℕ} (q : Finset (Fin n)) : ℕ :=
  2 ^ q.card

theorem subsystemDim_pos {n : ℕ} (q : Finset (Fin n)) : 0 < subsystemDim q :=
  pow_pos (by decide) q.card

theorem subsystemDim_real_pos {n : ℕ} (q : Finset (Fin n)) : (0 : ℝ) < (subsystemDim q : ℝ) := by
  exact_mod_cast subsystemDim_pos q

/-- The reduced density matrix `ρ^(q)(x) = Tr_{≠q}(Φ(ρ(x)))` on subsystem `q`. -/
def reducedState {n : ℕ} (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : MState (Reg n)) : MState (Reg q.card) :=
  subsystemReducedState q (Φ ρ)

/-- The single-subsystem RDM inner-product kernel `Q(x, x') = Tr(ρ^(q)(x) ρ^(q)(x'))`. -/
def rdmInnerProduct {n : ℕ} (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ σ : MState (Reg n)) : ℝ :=
  traceFeature (reducedState q Φ ρ).M (reducedState q Φ σ).M

/-- The globally lifted Pauli expectation `Tr((P_a^(q) ⊗ I^(≠q)) Φ(ρ))` appearing in
Theorem 1, Eq. (28) and Eq. (30). -/
def liftedPauliExpectation {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ : MState (Reg n))
    (a : Fin q.card → Fin 4) : ℝ :=
  traceFeature (pauliObs (subsystemWordExtension q a)) (Φ ρ).M

/-- The deterministic quantum feature (DQF) coordinate `z_a(x) = Tr((P_a^(q) ⊗ I^(≠q)) Φ(ρ)) / √N_q`
of Eq. (30). -/
def dqfFeature {n : ℕ} (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : MState (Reg n)) (a : Fin q.card → Fin 4) : ℝ :=
  liftedPauliExpectation q Φ ρ a / Real.sqrt (subsystemDim q : ℝ)

private theorem mstate_trace_re {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ρ.M.mat.trace.re = 1 := by
  have h := HermitianMat.trace_eq_re_trace ρ.M
  have htr := ρ.tr
  change RCLike.re ρ.M.mat.trace = 1
  linarith

private theorem traceFeature_pauliObs_abs_le_one {n : ℕ} (w : Fin n → Fin 4)
    (ρ : MState (Reg n)) :
    |traceFeature (pauliObs w) ρ.M| ≤ 1 := by
  have hsq : pauliWord w * pauliWord w = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (word_unitary w)
    rwa [Matrix.star_eq_conjTranspose, word_adjoint] at hu
  have htr1 : traceFeature (1 : HermitianMat (Reg n) ℂ) ρ.M = 1 := by
    simp only [traceFeature, HermitianMat.mat_one, Matrix.one_mul]
    exact mstate_trace_re ρ
  have hsub : 0 ≤ (1 : HermitianMat (Reg n) ℂ) - pauliObs w := by
    rw [HermitianMat.zero_le_iff]
    have hmat : ((1 : HermitianMat (Reg n) ℂ) - pauliObs w).mat =
        (1 / 2 : ℝ) • (((1 : Matrix (Reg n) (Reg n) ℂ) - pauliWord w)ᴴ *
          ((1 : Matrix (Reg n) (Reg n) ℂ) - pauliWord w)) := by
      change (1 : Matrix (Reg n) (Reg n) ℂ) - pauliWord w = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, word_adjoint]
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Complex.real_smul]
      push_cast
      ring
    rw [hmat]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hadd : 0 ≤ (1 : HermitianMat (Reg n) ℂ) + pauliObs w := by
    rw [HermitianMat.zero_le_iff]
    have hmat : ((1 : HermitianMat (Reg n) ℂ) + pauliObs w).mat =
        (1 / 2 : ℝ) • (((1 : Matrix (Reg n) (Reg n) ℂ) + pauliWord w)ᴴ *
          ((1 : Matrix (Reg n) (Reg n) ℂ) + pauliWord w)) := by
      change (1 : Matrix (Reg n) (Reg n) ℂ) + pauliWord w = _
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, word_adjoint]
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Complex.real_smul]
      push_cast
      ring
    rw [hmat]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h1 : 0 ≤ traceFeature ((1 : HermitianMat (Reg n) ℂ) - pauliObs w) ρ.M := by
    change 0 ≤ inner ℝ ((1 : HermitianMat (Reg n) ℂ) - pauliObs w) ρ.M
    exact HermitianMat.inner_ge_zero hsub ρ.nonneg
  have h2 : 0 ≤ traceFeature ((1 : HermitianMat (Reg n) ℂ) + pauliObs w) ρ.M := by
    change 0 ≤ inner ℝ ((1 : HermitianMat (Reg n) ℂ) + pauliObs w) ρ.M
    exact HermitianMat.inner_ge_zero hadd ρ.nonneg
  have hlin_sub : traceFeature ((1 : HermitianMat (Reg n) ℂ) - pauliObs w) ρ.M =
      1 - traceFeature (pauliObs w) ρ.M := by
    rw [← htr1]
    simp only [traceFeature, HermitianMat.mat_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hlin_add : traceFeature ((1 : HermitianMat (Reg n) ℂ) + pauliObs w) ρ.M =
      1 + traceFeature (pauliObs w) ρ.M := by
    rw [← htr1]
    simp only [traceFeature, HermitianMat.mat_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [abs_le]
  constructor <;> linarith

/-- Every globally lifted Pauli expectation lies in `[-1, 1]`. -/
theorem liftedPauliExpectation_abs_le_one {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ : MState (Reg n))
    (a : Fin q.card → Fin 4) :
    |liftedPauliExpectation q Φ ρ a| ≤ 1 :=
  traceFeature_pauliObs_abs_le_one (subsystemWordExtension q a) (Φ ρ)

/-- The identity Pauli expectation equals `1` for every density matrix. -/
theorem liftedPauliExpectation_zero {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ : MState (Reg n)) :
    liftedPauliExpectation q Φ ρ 0 = 1 := by
  have hzero : subsystemWordExtension q 0 = 0 := by
    funext i
    simp [subsystemWordExtension]
  rw [liftedPauliExpectation, hzero]
  have h1 : pauliObs (0 : Fin n → Fin 4) = 1 := by
    apply HermitianMat.ext
    ext x y
    change pauliWord (0 : Fin n → Fin 4) x y = (1 : Matrix (Reg n) (Reg n) ℂ) x y
    simp only [pauliWord, Pi.zero_apply, Qatlib.Concepts.GateVocabulary.GateVocab.pauliBool,
      Fin.val_zero, ite_true, Matrix.one_apply, Fintype.prod_boole, funext_iff]
    split_ifs <;> rfl
  rw [h1]
  simp only [traceFeature, HermitianMat.mat_one, Matrix.one_mul]
  exact mstate_trace_re (Φ ρ)

/-- **Theorem 1 (arXiv:2209.01958v1, Eq. (28))**: the reduced-state trace overlap equals
`1 / N_q` times the sum of products of globally lifted Pauli expectations over all `N_q²`
Pauli words acting on the retained subsystem `q`. -/
theorem rdmInnerProduct_eq_pauli {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n)) :
    rdmInnerProduct q Φ ρ σ =
      (1 / (subsystemDim q : ℝ)) *
        ∑ a : Fin q.card → Fin 4,
          liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a := by
  unfold rdmInnerProduct reducedState liftedPauliExpectation subsystemDim
  rw [traceFeature_eq_pauli]
  unfold TraceQKernel23.weightedTraceKernel
  simp_rw [subsystemTraceFeature_eq_global q, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp [one_div, inv_pow]

/-- **Eqs. (29)–(30)**: the reduced-state inner-product kernel is exactly the Euclidean inner
product `z(x)ᵀ z(x')` of the `N_q²`-dimensional deterministic quantum feature vector. -/
theorem rdmInnerProduct_eq_dqf_inner {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n)) :
    rdmInnerProduct q Φ ρ σ =
      ∑ a : Fin q.card → Fin 4, dqfFeature q Φ ρ a * dqfFeature q Φ σ a := by
  rw [rdmInnerProduct_eq_pauli]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold dqfFeature
  have hpos : (0 : ℝ) < (subsystemDim q : ℝ) := subsystemDim_real_pos q
  have hsq : Real.sqrt (subsystemDim q : ℝ) * Real.sqrt (subsystemDim q : ℝ) =
      (subsystemDim q : ℝ) := Real.mul_self_sqrt hpos.le
  rw [div_mul_div_comm, hsq]
  ring

/-- The trace pairing of any two density matrices lies in `[0, 1]`. -/
theorem traceFeature_mstate_bounds {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) :
    0 ≤ traceFeature ρ.M σ.M ∧ traceFeature ρ.M σ.M ≤ 1 := by
  constructor
  · change 0 ≤ inner ℝ ρ.M σ.M
    exact HermitianMat.inner_ge_zero ρ.nonneg σ.nonneg
  · have hle1 : ρ.M ≤ 1 := by
      have hspec := ρ.M.H.spectral_theorem
      rw [← sub_nonneg, HermitianMat.zero_le_iff]
      have hId : (1 : Matrix d d ℂ) =
          (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) ρ.M.H.eigenvectorUnitary)
            (Matrix.diagonal (fun _ : d => (1 : ℂ))) := by
        simp [Matrix.diagonal_one]
      have h1 : ((1 : HermitianMat d ℂ) - ρ.M).mat =
          (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) ρ.M.H.eigenvectorUnitary)
            (Matrix.diagonal (fun i => ((1 - ρ.M.H.eigenvalues i : ℝ) : ℂ))) := by
        calc
          ((1 : HermitianMat d ℂ) - ρ.M).mat
              = (1 : Matrix d d ℂ) - ρ.M.mat := rfl
          _ = (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) ρ.M.H.eigenvectorUnitary)
                (Matrix.diagonal (fun _ : d => (1 : ℂ))) -
              (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) ρ.M.H.eigenvectorUnitary)
                (Matrix.diagonal (RCLike.ofReal ∘ ρ.M.H.eigenvalues)) := by
              rw [← hId, ← hspec]
          _ = (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) ρ.M.H.eigenvectorUnitary)
                (Matrix.diagonal (fun i => ((1 - ρ.M.H.eigenvalues i : ℝ) : ℂ))) := by
              rw [← map_sub]
              congr 1
              ext i j
              by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      rw [h1]
      have hdiag : (Matrix.diagonal (fun i => ((1 - ρ.M.H.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
        refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
        have hnonneg : ∀ j, 0 ≤ ρ.M.H.eigenvalues j :=
          Matrix.PosSemidef.eigenvalues_nonneg ρ.psd
        have hsum : ∑ j, ρ.M.H.eigenvalues j = 1 := by
          have ht := ρ.M.H.trace_eq_sum_eigenvalues
          have hre := congrArg Complex.re ht
          rw [mstate_trace_re ρ, Complex.re_sum] at hre
          simpa using hre.symm
        have hle : ρ.M.H.eigenvalues i ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
        exact_mod_cast sub_nonneg.mpr hle
      simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using
        hdiag.mul_mul_conjTranspose_same (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
    have hnonneg : 0 ≤ traceFeature ((1 : HermitianMat d ℂ) - ρ.M) σ.M := by
      change 0 ≤ inner ℝ ((1 : HermitianMat d ℂ) - ρ.M) σ.M
      exact HermitianMat.inner_ge_zero (sub_nonneg.mpr hle1) σ.nonneg
    have htr : traceFeature ((1 : HermitianMat d ℂ) - ρ.M) σ.M = 1 - traceFeature ρ.M σ.M := by
      simp only [traceFeature, HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mul,
        Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
      rw [mstate_trace_re σ]
    linarith

/-- The squared Euclidean norm of the DQF vector equals the reduced-state purity
`Tr((ρ^(q)(x))²)` and lies in `[1 / N_q, 1]`. -/
theorem dqfFeature_norm_sq_bounds {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ : MState (Reg n)) :
    (1 / (subsystemDim q : ℝ)) ≤ ∑ a : Fin q.card → Fin 4, (dqfFeature q Φ ρ a) ^ 2 ∧
      ∑ a : Fin q.card → Fin 4, (dqfFeature q Φ ρ a) ^ 2 ≤ 1 := by
  have hsum : ∑ a : Fin q.card → Fin 4, (dqfFeature q Φ ρ a) ^ 2 = rdmInnerProduct q Φ ρ ρ := by
    rw [rdmInnerProduct_eq_dqf_inner]
    exact Finset.sum_congr rfl fun a _ => sq _
  rw [hsum]
  constructor
  · rw [rdmInnerProduct_eq_pauli]
    have h0 : (1 : ℝ) ≤ ∑ a : Fin q.card → Fin 4,
        liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ ρ a := by
      have hterm := Finset.single_le_sum
        (f := fun a => liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ ρ a)
        (fun a _ => mul_self_nonneg _) (Finset.mem_univ (0 : Fin q.card → Fin 4))
      rw [liftedPauliExpectation_zero, mul_one] at hterm
      exact hterm
    have hpos : (0 : ℝ) ≤ 1 / (subsystemDim q : ℝ) := by positivity
    simpa [mul_one] using mul_le_mul_of_nonneg_left h0 hpos
  · exact (traceFeature_mstate_bounds (reducedState q Φ ρ) (reducedState q Φ ρ)).2

/-- **Definition 1 & Eq. (11)**: multi-subsystem weighted RDM inner-product kernel
`Q(x, x') = ∑_{k} α_k Tr(ρ^(q_k)(x) ρ^(q_k)(x'))`. -/
def multiRdmInnerProduct {n : ℕ} {κ : Type*} [Fintype κ]
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (Φ : MState (Reg n) → MState (Reg n))
    (ρ σ : MState (Reg n)) : ℝ :=
  ∑ k : κ, α k * rdmInnerProduct (qs k) Φ ρ σ

/-- Concatenated weighted DQF feature map of Eq. (26) for a finite family of subsystems. -/
def multiDqfFeature {n : ℕ} {κ : Type*}
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : MState (Reg n)) (idx : (k : κ) × (Fin (qs k).card → Fin 4)) : ℝ :=
  Real.sqrt (α idx.1) * dqfFeature (qs idx.1) Φ ρ idx.2

/-- **Eqs. (24)–(26)**: for nonnegative weights `α_k ≥ 0`, the multi-subsystem RDM inner-product
kernel equals the Euclidean inner product of the concatenated weighted DQF vectors. -/
theorem multiRdmInnerProduct_eq_inner {n : ℕ} {κ : Type*} [Fintype κ]
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n)) :
    multiRdmInnerProduct qs α Φ ρ σ =
      ∑ idx : (k : κ) × (Fin (qs k).card → Fin 4),
        multiDqfFeature qs α Φ ρ idx * multiDqfFeature qs α Φ σ idx := by
  unfold multiRdmInnerProduct multiDqfFeature
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [rdmInnerProduct_eq_dqf_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hsq : Real.sqrt (α k) * Real.sqrt (α k) = α k := Real.mul_self_sqrt (hα k)
  calc
    α k * (dqfFeature (qs k) Φ ρ a * dqfFeature (qs k) Φ σ a)
        = (Real.sqrt (α k) * Real.sqrt (α k)) *
            (dqfFeature (qs k) Φ ρ a * dqfFeature (qs k) Φ σ a) := by rw [hsq]
    _ = Real.sqrt (α k) * dqfFeature (qs k) Φ ρ a *
          (Real.sqrt (α k) * dqfFeature (qs k) Φ σ a) := by ring

/-- The finite Gram matrix of the multi-subsystem RDM inner-product kernel (Eq. (11)) is
positive semidefinite for all nonnegative weights `α_k ≥ 0`. -/
theorem multiRdmInnerProduct_gram_posSemidef {n : ℕ} {κ ι : Type*} [Fintype κ] [Finite ι]
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (Φ : MState (Reg n) → MState (Reg n)) (ρ : ι → MState (Reg n)) :
    (Matrix.of fun i j => multiRdmInnerProduct qs α Φ (ρ i) (ρ j)).PosSemidef := by
  let F : Matrix ((k : κ) × (Fin (qs k).card → Fin 4)) ι ℝ :=
    Matrix.of fun idx i => multiDqfFeature qs α Φ (ρ i) idx
  have hG : (Matrix.of fun i j => multiRdmInnerProduct qs α Φ (ρ i) (ρ j)) = Fᴴ * F := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, F]
    exact multiRdmInnerProduct_eq_inner qs α hα Φ (ρ i) (ρ j)
  rw [hG]
  exact Matrix.posSemidef_conjTranspose_mul_self F

/-! ### Section III.B: Reduced-observable (RO) kernel identities (Eqs. (14)–(21)) -/

/-- **Eq. (14)**: for a pure state `ρ = |ψ⟩⟨ψ|` and Hermitian observables `A, B`, the squared
transition amplitude `|⟨ψ| A B |ψ⟩|²` equals `Tr((A ρ A)(B ρ B))`. -/
theorem roPureKernel_eq_trace {d : Type*} [Fintype d] [DecidableEq d]
    (ψ : Ket d) (A B : HermitianMat d ℂ) :
    ‖star (ψ : d → ℂ) ⬝ᵥ (A.mat * B.mat).mulVec (ψ : d → ℂ)‖ ^ 2 =
      ((A.mat * (MState.pure ψ).M.mat * A.mat) *
        (B.mat * (MState.pure ψ).M.mat * B.mat)).trace.re := by
  let c : ℂ := star (ψ : d → ℂ) ⬝ᵥ (A.mat * B.mat).mulVec (ψ : d → ℂ)
  let P : Matrix d d ℂ := Matrix.vecMulVec (ψ : d → ℂ) (star (ψ : d → ℂ))
  have hpure : (MState.pure ψ).M.mat = P := by
    ext i j
    change (MState.pure ψ).M.mat i j = ψ i * star (ψ j)
    rfl
  have hPMP : ∀ M : Matrix d d ℂ, P * M * P = (star (ψ : d → ℂ) ⬝ᵥ M.mulVec (ψ : d → ℂ)) • P := by
    intro M
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  have htrP : ∀ (X Y : Matrix d d ℂ),
      (X * P * Y).trace = star (ψ : d → ℂ) ⬝ᵥ (Y * X).mulVec (ψ : d → ℂ) := by
    intro X Y
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    ring
  have h2 : (A.mat * P * A.mat) * (B.mat * P * B.mat) = c • (A.mat * P * B.mat) := by
    calc
      (A.mat * P * A.mat) * (B.mat * P * B.mat)
          = A.mat * (P * (A.mat * B.mat) * P) * B.mat := by simp [Matrix.mul_assoc]
      _ = A.mat * (c • P) * B.mat := by rw [hPMP (A.mat * B.mat)]
      _ = c • (A.mat * P * B.mat) := by simp
  have hstar : star (ψ : d → ℂ) ⬝ᵥ (B.mat * A.mat).mulVec (ψ : d → ℂ) = (starRingEnd ℂ) c := by
    have hAB : (A.mat * B.mat)ᴴ = B.mat * A.mat := by
      rw [Matrix.conjTranspose_mul, A.H.eq, B.H.eq]
    rw [← hAB]
    simp only [c, dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change star (ψ j) * (star ((A.mat * B.mat) i j) * ψ i) =
      star (star (ψ i)) * (star ((A.mat * B.mat) i j) * star (ψ j))
    rw [star_star]
    ring
  have htrace :
      ((A.mat * (MState.pure ψ).M.mat * A.mat) *
        (B.mat * (MState.pure ψ).M.mat * B.mat)).trace = c * (starRingEnd ℂ) c := by
    rw [hpure, h2, Matrix.trace_smul, smul_eq_mul, htrP A.mat B.mat, hstar]
  rw [htrace, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Conjugation of `ρ` by `U P_j U†` is a genuine mixed state (`Eq. (21)`), since `U P_j U†`
is unitary for any unitary `U` and Pauli word `P_j`. -/
def roConjugatedState {n : ℕ} (U : Matrix.unitaryGroup (Reg n) ℂ)
    (P : Fin n → Fin 4) (ρ : MState (Reg n)) : MState (Reg n) :=
  ρ.uConj (U * ⟨pauliWord P, word_unitary P⟩ * star U)

/-- The diagonal reduced observable `A_ρ^(q)(x) = ∑_j γ_j² Tr_{≠q}(ρ_j(x))` of Eq. (20). -/
def roDiagReducedObs {n : ℕ} {ι : Type*} [Fintype ι]
    (q : Finset (Fin n)) (γ : ι → ℝ) (P : ι → Fin n → Fin 4)
    (U : Matrix.unitaryGroup (Reg n) ℂ) (ρ : MState (Reg n)) :
    HermitianMat (Reg q.card) ℂ :=
  ∑ j : ι, ((γ j) ^ 2) • (subsystemReducedState q (roConjugatedState U (P j) ρ)).M

/-- **Eqs. (19)–(21)**: the diagonal reduced-observable kernel `Q̃_RO(x, x')` equals a
nonnegative-weighted sum of reduced-state inner products `Tr(ρ_j^(q_k)(x) ρ_ℓ^(q_k)(x'))`
and produces a positive semidefinite Gram matrix on every finite dataset. -/
def roDiagKernel {n : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (γ : ι → ℝ) (P : ι → Fin n → Fin 4)
    (U V : Matrix.unitaryGroup (Reg n) ℂ) (ρ : MState (Reg n)) : ℝ :=
  ∑ k : κ, α k *
    traceFeature (roDiagReducedObs (qs k) γ P U ρ) (roDiagReducedObs (qs k) γ P V ρ)

theorem roDiagKernel_eq_weighted_rdm {n : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (γ : ι → ℝ) (P : ι → Fin n → Fin 4)
    (U V : Matrix.unitaryGroup (Reg n) ℂ) (ρ : MState (Reg n)) :
    roDiagKernel qs α γ P U V ρ =
      ∑ k : κ, α k * ∑ j : ι, ∑ l : ι,
        (γ j) ^ 2 * (γ l) ^ 2 *
          traceFeature (subsystemReducedState (qs k) (roConjugatedState U (P j) ρ)).M
            (subsystemReducedState (qs k) (roConjugatedState V (P l) ρ)).M := by
  unfold roDiagKernel roDiagReducedObs
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change inner ℝ (∑ j : ι, ((γ j) ^ 2) • (subsystemReducedState (qs k) (roConjugatedState U (P j) ρ)).M)
    (∑ l : ι, ((γ l) ^ 2) • (subsystemReducedState (qs k) (roConjugatedState V (P l) ρ)).M) = _
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rfl

theorem roDiagKernel_gram_posSemidef {n : ℕ} {κ ι S : Type*} [Fintype κ] [Fintype ι] [Finite S]
    (qs : κ → Finset (Fin n)) (α : κ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (γ : ι → ℝ) (P : ι → Fin n → Fin 4)
    (U : S → Matrix.unitaryGroup (Reg n) ℂ) (ρ : MState (Reg n)) :
    (Matrix.of fun s t => roDiagKernel qs α γ P (U s) (U t) ρ).PosSemidef := by
  let F : Matrix ((k : κ) × (Fin (qs k).card → Fin 4)) S ℝ :=
    Matrix.of fun idx s =>
      Real.sqrt (α idx.1) *
        (traceFeature (pauliObs idx.2) (roDiagReducedObs (qs idx.1) γ P (U s) ρ) /
          Real.sqrt (subsystemDim (qs idx.1) : ℝ))
  have hG : (Matrix.of fun s t => roDiagKernel qs α γ P (U s) (U t) ρ) = Fᴴ * F := by
    ext s t
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, F,
      Fintype.sum_sigma, roDiagKernel]
    apply Finset.sum_congr rfl
    intro k _
    rw [traceFeature_eq_pauli]
    unfold TraceQKernel23.weightedTraceKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hsqα : Real.sqrt (α k) * Real.sqrt (α k) = α k := Real.mul_self_sqrt (hα k)
    have hpos : (0 : ℝ) < (subsystemDim (qs k) : ℝ) := subsystemDim_real_pos (qs k)
    have hsqd : Real.sqrt (subsystemDim (qs k) : ℝ) * Real.sqrt (subsystemDim (qs k) : ℝ) =
        (subsystemDim (qs k) : ℝ) := Real.mul_self_sqrt hpos.le
    have hpow : (1 / 2 : ℝ) ^ (qs k).card = 1 / (subsystemDim (qs k) : ℝ) := by
      simp [subsystemDim, one_div, inv_pow]
    rw [hpow]
    calc
      α k * (1 / (subsystemDim (qs k) : ℝ) *
          traceFeature (pauliObs a) (roDiagReducedObs (qs k) γ P (U s) ρ) *
          traceFeature (pauliObs a) (roDiagReducedObs (qs k) γ P (U t) ρ))
          = (Real.sqrt (α k) * Real.sqrt (α k)) *
              ((traceFeature (pauliObs a) (roDiagReducedObs (qs k) γ P (U s) ρ) *
                traceFeature (pauliObs a) (roDiagReducedObs (qs k) γ P (U t) ρ)) /
                (Real.sqrt (subsystemDim (qs k) : ℝ) * Real.sqrt (subsystemDim (qs k) : ℝ))) := by
            rw [hsqα, hsqd]; ring
      _ = _ := by ring
  rw [hG]
  exact Matrix.posSemidef_conjTranspose_mul_self F

/-! ### Section IV.C & Fig. 1: Complexity and query-resource scaling -/

/-- **Section IV.C & Fig. 1**: for `M` training points and DQF dimension `D = N_q²`, the linear
regression time complexity `M · D² = M · N_q⁴` strictly beats exact kernel ridge regression
`M³` if and only if `N_q² < M` (equivalently `N_q < √M`), and the same threshold governs
storage `M · D < M²`. -/
theorem dqf_complexity_advantage_iff (M Nq : ℕ) (hM : 0 < M) :
    (M * (Nq ^ 2) ^ 2 < M ^ 3 ↔ Nq ^ 2 < M) ∧
      (M * Nq ^ 2 < M ^ 2 ↔ Nq ^ 2 < M) := by
  constructor
  · have h1 : M * (Nq ^ 2) ^ 2 < M ^ 3 ↔ (Nq ^ 2) ^ 2 < M ^ 2 := by
      have hpow : M ^ 3 = M * M ^ 2 := by ring
      rw [hpow, Nat.mul_lt_mul_left hM]
    rw [h1]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (Nat.pow_le_pow_left hle 2) h
    · intro h
      exact Nat.pow_lt_pow_left h (by decide)
  · have hpow : M ^ 2 = M * M := by ring
    rw [hpow, Nat.mul_lt_mul_left hM]

/-- **Section IV.C asymptotic speedup**: for any fixed reduced-space dimension `N_q`, the ratio
of DQF linear-regression time `M · N_q⁴` to exact kernel ridge regression time `M³` vanishes as
`M → ∞`, as does the ratio of DQF Pauli-expectation evaluations `M · N_q²` to exact Gram matrix
entries `M²`. -/
theorem dqf_cost_ratio_tendsto_zero (Nq : ℕ) :
    Tendsto (fun M : ℕ => ((M : ℝ) * (Nq : ℝ) ^ 4) / (M : ℝ) ^ 3) atTop (𝓝 0) ∧
      Tendsto (fun M : ℕ => ((M : ℝ) * (Nq : ℝ) ^ 2) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  constructor
  · have hmul : Tendsto (fun M : ℕ => (Nq : ℝ) ^ 4 * (((M : ℝ))⁻¹ * ((M : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (Nq : ℝ) ^ 4)).mul (hinv.mul hinv)
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    field_simp [hM']
  · have hmul : Tendsto (fun M : ℕ => (Nq : ℝ) ^ 2 * ((M : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (Nq : ℝ) ^ 2)).mul hinv
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    field_simp [hM']

/-- Total number of Pauli-expectation measurement shots to form all `M` DQF vectors on `q`
(using `N_q² - 1` non-identity Pauli observables per datum, since the identity word has
deterministic expectation `1`). -/
def dqfTotalShots {n : ℕ} (q : Finset (Fin n)) (M Nshot : ℕ) : ℕ :=
  M * ((subsystemDim q) ^ 2 - 1) * Nshot

/-- For fixed `q` and shot budget `Nshot`, `dqfTotalShots` scales linearly in dataset size `M`,
so its ratio to `M²` pairwise kernel evaluations vanishes as `M → ∞`. -/
theorem dqfTotalShots_over_pairs_tendsto_zero {n : ℕ} (q : Finset (Fin n)) (Nshot : ℕ) :
    Tendsto (fun M : ℕ => (dqfTotalShots q M Nshot : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun M : ℕ => (((subsystemDim q) ^ 2 - 1 : ℕ) : ℝ) * (Nshot : ℝ) * ((M : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (((subsystemDim q) ^ 2 - 1 : ℕ) : ℝ) * (Nshot : ℝ))).mul hinv
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  simp only [dqfTotalShots, Nat.cast_mul]
  field_simp [hM']

end

end QatlibQuantumMachineLearning.Papers.DetRandQKern22
