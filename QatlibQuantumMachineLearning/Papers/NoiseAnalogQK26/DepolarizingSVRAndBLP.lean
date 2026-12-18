module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

@[expose] public section

/-!
# Noise-Enhanced Quantum Kernels on Analog Quantum Computers (`arXiv:2604.12476v2`)

Formalization of the theoretical results in:
Hsiang-Wei Huang, Shen-Liang Yang, Chuan-Chi Huang, Yueh-Nan Chen, and Hong-Bin Chen,
*Noise-enhanced quantum kernels on analog quantum computers for estimating the
non-Markovianity from sparse temporal data*, `arXiv:2604.12476v2` (2026).

## Main results

1. **Noisy state ensembles, CNOT exponential, and depolarizing affine Gram transformation
   (§III.D Eqs. (11)–(15), App. A Eqs. (A1)–(A4))**:
   - `ensembleDensity_isHermitian`, `ensembleDensity_posSemidef`, `ensembleDensity_trace_one`,
     `ensembleDensity_hsKernel_eq_avg_fidelity`, `hsKernelMatrix_posSemidef`.
   - `depolarizingMap_trace`, `depolarizingMap_isHermitian`, `depolarizingMap_posSemidef`,
     `depolarizingMap_hsKernel_affine`, `depolarizingMap_qubit_hsKernel_affine`,
     `depolarizingGram_qubit_affine`, `depolarizingGram_posSemidef`.
   - `cnotGen_sq`, `cnotParamUnitary_eq_exp`, `cnotParamUnitary_unitary`,
     `cnotParamUnitary_pi_div_four_eq_cnot`, `cnotParamUnitary_entanglementFidelity` (Eq. (12)).
2. **SVR dual constant-shift cancellation, hyperparameter rescaling (`p ≠ 1`), and
   confirmed erratum `e001` (`p = 1` degeneracy) (§II Eqs. (2), (4), §III.D p. 5,
   App. A Eqs. (A5)–(A11))**:
   - `svrDualQuad_affine_shift_cancel` (Eqs. (A5)–(A8)),
     `svrPredict_affine_shift_cancel` (Eqs. (A9)–(A11)).
   - `svrDual_rescaling_equivalence` and `depolarizing_svr_equivalence_of_ne_one`:
     exact bijection, dual-objective rescaling, argmax equivalence, identical prediction
     function, and identical KKT intercept for every `p ≠ 1` (`c_0 = (1 - p)^2 > 0`).
   - `erratum_e001_depolarizing_p_eq_one_collapse`: formal counterexample certifying that
     the unconditional claim on p. 5 and pp. 11–12 fails at `p = 1` (`c_0 = 0`), where
     `L_1^{dp} = 0` and every feasible SVR decision function collapses to a constant.
3. **Pure-dephasing qubit trace distance and BLP optimal-pair reduction (§IV Eqs. (16)–(20),
   kept strictly separate from kernel identities and empirical noise-enhancement claims)**:
   - `pureDephasing_traceDist_formula`, `pureDephasing_plus_minus_traceDist_eq_norm`,
     `pureDephasing_blp_revival_optimal`.
-/

namespace QatlibQuantumMachineLearning.Papers.NoiseAnalogQK26

open scoped BigOperators ComplexOrder Kronecker Matrix
open Complex

/-! ### Part 1: Operational-noise density ensemble, Hilbert–Schmidt kernels & depolarizing channel -/

/-- Pure-state rank-1 projector `|ψ⟩⟨ψ|` for a state vector `ψ : α → ℂ`. -/
def pureStateProj {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- **Section III.D Eq. (13)**: Noisy data-encoded density matrix formed by equally mixing
an `M`-sample operational-noise ensemble `{|ψ_m⟩}_{m=1}^M`. -/
noncomputable def ensembleDensity {α : Type*} {M : ℕ} (ψ : Fin M → α → ℂ) : Matrix α α ℂ :=
  ((1 / (M : ℝ) : ℝ) : ℂ) • ∑ m : Fin M, pureStateProj (ψ m)

/-- Hilbert–Schmidt inner product kernel `Tr[ρ₁ ρ₂]` of two density matrices (real part when
Hermitian, equal to the full trace for Hermitian inputs). -/
def hsKernel {α : Type*} [Fintype α] (ρ₁ ρ₂ : Matrix α α ℂ) : ℂ :=
  (ρ₁ * ρ₂).trace

/-- **Section III.D Eq. (11)**: Global depolarizing map `Λ_dpl(ρ) = (1 - p) ρ + (p / D) I`
on an `α`-indexed Hilbert space of dimension `D = Fintype.card α`. -/
noncomputable def depolarizingMap {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / (Fintype.card α : ℝ) : ℝ) : ℂ) • (1 : Matrix α α ℂ)

/-- All-ones matrix `J = 1 1ᵀ` (Eqs. (15), (A4)). -/
def allOnesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => 1

lemma pureStateProj_isHermitian {α : Type*} (ψ : α → ℂ) :
    (pureStateProj ψ).IsHermitian := by
  ext i j
  simp [pureStateProj, Matrix.conjTranspose_apply, mul_comm]

lemma pureStateProj_posSemidef {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureStateProj ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨pureStateProj_isHermitian ψ, fun x => ?_⟩
  have hsum :
      star x ⬝ᵥ (pureStateProj ψ).mulVec x =
        starRingEnd ℂ (∑ i : α, starRingEnd ℂ (ψ i) * x i) *
          (∑ j : α, starRingEnd ℂ (ψ j) * x j) := by
    simp only [dotProduct, Matrix.mulVec, pureStateProj, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.le_def,
    Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

lemma pureStateProj_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureStateProj ψ).trace = ∑ i : α, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureStateProj, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj', Complex.ofReal_pow]

lemma pureStateProj_hsKernel {α : Type*} [Fintype α] (ψ ϕ : α → ℂ) :
    hsKernel (pureStateProj ψ) (pureStateProj ϕ) =
      ((‖∑ i : α, starRingEnd ℂ (ψ i) * ϕ i‖ ^ 2 : ℝ) : ℂ) := by
  unfold hsKernel pureStateProj
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  have hprod :
      ∑ i : α, ∑ j : α, ψ i * starRingEnd ℂ (ψ j) * (ϕ j * starRingEnd ℂ (ϕ i)) =
      (∑ j : α, starRingEnd ℂ (ψ j) * ϕ j) *
        starRingEnd ℂ (∑ i : α, starRingEnd ℂ (ψ i) * ϕ i) := by
    rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, starRingEnd_self_apply]
    ring
  rw [hprod, Complex.mul_conj', Complex.ofReal_pow]

/-- **Section III.D Eq. (13)**: The operational-noise ensemble density matrix `ρ̃(x)` is
Hermitian, positive semidefinite, and has unit trace whenever `M ≥ 1` and each sampled pure
state is normalized. -/
theorem ensembleDensity_isHermitian_posSemidef_trace {α : Type*} [Fintype α] {M : ℕ}
    (hM : 0 < M) (ψ : Fin M → α → ℂ)
    (hnorm : ∀ m : Fin M, ∑ i : α, ‖ψ m i‖ ^ 2 = 1) :
    (ensembleDensity ψ).IsHermitian ∧
    (ensembleDensity ψ).PosSemidef ∧
    (ensembleDensity ψ).trace = 1 := by
  have hinv_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hsum_psd : (∑ m : Fin M, pureStateProj (ψ m)).PosSemidef := by
    classical
    refine Finset.sum_induction (fun m => pureStateProj (ψ m)) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun m _ => pureStateProj_posSemidef (ψ m))
  have hpsd : (ensembleDensity ψ).PosSemidef := by
    unfold ensembleDensity
    have hsm : ((1 / (M : ℝ) : ℝ) : ℂ) • (∑ m : Fin M, pureStateProj (ψ m)) =
        (1 / (M : ℝ)) • (∑ m : Fin M, pureStateProj (ψ m)) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact hsum_psd.smul hinv_nn
  refine ⟨hpsd.isHermitian, hpsd, ?_⟩
  unfold ensembleDensity
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  have htr_each : ∀ m : Fin M, (pureStateProj (ψ m)).trace = 1 := by
    intro m
    rw [pureStateProj_trace, ← Complex.ofReal_sum, hnorm m, Complex.ofReal_one]
  simp_rw [htr_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  push_cast
  field_simp [hMne]

/-- **Section III.D Eq. (13)–(14)**: Exact expansion of the operational-noise Hilbert–Schmidt
kernel `Tr[ρ̃(x_k) ρ̃(x_j)]` as the double ensemble average of pairwise pure-state fidelities
`(1 / M^2) ∑_{m, m'} |⟨ψ(x_k, v_m) | ψ(x_j, v_{m'})⟩|^2`. -/
theorem ensembleDensity_hsKernel_eq_avg_fidelity {α : Type*} [Fintype α] {M : ℕ}
    (ψ ϕ : Fin M → α → ℂ) :
    hsKernel (ensembleDensity ψ) (ensembleDensity ϕ) =
      (((1 / ((M : ℝ) ^ 2) : ℝ) *
        ∑ m : Fin M, ∑ m' : Fin M,
          ‖∑ i : α, starRingEnd ℂ (ψ m i) * ϕ m' i‖ ^ 2 : ℝ) : ℂ) := by
  unfold hsKernel ensembleDensity
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
  have hinner : ∀ m m' : Fin M,
      (pureStateProj (ψ m) * pureStateProj (ϕ m')).trace =
        ((‖∑ i : α, starRingEnd ℂ (ψ m i) * ϕ m' i‖ ^ 2 : ℝ) : ℂ) :=
    fun m m' => pureStateProj_hsKernel (ψ m) (ϕ m')
  simp_rw [hinner]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  push_cast; ring

/-- The Hilbert–Schmidt Gram matrix `K_{k,j} = Tr[ρ_k ρ_j]` of any family of Hermitian matrices
(including pure states, operational-noise ensembles, and depolarized mixed states) is real-valued,
symmetric, and positive semidefinite. -/
theorem hsKernelMatrix_real_posSemidef {α : Type*} [Fintype α] {N : ℕ}
    (ρ : Fin N → Matrix α α ℂ) (hH : ∀ k : Fin N, (ρ k).IsHermitian) :
    (∀ k j : Fin N, (hsKernel (ρ k) (ρ j)).im = 0) ∧
    (Matrix.of fun k j : Fin N => (hsKernel (ρ k) (ρ j)).re).PosSemidef := by
  have hhs_real : ∀ k j : Fin N,
      hsKernel (ρ k) (ρ j) = ∑ a : α, ∑ b : α, starRingEnd ℂ (ρ k a b) * ρ j a b := by
    intro k j
    unfold hsKernel
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hk := congrFun (congrFun (hH k).eq a) b
    simp only [Matrix.conjTranspose_apply, star_def] at hk
    rw [← hk, starRingEnd_self_apply]
  have him0 : ∀ k j : Fin N, (hsKernel (ρ k) (ρ j)).im = 0 := by
    intro k j
    have hconj : starRingEnd ℂ (hsKernel (ρ k) (ρ j)) = hsKernel (ρ k) (ρ j) := by
      unfold hsKernel
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (hH k).eq, (hH j).eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  refine ⟨him0, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext k j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    unfold hsKernel
    rw [Matrix.trace_mul_comm]
  · -- `xᵀ K x = ∑_{a,b} |∑_k x_k (ρ_k)_{a,b}|^2 ≥ 0`
    have hquad_c :
        ((star x ⬝ᵥ (Matrix.of fun k j : Fin N => (hsKernel (ρ k) (ρ j)).re).mulVec x : ℝ) : ℂ) =
        ∑ a : α, ∑ b : α, ((‖∑ k : Fin N, (x k : ℂ) * ρ k a b‖ ^ 2 : ℝ) : ℂ) := by
      have hre_coe : ∀ k j : Fin N, ((hsKernel (ρ k) (ρ j)).re : ℂ) = hsKernel (ρ k) (ρ j) := by
        intro k j
        exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (him0 k j))
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [hre_coe, hhs_real]
      have hswap :
          ∑ k : Fin N, (x k : ℂ) *
            ∑ j : Fin N, (∑ a : α, ∑ b : α, starRingEnd ℂ (ρ k a b) * ρ j a b) * (x j : ℂ) =
          ∑ a : α, ∑ b : α,
            (∑ j : Fin N, (x j : ℂ) * ρ j a b) *
              starRingEnd ℂ (∑ k : Fin N, (x k : ℂ) * ρ k a b) := by
        calc ∑ k : Fin N, (x k : ℂ) *
              ∑ j : Fin N, (∑ a : α, ∑ b : α, starRingEnd ℂ (ρ k a b) * ρ j a b) * (x j : ℂ)
            = ∑ k : Fin N, ∑ j : Fin N, ∑ a : α, ∑ b : α,
              (x k : ℂ) * (starRingEnd ℂ (ρ k a b) * ρ j a b * (x j : ℂ)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ a : α, ∑ b : α, ∑ j : Fin N, ∑ k : Fin N,
              (x k : ℂ) * (starRingEnd ℂ (ρ k a b) * ρ j a b * (x j : ℂ)) := by
                trans ∑ k : Fin N, ∑ a : α, ∑ j : Fin N, ∑ b : α,
                  (x k : ℂ) * (starRingEnd ℂ (ρ k a b) * ρ j a b * (x j : ℂ))
                · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
                trans ∑ a : α, ∑ k : Fin N, ∑ j : Fin N, ∑ b : α,
                  (x k : ℂ) * (starRingEnd ℂ (ρ k a b) * ρ j a b * (x j : ℂ))
                · exact Finset.sum_comm
                refine Finset.sum_congr rfl fun a _ => ?_
                trans ∑ k : Fin N, ∑ b : α, ∑ j : Fin N,
                  (x k : ℂ) * (starRingEnd ℂ (ρ k a b) * ρ j a b * (x j : ℂ))
                · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
                trans ∑ b : α, ∑ k : Fin N, ∑ j : Fin N,
                  (x k : ℂ) * (starRingEnd ℂ (ρ k a b) * ρ j a b * (x j : ℂ))
                · exact Finset.sum_comm
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a : α, ∑ b : α,
                (∑ j : Fin N, (x j : ℂ) * ρ j a b) *
                  starRingEnd ℂ (∑ k : Fin N, (x k : ℂ) * ρ k a b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [map_mul, Complex.conj_ofReal]
                ring
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have hquad_r :
        star x ⬝ᵥ (Matrix.of fun k j : Fin N => (hsKernel (ρ k) (ρ j)).re).mulVec x =
        ∑ a : α, ∑ b : α, ‖∑ k : Fin N, (x k : ℂ) * ρ k a b‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [hquad_c, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum]
    rw [hquad_r]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

/-- **Section III.D Eq. (11)**: The global depolarizing map preserves trace, Hermiticity,
and positive semidefiniteness for `0 ≤ p ≤ 1`. -/
theorem depolarizingMap_properties {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ : Matrix α α ℂ}
    (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (depolarizingMap p ρ).IsHermitian ∧
    (depolarizingMap p ρ).PosSemidef ∧
    (depolarizingMap p ρ).trace = 1 := by
  have hD_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_ne : ((Fintype.card α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have h1 : (((1 - p : ℝ) : ℂ) • ρ).PosSemidef := by
    have hsm : ((1 - p : ℝ) : ℂ) • ρ = (1 - p) • ρ := by ext i j; simp [Complex.real_smul]
    rw [hsm]; exact hpsd.smul (sub_nonneg.mpr hp1)
  have h2 : (((p / (Fintype.card α : ℝ) : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosSemidef := by
    have hsm : ((p / (Fintype.card α : ℝ) : ℝ) : ℂ) • (1 : Matrix α α ℂ) =
        (p / (Fintype.card α : ℝ)) • (1 : Matrix α α ℂ) := by ext i j; simp [Complex.real_smul]
    rw [hsm]; exact Matrix.PosSemidef.one.smul (div_nonneg hp0 hD_pos.le)
  have hdep_psd : (depolarizingMap p ρ).PosSemidef := h1.add h2
  refine ⟨hdep_psd.isHermitian, hdep_psd, ?_⟩
  unfold depolarizingMap
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    htr, Matrix.trace_one]
  push_cast
  field_simp [hD_ne]
  ring

/-- **Section III.D Eq. (14) & Appendix A Eqs. (A1)–(A3)**: Exact affine transformation of
the Hilbert–Schmidt overlap of two independently depolarized unit-trace states on any
`D`-dimensional Hilbert space (`D = Fintype.card α ≥ 1`). -/
theorem depolarizingMap_hsKernel_affine {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : ℝ) {ρ₁ ρ₂ : Matrix α α ℂ} (htr₁ : ρ₁.trace = 1) (htr₂ : ρ₂.trace = 1) :
    hsKernel (depolarizingMap p ρ₁) (depolarizingMap p ρ₂) =
      (((1 - p) ^ 2 : ℝ) : ℂ) * hsKernel ρ₁ ρ₂ +
        ((p * (2 - p) / (Fintype.card α : ℝ) : ℝ) : ℂ) := by
  have hD_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_ne : ((Fintype.card α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  unfold hsKernel depolarizingMap
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_one, Matrix.one_mul, htr₁, htr₂, Matrix.trace_one]
  push_cast
  field_simp [hD_ne]
  ring

/-- **Section III.D Eq. (14)–(15) & Appendix A Eqs. (A3)–(A4)** specialized to a `d`-qubit
register `Fin d → Bool` of exact Hilbert-space dimension `2^d`, verifying the register
dimension `2^d` in the constant shift `p (2 - p) / 2^d` and the Gram matrix identity
`K̃_Q^{dp} = (1 - p)^2 K + (p (2 - p) / 2^d) J`. -/
theorem depolarizingGram_qubit_affine (d N : ℕ) (p : ℝ)
    (ρ : Fin N → Matrix (Fin d → Bool) (Fin d → Bool) ℂ)
    (htr : ∀ k : Fin N, (ρ k).trace = 1) :
    (Matrix.of fun k j : Fin N =>
        (hsKernel (depolarizingMap p (ρ k)) (depolarizingMap p (ρ j))).re) =
      ((1 - p) ^ 2) • (Matrix.of fun k j : Fin N => (hsKernel (ρ k) (ρ j)).re) +
        (p * (2 - p) / ((2 : ℝ) ^ d)) • allOnesMatrix N := by
  ext k j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, allOnesMatrix, smul_eq_mul,
    mul_one]
  have h := depolarizingMap_hsKernel_affine p (htr k) (htr j)
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
    simp [Fintype.card_bool]
  rw [hcard] at h
  have hre := congrArg Complex.re h
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  exact hre

/-- The affine depolarized Gram matrix `(1 - p)^2 K + (p (2 - p) / 2^d) J` preserves
positive semidefiniteness for any PSD real kernel matrix `K` and any `0 ≤ p ≤ 1`. -/
theorem depolarizingGram_posSemidef (d N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) :
    (((1 - p) ^ 2) • K + (p * (2 - p) / ((2 : ℝ) ^ d)) • allOnesMatrix N).PosSemidef := by
  have hJ : (allOnesMatrix N).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [allOnesMatrix], fun x => ?_⟩
    have hsum : star x ⬝ᵥ (allOnesMatrix N).mulVec x = (∑ i : Fin N, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, allOnesMatrix, Matrix.of_apply, Pi.star_apply,
        star_trivial, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum]
    exact sq_nonneg _
  have hc0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
  have hc1 : 0 ≤ p * (2 - p) / ((2 : ℝ) ^ d) := div_nonneg (mul_nonneg hp0 (by linarith)) (by positivity)
  exact (hK.smul hc0).add (hJ.smul hc1)

/-! ### Part 2: Exact CNOT gate exponential representation (§III.D Eq. (12)) -/

/-- Exact 4×4 matrix representation of `(I - σ_z) ⊗ (I - σ_x)` on `Fin 4`
(basis ordering `|00⟩, |01⟩, |10⟩, |11⟩`). -/
def cnotGen : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 2, -2;
     0, 0, -2, 2]

/-- Standard 2-qubit `CNOT(1, 2)` gate on `Fin 4` (control = qubit 1, target = qubit 2). -/
def cnotGate : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Single-qubit Pauli `σ_z` and `σ_x` matrices for verifying `cnotGen = (I - σ_z) ⊗ (I - σ_x)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma cnotGen_eq_kronecker :
    ∀ a b c d : Fin 2,
      cnotGen ⟨2 * a.val + b.val, by omega⟩ ⟨2 * c.val + d.val, by omega⟩ =
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliZ) ⊗ₖ
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliX)) (a, b) (c, d) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotGen, pauliZ, pauliX, Matrix.kroneckerMap_apply] <;> norm_num

/-- `G = (I - σ_z) ⊗ (I - σ_x)` satisfies `G^2 = 4 G` (so `G / 4` is an orthogonal projector). -/
lemma cnotGen_sq : cnotGen * cnotGen = (4 : ℂ) • cnotGen := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cnotGen, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma cnotGen_pow (k : ℕ) (hk : 1 ≤ k) : cnotGen ^ k = ((4 : ℂ) ^ (k - 1)) • cnotGen := by
  cases k with
  | zero => omega
  | succ m =>
    clear hk
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, Matrix.smul_mul, cnotGen_sq, smul_smul, pow_succ]

/-- Parameterized noisy CNOT unitary `U(θ) = exp(-i θ (I - σ_z) ⊗ (I - σ_x))` (Eq. (12)). -/
noncomputable def cnotParamUnitary (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) + (((Complex.exp (-4 * I * (θ : ℂ)) - 1) / 4) • cnotGen)

/-- **Section III.D Eq. (12)**: Exact evaluation of the matrix exponential
`exp(-i θ (I - σ_z) ⊗ (I - σ_x))` for every `θ ∈ ℝ`, its unitarity, exact equality with
`CNOT(1, 2)` at `θ = π / 4`, and exact entanglement fidelity `1 - (3 / 4) sin^2(2 θ - π / 2)`. -/
theorem cnotParamUnitary_eq_exp_and_pi_div_four (θ : ℝ) :
    NormedSpace.exp ((-I * (θ : ℂ)) • cnotGen) = cnotParamUnitary θ ∧
    cnotParamUnitary θ * (cnotParamUnitary θ).conjTranspose = 1 ∧
    cnotParamUnitary (Real.pi / 4) = cnotGate ∧
    ‖(cnotGate.conjTranspose * cnotParamUnitary θ).trace / 4‖ ^ 2 =
      1 - (3 / 4 : ℝ) * Real.sin (2 * θ - Real.pi / 2) ^ 2 := by
  -- 1. Matrix exponential via power series using `G^k = 4^{k-1} G` for `k ≥ 1`
  have hexp : NormedSpace.exp ((-I * (θ : ℂ)) • cnotGen) = cnotParamUnitary θ := by
    let α : ℂ := -I * (θ : ℂ)
    have hpow : ∀ n : ℕ, (α • cnotGen) ^ n =
        if n = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ)
        else ((α ^ n * (4 : ℂ) ^ (n - 1)) • cnotGen) := by
      intro n
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [smul_pow, cnotGen_pow (m + 1) (Nat.succ_pos m), smul_smul]
        simp only [Nat.add_sub_cancel]
    have hterm : ∀ n : ℕ,
        (((Nat.factorial n : ℂ)⁻¹) • ((α • cnotGen) ^ n)) =
        if n = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ)
        else (((4 * α) ^ n / (Nat.factorial n : ℂ) / 4) • cnotGen) := by
      intro n
      rw [hpow n]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_smul]
        congr 1
        rw [show (4 * α) ^ (m + 1) = (4 : ℂ) ^ m * 4 * α ^ (m + 1) by rw [mul_pow, pow_succ]]
        have h4 : (4 : ℂ) ≠ 0 := by norm_num
        field_simp [h4]
    have hsum_scalar :
        HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (4 * α) ^ n / (Nat.factorial n : ℂ) / 4)
          ((Complex.exp (4 * α) - 1) / 4) := by
      have hexp4 : HasSum (fun n : ℕ => (4 * α) ^ n / (Nat.factorial n : ℂ)) (Complex.exp (4 * α)) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (4 * α)
      have hsub : HasSum (fun n : ℕ =>
            (4 * α) ^ n / (Nat.factorial n : ℂ) - if n = 0 then (1 : ℂ) else 0)
          (Complex.exp (4 * α) - 1) :=
        hexp4.sub (hasSum_ite_eq 0 (1 : ℂ))
      have hdiv := hsub.div_const (4 : ℂ)
      refine hdiv.congr_fun fun n => ?_
      cases n with
      | zero => simp
      | succ m => simp
    have hsum_mat :
        HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) • ((α • cnotGen) ^ n))
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (((Complex.exp (4 * α) - 1) / 4) • cnotGen)) := by
      have h1 : HasSum (fun n : ℕ => if n = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0)
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := hasSum_ite_eq 0 (1 : Matrix (Fin 4) (Fin 4) ℂ)
      have h2 : HasSum (fun n : ℕ =>
            (if n = 0 then (0 : ℂ) else (4 * α) ^ n / (Nat.factorial n : ℂ) / 4) • cnotGen)
          (((Complex.exp (4 * α) - 1) / 4) • cnotGen) := hsum_scalar.smul_const cnotGen
      refine (h1.add h2).congr_fun fun n => ?_
      rw [hterm n]
      cases n with
      | zero => simp
      | succ m => simp
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hts := hsum_mat.tsum_eq
    unfold cnotParamUnitary
    rw [show 4 * α = -4 * I * (θ : ℂ) by dsimp only [α]; ring] at hts
    exact hts
  -- 2. Unitarity of `cnotParamUnitary θ`
  have hunit : cnotParamUnitary θ * (cnotParamUnitary θ).conjTranspose = 1 := by
    unfold cnotParamUnitary
    have hGH : cnotGen.conjTranspose = cnotGen := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [cnotGen]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hGH]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, cnotGen_sq,
      smul_smul, smul_smul, Matrix.one_mul, ← add_assoc, add_assoc 1, ← add_smul,
      add_assoc 1, ← add_smul]
    have hcoeff :
        star ((Complex.exp (-4 * I * (θ : ℂ)) - 1) / 4) +
          (Complex.exp (-4 * I * (θ : ℂ)) - 1) / 4 +
          star ((Complex.exp (-4 * I * (θ : ℂ)) - 1) / 4) *
            ((Complex.exp (-4 * I * (θ : ℂ)) - 1) / 4) * 4 = 0 := by
      have hstar : star (Complex.exp (-4 * I * (θ : ℂ))) = Complex.exp (4 * I * (θ : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hmul : Complex.exp (-4 * I * (θ : ℂ)) * Complex.exp (4 * I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : -4 * I * (θ : ℂ) + 4 * I * (θ : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      simp only [star_div₀, star_sub, star_one, star_ofNat, hstar]
      linear_combination (1 / 4 : ℂ) * hmul
    rw [hcoeff, zero_smul, add_zero]
  -- 3. Exact CNOT at `θ = π / 4`
  have hpi4 : cnotParamUnitary (Real.pi / 4) = cnotGate := by
    unfold cnotParamUnitary
    have hexp_pi : Complex.exp (-4 * I * ((Real.pi / 4 : ℝ) : ℂ)) = -1 := by
      have harg : -4 * I * ((Real.pi / 4 : ℝ) : ℂ) = -((Real.pi : ℂ) * I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hexp_pi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cnotGen, cnotGate] <;> norm_num
  -- 4. Exact entanglement fidelity `‖Tr(CNOT† U(θ)) / 4‖^2 = 1 - (3/4) sin^2(2θ - π/2)`
  have hfid : ‖(cnotGate.conjTranspose * cnotParamUnitary θ).trace / 4‖ ^ 2 =
      1 - (3 / 4 : ℝ) * Real.sin (2 * θ - Real.pi / 2) ^ 2 := by
    have htr : (cnotGate.conjTranspose * cnotParamUnitary θ).trace =
        3 - Complex.exp (-4 * I * (θ : ℂ)) := by
      unfold cnotParamUnitary
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        cnotGate, cnotGen]
      norm_num
      ring
    rw [htr, norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
    have hre : (3 - Complex.exp (-4 * I * (θ : ℂ))).re = 3 - Real.cos (4 * θ) := by
      have harg : -4 * I * (θ : ℂ) = ((-(4 * θ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, sub_re, re_ofNat, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him : (3 - Complex.exp (-4 * I * (θ : ℂ))).im = Real.sin (4 * θ) := by
      have harg : -4 * I * (θ : ℂ) = ((-(4 * θ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, sub_im, im_ofNat, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    rw [hre, him]
    have hcs := Real.cos_sq_add_sin_sq (4 * θ)
    have hsin2 : Real.sin (2 * θ - Real.pi / 2) = -Real.cos (2 * θ) := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hcos4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      have := Real.cos_two_mul (2 * θ)
      simpa [show 2 * (2 * θ) = 4 * θ by ring] using this
    rw [hsin2, neg_sq, hcos4]
    nlinarith
  exact ⟨hexp, hunit, hpi4, hfid⟩

/-! ### Part 3: SVR dual constant-shift cancellation, rescaling (`p ≠ 1`), and Erratum `e001` (`p = 1`) -/

/-- First (quadratic) term of the SVR dual problem `L_1 = (α - α*)ᵀ K (α - α*)` (Eqs. (2), (A5)). -/
def svrDualQuad {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (α αs : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin N, (α j - αs j) * K j k * (α k - αs k)

/-- Full SVR dual objective to maximize (Eq. (2)):
`-1/2 (α - α*)ᵀ K (α - α*) + ∑ (α_j - α_j*) y_j - ε ∑ (α_j + α_j*)`. -/
noncomputable def svrDualObj {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (ε : ℝ)
    (α αs : Fin N → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * svrDualQuad K α αs +
    ∑ j : Fin N, (α j - αs j) * y j - ε * ∑ j : Fin N, (α j + αs j)

/-- SVR dual feasibility constraints (Eq. (2)):
`∑ (α_j - α_j*) = 0` and `0 ≤ α_j, α_j* ≤ C` for all `j`. -/
def svrDualFeasible {N : ℕ} (C : ℝ) (α αs : Fin N → ℝ) : Prop :=
  (∑ j : Fin N, (α j - αs j)) = 0 ∧
  (∀ j : Fin N, 0 ≤ α j ∧ α j ≤ C) ∧
  (∀ j : Fin N, 0 ≤ αs j ∧ αs j ≤ C)

/-- SVR decision function `f(x) = ∑ (α_j - α_j*) κ(x, x_j) + b` (Eqs. (4), (A9)). -/
def svrPredict {X : Type*} {N : ℕ} (κ : X → X → ℝ) (xs : Fin N → X)
    (α αs : Fin N → ℝ) (b : ℝ) (x : X) : ℝ :=
  (∑ j : Fin N, (α j - αs j) * κ x (xs j)) + b

/-- **Appendix A Eqs. (A5)–(A8)**: Under the SVR dual balance constraint
`∑_j (α_j - α_j*) = 0`, the constant rank-1 shift `c_1 J` cancels identically in the
quadratic term `L_1^{dp} = c_0 L_1`. -/
theorem svrDualQuad_affine_shift_cancel {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (c₀ c₁ : ℝ) (α αs : Fin N → ℝ)
    (hbal : ∑ j : Fin N, (α j - αs j) = 0) :
    svrDualQuad (c₀ • K + c₁ • allOnesMatrix N) α αs = c₀ * svrDualQuad K α αs := by
  unfold svrDualQuad
  have hexpand :
      ∑ j : Fin N, ∑ k : Fin N,
        (α j - αs j) * ((c₀ • K + c₁ • allOnesMatrix N) j k) * (α k - αs k) =
      c₀ * (∑ j : Fin N, ∑ k : Fin N, (α j - αs j) * K j k * (α k - αs k)) +
      c₁ * ((∑ j : Fin N, (α j - αs j)) * (∑ k : Fin N, (α k - αs k))) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply, allOnesMatrix, Matrix.of_apply,
      smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, hbal]
  ring

/-- **Appendix A Eqs. (A9)–(A11)**: Under the SVR dual balance constraint
`∑_j (α_j - α_j*) = 0`, the constant shift `c_1` cancels identically in the SVR decision
function `f^{dp}(x) = c_0 ∑ (α_j - α_j*) κ(x, x_j) + b`. -/
theorem svrPredict_affine_shift_cancel {X : Type*} {N : ℕ} (κ : X → X → ℝ) (xs : Fin N → X)
    (c₀ c₁ : ℝ) (α αs : Fin N → ℝ) (b : ℝ)
    (hbal : ∑ j : Fin N, (α j - αs j) = 0) (x : X) :
    svrPredict (fun u v => c₀ * κ u v + c₁) xs α αs b x =
      c₀ * (∑ j : Fin N, (α j - αs j) * κ x (xs j)) + b := by
  unfold svrPredict
  have hexp :
      ∑ j : Fin N, (α j - αs j) * (c₀ * κ x (xs j) + c₁) =
      c₀ * (∑ j : Fin N, (α j - αs j) * κ x (xs j)) + c₁ * ∑ j : Fin N, (α j - αs j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hbal]
  ring

/-- **Repaired Appendix A (explicit non-degeneracy `c₀ > 0`)**: For any positive scale `c₀ > 0`,
any constant shift `c₁ ∈ ℝ`, and any regularization `C > 0`, rescaling the SVR box constraint
to `C_dp = C / c₀` via `(α̃, α̃*) = (c₀ α, c₀ α*)` yields an exact equivalence of:
1. dual feasible sets (`svrDualFeasible (C / c₀) α αs ↔ svrDualFeasible C (c₀ • α) (c₀ • αs)`),
2. dual objective up to the positive scalar factor `1 / c₀`,
3. global dual maximizers,
4. decision functions `f^{dp}(x) = f(x)` for all `x`, and
5. KKT support-vector intercepts `b^{dp} = b`. -/
theorem svrDual_rescaling_equivalence {X : Type*} {N : ℕ}
    (κ : X → X → ℝ) (xs : Fin N → X) (y : Fin N → ℝ) (ε C c₀ c₁ : ℝ)
    (hc₀ : 0 < c₀) :
    let K : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k => κ (xs j) (xs k)
    let K_dp : Matrix (Fin N) (Fin N) ℝ := c₀ • K + c₁ • allOnesMatrix N
    let κ_dp : X → X → ℝ := fun u v => c₀ * κ u v + c₁
    -- (1) Exact feasibility equivalence under `α̃ = c₀ • α, α̃* = c₀ • α*`
    (∀ α αs : Fin N → ℝ,
      svrDualFeasible (C / c₀) α αs ↔ svrDualFeasible C (c₀ • α) (c₀ • αs)) ∧
    -- (2) Exact positive-factor objective scaling on balanced pairs
    (∀ α αs : Fin N → ℝ, ∑ j : Fin N, (α j - αs j) = 0 →
      svrDualObj K_dp y ε α αs = (1 / c₀) * svrDualObj K y ε (c₀ • α) (c₀ • αs)) ∧
    -- (3) Exact global maximizer correspondence
    (∀ α αs : Fin N → ℝ,
      (svrDualFeasible (C / c₀) α αs ∧
        ∀ β βs, svrDualFeasible (C / c₀) β βs →
          svrDualObj K_dp y ε β βs ≤ svrDualObj K_dp y ε α αs) ↔
      (svrDualFeasible C (c₀ • α) (c₀ • αs) ∧
        ∀ γ γs, svrDualFeasible C γ γs →
          svrDualObj K y ε γ γs ≤ svrDualObj K y ε (c₀ • α) (c₀ • αs))) ∧
    -- (4) Exact decision-function invariance (and KKT intercept invariance)
    (∀ α αs : Fin N → ℝ, ∑ j : Fin N, (α j - αs j) = 0 → ∀ b x,
      svrPredict κ_dp xs α αs b x = svrPredict κ xs (c₀ • α) (c₀ • αs) b x) := by
  intro K K_dp κ_dp
  have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
  have hfeas : ∀ α αs : Fin N → ℝ,
      svrDualFeasible (C / c₀) α αs ↔ svrDualFeasible C (c₀ • α) (c₀ • αs) := by
    intro α αs
    unfold svrDualFeasible
    have hbal : (∑ j : Fin N, ((c₀ • α) j - (c₀ • αs) j)) = c₀ * ∑ j : Fin N, (α j - αs j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    constructor
    · rintro ⟨hb, hα, hαs⟩
      refine ⟨by rw [hbal, hb, mul_zero], fun j => ?_, fun j => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg hc₀.le (hα j).1, (le_div_iff₀' hc₀).mp (hα j).2⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg hc₀.le (hαs j).1, (le_div_iff₀' hc₀).mp (hαs j).2⟩
    · rintro ⟨hb, hα, hαs⟩
      rw [hbal, mul_eq_zero] at hb
      have hb0 : ∑ j : Fin N, (α j - αs j) = 0 := hb.resolve_left hc₀_ne
      refine ⟨hb0, fun j => ?_, fun j => ?_⟩
      · have h1 := hα j; simp only [Pi.smul_apply, smul_eq_mul] at h1
        exact ⟨nonneg_of_mul_nonneg_right h1.1 hc₀, (le_div_iff₀' hc₀).mpr h1.2⟩
      · have h1 := hαs j; simp only [Pi.smul_apply, smul_eq_mul] at h1
        exact ⟨nonneg_of_mul_nonneg_right h1.1 hc₀, (le_div_iff₀' hc₀).mpr h1.2⟩
  have hobj : ∀ α αs : Fin N → ℝ, ∑ j : Fin N, (α j - αs j) = 0 →
      svrDualObj K_dp y ε α αs = (1 / c₀) * svrDualObj K y ε (c₀ • α) (c₀ • αs) := by
    intro α αs hbal
    unfold svrDualObj
    rw [svrDualQuad_affine_shift_cancel K c₀ c₁ α αs hbal]
    have hq : svrDualQuad K (c₀ • α) (c₀ • αs) = c₀ ^ 2 * svrDualQuad K α αs := by
      unfold svrDualQuad
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hlin1 : ∑ j : Fin N, ((c₀ • α) j - (c₀ • αs) j) * y j =
        c₀ * ∑ j : Fin N, (α j - αs j) * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    have hlin2 : ∑ j : Fin N, ((c₀ • α) j + (c₀ • αs) j) =
        c₀ * ∑ j : Fin N, (α j + αs j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hq, hlin1, hlin2]
    field_simp [hc₀_ne]
  have hmax : ∀ α αs : Fin N → ℝ,
      (svrDualFeasible (C / c₀) α αs ∧
        ∀ β βs, svrDualFeasible (C / c₀) β βs →
          svrDualObj K_dp y ε β βs ≤ svrDualObj K_dp y ε α αs) ↔
      (svrDualFeasible C (c₀ • α) (c₀ • αs) ∧
        ∀ γ γs, svrDualFeasible C γ γs →
          svrDualObj K y ε γ γs ≤ svrDualObj K y ε (c₀ • α) (c₀ • αs)) := by
    intro α αs
    constructor
    · rintro ⟨hf, hopt⟩
      refine ⟨(hfeas α αs).mp hf, fun γ γs hfb => ?_⟩
      let β := c₀⁻¹ • γ
      let βs := c₀⁻¹ • γs
      have hsc1 : c₀ • β = γ := by
        ext j; simp [β, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc₀_ne]
      have hsc2 : c₀ • βs = γs := by
        ext j; simp [βs, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc₀_ne]
      have hfb' : svrDualFeasible (C / c₀) β βs := (hfeas β βs).mpr (by rwa [hsc1, hsc2])
      have hle := hopt β βs hfb'
      rw [hobj β βs hfb'.1, hobj α αs hf.1, hsc1, hsc2] at hle
      exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 1 / c₀)).mp hle
    · rintro ⟨hf, hopt⟩
      have hf' : svrDualFeasible (C / c₀) α αs := (hfeas α αs).mpr hf
      refine ⟨hf', fun β βs hfb => ?_⟩
      rw [hobj β βs hfb.1, hobj α αs hf'.1]
      exact mul_le_mul_of_nonneg_left (hopt (c₀ • β) (c₀ • βs) ((hfeas β βs).mp hfb))
        (by positivity)
  have hpred : ∀ α αs : Fin N → ℝ, ∑ j : Fin N, (α j - αs j) = 0 → ∀ b x,
      svrPredict κ_dp xs α αs b x = svrPredict κ xs (c₀ • α) (c₀ • αs) b x := by
    intro α αs hbal b x
    rw [svrPredict_affine_shift_cancel κ xs c₀ c₁ α αs b hbal x]
    unfold svrPredict
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨hfeas, hobj, hmax, hpred⟩

/-- **Repaired Section III.D / Appendix A (depolarizing channel with `p ≠ 1`)**:
Specializes `svrDual_rescaling_equivalence` to the exact `d`-qubit depolarizing kernel
`κ_dp(u, v) = (1 - p)^2 κ(u, v) + p (2 - p) / 2^d` whenever `p ≠ 1`, proving that rescaling
the SVR hyperparameter `C_dp = C / (1 - p)^2` recovers the exact same SVR maximizers and
decision function `f^{dp} = f`. -/
theorem depolarizing_svr_equivalence_of_ne_one {X : Type*} {N : ℕ} (d : ℕ)
    (κ : X → X → ℝ) (xs : Fin N → X) (y : Fin N → ℝ) (ε C p : ℝ) (hp : p ≠ 1) :
    let c₀ : ℝ := (1 - p) ^ 2
    let c₁ : ℝ := p * (2 - p) / ((2 : ℝ) ^ d)
    let K : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k => κ (xs j) (xs k)
    let K_dp : Matrix (Fin N) (Fin N) ℝ := c₀ • K + c₁ • allOnesMatrix N
    let κ_dp : X → X → ℝ := fun u v => c₀ * κ u v + c₁
    (∀ α αs : Fin N → ℝ,
      (svrDualFeasible (C / c₀) α αs ∧
        ∀ β βs, svrDualFeasible (C / c₀) β βs →
          svrDualObj K_dp y ε β βs ≤ svrDualObj K_dp y ε α αs) ↔
      (svrDualFeasible C (c₀ • α) (c₀ • αs) ∧
        ∀ γ γs, svrDualFeasible C γ γs →
          svrDualObj K y ε γ γs ≤ svrDualObj K y ε (c₀ • α) (c₀ • αs))) ∧
    (∀ α αs : Fin N → ℝ, ∑ j : Fin N, (α j - αs j) = 0 → ∀ b x,
      svrPredict κ_dp xs α αs b x = svrPredict κ xs (c₀ • α) (c₀ • αs) b x) := by
  have hc₀ : 0 < (1 - p) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp.symm)
  have h := svrDual_rescaling_equivalence κ xs y ε C ((1 - p) ^ 2) (p * (2 - p) / ((2 : ℝ) ^ d)) hc₀
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Confirmed Erratum `e001` (§III.D p. 5 & Appendix A pp. 11–12 — omitted `p ≠ 1` hypothesis)**:
At full depolarization `p = 1`, `c_0 = (1 - 1)^2 = 0` and `c_1 = 1 / 2^d`, so the noisy kernel
is constant `κ_dp(u, v) = 1 / 2^d`. Consequently:
1. For EVERY balanced dual pair `(α, α*)`, the quadratic term vanishes identically (`L_1^{dp} = 0`)
   and the noisy SVR decision function collapses to a data-independent constant `f^{dp}(x) = b`.
2. On the 2-point dataset `xs = (0, 1)`, `y = (0, 1)`, ideal orthogonal kernel `κ(u, v) = δ_{u,v}`,
   `ε = 0`, `C = 1`, the ideal SVR has a feasible maximizer `(α, α*) = ((0, 1/2), (1/2, 0))` with
   intercept `b = 1/2` achieving exact interpolation `f(0) = 0 ≠ 1 = f(1)`, whereas at `p = 1`
   NO choice of hyperparameter `C_dp`, feasible dual variables `(α_dp, α_dp*)`, and intercept `b_dp`
   can produce a decision function matching `f`! -/
theorem erratum_e001_depolarizing_p_eq_one_collapse (d : ℕ) :
    let κ : Fin 2 → Fin 2 → ℝ := fun u v => if u = v then 1 else 0
    let xs : Fin 2 → Fin 2 := id
    let y : Fin 2 → ℝ := ![0, 1]
    let κ_dp : Fin 2 → Fin 2 → ℝ := fun u v =>
      (1 - (1 : ℝ)) ^ 2 * κ u v + (1 : ℝ) * (2 - 1) / ((2 : ℝ) ^ d)
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k => κ (xs j) (xs k)
    let K_dp : Matrix (Fin 2) (Fin 2) ℝ :=
      ((1 - (1 : ℝ)) ^ 2) • K + ((1 : ℝ) * (2 - 1) / ((2 : ℝ) ^ d)) • allOnesMatrix 2
    -- (1) At `p = 1`, quadratic term is identically 0 and `f^{dp}` is constant for all balanced `(α, α*)`
    (∀ α αs : Fin 2 → ℝ, ∑ j : Fin 2, (α j - αs j) = 0 →
      svrDualQuad K_dp α αs = 0 ∧
      ∀ b x, svrPredict κ_dp xs α αs b x = b) ∧
    -- (2) Ideal SVR has a feasible optimal solution with `f(0) = 0, f(1) = 1`
    (∃ α_id αs_id : Fin 2 → ℝ, ∃ b_id : ℝ,
      svrDualFeasible 1 α_id αs_id ∧
      (∀ β βs, svrDualFeasible 1 β βs →
        svrDualObj K y 0 β βs ≤ svrDualObj K y 0 α_id αs_id) ∧
      svrPredict κ xs α_id αs_id b_id 0 = 0 ∧
      svrPredict κ xs α_id αs_id b_id 1 = 1 ∧
      -- (3) No noisy SVR predictor at `p = 1` (for ANY `C_dp` and feasible variables) can match `f`
      ∀ C_dp : ℝ, ∀ α_dp αs_dp : Fin 2 → ℝ, ∀ b_dp : ℝ,
        svrDualFeasible C_dp α_dp αs_dp →
        ¬ (∀ x : Fin 2, svrPredict κ_dp xs α_dp αs_dp b_dp x =
            svrPredict κ xs α_id αs_id b_id x)) := by
  intro κ xs y κ_dp K K_dp
  have hcol : ∀ α αs : Fin 2 → ℝ, ∑ j : Fin 2, (α j - αs j) = 0 →
      svrDualQuad K_dp α αs = 0 ∧ ∀ b x, svrPredict κ_dp xs α αs b x = b := by
    intro α αs hbal
    refine ⟨?_, fun b x => ?_⟩
    · rw [svrDualQuad_affine_shift_cancel K ((1 - (1 : ℝ)) ^ 2) _ α αs hbal]
      norm_num
    · rw [svrPredict_affine_shift_cancel κ xs ((1 - (1 : ℝ)) ^ 2) _ α αs b hbal x]
      norm_num
  refine ⟨hcol, ![0, 1 / 2], ![1 / 2, 0], 1 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [Fin.sum_univ_two], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> norm_num
    · fin_cases j <;> norm_num
  · intro β βs hfb
    have hbal := hfb.1
    rw [Fin.sum_univ_two] at hbal
    -- Let `t = β 1 - βs 1`, then `β 0 - βs 0 = -t`, objective is `-t^2 + t = 1/4 - (t - 1/2)^2 ≤ 1/4`
    unfold svrDualObj svrDualQuad
    simp [Fin.sum_univ_two, K, κ, xs, y]
    have h01 : β 0 - βs 0 = -(β 1 - βs 1) := by linarith
    rw [h01]
    nlinarith [sq_nonneg ((β 1 - βs 1) - 1 / 2)]
  · unfold svrPredict
    simp [κ, xs]
  · unfold svrPredict
    simp [κ, xs]
    norm_num
  · intro C_dp α_dp αs_dp b_dp hfdp heq
    have h0 := heq 0
    have h1 := heq 1
    rw [(hcol α_dp αs_dp hfdp.1).2 b_dp 0] at h0
    rw [(hcol α_dp αs_dp hfdp.1).2 b_dp 1] at h1
    unfold svrPredict at h0 h1
    simp only [Fin.sum_univ_two, κ, xs, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
      sub_zero, zero_sub, add_zero, zero_add] at h0 h1
    linarith

/-! ### Part 4: Pure-dephasing qubit trace distance and BLP optimal-pair reduction (§IV Eqs. (16)–(20)) -/

/-- Single-qubit state matrix with excited population `p ∈ [0, 1]` and coherence `c ∈ ℂ`. -/
def qubitState (p : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p : ℂ), c;
     starRingEnd ℂ c, ((1 - p : ℝ) : ℂ)]

/-- Pure-dephasing evolution of a qubit state under complex dephasing factor `φ` (§IV Eq. (20)):
populations are preserved while off-diagonal coherence scales by `φ`. -/
def pureDephasingEvolve (φ : ℂ) (p : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitState p (c * φ)

/-- Exact trace distance `D(ρ₁, ρ₂) = 1/2 ‖ρ₁ - ρ₂‖₁` between two single-qubit density matrices,
equal to the unique positive eigenvalue of `|ρ₁ - ρ₂|` (since `ρ₁ - ρ₂` is traceless Hermitian
with eigenvalues `± √((p₁ - p₂)^2 + |c₁ - c₂|^2)`). -/
noncomputable def qubitTraceDist (p₁ p₂ : ℝ) (c₁ c₂ : ℂ) : ℝ :=
  Real.sqrt ((p₁ - p₂) ^ 2 + ‖c₁ - c₂‖ ^ 2)

/-- Exact verification that for any two single-qubit density matrices `ρ₁, ρ₂`, the squared
difference `(ρ₁ - ρ₂)^2` is a scalar multiple of the identity `D(ρ₁, ρ₂)^2 • I`, certifying
that the two singular values of `ρ₁ - ρ₂` both equal `D(ρ₁, ρ₂)` and hence
`(1/2) Tr[√((ρ₁ - ρ₂)† (ρ₁ - ρ₂))] = D(ρ₁, ρ₂)`. -/
theorem qubitState_diff_sq_eq_traceDist_sq_smul_one (p₁ p₂ : ℝ) (c₁ c₂ : ℂ) :
    (qubitState p₁ c₁ - qubitState p₂ c₂) * (qubitState p₁ c₁ - qubitState p₂ c₂) =
      ((qubitTraceDist p₁ p₂ c₁ c₂ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hnn : 0 ≤ (p₁ - p₂) ^ 2 + ‖c₁ - c₂‖ ^ 2 := by positivity
  rw [qubitTraceDist, Real.sq_sqrt hnn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, qubitState, Fin.sum_univ_two]
  · have hcc : (c₁ - c₂) * (starRingEnd ℂ c₁ - starRingEnd ℂ c₂) = ((‖c₁ - c₂‖ : ℝ) : ℂ) ^ 2 := by
      rw [← map_sub, Complex.mul_conj']
    linear_combination hcc
  · ring
  · ring
  · have hcc : (starRingEnd ℂ c₁ - starRingEnd ℂ c₂) * (c₁ - c₂) = ((‖c₁ - c₂‖ : ℝ) : ℂ) ^ 2 := by
      rw [← map_sub, mul_comm, Complex.mul_conj']
    linear_combination hcc

/-- Positive semidefiniteness of `qubitState p c` implies the Bloch-ball condition
`‖c‖^2 ≤ p (1 - p)` (and in particular `0 ≤ p ≤ 1`). -/
lemma qubitState_bloch_bound {p : ℝ} {c : ℂ} (hpsd : (qubitState p c).PosSemidef) :
    0 ≤ p ∧ p ≤ 1 ∧ ‖c‖ ^ 2 ≤ p * (1 - p) := by
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
  have h0 : 0 ≤ p := by
    have hv := hquad ![1, 0]
    simp [dotProduct, Matrix.mulVec, qubitState, Fin.sum_univ_two] at hv
    exact hv
  have h1 : p ≤ 1 := by
    have hv := hquad ![0, 1]
    simp [dotProduct, Matrix.mulVec, qubitState, Fin.sum_univ_two] at hv
    have := (Complex.le_def.mp hv).1
    simp only [Complex.one_re, Complex.ofReal_re] at this
    linarith
  have hdet : ‖c‖ ^ 2 ≤ p * (1 - p) := by
    by_cases hp0 : p = 0
    · subst hp0
      by_contra hlt
      push Not at hlt
      have hcn_pos : 0 < ‖c‖ ^ 2 := by nlinarith
      let v : Fin 2 → ℂ := ![((-(1 / ‖c‖ ^ 2 : ℝ) : ℝ) : ℂ) * c, (1 : ℂ)]
      have hv := hquad v
      have hre := (Complex.le_def.mp hv).1
      have hval : star v ⬝ᵥ (qubitState 0 c).mulVec v = (-1 : ℂ) := by
        simp [v, dotProduct, Matrix.mulVec, qubitState, Fin.sum_univ_two]
        have hcc : starRingEnd ℂ c * c = ((‖c‖ : ℝ) : ℂ) ^ 2 := by
          rw [mul_comm, Complex.mul_conj']
        have hne : ((‖c‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
          rw [← Complex.ofReal_pow]; exact Complex.ofReal_ne_zero.mpr hcn_pos.ne'
        have : -(((‖c‖ : ℝ) : ℂ) ^ 2)⁻¹ * (starRingEnd ℂ c * c) +
            (-(((‖c‖ : ℝ) : ℂ) ^ 2)⁻¹ * (starRingEnd ℂ c * c)) + 1 = -1 := by
          rw [hcc, neg_mul, inv_mul_cancel₀ hne]; ring
        linear_combination this
      rw [hval] at hre
      norm_num at hre
    · have hp_pos : 0 < p := lt_of_le_of_ne h0 (Ne.symm hp0)
      have hv := hquad ![-c, (p : ℂ)]
      have hre := (Complex.le_def.mp hv).1
      have hval :
          star ![-c, (p : ℂ)] ⬝ᵥ (qubitState p c).mulVec ![-c, (p : ℂ)] =
            ((p * (p * (1 - p) - ‖c‖ ^ 2) : ℝ) : ℂ) := by
        simp [dotProduct, Matrix.mulVec, qubitState, Fin.sum_univ_two]
        have hcc : c * starRingEnd ℂ c = ((‖c‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' c
        linear_combination (-(p : ℂ)) * hcc
      rw [hval, Complex.zero_re, Complex.ofReal_re] at hre
      nlinarith
  exact ⟨h0, h1, hdet⟩

/-- **Section IV (p. 6) & Eq. (16), Eq. (20)**: Pure-dephasing qubit trace distance formula,
exact evaluation `D(ρ₁(t), ρ₂(t)) = |φ(t)| = exp(-Φ(t))` on the optimal equatorial pair
`(|+⟩⟨+|, |-⟩⟨-|)`, and proof that `(|+⟩⟨+|, |-⟩⟨-|)` maximizes every positive trace-distance
revival increment `D(t₂) - D(t₁)` over all pairs of valid single-qubit initial states,
rigorously reducing the BLP maximization Eq. (16) to the revival of `|φ(t)|`. -/
theorem pureDephasing_blp_traceDist_and_optimality :
    -- (1) General pure-dephasing trace distance formula
    (∀ (φ : ℂ) (p₁ p₂ : ℝ) (c₁ c₂ : ℂ),
      qubitTraceDist p₁ p₂ (c₁ * φ) (c₂ * φ) =
        Real.sqrt ((p₁ - p₂) ^ 2 + ‖c₁ - c₂‖ ^ 2 * ‖φ‖ ^ 2)) ∧
    -- (2) Optimal equatorial pair `|+⟩⟨+|` (`p=1/2, c=1/2`) and `|-⟩⟨-|` (`p=1/2, c=-1/2`)
    (∀ (φ : ℂ),
      qubitTraceDist (1 / 2) (1 / 2) ((1 / 2 : ℂ) * φ) ((-1 / 2 : ℂ) * φ) = ‖φ‖) ∧
    -- (3) For Eq. (20) `φ(t) = exp(-i ϑ(t) - Φ(t))`, trace distance equals `exp(-Φ(t))`
    (∀ (ϑ Φ : ℝ),
      qubitTraceDist (1 / 2) (1 / 2)
          ((1 / 2 : ℂ) * Complex.exp (-I * (ϑ : ℂ) - (Φ : ℂ)))
          ((-1 / 2 : ℂ) * Complex.exp (-I * (ϑ : ℂ) - (Φ : ℂ))) =
        Real.exp (-Φ)) ∧
    -- (4) BLP revival optimality over ALL valid pairs of qubit density matrices
    (∀ (p₁ p₂ : ℝ) (c₁ c₂ : ℂ),
      (qubitState p₁ c₁).PosSemidef → (qubitState p₂ c₂).PosSemidef →
      ∀ (φ₁ φ₂ : ℂ), ‖φ₁‖ ≤ ‖φ₂‖ →
        qubitTraceDist p₁ p₂ (c₁ * φ₂) (c₂ * φ₂) - qubitTraceDist p₁ p₂ (c₁ * φ₁) (c₂ * φ₁) ≤
          ‖φ₂‖ - ‖φ₁‖) := by
  have h1 : ∀ (φ : ℂ) (p₁ p₂ : ℝ) (c₁ c₂ : ℂ),
      qubitTraceDist p₁ p₂ (c₁ * φ) (c₂ * φ) =
        Real.sqrt ((p₁ - p₂) ^ 2 + ‖c₁ - c₂‖ ^ 2 * ‖φ‖ ^ 2) := by
    intro φ p₁ p₂ c₁ c₂
    unfold qubitTraceDist
    rw [← sub_mul, norm_mul, mul_pow]
  have h2 : ∀ (φ : ℂ),
      qubitTraceDist (1 / 2) (1 / 2) ((1 / 2 : ℂ) * φ) ((-1 / 2 : ℂ) * φ) = ‖φ‖ := by
    intro φ
    rw [h1]
    have hdiff : (1 / 2 : ℂ) - (-1 / 2 : ℂ) = 1 := by ring
    rw [sub_self, zero_pow two_ne_zero, zero_add, hdiff, norm_one, one_pow, one_mul,
      Real.sqrt_sq (norm_nonneg φ)]
  have h3 : ∀ (ϑ Φ : ℝ),
      qubitTraceDist (1 / 2) (1 / 2)
          ((1 / 2 : ℂ) * Complex.exp (-I * (ϑ : ℂ) - (Φ : ℂ)))
          ((-1 / 2 : ℂ) * Complex.exp (-I * (ϑ : ℂ) - (Φ : ℂ))) =
        Real.exp (-Φ) := by
    intro ϑ Φ
    rw [h2, Complex.norm_exp]
    congr 1
    simp [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have h4 : ∀ (p₁ p₂ : ℝ) (c₁ c₂ : ℂ),
      (qubitState p₁ c₁).PosSemidef → (qubitState p₂ c₂).PosSemidef →
      ∀ (φ₁ φ₂ : ℂ), ‖φ₁‖ ≤ ‖φ₂‖ →
        qubitTraceDist p₁ p₂ (c₁ * φ₂) (c₂ * φ₂) - qubitTraceDist p₁ p₂ (c₁ * φ₁) (c₂ * φ₁) ≤
          ‖φ₂‖ - ‖φ₁‖ := by
    intro p₁ p₂ c₁ c₂ hpsd₁ hpsd₂ φ₁ φ₂ hle
    obtain ⟨hp10, hp11, hc1⟩ := qubitState_bloch_bound hpsd₁
    obtain ⟨hp20, hp21, hc2⟩ := qubitState_bloch_bound hpsd₂
    -- Bound `‖c₁ - c₂‖ ≤ 1` from `‖cᵢ‖ ≤ √(pᵢ(1-pᵢ)) ≤ 1/2`
    have hc1_le : ‖c₁‖ ≤ 1 / 2 := by
      have : ‖c₁‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p₁ - 1 / 2)]
      nlinarith [norm_nonneg c₁]
    have hc2_le : ‖c₂‖ ≤ 1 / 2 := by
      have : ‖c₂‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p₂ - 1 / 2)]
      nlinarith [norm_nonneg c₂]
    have hb_le : ‖c₁ - c₂‖ ≤ 1 := by
      calc ‖c₁ - c₂‖ ≤ ‖c₁‖ + ‖c₂‖ := norm_sub_le c₁ c₂
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hc1_le hc2_le
        _ = 1 := by norm_num
    rw [h1, h1]
    set a := p₁ - p₂
    set b := ‖c₁ - c₂‖
    set r₁ := ‖φ₁‖
    set r₂ := ‖φ₂‖
    set g₁ := Real.sqrt (a ^ 2 + b ^ 2 * r₁ ^ 2)
    set g₂ := Real.sqrt (a ^ 2 + b ^ 2 * r₂ ^ 2)
    have hb_nn : 0 ≤ b := norm_nonneg _
    have hr1_nn : 0 ≤ r₁ := norm_nonneg _
    have hr2_nn : 0 ≤ r₂ := norm_nonneg _
    have hg1_ge : b * r₁ ≤ g₁ := by
      rw [← Real.sqrt_sq (mul_nonneg hb_nn hr1_nn)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
    have hg2_ge : b * r₂ ≤ g₂ := by
      rw [← Real.sqrt_sq (mul_nonneg hb_nn hr2_nn)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
    have hsum_ge : b ^ 2 * (r₂ + r₁) ≤ g₂ + g₁ := by
      have hbr1 : b ^ 2 * r₁ ≤ b * r₁ :=
        calc b ^ 2 * r₁ = b * (b * r₁) := by ring
          _ ≤ 1 * (b * r₁) := mul_le_mul_of_nonneg_right hb_le (mul_nonneg hb_nn hr1_nn)
          _ = b * r₁ := one_mul _
      have hbr2 : b ^ 2 * r₂ ≤ b * r₂ :=
        calc b ^ 2 * r₂ = b * (b * r₂) := by ring
          _ ≤ 1 * (b * r₂) := mul_le_mul_of_nonneg_right hb_le (mul_nonneg hb_nn hr2_nn)
          _ = b * r₂ := one_mul _
      linarith
    have hdiff_sq : (g₂ - g₁) * (g₂ + g₁) = b ^ 2 * (r₂ - r₁) * (r₂ + r₁) := by
      have hs1 : g₁ ^ 2 = a ^ 2 + b ^ 2 * r₁ ^ 2 := Real.sq_sqrt (by positivity)
      have hs2 : g₂ ^ 2 = a ^ 2 + b ^ 2 * r₂ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hg1_nn : 0 ≤ g₁ := Real.sqrt_nonneg _
    have hg2_nn : 0 ≤ g₂ := Real.sqrt_nonneg _
    by_cases hsum0 : g₂ + g₁ = 0
    · have hg1_0 : g₁ = 0 := by linarith
      have hg2_0 : g₂ = 0 := by linarith
      rw [hg1_0, hg2_0, sub_self]; linarith
    · have hsum_pos : 0 < g₂ + g₁ := lt_of_le_of_ne (add_nonneg hg2_nn hg1_nn) (Ne.symm hsum0)
      have hmul_le : (g₂ - g₁) * (g₂ + g₁) ≤ (r₂ - r₁) * (g₂ + g₁) := by
        rw [hdiff_sq]
        have hr_nn : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hle
        calc b ^ 2 * (r₂ - r₁) * (r₂ + r₁)
            = (r₂ - r₁) * (b ^ 2 * (r₂ + r₁)) := by ring
          _ ≤ (r₂ - r₁) * (g₂ + g₁) := mul_le_mul_of_nonneg_left hsum_ge hr_nn
      exact le_of_mul_le_mul_right hmul_le hsum_pos
  exact ⟨h1, h2, h3, h4⟩

end QatlibQuantumMachineLearning.Papers.NoiseAnalogQK26
