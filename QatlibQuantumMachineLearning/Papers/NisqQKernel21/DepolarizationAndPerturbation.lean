module

public import QatlibQuantumMachineLearning.Papers.DetRandQKern22.ApproximationBounds
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depolarization Noise, Finite-Shot Perturbation, and Generalization Bounds (`NisqQKernel21`, Part 1)

Formalizes Section 2 (Eqs. (1), (3)–(5), Theorem 1) and Appendix C (Lemmas 2–6, Eqs. (14)–(48)) of
Xinbiao Wang, Yuxuan Du, Yong Luo, and Dacheng Tao,
*Towards understanding the power of quantum kernels in the NISQ era*,
*Quantum* 5, 531 (2021) (`arXiv:2103.16774v2`), together with formal Lean counterexamples for
confirmed source errata `e001`, `e002`, and `e004`:

* **Ideal Fidelity Kernel & Multi-Layer Depolarization Compression (§2 Eqs. (1), (3); Lemma 2
  Eq. (14))**: Proves Gram positive semidefiniteness, entry bounds `[0, 1]`, pure-state unit
  diagonal, exact multi-layer depolarization compression `p = 1 - (1 - p̃)^{L_Q}`, exact depolarized
  expectation `W̃_ij = (1 - p) W_ij + p / 2^N`, and exact bias bound
  `|W_ij - W̃_ij| ≤ p (1 - 1 / 2^N)` for `N ≥ 1`.
* **Repaired Lemma 5 & Confirmed Erratum `e001`**: Proves finite-shot concentration
  `Pr(|W_ij - Ŵ_ij| ≥ δ/2 + p (1 - 1/2^N)) ≤ 2 exp(-δ² m / 2)` from first-principles Hoeffding,
  and refutes both Eq. (43)'s factor-of-2 bias bound `p(W_ij + 1/2^{N+1})` on orthogonal states
  (`W_ij = 0`) and Eq. (32)'s missing factor `2` at `m = 1, p = 0, W_ij = 1/2, δ = 1/2`.
* **Repaired Lemma 6, Repaired Lemma 4, Theorem 1 Perturbation & Asymptotics, and Confirmed
  Errata `e002`, `e004`**: Proves automatic invertibility and operator-norm inverse perturbation
  under strict `‖A⁻¹(B - A)‖₂ < 1`, finite-shot inverse concentration on the strictly positive
  conditioning range `c₂ > 0`, Theorem 1 quadratic-form perturbation Eqs. (18)–(21), cubic shot
  scaling (`m = C n³`) vs. `m = n` divergence and depolarization noise ceiling; refutes Lemma 6's
  non-strict `≤ 1` and `c₂ = 0` (`e002`) as well as Lemma 3 Eq. (31)'s indefinite Krein norm
  bound `αᵀ Ŵ^* α ≤ |αᵀ Ŵ α|` and `Tr(Ŵ^*) = n` drop (`e004`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
open QatlibQuantumMachineLearning.Papers.DetRandQKern22

namespace QatlibQuantumMachineLearning.Papers.NisqQKernel21

noncomputable section

/-! ## Section 1: Ideal Fidelity Kernel and Multi-Layer Depolarization Compression -/

/-- Ideal noiseless quantum kernel entry `W_{ij} = Tr(ρ σ)` (Eq. (1)). -/
def idealKernelEntry {N : ℕ} (ρ σ : MState (Reg N)) : ℝ :=
  traceFeature ρ.M σ.M

/-- Ideal noiseless quantum kernel Gram matrix `W` (Eq. (1)). -/
def idealKernelMat {N n : ℕ} (ρ : Fin n → MState (Reg N)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => idealKernelEntry (ρ i) (ρ j)

theorem idealKernelEntry_bounds {N : ℕ} (ρ σ : MState (Reg N)) :
    0 ≤ idealKernelEntry ρ σ ∧ idealKernelEntry ρ σ ≤ 1 :=
  traceFeature_mstate_bounds ρ σ

theorem idealKernelEntry_pure_self {N : ℕ} (ψ : Ket (Reg N)) :
    idealKernelEntry (MState.pure ψ) (MState.pure ψ) = 1 := by
  unfold idealKernelEntry traceFeature
  have hsq : (MState.pure ψ).M.mat * (MState.pure ψ).M.mat = (MState.pure ψ).M.mat := by
    ext a b
    simp only [MState.pure, Matrix.mul_apply]
    change ∑ x : Reg N, (ψ a * starRingEnd ℂ (ψ x)) * (ψ x * starRingEnd ℂ (ψ b)) =
      ψ a * starRingEnd ℂ (ψ b)
    calc
      ∑ x : Reg N, (ψ a * starRingEnd ℂ (ψ x)) * (ψ x * starRingEnd ℂ (ψ b))
          = ψ a * starRingEnd ℂ (ψ b) * ∑ x : Reg N, starRingEnd ℂ (ψ x) * ψ x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ψ a * starRingEnd ℂ (ψ b) * 1 := by
            have hnorm : ∑ x : Reg N, starRingEnd ℂ (ψ x) * ψ x = 1 := by
              have h1 : ∑ x : Reg N, ‖ψ.vec x‖ ^ 2 = 1 := ψ.normalized'
              have h2 : ∑ x : Reg N, starRingEnd ℂ (ψ x) * ψ x =
                  ∑ x : Reg N, ((‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                rfl
              rw [h2, ← Complex.ofReal_sum, h1, Complex.ofReal_one]
            rw [hnorm]
      _ = ψ a * starRingEnd ℂ (ψ b) := mul_one _
  rw [hsq]
  have htr : (MState.pure ψ).M.mat.trace = 1 := (MState.pure ψ).tr'
  rw [htr]; rfl

theorem idealKernelMat_posSemidef {N n : ℕ} (ρ : Fin n → MState (Reg N)) :
    (idealKernelMat ρ).PosSemidef := by
  have hsym : (idealKernelMat ρ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, idealKernelMat, Matrix.of_apply,
      idealKernelEntry, traceFeature]
    rw [Matrix.trace_mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun v => ?_⟩
  let M : Matrix (Reg N) (Reg N) ℂ := ∑ i : Fin n, ((v i : ℝ) : ℂ) • (ρ i).M.mat
  have hM_herm : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(ρ i).M.H]
  have hquad : dotProduct (star v) ((idealKernelMat ρ) *ᵥ v) =
      (Mᴴ * M).trace.re := by
    rw [hM_herm]
    have hmulM : M * M =
        ∑ i : Fin n, ∑ j : Fin n, (((v i : ℝ) : ℂ) • (ρ i).M.mat) * (((v j : ℝ) : ℂ) • (ρ j).M.mat) := by
      simp only [M, Matrix.sum_mul, Matrix.mul_sum]
      rw [Finset.sum_comm]
    rw [hmulM, Matrix.trace_sum, Complex.re_sum]
    simp only [dotProduct, star_trivial, Matrix.mulVec, idealKernelMat, Matrix.of_apply,
      idealKernelEntry, traceFeature, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hquad]
  have htr_sq : (Mᴴ * M).trace.re = ∑ a : Reg N, ∑ b : Reg N, Complex.normSq (M a b) := by
    rw [Matrix.trace, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [htr_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- `N`-qubit global depolarizing channel `𝒩_p(M) = (1 - p) M + (p / 2^N) I` (Eq. (3)). -/
def depolarizeMat {N : ℕ} (p : ℝ) (M : Matrix (Reg N) (Reg N) ℂ) : Matrix (Reg N) (Reg N) ℂ :=
  ((1 - p : ℝ) : ℂ) • M + ((p / (2 ^ N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Reg N) (Reg N) ℂ)

/-- Product of a list of unitary layers `U_{L} ⋯ U_1` (head is applied last). -/
def unitaryLayerProd {N : ℕ} : List (Matrix.unitaryGroup (Reg N) ℂ) → Matrix (Reg N) (Reg N) ℂ
  | [] => 1
  | U :: Us => (U : Matrix (Reg N) (Reg N) ℂ) * unitaryLayerProd Us

/-- Interleaved noisy circuit applying unitary `U_l` followed by depolarization `𝒩_{p̃}` at each
layer (head applied last, matching Eq. (14)). -/
def depolarizeCircuitIter {N : ℕ} (ptilde : ℝ) :
    List (Matrix.unitaryGroup (Reg N) ℂ) → Matrix (Reg N) (Reg N) ℂ → Matrix (Reg N) (Reg N) ℂ
  | [], ρ => ρ
  | U :: Us, ρ =>
    let prev := depolarizeCircuitIter ptilde Us ρ
    depolarizeMat ptilde ((U : Matrix (Reg N) (Reg N) ℂ) * prev * star (U : Matrix (Reg N) (Reg N) ℂ))

theorem depolarizeMat_unitary_conj {N : ℕ} (p : ℝ) (U : Matrix.unitaryGroup (Reg N) ℂ)
    (M : Matrix (Reg N) (Reg N) ℂ) :
    (U : Matrix (Reg N) (Reg N) ℂ) * depolarizeMat p M * star (U : Matrix (Reg N) (Reg N) ℂ) =
      depolarizeMat p ((U : Matrix (Reg N) (Reg N) ℂ) * M * star (U : Matrix (Reg N) (Reg N) ℂ)) := by
  have hU : (U : Matrix (Reg N) (Reg N) ℂ) * star (U : Matrix (Reg N) (Reg N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  unfold depolarizeMat
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

theorem depolarizeMat_comp {N : ℕ} (p₁ p₂ : ℝ) (M : Matrix (Reg N) (Reg N) ℂ) :
    depolarizeMat p₁ (depolarizeMat p₂ M) = depolarizeMat (1 - (1 - p₁) * (1 - p₂)) M := by
  unfold depolarizeMat
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

/-- **Lemma 2 (Eq. (14))**: An `L_Q`-layer unitary circuit with per-layer depolarization `𝒩_{p̃}`
compresses identically to a single final depolarization channel `𝒩_p` with
`p = 1 - (1 - p̃)^{L_Q}`. -/
theorem lemma2_depolarize_compression {N : ℕ} (ptilde : ℝ)
    (Us : List (Matrix.unitaryGroup (Reg N) ℂ)) (ρ : Matrix (Reg N) (Reg N) ℂ) :
    depolarizeCircuitIter ptilde Us ρ =
      depolarizeMat (1 - (1 - ptilde) ^ Us.length)
        (unitaryLayerProd Us * ρ * star (unitaryLayerProd Us)) := by
  induction Us with
  | nil =>
    simp [depolarizeCircuitIter, unitaryLayerProd, depolarizeMat]
  | cons U Us ih =>
    simp only [depolarizeCircuitIter, unitaryLayerProd, List.length_cons, ih]
    rw [depolarizeMat_unitary_conj, depolarizeMat_comp]
    have hpow : 1 - (1 - ptilde) * (1 - (1 - (1 - ptilde) ^ Us.length)) =
        1 - (1 - ptilde) ^ (Us.length + 1) := by
      rw [pow_succ']
      ring
    rw [hpow, star_mul]
    simp only [Matrix.mul_assoc]

/-! ## Section 2: Depolarized Kernel Expectation, Exact Bias, Repaired Lemma 5, and Erratum `e001` -/

/-- Depolarized kernel expectation `W̃_{ij} = Tr(𝒩_p(ρ_i) ρ_j)` (Eqs. (3)–(4)). -/
def depolarizedKernelEntry {N : ℕ} (p : ℝ) (ρ σ : MState (Reg N)) : ℝ :=
  ((depolarizeMat p ρ.M.mat * σ.M.mat).trace).re

theorem depolarizedKernelEntry_eq {N : ℕ} (p : ℝ) (ρ σ : MState (Reg N)) :
    depolarizedKernelEntry p ρ σ =
      (1 - p) * idealKernelEntry ρ σ + p / (2 ^ N : ℝ) := by
  unfold depolarizedKernelEntry depolarizeMat idealKernelEntry traceFeature
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.one_mul, Complex.add_re]
  have htrσ : σ.M.mat.trace = 1 := σ.tr'
  rw [htrσ, smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]

/-- Exact depolarization bias identity and tight upper bound `|W_{ij} - W̃_{ij}| ≤ p (1 - 1/2^N)`
for `N ≥ 1` and `p ≥ 0`. -/
theorem depolarizedKernel_bias_bound {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 ≤ p)
    (ρ σ : MState (Reg N)) :
    |idealKernelEntry ρ σ - depolarizedKernelEntry p ρ σ| =
      p * |idealKernelEntry ρ σ - 1 / (2 ^ N : ℝ)| ∧
    |idealKernelEntry ρ σ - depolarizedKernelEntry p ρ σ| ≤ p * (1 - 1 / (2 ^ N : ℝ)) := by
  rw [depolarizedKernelEntry_eq]
  have heq : idealKernelEntry ρ σ - ((1 - p) * idealKernelEntry ρ σ + p / (2 ^ N : ℝ)) =
      p * (idealKernelEntry ρ σ - 1 / (2 ^ N : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg hp]
  refine ⟨rfl, ?_⟩
  rcases idealKernelEntry_bounds ρ σ with ⟨hw0, hw1⟩
  have h2pow : (2 : ℝ) ≤ (2 ^ N : ℝ) := by
    have : (2 : ℕ) ≤ 2 ^ N := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    exact_mod_cast this
  have hinv_le : 1 / (2 ^ N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hinv_nonneg : 0 ≤ 1 / (2 ^ N : ℝ) := by positivity
  have habs : |idealKernelEntry ρ σ - 1 / (2 ^ N : ℝ)| ≤ 1 - 1 / (2 ^ N : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact mul_le_mul_of_nonneg_left habs hp

/-- **Repaired Lemma 5 (Eqs. (32), (42)–(45))**:
For `N ≥ 1`, `0 ≤ p`, `m > 0`, and i.i.d. `[0, 1]`-valued measurement outcomes `V_k` with mean
`W̃_{ij} = (1 - p) W_{ij} + p / 2^N`,
`Pr(|W_{ij} - Ŵ_{ij}| ≥ δ/2 + p (1 - 1/2^N)) ≤ 2 exp(-δ² m / 2)`
(which is strictly tighter on the depolarization bias than Eq. (45)'s `p(1 + 1/2^{N+1})` while
restoring the factor `2` omitted in Eq. (32)). -/
theorem lemma5_repaired_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N m : ℕ} (hN : 1 ≤ N) (hm : 0 < m)
    {p : ℝ} (hp : 0 ≤ p) (ρ σ : MState (Reg N))
    (V : Fin m → Ω → ℝ) (hIndep : iIndepFun V μ)
    (hMeas : ∀ k, AEMeasurable (V k) μ)
    (hBound : ∀ k, ∀ᵐ ω ∂μ, V k ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ k, ∫ ω, V k ω ∂μ = depolarizedKernelEntry p ρ σ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ / 2 + p * (1 - 1 / (2 ^ N : ℝ)) ≤
      |idealKernelEntry ρ σ - (1 / (m : ℝ)) * ∑ k : Fin m, V k ω|} ≤
      2 * Real.exp (-δ ^ 2 * (m : ℝ) / 2) := by
  have hbias := (depolarizedKernel_bias_bound hN hp ρ σ).2
  have hsub :
      {ω | δ / 2 + p * (1 - 1 / (2 ^ N : ℝ)) ≤
          |idealKernelEntry ρ σ - (1 / (m : ℝ)) * ∑ k : Fin m, V k ω|} ⊆
      {ω | δ / 2 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, V k ω - depolarizedKernelEntry p ρ σ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |idealKernelEntry ρ σ - (1 / (m : ℝ)) * ∑ k : Fin m, V k ω| ≤
        |idealKernelEntry ρ σ - depolarizedKernelEntry p ρ σ| +
        |depolarizedKernelEntry p ρ σ - (1 / (m : ℝ)) * ∑ k : Fin m, V k ω| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (depolarizedKernelEntry p ρ σ)] at htri
    linarith
  let X : Fin m → Ω → ℝ := fun k ω => 2 * V k ω - 1
  have hX_indep : iIndepFun X μ :=
    hIndep.comp (fun _ x => 2 * x - 1) (fun _ => (measurable_const.mul measurable_id).sub measurable_const)
  have hX_meas : ∀ k, AEMeasurable (X k) μ := fun k =>
    ((hMeas k).const_mul 2).sub aemeasurable_const
  have hX_bound : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    filter_upwards [hBound k] with ω ⟨h0, h1⟩
    exact ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
  have hX_mean : ∀ k, ∫ ω, X k ω ∂μ = 2 * depolarizedKernelEntry p ρ σ - 1 := by
    intro k
    have hInt : Integrable (V k) μ := by
      refine Integrable.of_bound (hMeas k).aestronglyMeasurable 1 ?_
      filter_upwards [hBound k] with ω ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    simp only [X]
    rw [integral_sub (hInt.const_mul 2) (integrable_const 1), integral_const_mul, integral_const,
      probReal_univ, one_smul, hMean k]
  have hhoeff := hoeffding_two_sided_avg_Icc hm X hX_indep hX_meas hX_bound hX_mean hδ
  have hset_eq :
      {ω | δ / 2 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, V k ω - depolarizedKernelEntry p ρ σ|} =
      {ω | δ ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, X k ω - (2 * depolarizedKernelEntry p ρ σ - 1)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hlin : (1 / (m : ℝ)) * ∑ k : Fin m, (2 * V k ω - 1) -
        (2 * depolarizedKernelEntry p ρ σ - 1) =
        2 * ((1 / (m : ℝ)) * ∑ k : Fin m, V k ω - depolarizedKernelEntry p ρ σ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hm_ne]
      ring
    rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  have hexp : -(m : ℝ) * δ ^ 2 / 2 = -δ ^ 2 * (m : ℝ) / 2 := by ring
  rw [hexp] at hhoeff
  rw [hset_eq] at hsub
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans hhoeff

/-- Computational basis ket `|0^N⟩` on `N` qubits (`Reg N = Fin N → Bool`). -/
def zeroBasisKet (N : ℕ) : Ket (Reg N) where
  vec i := if i = (fun _ => false) then 1 else 0
  normalized' := by
    have h : ∑ i : Reg N, ‖if i = (fun _ : Fin N => false) then (1 : ℂ) else 0‖ ^ 2 =
        ∑ i : Reg N, if i = (fun _ : Fin N => false) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h, Finset.sum_ite_eq']
    simp

/-- Computational basis ket `|1, 0^{N-1}⟩` on `N ≥ 1` qubits. -/
def oneBasisKet {N : ℕ} (hN : 1 ≤ N) : Ket (Reg N) where
  vec i := if i = (fun k : Fin N => decide (k = ⟨0, hN⟩)) then 1 else 0
  normalized' := by
    have h : ∑ i : Reg N, ‖if i = (fun k : Fin N => decide (k = ⟨0, hN⟩)) then (1 : ℂ) else 0‖ ^ 2 =
        ∑ i : Reg N, if i = (fun k : Fin N => decide (k = ⟨0, hN⟩)) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h, Finset.sum_ite_eq']
    simp

/-- **Confirmed Erratum `e001` (Part 1 — Eq. (43) factor-of-2 bias error)**:
For every `N ≥ 1` and `p > 0`, on orthogonal pure states `ρ = |0^N⟩⟨0^N|` and
`σ = |1, 0^{N-1}⟩⟨1, 0^{N-1}|` (`W_{ij} = 0`), the true depolarization discrepancy satisfies
`|W_{ij} - Tr(𝒩_p(ρ) σ)| = p / 2^N > p (W_{ij} + 1 / 2^{N+1})`, and under the literal printed
`Tr(𝒩_p(ρ σ))` it equals `p > p (W_{ij} + 1 / 2^{N+1})`, refuting Eq. (43) in both readings. -/
theorem erratum_eq43_depol_bias_counterexample {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    let ρ := MState.pure (zeroBasisKet N)
    let σ := MState.pure (oneBasisKet hN)
    idealKernelEntry ρ σ = 0 ∧
    p * (idealKernelEntry ρ σ + 1 / (2 ^ (N + 1) : ℝ)) <
      |idealKernelEntry ρ σ - depolarizedKernelEntry p ρ σ| ∧
    p * (idealKernelEntry ρ σ + 1 / (2 ^ (N + 1) : ℝ)) <
      |idealKernelEntry ρ σ - ((depolarizeMat p (ρ.M.mat * σ.M.mat)).trace).re| := by
  intro ρ σ
  let z0 : Reg N := fun _ => false
  let z1 : Reg N := fun k : Fin N => decide (k = ⟨0, hN⟩)
  have hne : z0 ≠ z1 := by
    intro h
    have := congrFun h ⟨0, hN⟩
    simp [z0, z1] at this
  have hprod : ρ.M.mat * σ.M.mat = 0 := by
    ext a b
    simp only [ρ, σ, MState.pure, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    change ((zeroBasisKet N).vec a * starRingEnd ℂ ((zeroBasisKet N).vec x)) *
      ((oneBasisKet hN).vec x * starRingEnd ℂ ((oneBasisKet hN).vec b)) = 0
    by_cases hx0 : x = z0
    · subst hx0
      have h10 : (oneBasisKet hN).vec z0 = 0 := by
        change (if z0 = z1 then (1 : ℂ) else 0) = 0
        exact ite_eq_right_iff.mpr fun h => (hne h).elim
      rw [h10]; simp
    · have h00 : (zeroBasisKet N).vec x = 0 := by
        change (if x = z0 then (1 : ℂ) else 0) = 0
        exact ite_eq_right_iff.mpr fun h => (hx0 h).elim
      rw [h00]; simp
  have hW0 : idealKernelEntry ρ σ = 0 := by
    unfold idealKernelEntry traceFeature
    rw [hprod, Matrix.trace_zero, Complex.zero_re]
  have hpow_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have h1 : p * (idealKernelEntry ρ σ + 1 / (2 ^ (N + 1) : ℝ)) <
      |idealKernelEntry ρ σ - depolarizedKernelEntry p ρ σ| := by
    rw [depolarizedKernelEntry_eq, hW0]
    simp only [mul_zero, zero_add, zero_sub, abs_neg]
    rw [abs_of_pos (div_pos hp hpow_pos)]
    rw [pow_succ]
    have : p / (2 ^ N : ℝ) - p * (1 / ((2 ^ N : ℝ) * 2)) = p / (2 * (2 ^ N : ℝ)) := by
      field_simp
      ring
    linarith [show (0 : ℝ) < p / (2 * (2 ^ N : ℝ)) by positivity]
  have h2 : p * (idealKernelEntry ρ σ + 1 / (2 ^ (N + 1) : ℝ)) <
      |idealKernelEntry ρ σ - ((depolarizeMat p (ρ.M.mat * σ.M.mat)).trace).re| := by
    rw [hprod, hW0]
    unfold depolarizeMat
    simp only [smul_zero, zero_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : Fintype.card (Reg N) = 2 ^ N := by
      simp [Reg]
    rw [hcard]
    have htr : (((p / (2 ^ N : ℝ) : ℝ) : ℂ) * (2 ^ N : ℕ)).re = p := by
      have hcast : ((2 ^ N : ℕ) : ℂ) = ((2 ^ N : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    rw [htr, zero_sub, abs_neg, abs_of_pos hp]
    have hle : (1 : ℝ) / (2 ^ (N + 1) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2 : ℕ) ≤ 2 ^ (N + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hreal : (2 : ℝ) ≤ (2 ^ (N + 1) : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  exact ⟨hW0, h1, h2⟩

/-- **Confirmed Erratum `e001` (Part 2 — Lemma 5 Eq. (32) missing factor `2`)**:
With `m = 1`, `p = 0`, `W_{ij} = 1/2`, and `δ = 1/2`, every Bernoulli outcome `V ∈ {0, 1}` satisfies
`|1/2 - V| = 1/2 ≥ δ/2 = 1/4`, so the event has probability `1`, strictly exceeding Eq. (32)'s
printed right-hand side `exp(-δ² m / 2) = exp(-1/8) < 1`. -/
theorem erratum_eq32_missing_factor_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : ∀ ω, V ω = 0 ∨ V ω = 1) :
    let m : ℕ := 1
    let δ : ℝ := 1 / 2
    Real.exp (-δ ^ 2 * (m : ℝ) / 2) < μ.real {ω | δ / 2 ≤ |(1 / 2 : ℝ) - V ω|} := by
  intro m δ
  have huniv : {ω | δ / 2 ≤ |(1 / 2 : ℝ) - V ω|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, δ]
    rcases hV ω with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  rw [huniv, probReal_univ]
  exact Real.exp_lt_one_iff.mpr (by norm_num [m, δ])

/-! ## Section 3: Matrix Spectral and Frobenius Norms & Repaired Lemma 6 -/

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i,j} A_{ij}²` of a real `n × n` matrix. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{ij}²)`. -/
def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Spectral (Euclidean `ℓ₂ → ℓ₂` operator) norm `‖A‖₂` of a real `n × n` matrix. -/
def spectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

theorem spectralNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ spectralNorm A :=
  norm_nonneg _

private theorem toEuclideanLin_apply_ofLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((Matrix.toEuclideanLin A) x).ofLp i = (A *ᵥ x.ofLp) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

theorem spectralNorm_sub_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (A - B) = spectralNorm (B - A) := by
  unfold spectralNorm
  have h : (Matrix.toEuclideanLin (A - B)).toContinuousLinearMap =
      -((Matrix.toEuclideanLin (B - A)).toContinuousLinearMap) := by
    ext v i
    simp [sub_eq_add_neg]
  rw [h, norm_neg]

theorem spectralNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  unfold spectralNorm
  have h : (Matrix.toEuclideanLin (A + B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap +
      (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext v i
    simp
  rw [h]
  exact norm_add_le _ _

theorem spectralNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  unfold spectralNorm
  have h : (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap =
      ((Matrix.toEuclideanLin A).toContinuousLinearMap).comp
        ((Matrix.toEuclideanLin B).toContinuousLinearMap) := by
    ext v i
    simp [toEuclideanLin_apply_ofLp, Matrix.mulVec_mulVec]
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem spectralNorm_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, ((A *ᵥ v) i) ^ 2) ≤
      spectralNorm A * Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : ‖x‖ = Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [x, Real.norm_eq_abs, sq_abs]
  have hAx : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ =
      Real.sqrt (∑ i : Fin n, ((A *ᵥ v) i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖((Matrix.toEuclideanLin A) x).ofLp i‖ ^ 2 = ((A *ᵥ v) i) ^ 2
    rw [toEuclideanLin_apply_ofLp, Real.norm_eq_abs, sq_abs]
  rw [← hx, ← hAx]
  exact ((Matrix.toEuclideanLin A).toContinuousLinearMap).le_opNorm x

/-- Standard matrix norm inequality `‖A‖₂ ≤ ‖A‖_F`. -/
theorem spectralNorm_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm A ≤ frobNorm A := by
  unfold spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x => ?_
  have hsq : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 ≤
      (frobNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, frobNorm_sq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    unfold frobNormSq
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnorm : ‖((Matrix.toEuclideanLin A).toContinuousLinearMap x).ofLp i‖ ^ 2 =
        (∑ j : Fin n, A i j * x.ofLp j) ^ 2 := by
      change ‖((Matrix.toEuclideanLin A) x).ofLp i‖ ^ 2 = _
      rw [toEuclideanLin_apply_ofLp, Real.norm_eq_abs, sq_abs]
      rfl
    rw [hnorm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x.ofLp j)
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  have h1 : 0 ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ := norm_nonneg _
  have h2 : 0 ≤ frobNorm A * ‖x‖ := mul_nonneg (frobNorm_nonneg A) (norm_nonneg _)
  nlinarith

/-- Standard matrix norm inequality `‖A‖_F ≤ √n ‖A‖₂` (equivalently `‖A‖₂ ≥ ‖A‖_F / √n`,
used in Appendix D.2 Eq. (52)). -/
theorem frobNorm_le_sqrt_mul_spectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm A ≤ Real.sqrt (n : ℝ) * spectralNorm A := by
  have hsq : frobNormSq A ≤ (n : ℝ) * (spectralNorm A) ^ 2 := by
    unfold frobNormSq
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ i : Fin n, (A i j) ^ 2
          ≤ ∑ _j : Fin n, (spectralNorm A) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            let e : Fin n → ℝ := fun k => if k = j then 1 else 0
            have hmv := spectralNorm_mulVec_le A e
            have he_norm : Real.sqrt (∑ k : Fin n, (e k) ^ 2) = 1 := by
              have hsum : ∑ k : Fin n, (e k) ^ 2 = 1 := by
                simp [e]
              rw [hsum, Real.sqrt_one]
            rw [he_norm, mul_one] at hmv
            have hcol : ∑ i : Fin n, ((A *ᵥ e) i) ^ 2 = ∑ i : Fin n, (A i j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have : (A *ᵥ e) i = A i j := by
                simp [Matrix.mulVec, dotProduct, e]
              rw [this]
            rw [hcol] at hmv
            have hnonneg : 0 ≤ ∑ i : Fin n, (A i j) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hsq' : (Real.sqrt (∑ i : Fin n, (A i j) ^ 2)) ^ 2 ≤ (spectralNorm A) ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i : Fin n, (A i j) ^ 2),
                spectralNorm_nonneg A]) hmv
            rwa [Real.sq_sqrt hnonneg] at hsq'
      _ = (n : ℝ) * (spectralNorm A) ^ 2 := by
            simp
  have hmul_nonneg : 0 ≤ Real.sqrt (n : ℝ) * spectralNorm A :=
    mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg A)
  have hsq2 : (frobNorm A) ^ 2 ≤ (Real.sqrt (n : ℝ) * spectralNorm A) ^ 2 := by
    rw [frobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hsq
  nlinarith [frobNorm_nonneg A]

/-- **Repaired Lemma 6 (Eq. (33) & Eqs. (46)–(48))**:
Under the **strict** condition `‖A⁻¹ (B - A)‖₂ < 1` (repairing the printed non-strict `≤ 1` in
Eq. (33)), invertibility of `A` automatically implies invertibility of `B`, together with both
`‖B⁻¹‖₂ ≤ ‖A⁻¹‖₂ / (1 - ‖A⁻¹ (A - B)‖₂)` and
`‖A⁻¹ - B⁻¹‖₂ ≤ ‖A⁻¹‖₂² ‖A - B‖₂ / (1 - ‖A⁻¹ (A - B)‖₂)`. -/
theorem lemma6_repaired_inverse_perturbation {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) (hlt : spectralNorm (A⁻¹ * (B - A)) < 1) :
    IsUnit B ∧
    spectralNorm B⁻¹ ≤ spectralNorm A⁻¹ / (1 - spectralNorm (A⁻¹ * (A - B))) ∧
    spectralNorm (A⁻¹ - B⁻¹) ≤
      (spectralNorm A⁻¹) ^ 2 * spectralNorm (A - B) / (1 - spectralNorm (A⁻¹ * (A - B))) := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hAinvA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hB_unit : IsUnit B := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have hzero : B *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hmv : (A⁻¹ * (B - A)) *ᵥ (v - w) = -(v - w) := by
      rw [Matrix.mul_sub, hAAinv, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero, zero_sub]
    have hnorm := spectralNorm_mulVec_le (A⁻¹ * (B - A)) (v - w)
    rw [hmv] at hnorm
    have hneg : ∑ i : Fin n, ((-(v - w)) i) ^ 2 = ∑ i : Fin n, ((v - w) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [hneg] at hnorm
    have hsq0 : Real.sqrt (∑ i : Fin n, ((v - w) i) ^ 2) = 0 := by
      by_contra hne
      have hpos : 0 < Real.sqrt (∑ i : Fin n, ((v - w) i) ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
      nlinarith
    have hsum0 : ∑ i : Fin n, ((v - w) i) ^ 2 = 0 := by
      have := congrArg (· ^ 2) hsq0
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
      simpa using this
    ext i
    have hi : ((v - w) i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    have hsub0 : v i - w i = 0 := sq_eq_zero_iff.mp hi
    linarith
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_det
  have hres : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    calc
      A⁻¹ - B⁻¹ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
        rw [hBBinv, hAAinv, Matrix.mul_one, Matrix.one_mul]
      _ = A⁻¹ * B * B⁻¹ - A⁻¹ * A * B⁻¹ := by
        rw [← Matrix.mul_assoc A⁻¹ B B⁻¹]
      _ = A⁻¹ * (B - A) * B⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
  have hAB_norm : spectralNorm (A⁻¹ * (B - A)) = spectralNorm (A⁻¹ * (A - B)) := by
    have hneg : A⁻¹ * (B - A) = -(A⁻¹ * (A - B)) := by
      rw [← Matrix.mul_neg, neg_sub]
    unfold spectralNorm
    have hclm : (Matrix.toEuclideanLin (A⁻¹ * (B - A))).toContinuousLinearMap =
        -((Matrix.toEuclideanLin (A⁻¹ * (A - B))).toContinuousLinearMap) := by
      rw [hneg]
      ext v i
      simp
    rw [hclm, norm_neg]
  have hdenom_pos : 0 < 1 - spectralNorm (A⁻¹ * (A - B)) := by
    rw [← hAB_norm]; linarith
  have hBinv_le : spectralNorm B⁻¹ ≤ spectralNorm A⁻¹ / (1 - spectralNorm (A⁻¹ * (A - B))) := by
    have hB_eq : B⁻¹ = A⁻¹ + -(A⁻¹ * (B - A) * B⁻¹) := by
      rw [← hres]; abel
    have htri : spectralNorm B⁻¹ ≤ spectralNorm A⁻¹ + spectralNorm (A⁻¹ * (B - A) * B⁻¹) := by
      have hneg_eq : spectralNorm (-(A⁻¹ * (B - A) * B⁻¹)) =
          spectralNorm (A⁻¹ * (B - A) * B⁻¹) := by
        unfold spectralNorm
        have hclm : (Matrix.toEuclideanLin (-(A⁻¹ * (B - A) * B⁻¹))).toContinuousLinearMap =
            -((Matrix.toEuclideanLin (A⁻¹ * (B - A) * B⁻¹)).toContinuousLinearMap) := by
          ext v i; simp
        rw [hclm, norm_neg]
      calc spectralNorm B⁻¹ = spectralNorm (A⁻¹ + -(A⁻¹ * (B - A) * B⁻¹)) := by rw [← hB_eq]
        _ ≤ spectralNorm A⁻¹ + spectralNorm (-(A⁻¹ * (B - A) * B⁻¹)) := spectralNorm_add_le _ _
        _ = spectralNorm A⁻¹ + spectralNorm (A⁻¹ * (B - A) * B⁻¹) := by rw [hneg_eq]
    have hmul : spectralNorm (A⁻¹ * (B - A) * B⁻¹) ≤
        spectralNorm (A⁻¹ * (B - A)) * spectralNorm B⁻¹ := spectralNorm_mul_le _ _
    rw [le_div_iff₀ hdenom_pos, ← hAB_norm]
    nlinarith
  have hdiff_le : spectralNorm (A⁻¹ - B⁻¹) ≤
      (spectralNorm A⁻¹) ^ 2 * spectralNorm (A - B) / (1 - spectralNorm (A⁻¹ * (A - B))) := by
    calc
      spectralNorm (A⁻¹ - B⁻¹)
          = spectralNorm (A⁻¹ * (B - A) * B⁻¹) := by rw [hres]
      _ ≤ spectralNorm (A⁻¹ * (B - A)) * spectralNorm B⁻¹ := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm A⁻¹ * spectralNorm (B - A)) * spectralNorm B⁻¹ :=
            mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
      _ = spectralNorm A⁻¹ * spectralNorm (A - B) * spectralNorm B⁻¹ := by
            rw [spectralNorm_sub_comm B A]
      _ ≤ spectralNorm A⁻¹ * spectralNorm (A - B) *
            (spectralNorm A⁻¹ / (1 - spectralNorm (A⁻¹ * (A - B)))) :=
            mul_le_mul_of_nonneg_left hBinv_le
              (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
      _ = (spectralNorm A⁻¹) ^ 2 * spectralNorm (A - B) /
            (1 - spectralNorm (A⁻¹ * (A - B))) := by ring
  exact ⟨hB_unit, hBinv_le, hdiff_le⟩

/-! ## Section 4: Repaired Lemma 4, Theorem 1 Perturbation, and Asymptotic Regimes -/

/-- Repaired conditioning constant `c₂` in Lemma 4 / Theorem 1 using the exact depolarization bias
`p (1 - 1 / 2^N)` in place of Eq. (43)'s invalid `p (1 + 1 / 2^{N+1})`. -/
def repairedC2 (cW : ℝ) (n N m : ℕ) (p δ : ℝ) : ℝ :=
  1 / (cW ^ 2 * (Real.sqrt ((1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ)) +
      Real.sqrt (m : ℝ) * p * (1 - 1 / (2 ^ N : ℝ)))) -
    ((n : ℝ) / Real.sqrt (m : ℝ)) * (1 / cW)

/-- **Repaired Lemma 4 (Eqs. (16), (34)–(41))**:
On the strictly positive conditioning regime `0 < repairedC2 cW n N m p δ`, with probability at
least `1 - δ / 2`, the empirical noisy Gram matrix `Ŵ` is automatically **nonsingular** and
satisfies `‖W⁻¹ - Ŵ⁻¹‖₂ ≤ (1 / repairedC2 cW n N m p δ) * (n / √m)`. -/
theorem lemma4_repaired_inverse_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N n m : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p δ : ℝ} (hp : 0 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 4 * (n : ℝ) ^ 2)
    (ρ : Fin n → MState (Reg N))
    (hW_unit : IsUnit (idealKernelMat ρ))
    (V : Fin n → Fin n → Fin m → Ω → ℝ)
    (hIndep : ∀ i j, iIndepFun (V i j) μ)
    (hMeas : ∀ i j k, AEMeasurable (V i j k) μ)
    (hBound : ∀ i j k, ∀ᵐ ω ∂μ, V i j k ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i j k, ∫ ω, V i j k ω ∂μ = depolarizedKernelEntry p (ρ i) (ρ j))
    (hc2_pos : 0 < repairedC2 (spectralNorm (idealKernelMat ρ)⁻¹) n N m p δ) :
    let W := idealKernelMat ρ
    let cW := spectralNorm W⁻¹
    let What : Ω → Matrix (Fin n) (Fin n) ℝ :=
      fun ω => Matrix.of fun i j => (1 / (m : ℝ)) * ∑ k : Fin m, V i j k ω
    μ.real {ω | ¬ (IsUnit (What ω) ∧
      spectralNorm (W⁻¹ - (What ω)⁻¹) ≤
        (1 / repairedC2 cW n N m p δ) * ((n : ℝ) / Real.sqrt (m : ℝ)))} ≤ δ / 2 := by
  intro W cW What
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog_nonneg : 0 ≤ Real.log (4 * (n : ℝ) ^ 2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  let t : ℝ := Real.sqrt ((1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ))
  let bias : ℝ := p * (1 - 1 / (2 ^ N : ℝ))
  let η : ℝ := t / Real.sqrt (m : ℝ) + bias
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hbias_nonneg : 0 ≤ bias := by
    refine mul_nonneg hp ?_
    have h2 : (1 : ℝ) ≤ (2 ^ N : ℝ) := by
      have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
      exact_mod_cast this
    rw [sub_nonneg, div_le_one (by positivity)]
    exact h2
  -- Show cW > 0 from hc2_pos and W invertible
  have hcW_pos : 0 < cW := by
    by_contra hle
    push Not at hle
    have hcW0 : cW = 0 := le_antisymm hle (spectralNorm_nonneg _)
    have hc2_zero : repairedC2 cW n N m p δ = 0 := by
      unfold repairedC2
      rw [hcW0]; norm_num
    change 0 < repairedC2 cW n N m p δ at hc2_pos
    linarith
  let denomTerm : ℝ := t + Real.sqrt (m : ℝ) * bias
  have hdenomTerm_pos : 0 < denomTerm := by
    by_contra hle
    push Not at hle
    have h0 : denomTerm = 0 := le_antisymm hle (add_nonneg ht_nonneg (mul_nonneg hsqrtm_pos.le hbias_nonneg))
    have hc2_eq : repairedC2 cW n N m p δ =
        1 / (cW ^ 2 * denomTerm) - ((n : ℝ) / Real.sqrt (m : ℝ)) * (1 / cW) := by
      unfold repairedC2 denomTerm t bias; ring_nf
    change 0 < repairedC2 cW n N m p δ at hc2_pos
    rw [hc2_eq, h0, mul_zero, div_zero, zero_sub] at hc2_pos
    have : 0 < ((n : ℝ) / Real.sqrt (m : ℝ)) * (1 / cW) := by positivity
    linarith
  -- Key algebraic equivalence: c2 > 0 ↔ cW * (n * η) < 1
  have hη_eq : Real.sqrt (m : ℝ) * η = denomTerm := by
    unfold η denomTerm
    field_simp
  have hη_pos : 0 < η := by
    have : 0 < Real.sqrt (m : ℝ) * η := by rw [hη_eq]; exact hdenomTerm_pos
    nlinarith
  have hc2_rewrite : repairedC2 cW n N m p δ =
      (1 - cW * ((n : ℝ) * η)) / (cW ^ 2 * denomTerm) := by
    have hc2_eq : repairedC2 cW n N m p δ =
        1 / (cW ^ 2 * denomTerm) - ((n : ℝ) / Real.sqrt (m : ℝ)) * (1 / cW) := by
      unfold repairedC2 denomTerm t bias; ring_nf
    rw [hc2_eq, ← hη_eq]
    field_simp [hcW_pos.ne', hsqrtm_pos.ne', hη_pos.ne']
  have hcontraction : cW * ((n : ℝ) * η) < 1 := by
    rw [hc2_rewrite, div_pos_iff_of_pos_right (by positivity)] at hc2_pos
    linarith
  have hgood_subset :
      {ω | ¬ (IsUnit (What ω) ∧
        spectralNorm (W⁻¹ - (What ω)⁻¹) ≤
          (1 / repairedC2 cW n N m p δ) * ((n : ℝ) / Real.sqrt (m : ℝ)))} ⊆
      ⋃ pIdx : Fin n × Fin n, {ω | η ≤ |W pIdx.1 pIdx.2 - What ω pIdx.1 pIdx.2|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hfrob : frobNorm (W - What ω) ≤ (n : ℝ) * η := by
      have hsq : frobNormSq (W - What ω) ≤ ((n : ℝ) * η) ^ 2 := by
        unfold frobNormSq
        calc
          ∑ i : Fin n, ∑ j : Fin n, ((W - What ω) i j) ^ 2
              ≤ ∑ _i : Fin n, ∑ _j : Fin n, η ^ 2 := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                have hlt := hnot (i, j)
                have hle : |W i j - What ω i j| ≤ η := le_of_lt hlt
                have hsq' : |W i j - What ω i j| ^ 2 ≤ η ^ 2 :=
                  sq_le_sq' (by linarith [abs_nonneg (W i j - What ω i j), hlt]) hle
                simpa [Matrix.sub_apply, sq_abs] using hsq'
          _ = ((n : ℝ) * η) ^ 2 := by
                simp; ring
      have hη_nonneg : 0 ≤ η := add_nonneg (div_nonneg ht_nonneg hsqrtm_pos.le) hbias_nonneg
      have hsq2 : (frobNorm (W - What ω)) ^ 2 ≤ ((n : ℝ) * η) ^ 2 := by
        rw [frobNorm_sq]; exact hsq
      nlinarith [frobNorm_nonneg (W - What ω), mul_nonneg hn_pos.le hη_nonneg]
    have hop_le : spectralNorm (W - What ω) ≤ (n : ℝ) * η :=
      (spectralNorm_le_frobNorm _).trans hfrob
    have hprod_le : spectralNorm (W⁻¹ * (What ω - W)) ≤ cW * ((n : ℝ) * η) := by
      calc
        spectralNorm (W⁻¹ * (What ω - W))
            ≤ cW * spectralNorm (What ω - W) := spectralNorm_mul_le _ _
        _ = cW * spectralNorm (W - What ω) := by rw [spectralNorm_sub_comm]
        _ ≤ cW * ((n : ℝ) * η) := mul_le_mul_of_nonneg_left hop_le hcW_pos.le
    have hprod_lt : spectralNorm (W⁻¹ * (What ω - W)) < 1 := lt_of_le_of_lt hprod_le hcontraction
    rcases lemma6_repaired_inverse_perturbation W (What ω) hW_unit hprod_lt with
      ⟨hWhat_unit, _, hinv_le⟩
    have hprod_eq : spectralNorm (W⁻¹ * (W - What ω)) = spectralNorm (W⁻¹ * (What ω - W)) := by
      have hneg : W⁻¹ * (W - What ω) = -(W⁻¹ * (What ω - W)) := by
        rw [← Matrix.mul_neg, neg_sub]
      unfold spectralNorm
      have hclm : (Matrix.toEuclideanLin (W⁻¹ * (W - What ω))).toContinuousLinearMap =
          -((Matrix.toEuclideanLin (W⁻¹ * (What ω - W))).toContinuousLinearMap) := by
        rw [hneg]; ext v i; simp
      rw [hclm, norm_neg]
    have hden_ge : 1 - cW * ((n : ℝ) * η) ≤ 1 - spectralNorm (W⁻¹ * (W - What ω)) := by
      rw [hprod_eq]; linarith
    have hfinal : spectralNorm (W⁻¹ - (What ω)⁻¹) ≤
        (1 / repairedC2 cW n N m p δ) * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
      calc
        spectralNorm (W⁻¹ - (What ω)⁻¹)
            ≤ cW ^ 2 * spectralNorm (W - What ω) / (1 - spectralNorm (W⁻¹ * (W - What ω))) :=
              hinv_le
        _ ≤ cW ^ 2 * ((n : ℝ) * η) / (1 - cW * ((n : ℝ) * η)) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hop_le (sq_nonneg cW))
                (by linarith) hden_ge
        _ = (1 / repairedC2 cW n N m p δ) * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
              rw [hc2_rewrite, ← hη_eq]
              have hne1 : 1 - cW * ((n : ℝ) * η) ≠ 0 := by linarith
              field_simp
    exact hω ⟨hWhat_unit, hfinal⟩
  -- Union bound over n^2 entries using repaired Lemma 5
  calc
    μ.real {ω | ¬ (IsUnit (What ω) ∧
        spectralNorm (W⁻¹ - (What ω)⁻¹) ≤
          (1 / repairedC2 cW n N m p δ) * ((n : ℝ) / Real.sqrt (m : ℝ)))}
        ≤ μ.real (⋃ pIdx : Fin n × Fin n,
            {ω | η ≤ |W pIdx.1 pIdx.2 - What ω pIdx.1 pIdx.2|}) :=
          measureReal_mono hgood_subset (measure_ne_top μ _)
    _ ≤ ∑ pIdx : Fin n × Fin n,
          μ.real {ω | η ≤ |W pIdx.1 pIdx.2 - What ω pIdx.1 pIdx.2|} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _pIdx : Fin n × Fin n,
          (2 * Real.exp (-(2 * t / Real.sqrt (m : ℝ)) ^ 2 * (m : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun pIdx _ => ?_
          have h5 := lemma5_repaired_concentration hN hm hp (ρ pIdx.1) (ρ pIdx.2)
            (V pIdx.1 pIdx.2) (hIndep pIdx.1 pIdx.2) (hMeas pIdx.1 pIdx.2)
            (hBound pIdx.1 pIdx.2) (hMean pIdx.1 pIdx.2)
            (δ := 2 * t / Real.sqrt (m : ℝ)) (by positivity)
          have hη' : (2 * t / Real.sqrt (m : ℝ)) / 2 + p * (1 - 1 / (2 ^ N : ℝ)) = η := by
            unfold η bias; ring
          rw [hη'] at h5
          exact h5
    _ = (n : ℝ) ^ 2 * (2 * Real.exp (-(2 * t / Real.sqrt (m : ℝ)) ^ 2 * (m : ℝ) / 2)) := by
          simp [sq]
    _ = δ / 2 := by
          have hexp_arg : -(2 * t / Real.sqrt (m : ℝ)) ^ 2 * (m : ℝ) / 2 =
              -Real.log (4 * (n : ℝ) ^ 2 / δ) := by
            have ht2 : t ^ 2 = (1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ) :=
              Real.sq_sqrt (by positivity)
            have hm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
            field_simp [hsqrtm_pos.ne']
            rw [ht2, hm2]
            ring
          rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
          ring

/-- **Theorem 1 Quadratic-Form Perturbation (Eqs. (18)–(21))**:
For any positive semidefinite invertible `W` (so `Yᵀ W⁻¹ Y ≥ 0`), any invertible `Ŵ`, and any
label vector `Y`,
`√|Yᵀ Ŵ⁻¹ Y| ≤ √(‖Ŵ⁻¹ - W⁻¹‖₂ · ‖Y‖₂²) + √(Yᵀ W⁻¹ Y)`. -/
theorem thm1_quadratic_form_perturbation {n : ℕ} (W What : Matrix (Fin n) (Fin n) ℝ)
    (hW_psd : W.PosSemidef) (hW_unit : IsUnit W) (Y : Fin n → ℝ) :
    Real.sqrt |dotProduct Y (What⁻¹ *ᵥ Y)| ≤
      Real.sqrt (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y) +
        Real.sqrt (dotProduct Y (W⁻¹ *ᵥ Y)) := by
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
  have hWinv_nn : 0 ≤ dotProduct Y (W⁻¹ *ᵥ Y) := by
    let u := W⁻¹ *ᵥ Y
    have hWu : W *ᵥ u = Y := by
      simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_det]
    have heq : dotProduct Y (W⁻¹ *ᵥ Y) = dotProduct u (W *ᵥ u) := by
      calc dotProduct Y (W⁻¹ *ᵥ Y) = dotProduct (W *ᵥ u) u := by rw [hWu]
        _ = dotProduct u (W *ᵥ u) := dotProduct_comm _ _
    rw [heq]
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW_psd).2 u
  have hdiff_abs : |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)| ≤
      spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y := by
    have hcs : |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)| ≤
        Real.sqrt (∑ i : Fin n, (Y i) ^ 2) *
          Real.sqrt (∑ i : Fin n, (((What⁻¹ - W⁻¹) *ᵥ Y) i) ^ 2) := by
      have hsq : (dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)) ^ 2 ≤
          (∑ i : Fin n, (Y i) ^ 2) * (∑ i : Fin n, (((What⁻¹ - W⁻¹) *ᵥ Y) i) ^ 2) := by
        simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Y ((What⁻¹ - W⁻¹) *ᵥ Y)
      have h1 : 0 ≤ ∑ i : Fin n, (Y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ i : Fin n, (((What⁻¹ - W⁻¹) *ᵥ Y) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hprod : (Real.sqrt (∑ i : Fin n, (Y i) ^ 2) *
          Real.sqrt (∑ i : Fin n, (((What⁻¹ - W⁻¹) *ᵥ Y) i) ^ 2)) ^ 2 =
          (∑ i : Fin n, (Y i) ^ 2) * (∑ i : Fin n, (((What⁻¹ - W⁻¹) *ᵥ Y) i) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
      have habs_sq : |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)| ^ 2 =
          (dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)) ^ 2 := sq_abs _
      nlinarith [abs_nonneg (dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)),
        mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, (Y i) ^ 2))
          (Real.sqrt_nonneg (∑ i : Fin n, (((What⁻¹ - W⁻¹) *ᵥ Y) i) ^ 2))]
    have hmv := spectralNorm_mulVec_le (What⁻¹ - W⁻¹) Y
    have hYY : dotProduct Y Y = ∑ i : Fin n, (Y i) ^ 2 := by
      simp [dotProduct, sq]
    calc
      |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)|
          ≤ Real.sqrt (∑ i : Fin n, (Y i) ^ 2) *
              (spectralNorm (What⁻¹ - W⁻¹) * Real.sqrt (∑ i : Fin n, (Y i) ^ 2)) :=
            hcs.trans (mul_le_mul_of_nonneg_left hmv (Real.sqrt_nonneg _))
      _ = spectralNorm (What⁻¹ - W⁻¹) * (Real.sqrt (∑ i : Fin n, (Y i) ^ 2)) ^ 2 := by ring
      _ = spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hYY]
  have hsplit : |dotProduct Y (What⁻¹ *ᵥ Y)| ≤
      spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y + dotProduct Y (W⁻¹ *ᵥ Y) := by
    have heq : dotProduct Y (What⁻¹ *ᵥ Y) =
        dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y) + dotProduct Y (W⁻¹ *ᵥ Y) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [heq]
    calc |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y) + dotProduct Y (W⁻¹ *ᵥ Y)|
        ≤ |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)| + |dotProduct Y (W⁻¹ *ᵥ Y)| := abs_add_le _ _
      _ = |dotProduct Y ((What⁻¹ - W⁻¹) *ᵥ Y)| + dotProduct Y (W⁻¹ *ᵥ Y) := by
            rw [abs_of_nonneg hWinv_nn]
      _ ≤ spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y + dotProduct Y (W⁻¹ *ᵥ Y) := by
            linarith
  have hA_nn : 0 ≤ spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y := by
    refine mul_nonneg (spectralNorm_nonneg _) ?_
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Y i)
  calc
    Real.sqrt |dotProduct Y (What⁻¹ *ᵥ Y)|
        ≤ Real.sqrt (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y + dotProduct Y (W⁻¹ *ᵥ Y)) :=
          Real.sqrt_le_sqrt hsplit
    _ ≤ Real.sqrt (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y) +
          Real.sqrt (dotProduct Y (W⁻¹ *ᵥ Y)) := by
          have hsq :
              (Real.sqrt (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y +
                dotProduct Y (W⁻¹ *ᵥ Y))) ^ 2 ≤
              (Real.sqrt (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y) +
                Real.sqrt (dotProduct Y (W⁻¹ *ᵥ Y))) ^ 2 := by
            rw [Real.sq_sqrt (add_nonneg hA_nn hWinv_nn), add_sq,
              Real.sq_sqrt hA_nn, Real.sq_sqrt hWinv_nn]
            nlinarith [Real.sqrt_nonneg (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y),
              Real.sqrt_nonneg (dotProduct Y (W⁻¹ *ᵥ Y))]
          nlinarith [Real.sqrt_nonneg (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y +
              dotProduct Y (W⁻¹ *ᵥ Y)),
            Real.sqrt_nonneg (spectralNorm (What⁻¹ - W⁻¹) * dotProduct Y Y),
            Real.sqrt_nonneg (dotProduct Y (W⁻¹ *ᵥ Y))]

/-- **Theorem 1 Asymptotic Shot & Depolarization Regimes (§2, p. 4 bullets)**:
1. Under cubic shot scaling `m(n) = C n³` (`C > 0`), `√(n / √(C n³)) → 0` as `n → ∞`.
2. Under linear shot scaling `m(n) = n`, `n / √n = √n → ∞` (the error bound diverges).
3. Whenever `p ≥ 1 / (n c_W (1 - 1 / 2^N))` (`N ≥ 1, n ≥ 1, c_W > 0, δ ≤ 4 n²`), the repaired
   conditioning parameter satisfies `repairedC2 cW n N m p δ ≤ 0` for **every** finite shot count
   `m ≥ 1` (the depolarization noise ceiling). -/
theorem thm1_asymptotic_shot_and_noise_regimes {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / Real.sqrt (C * (n : ℝ) ^ 3)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop Filter.atTop ∧
    (∀ {N n m : ℕ}, 1 ≤ N → 1 ≤ n → 1 ≤ m → ∀ {cW p δ : ℝ},
      0 < cW → 0 < δ → δ ≤ 4 * (n : ℝ) ^ 2 →
      1 / ((n : ℝ) * cW * (1 - 1 / (2 ^ N : ℝ))) ≤ p →
      repairedC2 cW n N m p δ ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Cubic shots m = C n^3 => n / sqrt(C n^3) = 1 / sqrt(C n) -> 0
    have hinv : Filter.Tendsto (fun n : ℕ => (1 / Real.sqrt C) * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using h1.const_mul (1 / Real.sqrt C)
    have hsq : Filter.Tendsto (fun n : ℕ => (n : ℝ) / Real.sqrt (C * (n : ℝ) ^ 3))
        Filter.atTop (nhds 0) := by
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
      have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hpow : Real.sqrt (C * (n : ℝ) ^ 3) = Real.sqrt C * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_mul hC.le, show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
      rw [hpow, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      field_simp
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  · -- Linear shots m = n => n / sqrt n = sqrt n -> atTop
    have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2), fun x hx => by
        have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
        have hxb : b ^ 2 ≤ x := le_trans (le_max_right _ _) hx
        have := Real.sqrt_le_sqrt hxb
        by_cases hb : 0 ≤ b
        · rwa [Real.sqrt_sq hb] at this
        · linarith [Real.sqrt_nonneg x]⟩).comp tendsto_natCast_atTop_atTop
    refine hsqrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    field_simp [hsqrtn.ne']
    exact Real.sq_sqrt hn_pos.le
  · -- Depolarization noise ceiling
    intro N n m hN hn hm cW p δ hcW hδ0 hδ1 hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have h1m_pos : 0 < 1 - 1 / (2 ^ N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 ^ N : ℝ) := by
        have : 2 ≤ 2 ^ N := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        exact_mod_cast this
      have : 1 / (2 ^ N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlog_nn : 0 ≤ Real.log (4 * (n : ℝ) ^ 2 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have ht_nn : 0 ≤ Real.sqrt ((1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ)) :=
      Real.sqrt_nonneg _
    have hp_prod : 1 ≤ (n : ℝ) * cW * p * (1 - 1 / (2 ^ N : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ (n : ℝ) * cW * (1 - 1 / (2 ^ N : ℝ)) by positivity)
      have hne : (n : ℝ) * cW * (1 - 1 / (2 ^ N : ℝ)) ≠ 0 := by positivity
      calc 1 = (n : ℝ) * cW * (1 - 1 / (2 ^ N : ℝ)) * (1 / ((n : ℝ) * cW * (1 - 1 / (2 ^ N : ℝ)))) :=
            (mul_one_div_cancel hne).symm
        _ ≤ (n : ℝ) * cW * (1 - 1 / (2 ^ N : ℝ)) * p := hmul
        _ = (n : ℝ) * cW * p * (1 - 1 / (2 ^ N : ℝ)) := by ring
    unfold repairedC2
    have hden_ge : Real.sqrt (m : ℝ) * p * (1 - 1 / (2 ^ N : ℝ)) ≤
        Real.sqrt ((1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ)) +
          Real.sqrt (m : ℝ) * p * (1 - 1 / (2 ^ N : ℝ)) := by linarith
    have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
    have hden_pos : 0 < cW ^ 2 * (Real.sqrt ((1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ)) +
        Real.sqrt (m : ℝ) * p * (1 - 1 / (2 ^ N : ℝ))) := by positivity
    rw [sub_nonpos, div_le_iff₀ hden_pos]
    calc
      (1 : ℝ) ≤ (n : ℝ) * cW * p * (1 - 1 / (2 ^ N : ℝ)) := hp_prod
      _ = ((n : ℝ) / Real.sqrt (m : ℝ)) * (1 / cW) *
            (cW ^ 2 * (Real.sqrt (m : ℝ) * p * (1 - 1 / (2 ^ N : ℝ)))) := by
            field_simp [hsqrtm_pos.ne', hcW.ne']
      _ ≤ ((n : ℝ) / Real.sqrt (m : ℝ)) * (1 / cW) *
            (cW ^ 2 * (Real.sqrt ((1 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ 2 / δ)) +
              Real.sqrt (m : ℝ) * p * (1 - 1 / (2 ^ N : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge (sq_nonneg cW))
              (by positivity)

/-! ## Section 5: Confirmed Errata `e002` and `e004` -/

/-- **Confirmed Erratum `e002` (Lemma 6 non-strict `≤ 1` & Lemma 4 `c₂ = 0` singularity)**:
1. For `n = 1`, `A = 1`, `B = 2 • 1`, both `A` and `B` are nonsingular and
   `‖A⁻¹(B - A)‖₂ = 1 ≤ 1`, yet the denominator `1 - ‖A⁻¹(A - B)‖₂` in Eq. (33) equals `0`
   (division by zero, while `‖A⁻¹ - B⁻¹‖₂ = 1/2 > 0`).
2. For `n = 1`, `W = 1` (`c_W = 1`) and `Ŵ = 0`, `‖W - Ŵ‖₂ = 1 = c_W⁻¹` yields `c₂ = 0` and
   singular `Ŵ` (`¬ IsUnit Ŵ`), so `Ŵ⁻¹` and `1/c₂` in Lemma 4 / Theorem 1 are undefined. -/
theorem erratum_lemma6_nonstrict_and_c2_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsUnit A ∧ IsUnit B ∧
      spectralNorm (A⁻¹ * (B - A)) = 1 ∧
      1 - spectralNorm (A⁻¹ * (A - B)) = 0 ∧
      spectralNorm (A⁻¹ - B⁻¹) = 1 / 2 ∧
      ¬ IsUnit Z ∧ spectralNorm (A - Z) = 1 := by
  intro A B Z
  have h1_norm : ∀ c : ℝ, spectralNorm (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = |c| := by
    intro c
    unfold spectralNorm
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x => ?_
      have h : (Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toContinuousLinearMap x =
          c • x := by
        ext i; change ((Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) x).ofLp i = (c • x).ofLp i
        rw [toEuclideanLin_apply_ofLp]; simp [Matrix.smul_mulVec]
      rw [h, norm_smul, Real.norm_eq_abs]
    · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
      have hle := ((Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toContinuousLinearMap).le_opNorm e
      have hval : ‖(Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toContinuousLinearMap e‖ = |c| := by
        have h : (Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toContinuousLinearMap e =
            c • e := by
          ext i; change ((Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) e).ofLp i = (c • e).ofLp i
          rw [toEuclideanLin_apply_ofLp]; simp [Matrix.smul_mulVec]
        rw [h, norm_smul, Real.norm_eq_abs, he, mul_one]
      rw [hval, he, mul_one] at hle
      exact hle
  have hA_unit : IsUnit A := isUnit_one
  have hB_unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [B]
  have hAinv : A⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hBinv : B⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hmul : B * ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      simp [B]
    exact Matrix.inv_eq_right_inv hmul
  have hBA : A⁻¹ * (B - A) = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hAinv, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j; simp [A, B]; norm_num
  have hAB : A⁻¹ * (A - B) = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hAinv, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j; simp [A, B]; norm_num
  have hdiff : A⁻¹ - B⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hAinv, hBinv]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hAZ : A - Z = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [A, Z]
  refine ⟨hA_unit, hB_unit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBA, h1_norm]; norm_num
  · rw [hAB, h1_norm]; norm_num
  · rw [hdiff, h1_norm]; norm_num
  · rw [Matrix.isUnit_iff_isUnit_det]; simp [Z]
  · rw [hAZ, h1_norm]; norm_num

/-- **Confirmed Erratum `e004` (Lemma 3 Eq. (31) indefinite Krein norm & `Tr(Ŵ^*)` errors)**:
1. For `n = 2`, the indefinite symmetric invertible matrix `Ŵ = diag(1, -1)` has positive/negative
   decomposition `Ŵ_+ = diag(1, 0)`, `Ŵ_- = diag(0, 1)`, `Ŵ^* = Ŵ_+ + Ŵ_- = I₂`. For labels
   `Y = (1, 1)` and `α̂ = Ŵ⁻¹ Y = (1, -1)`, `|Yᵀ Ŵ⁻¹ Y| = |α̂ᵀ Ŵ α̂| = 0 < 2 = α̂ᵀ Ŵ^* α̂`, refuting
   Eq. (31)'s claim `αᵀ Ŵ^* α ≤ ‖α‖₁² := |αᵀ Ŵ α|`. Moreover, for every `t : ℝ`, `α(t) = (t, t)`
   satisfies `|α(t)ᵀ Ŵ α(t)| = 0` while `α(t)ᵀ Ŵ^* α(t) = 2 t²` (unbounded).
2. For any real symmetric matrix `Ŵ` (`hW : Ŵ.IsHermitian`) with at least one negative eigenvalue
   `hW.eigenvalues i₀ < 0`, the sum of absolute eigenvalues `Tr(Ŵ^*) = ∑_i |λ_i|` satisfies
   `∑_i |λ_i| > Tr(Ŵ)`, refuting Eq. (31)'s unstated replacement of `Tr(Ŵ^*)` by `n = Tr(Ŵ)`. -/
theorem erratum_lemma3_krein_norm_counterexample :
    (let What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
     let Wstar : Matrix (Fin 2) (Fin 2) ℝ := 1
     let Y : Fin 2 → ℝ := ![1, 1]
     let αhat : Fin 2 → ℝ := ![1, -1]
     What *ᵥ αhat = Y ∧
     |dotProduct Y αhat| = 0 ∧
     dotProduct αhat (Wstar *ᵥ αhat) = 2 ∧
     (∀ t : ℝ, let α : Fin 2 → ℝ := ![t, t]
       |dotProduct α (What *ᵥ α)| = 0 ∧ dotProduct α (Wstar *ᵥ α) = 2 * t ^ 2)) ∧
    (∀ {n : ℕ} (What : Matrix (Fin n) (Fin n) ℝ) (hW : What.IsHermitian)
      (i₀ : Fin n), hW.eigenvalues i₀ < 0 →
      Matrix.trace What < ∑ i : Fin n, |hW.eigenvalues i|) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [dotProduct, Fin.sum_univ_two]
    · simp [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]; norm_num
    · intro t
      refine ⟨?_, ?_⟩
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      · simp [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]; ring
  · intro n What hW i₀ hi₀
    have htr : Matrix.trace What = ∑ i : Fin n, hW.eigenvalues i := by
      have hspec := hW.spectral_theorem
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      rw [Matrix.trace_mul_cycle]
      have hU : star (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hW.eigenvectorUnitary.property
      rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr]
    exact Finset.sum_lt_sum (fun i _ => le_abs_self _)
      ⟨i₀, Finset.mem_univ i₀, by rw [abs_of_neg hi₀]; linarith⟩

end

end QatlibQuantumMachineLearning.Papers.NisqQKernel21
