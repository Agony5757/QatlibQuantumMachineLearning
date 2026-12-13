module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Branching Quantum Convolutional Neural Networks (`BranchQCNN20`):
# Branching Channels, Coherent Dilation, QCNN Specialization, Parameter Scaling, and Haar Fidelity

Formalization of the mathematical and circuit-structural results of:
* Ian MacCormack, Conor Delaney, Alexey Galda, Nidhi Aggarwal, and Prineha Narang,
  "Branching Quantum Convolutional Neural Networks", arXiv:2012.14439v1 (2020).

Covers:
* **Section II.B–C, pp. 3–4 (Mid-circuit branching channel and coherent dilation)**:
  - For any finite control (measured/discarded) register `C` and surviving register `S`, the
    mid-circuit measurement-and-branching channel `Φ_branch(ρ) = ∑ b, K_b ρ K_b†` with Kraus
    operators `K_b = U_b ⊗ ⟨b|` is trace-preserving whenever each branch `U_b` is unitary.
  - Its coherent multi-qubit controlled-unitary dilation `U_ctrl = ∑ b, |b⟩⟨b| ⊗ U_b` is unitary
    whenever each `U_b` is unitary, and tracing out `C` after `U_ctrl` recovers the exact same
    state `Tr_C(U_ctrl ρ U_ctrl†) = Φ_branch(ρ)` and identical expectations for every observable
    `I_C ⊗ O` on the classification register.
* **Section III, p. 5 (QCNN specialization and strict expressive separation)**:
  - Setting all branch unitaries equal (`U_b = U_0`) reduces `Φ_branch(ρ)` identically to the
    unbranched QCNN channel `U_0 (Tr_C ρ) U_0†`; hence every QCNN circuit is realized inside the
    bQCNN family.
  - Strictly more expressive on the same register and depth: on `(C, S) = (Fin 2, Fin 2)`, a
    2-branch bQCNN separates `|00⟩` and `|10⟩` to orthogonal outputs `|0⟩, |1⟩`, whereas every
    unbranched QCNN channel maps both inputs to the exact same reduced output state.
* **Section II.B, Figs. 1–2, Appendix VII.A, pp. 2–4, 8 (Parameter scaling vs executed depth)**:
  - With `15 = 4² - 1` parameters per `SU(4)` block and `3 = 2² - 1` parameters per controlled
    `SU(2)` pooling block, the Fig. 2 four-qubit architecture (3 conv1 `SU(4)` + 2 pooling `SU(2)`
    + 1 conv2 `SU(4)` per branch, `2² = 4` branches) has `66` parameters for QCNN and `111` stored
    parameters for bQCNN (difference `45 = 3 × 15`), while the executed circuit depth along every
    measurement branch is identical.
* **Section II.C, Eqs. (1)–(2), p. 4 (Haar fidelity density)**:
  - For every `N ≥ 1`, `2^N - 2` is even, so Eq. (2)'s `P_Haar(F) = (2^N - 1)(F - 1)^{2^N - 2}`
    equals `(2^N - 1)(1 - F)^{2^N - 2} ≥ 0` on `[0, 1]` and integrates to `1` over `[0, 1]`.
* **Confirmed Erratum `e001` (Appendix VII.B Eq. (8), p. 8)**:
  - Eq. (8) writes `MAE = ∑_α |f(α) - ⟨f(α)|Û(θ)|α⟩|` with binary label `f(α) ∈ {0, 1}` and
    amplitude `⟨f(α)|Û(θ)|α⟩`; on a perfectly classified `0`-labeled state `|0⟩` with `Û = I` this
    evaluates to `|0 - 1| = 1`, and on a perfectly classified `1`-labeled state `|1⟩` with global
    phase `Û = -I` it evaluates to `|1 - (-1)| = 2`. By contrast, the corrected mean absolute
    error `(1 / |A|) ∑_α |f(α) - Pr(1 | α)| = (1 / |A|) ∑_α (1 - Pr(f(α) | α))` lies in `[0, 1]`,
    is global-phase invariant, and vanishes iff every sample is classified with probability `1`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.BranchQCNN20

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Branching channel, coherent controlled dilation, and partial trace -/

/-- Partial trace over the measured/discarded control register `C`, yielding a matrix on `S`. -/
def partialTraceC {C S : Type*} [Fintype C] (σ : Matrix (C × S) (C × S) ℂ) : Matrix S S ℂ :=
  fun s₁ s₂ => ∑ c : C, σ (c, s₁) (c, s₂)

/-- Post-measurement unnormalized block `(⟨b| ⊗ I_S) ρ (|b⟩ ⊗ I_S)` for control outcome `b : C`. -/
def outcomeBlock {C S : Type*} (ρ : Matrix (C × S) (C × S) ℂ) (b : C) : Matrix S S ℂ :=
  fun s₁ s₂ => ρ (b, s₁) (b, s₂)

/-- Kraus operator `K_b = U_b ⊗ ⟨b| : (C × S) → S` applying branch `U b` upon measuring `b : C`. -/
def branchKraus {C S : Type*} [DecidableEq C] (U : C → Matrix S S ℂ) (b : C) :
    Matrix S (C × S) ℂ :=
  fun s cs => if cs.1 = b then U b s cs.2 else 0

/-- Mid-circuit measurement branching channel `Φ_branch(ρ) = ∑ b, K_b ρ K_b†` (Section II.B–C). -/
def branchChannel {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]
    (U : C → Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ) : Matrix S S ℂ :=
  ∑ b : C, branchKraus U b * ρ * (branchKraus U b)ᴴ

/-- Coherent multi-qubit controlled-unitary dilation `U_ctrl = ∑ b, |b⟩⟨b| ⊗ U_b` (Section II.C). -/
def ctrlUnitary {C S : Type*} [DecidableEq C] (U : C → Matrix S S ℂ) :
    Matrix (C × S) (C × S) ℂ :=
  fun cs₁ cs₂ => if cs₁.1 = cs₂.1 then U cs₁.1 cs₁.2 cs₂.2 else 0

/-- Lifted observable `I_C ⊗ O` acting solely on the classification/surviving register `S`. -/
def liftObs {C S : Type*} [DecidableEq C] (O : Matrix S S ℂ) : Matrix (C × S) (C × S) ℂ :=
  fun cs₁ cs₂ => if cs₁.1 = cs₂.1 then O cs₁.2 cs₂.2 else 0

/-- Unbranched QCNN channel applying a single unitary `U₀` after tracing out the discarded register `C`. -/
def qcnnChannel {C S : Type*} [Fintype C] [Fintype S]
    (U₀ : Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ) : Matrix S S ℂ :=
  U₀ * partialTraceC ρ * U₀ᴴ

/-- Pure-state density matrix `|ψ⟩⟨ψ|` on a finite basis `ι`. -/
def pureDensity {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => ψ i * star (ψ j)

/-- A matrix `U` is unitary: `Uᴴ * U = 1` and `U * Uᴴ = 1`. -/
def IsUnitaryMat {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-! ## Section 2: Parameter counts, executed depth, Haar fidelity, and MAE -/

/-- Parameter count of a 1-stage unbranched QCNN with `k₁` conv1 `SU(4)` gates (15 params each),
`p₁` controlled-`SU(2)` pooling gates (3 params each), and `k₂` conv2 `SU(4)` gates. -/
def qcnnParams (k₁ p₁ k₂ : ℕ) : ℕ := 15 * k₁ + 3 * p₁ + 15 * k₂

/-- Stored parameter count of a 1-stage bQCNN measuring `m` pooling qubits (`2^m` branches) with
`k₁` conv1 `SU(4)` gates, `p₁` pooling `SU(2)` gates, and `k₂` conv2 `SU(4)` gates per branch. -/
def bqcnnParams (m k₁ p₁ k₂ : ℕ) : ℕ := 15 * k₁ + 3 * p₁ + 2 ^ m * (15 * k₂)

/-- Executed circuit depth along any single branch `b` (conv1 depth + pooling depth + one conv2 branch). -/
def executedBranchDepth (d₁ dp d₂ : ℕ) (_branch : ℕ) : ℕ := d₁ + dp + d₂

/-- Eq. (2) Haar-random fidelity density `P_Haar(F) = (2^N - 1)(F - 1)^{2^N - 2}` (p. 4). -/
def haarFidelityDensity (N : ℕ) (F : ℝ) : ℝ :=
  ((2 ^ N : ℝ) - 1) * (F - 1) ^ (2 ^ N - 2)

/-- Printed Eq. (8) per-sample term `|f - a|` using amplitude `a = ⟨f|Û|α⟩` (Appendix VII.B, p. 8). -/
noncomputable def printedEq8Term (f : ℕ) (amp : ℂ) : ℝ := ‖(f : ℂ) - amp‖

/-- Corrected per-sample binary MAE `|f - p₁|` where `f ∈ {0, 1}` and `p₁ = Pr(outcome = 1)`. -/
def correctedBinaryMAE (f : Fin 2) (p₁ : ℝ) : ℝ := |(f.val : ℝ) - p₁|

/-! ## Internal sum and matrix-entry lemmas -/

private lemma sum_sum_ite_eq {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]
    (b : C) (f : C → S → ℂ) :
    (∑ c : C, ∑ s : S, if c = b then f c s else 0) = ∑ s : S, f b s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

private lemma sum_sum_ite_eq' {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]
    (b : C) (f : C → S → ℂ) :
    (∑ c : C, ∑ s : S, if b = c then f c s else 0) = ∑ s : S, f b s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

private lemma branchKraus_mul_rho_mul_conjTranspose {C S : Type*} [Fintype C] [DecidableEq C]
    [Fintype S] (U : C → Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ) (b : C) :
    branchKraus U b * ρ * (branchKraus U b)ᴴ = U b * outcomeBlock ρ b * (U b)ᴴ := by
  ext s₁ s₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, branchKraus, outcomeBlock]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ c : C, ∀ x : S,
      (∑ cs : C × S, (if cs.1 = b then U b s₁ cs.2 else 0) * ρ cs (c, x)) =
        ∑ y : S, U b s₁ y * ρ (b, y) (c, x) := by
    intro c x
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul]
    exact sum_sum_ite_eq b (fun c' y => U b s₁ y * ρ (c', y) (c, x))
  simp only [h1, apply_ite star, star_zero, mul_ite, mul_zero]
  exact sum_sum_ite_eq b (fun c x => (∑ y : S, U b s₁ y * ρ (b, y) (c, x)) * star (U b s₂ x))

private lemma ctrlUnitary_mul_apply {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]
    (U : C → Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ) (c₁ c₂ : C) (s₁ s₂ : S) :
    (ctrlUnitary U * ρ) (c₁, s₁) (c₂, s₂) = ∑ y : S, U c₁ s₁ y * ρ (c₁, y) (c₂, s₂) := by
  simp only [Matrix.mul_apply, ctrlUnitary]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  exact sum_sum_ite_eq' c₁ (fun c y => U c₁ s₁ y * ρ (c, y) (c₂, s₂))

private lemma ctrlUnitary_conj_apply {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]
    (U : C → Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ) (c₁ c₂ : C) (s₁ s₂ : S) :
    (ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ) (c₁, s₁) (c₂, s₂) =
      ∑ x : S, (∑ y : S, U c₁ s₁ y * ρ (c₁, y) (c₂, x)) * star (U c₂ s₂ x) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ c : C, ∀ x : S,
      (ctrlUnitary U * ρ) (c₁, s₁) (c, x) * (ctrlUnitary U)ᴴ (c, x) (c₂, s₂) =
        if c₂ = c then (∑ y : S, U c₁ s₁ y * ρ (c₁, y) (c, x)) * star (U c₂ s₂ x) else 0 := by
    intro c x
    simp only [Matrix.conjTranspose_apply, ctrlUnitary, apply_ite star, star_zero, mul_ite,
      mul_zero]
    by_cases h : c₂ = c
    · simp only [h, ↓reduceIte, ctrlUnitary_mul_apply]
    · simp only [h, ↓reduceIte]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => hterm c x]
  exact sum_sum_ite_eq' c₂ (fun c x => (∑ y : S, U c₁ s₁ y * ρ (c₁, y) (c, x)) * star (U c₂ s₂ x))

/-! ## Theorem 1: Branching channel, coherent dilation unitarity, and classification-qubit equivalence -/

/-- **Section II.B–C (pp. 3–4): Mid-circuit branching channel vs coherent controlled-unitary dilation.**
For arbitrary finite control register `C`, surviving register `S`, branch family `U : C → Mat(S)`,
state `ρ : Mat(C × S)`, and classification-register observable `O : Mat(S)`:
(i) Each Kraus term satisfies `K_b ρ K_b† = U_b (⟨b|ρ|b⟩) U_b†`, so `Φ_branch(ρ) = ∑ b, U_b (⟨b|ρ|b⟩) U_b†`;
(ii) If every branch `U_b` is unitary, then the coherent dilation `U_ctrl = ∑ b, |b⟩⟨b| ⊗ U_b` is
     unitary and the Kraus operators satisfy completeness `∑ b, K_b† K_b = I_{C×S}` (hence
     `Tr(Φ_branch(ρ)) = Tr(ρ)`);
(iii) Tracing out the control register after the coherent dilation recovers the mid-circuit
      branching channel identically: `Tr_C(U_ctrl ρ U_ctrl†) = Φ_branch(ρ)`;
(iv) Every classification-register observable `I_C ⊗ O` has identical expectation value under both:
     `Tr((I_C ⊗ O) U_ctrl ρ U_ctrl†) = Tr(O Φ_branch(ρ))`. -/
theorem sec2_branching_channel_coherent_dilation_equivalence
    {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (U : C → Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ) (O : Matrix S S ℂ) :
    branchChannel U ρ = ∑ b : C, U b * outcomeBlock ρ b * (U b)ᴴ ∧
    ((∀ b, IsUnitaryMat (U b)) →
      IsUnitaryMat (ctrlUnitary U) ∧
      (∑ b : C, (branchKraus U b)ᴴ * branchKraus U b) = 1 ∧
      Matrix.trace (branchChannel U ρ) = Matrix.trace ρ) ∧
    partialTraceC (ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ) = branchChannel U ρ ∧
    Matrix.trace (liftObs O * (ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ)) =
      Matrix.trace (O * branchChannel U ρ) := by
  have hform : branchChannel U ρ = ∑ b : C, U b * outcomeBlock ρ b * (U b)ᴴ := by
    unfold branchChannel
    exact Finset.sum_congr rfl fun b _ => branchKraus_mul_rho_mul_conjTranspose U ρ b
  have hpt : partialTraceC (ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ) = branchChannel U ρ := by
    rw [hform]
    ext s₁ s₂
    simp only [partialTraceC, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      outcomeBlock]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact ctrlUnitary_conj_apply U ρ b b s₁ s₂
  refine ⟨hform, ?_, hpt, ?_⟩
  · intro hU
    have hctrl : IsUnitaryMat (ctrlUnitary U) := by
      constructor
      · ext ⟨c₁, s₁⟩ ⟨c₂, s₂⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlUnitary, Matrix.one_apply,
          Prod.mk.injEq]
        rw [Fintype.sum_prod_type]
        simp only [apply_ite star, star_zero, ite_mul, zero_mul]
        rw [sum_sum_ite_eq c₁ (fun c s => star (U c s s₁) * (if c = c₂ then U c s s₂ else 0))]
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [↓reduceIte, true_and]
          have hent := congrFun (congrFun (hU c₁).1 s₁) s₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
        · simp [hc]
      · ext ⟨c₁, s₁⟩ ⟨c₂, s₂⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlUnitary, Matrix.one_apply,
          Prod.mk.injEq]
        rw [Fintype.sum_prod_type]
        simp only [apply_ite star, star_zero, ite_mul, zero_mul]
        rw [sum_sum_ite_eq' c₁ (fun c s => U c₁ s₁ s * (if c₂ = c then star (U c₂ s₂ s) else 0))]
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [↓reduceIte, true_and]
          have hent := congrFun (congrFun (hU c₁).2 s₁) s₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
        · have hne : ¬ (c₂ = c₁) := Ne.symm hc
          simp [hc, hne]
    have hkraus : (∑ b : C, (branchKraus U b)ᴴ * branchKraus U b) = 1 := by
      ext ⟨c₁, s₁⟩ ⟨c₂, s₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, branchKraus,
        Matrix.one_apply, Prod.mk.injEq]
      simp only [apply_ite star, star_zero, ite_mul, zero_mul]
      rw [sum_sum_ite_eq' c₁ (fun b s => star (U b s s₁) * (if c₂ = b then U b s s₂ else 0))]
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [↓reduceIte, true_and]
        have hent := congrFun (congrFun (hU c₁).1 s₁) s₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
      · have hne : ¬ (c₂ = c₁) := Ne.symm hc
        simp [hc, hne]
    have htr : Matrix.trace (branchChannel U ρ) = Matrix.trace ρ := by
      rw [hform]
      have htrsum : Matrix.trace (∑ b : C, U b * outcomeBlock ρ b * (U b)ᴴ) =
          ∑ b : C, Matrix.trace (U b * outcomeBlock ρ b * (U b)ᴴ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
        rw [Finset.sum_comm]
      rw [htrsum]
      calc ∑ b : C, Matrix.trace (U b * outcomeBlock ρ b * (U b)ᴴ)
          = ∑ b : C, Matrix.trace ((U b)ᴴ * (U b * outcomeBlock ρ b)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Matrix.trace_mul_comm]
        _ = ∑ b : C, Matrix.trace (outcomeBlock ρ b) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Matrix.mul_assoc, (hU b).1, Matrix.one_mul]
        _ = Matrix.trace ρ := by
              simp only [Matrix.trace, Matrix.diag, outcomeBlock]
              rw [Fintype.sum_prod_type]
    exact ⟨hctrl, hkraus, htr⟩
  · rw [← hpt]
    set σ : Matrix (C × S) (C × S) ℂ := ctrlUnitary U * ρ * (ctrlUnitary U)ᴴ
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftObs, partialTraceC]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ c : C, ∀ s : S,
        (∑ cs : C × S, (if c = cs.1 then O s cs.2 else 0) * σ cs (c, s)) =
          ∑ x : S, O s x * σ (c, x) (c, s) := by
      intro c s
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul]
      exact sum_sum_ite_eq' c (fun a x => O s x * σ (a, x) (c, s))
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]

/-! ## Theorem 2: QCNN specialization and strict expressive separation (Section III) -/

/-- **Section III (p. 5): QCNN specialization and strict expressive separation of bQCNN.**
(i) Setting all branches equal (`U_b = U₀`) reduces `Φ_branch` identically to `qcnnChannel U₀`:
    `Φ_branch (fun _ => U₀) ρ = U₀ (Tr_C ρ) U₀†`.
(ii) Consequently, for every objective functional `loss` on channels, every unbranched QCNN unitary
     `U₀` is exactly matched by a constant-branch bQCNN, so any lower bound on all bQCNN losses
     bounds all QCNN losses.
(iii) Strict separation on `C = Fin 2`, `S = Fin 2`: the pure inputs `|00⟩` and `|10⟩` have identical
      reduced state `Tr_C(|00⟩⟨00|) = Tr_C(|10⟩⟨10|)`, so **every** unbranched QCNN channel `qcnnChannel U₀`
      maps both inputs to the exact same output density matrix; yet the 2-branch bQCNN with
      `U(0) = I`, `U(1) = X` maps `|00⟩` to `|0⟩⟨0|` (`Pr(0) = 1`) and `|10⟩` to `|1⟩⟨1|` (`Pr(1) = 1`). -/
theorem sec3_qcnn_specialization_and_strict_separation :
    (∀ {C S : Type} [Fintype C] [DecidableEq C] [Fintype S]
        (U₀ : Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ),
      branchChannel (fun _ : C => U₀) ρ = qcnnChannel U₀ ρ) ∧
    (∀ {C S : Type} [Fintype C] [DecidableEq C] [Fintype S]
        (loss : (Matrix (C × S) (C × S) ℂ → Matrix S S ℂ) → ℝ) (U₀ : Matrix S S ℂ),
      ∃ U : C → Matrix S S ℂ, loss (branchChannel U) = loss (qcnnChannel U₀)) ∧
    (∃ (ρ₀ ρ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ b, IsUnitaryMat (U b)) ∧
      (∀ U₀ : Matrix (Fin 2) (Fin 2) ℂ, qcnnChannel U₀ ρ₀ = qcnnChannel U₀ ρ₁) ∧
      branchChannel U ρ₀ 0 0 = 1 ∧ branchChannel U ρ₀ 1 1 = 0 ∧
      branchChannel U ρ₁ 0 0 = 0 ∧ branchChannel U ρ₁ 1 1 = 1) := by
  have hspec : ∀ {C S : Type} [Fintype C] [DecidableEq C] [Fintype S]
      (U₀ : Matrix S S ℂ) (ρ : Matrix (C × S) (C × S) ℂ),
      branchChannel (fun _ : C => U₀) ρ = qcnnChannel U₀ ρ := by
    intro C S _ _ _ U₀ ρ
    unfold branchChannel qcnnChannel
    have h1 : (∑ b : C, branchKraus (fun _ : C => U₀) b * ρ * (branchKraus (fun _ : C => U₀) b)ᴴ) =
        ∑ b : C, U₀ * outcomeBlock ρ b * U₀ᴴ :=
      Finset.sum_congr rfl fun b _ => branchKraus_mul_rho_mul_conjTranspose (fun _ => U₀) ρ b
    rw [h1]
    have hsum : (∑ b : C, outcomeBlock ρ b) = partialTraceC ρ := by
      ext s₁ s₂
      simp [Matrix.sum_apply, partialTraceC, outcomeBlock]
    rw [← hsum, Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨hspec, ?_, ?_⟩
  · intro C S _ _ _ loss U₀
    refine ⟨fun _ => U₀, ?_⟩
    congr 1
    funext ρ
    exact hspec U₀ ρ
  · let ψ₀ : Fin 2 × Fin 2 → ℂ := fun cs => if cs = (0, 0) then 1 else 0
    let ψ₁ : Fin 2 × Fin 2 → ℂ := fun cs => if cs = (1, 0) then 1 else 0
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun b => if b = 0 then 1 else X
    have hXdag : Xᴴ = X := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    have hbc0 : branchChannel U (pureDensity ψ₀) =
        outcomeBlock (pureDensity ψ₀) 0 + X * outcomeBlock (pureDensity ψ₀) 1 * X := by
      unfold branchChannel
      rw [Finset.sum_congr rfl fun b _ => branchKraus_mul_rho_mul_conjTranspose U (pureDensity ψ₀) b]
      rw [Fin.sum_univ_two]
      simp [U, hXdag]
    have hbc1 : branchChannel U (pureDensity ψ₁) =
        outcomeBlock (pureDensity ψ₁) 0 + X * outcomeBlock (pureDensity ψ₁) 1 * X := by
      unfold branchChannel
      rw [Finset.sum_congr rfl fun b _ => branchKraus_mul_rho_mul_conjTranspose U (pureDensity ψ₁) b]
      rw [Fin.sum_univ_two]
      simp [U, hXdag]
    have hob0_1 : outcomeBlock (pureDensity ψ₀) 1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [outcomeBlock, pureDensity, ψ₀]
    have hob1_0 : outcomeBlock (pureDensity ψ₁) 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [outcomeBlock, pureDensity, ψ₁]
    refine ⟨pureDensity ψ₀, pureDensity ψ₁, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b
      fin_cases b
      · refine ⟨by simp [U], by simp [U]⟩
      · refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [U, X, Matrix.mul_apply, Fin.sum_univ_two]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [U, X, Matrix.mul_apply, Fin.sum_univ_two]
    · intro U₀
      unfold qcnnChannel
      have hpt : partialTraceC (pureDensity ψ₀) = partialTraceC (pureDensity ψ₁) := by
        ext s₁ s₂
        fin_cases s₁ <;> fin_cases s₂ <;> simp [partialTraceC, pureDensity, ψ₀, ψ₁]
      rw [hpt]
    · rw [hbc0, hob0_1]
      simp [outcomeBlock, pureDensity, ψ₀]
    · rw [hbc0, hob0_1]
      simp [outcomeBlock, pureDensity, ψ₀]
    · rw [hbc1, hob1_0]
      simp [X, outcomeBlock, pureDensity, ψ₁, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    · rw [hbc1, hob1_0]
      simp [X, outcomeBlock, pureDensity, ψ₁, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-! ## Theorem 3: Parameter scaling vs executed depth (Figs. 1–2, Section II.B, Appendix VII.A) -/

/-- **Section II.B, Figs. 1–2 & Appendix VII.A (pp. 2–4, 8): Stored parameter scaling vs executed depth.**
(i) General `SU(2^N)` has `(2^N)^2 - 1 = 2^(2N) - 1` real parameters (`3` for `SU(2)`, `15` for `SU(4)`).
(ii) For the Fig. 2 four-qubit architecture (`k₁ = 3` conv1 `SU(4)` blocks, `p₁ = 2` controlled-`SU(2)`
     pooling gates, `k₂ = 1` conv2 `SU(4)` block per branch, `m = 2` measured pooling qubits giving
     `2^2 = 4` branches), QCNN has `66` parameters and bQCNN has `111` stored parameters
     (excess `111 - 66 = 45 = (4 - 1) × 15`).
(iii) For every `m ≥ 1` and `k₂ ≥ 1`, `bqcnnParams m k₁ p₁ k₂ > qcnnParams k₁ p₁ k₂` strictly, with
      exact excess `(2^m - 1) * 15 * k₂`, while the executed quantum depth along every measurement
      branch `b` equals the unbranched QCNN depth `d₁ + dp + d₂`. -/
theorem sec2_parameter_count_and_executed_depth_invariance
    (m k₁ p₁ k₂ d₁ dp d₂ : ℕ) (hm : 1 ≤ m) (hk₂ : 1 ≤ k₂) :
    (2 ^ 1) ^ 2 - 1 = 3 ∧
    (2 ^ 2) ^ 2 - 1 = 15 ∧
    (∀ N : ℕ, (2 ^ N) ^ 2 - 1 = 2 ^ (2 * N) - 1) ∧
    qcnnParams 3 2 1 = 66 ∧
    bqcnnParams 2 3 2 1 = 111 ∧
    bqcnnParams m k₁ p₁ k₂ = qcnnParams k₁ p₁ k₂ + (2 ^ m - 1) * (15 * k₂) ∧
    qcnnParams k₁ p₁ k₂ < bqcnnParams m k₁ p₁ k₂ ∧
    (∀ b : ℕ, executedBranchDepth d₁ dp d₂ b = executedBranchDepth d₁ dp d₂ 0) := by
  have h2m_gt : 1 < 2 ^ m := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hdiff : bqcnnParams m k₁ p₁ k₂ = qcnnParams k₁ p₁ k₂ + (2 ^ m - 1) * (15 * k₂) := by
    unfold bqcnnParams qcnnParams
    have hsplit : 2 ^ m * (15 * k₂) = 15 * k₂ + (2 ^ m - 1) * (15 * k₂) := by
      have : 2 ^ m = 1 + (2 ^ m - 1) := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  refine ⟨by norm_num, by norm_num, ?_, by decide, by decide, hdiff, ?_, fun _ => rfl⟩
  · intro N
    rw [← pow_mul, mul_comm]
  · have hpos : 0 < (2 ^ m - 1) * (15 * k₂) := Nat.mul_pos (by omega) (by omega)
    omega

/-! ## Theorem 4: Haar-random fidelity density normalization (Section II.C, Eq. (2), p. 4) -/

/-- **Section II.C Eq. (2) (p. 4): Haar fidelity distribution `P_Haar(F) = (2^N - 1)(F - 1)^{2^N - 2}`.**
For every qubit count `N ≥ 1`:
(i) The exponent `2^N - 2` is even, so Eq. (2) equals `(2^N - 1)(1 - F)^{2^N - 2}` identically and
    is nonnegative on `[0, 1]`;
(ii) `∫_0^1 P_Haar(F) dF = 1`, confirming that Eq. (2) is a valid probability density on `[0, 1]`
     for all `N ≥ 1`. -/
theorem sec2_eq2_haar_fidelity_density_normalized (N : ℕ) (hN : 1 ≤ N) :
    Even (2 ^ N - 2) ∧
    (∀ F : ℝ, haarFidelityDensity N F = ((2 ^ N : ℝ) - 1) * (1 - F) ^ (2 ^ N - 2)) ∧
    (∀ F : ℝ, 0 ≤ F → F ≤ 1 → 0 ≤ haarFidelityDensity N F) ∧
    (∫ F in (0 : ℝ)..1, haarFidelityDensity N F) = 1 := by
  have hpow : 2 ≤ 2 ^ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have heven : Even (2 ^ N - 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    refine ⟨2 ^ k - 1, ?_⟩
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have heq : ∀ F : ℝ, haarFidelityDensity N F = ((2 ^ N : ℝ) - 1) * (1 - F) ^ (2 ^ N - 2) := by
    intro F
    unfold haarFidelityDensity
    rw [show F - 1 = -(1 - F) by ring, heven.neg_pow]
  have hnonneg : ∀ F : ℝ, 0 ≤ F → F ≤ 1 → 0 ≤ haarFidelityDensity N F := by
    intro F _ hF1
    rw [heq]
    have h2N : (2 : ℝ) ≤ (2 ^ N : ℝ) := by exact_mod_cast hpow
    exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  refine ⟨heven, heq, hnonneg, ?_⟩
  let m : ℕ := 2 ^ N - 1
  have hm_sub : m - 1 = 2 ^ N - 2 := by omega
  have hm_cast : (m : ℝ) = (2 ^ N : ℝ) - 1 := by
    have : m + 1 = 2 ^ N := by omega
    have hcast : ((m + 1 : ℕ) : ℝ) = ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hfun : (fun F : ℝ => haarFidelityDensity N F) =
      fun F : ℝ => (m : ℝ) * (1 - F) ^ (m - 1) := by
    funext F
    rw [heq, hm_cast, hm_sub]
  rw [hfun]
  have hderiv : ∀ F ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -((1 - x) ^ m)) ((m : ℝ) * (1 - F) ^ (m - 1)) F := by
    intro F _
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) F :=
      (hasDerivAt_id F).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ m) ((m : ℝ) * (1 - F) ^ (m - 1) * (-1)) F :=
      h1.pow m
    have h3 : HasDerivAt (fun x : ℝ => -((1 - x) ^ m)) (-((m : ℝ) * (1 - F) ^ (m - 1) * (-1))) F :=
      h2.neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun F : ℝ => (m : ℝ) * (1 - F) ^ (m - 1))
      MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by continuity) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hm_ne : m ≠ 0 := by omega
  simp [zero_pow hm_ne]

/-! ## Theorem 5: Confirmed Erratum `e001` in Appendix VII.B Eq. (8) (p. 8) -/

/-- **Confirmed erratum `e001` (Appendix VII.B Eq. (8), p. 8) and corrected binary MAE**:
Eq. (8) prints `MAE = ∑_α |f(α) - ⟨f(α)|Û(θ)|α⟩|` with binary label `f(α) ∈ {0, 1}` and state
amplitude `⟨f(α)|Û(θ)|α⟩`:
(i) For a perfectly classified `0`-labeled state (`f = 0`, amplitude `⟨0|I|0⟩ = 1`), Eq. (8) gives
    `|0 - 1| = 1 ≠ 0` instead of `0`.
(ii) For a perfectly classified `1`-labeled state under a global phase `-1` (`f = 1`, amplitude
     `⟨1|-I|1⟩ = -1`), Eq. (8) gives `|1 - (-1)| = 2 ≠ 0` instead of `0`.
(iii) By contrast, for any binary label `f : Fin 2` and Born probability `p₁ ∈ [0, 1]` of measuring
      `|1⟩` (so `Pr(f) = 1 - p₁` if `f = 0`, `p₁` if `f = 1`), the corrected per-sample MAE
      `|f - p₁|` equals `1 - Pr(f)`, lies in `[0, 1]`, and equals `0` iff `Pr(f) = 1`. -/
theorem erratum_e001_eq8_mae_formula_and_correction :
    printedEq8Term 0 (1 : ℂ) = 1 ∧
    printedEq8Term 1 (-1 : ℂ) = 2 ∧
    (∀ (f : Fin 2) (p₁ : ℝ), 0 ≤ p₁ → p₁ ≤ 1 →
      let pCorrect : ℝ := if f = 0 then 1 - p₁ else p₁
      correctedBinaryMAE f p₁ = 1 - pCorrect ∧
      0 ≤ correctedBinaryMAE f p₁ ∧
      correctedBinaryMAE f p₁ ≤ 1 ∧
      (correctedBinaryMAE f p₁ = 0 ↔ pCorrect = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [printedEq8Term]
  · unfold printedEq8Term
    norm_num [show (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) by ring]
  · intro f p₁ hp0 hp1
    fin_cases f
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, correctedBinaryMAE,
        Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp0]
      refine ⟨by ring, hp0, hp1, by constructor <;> intro h <;> linarith⟩
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, correctedBinaryMAE,
        Nat.cast_one, abs_of_nonneg (show 0 ≤ 1 - p₁ by linarith)]
      refine ⟨trivial, by linarith, by linarith, by constructor <;> intro h <;> linarith⟩

end QatlibQuantumMachineLearning.Papers.BranchQCNN20
