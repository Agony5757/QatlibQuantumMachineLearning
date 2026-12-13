module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Quantum Neural Network and Soft Quantum Computing:
# Kraus Channels, Controlled Kraus Operations, Classical-Quantum Correlations, and Noncommuting Control Order

Formalization of the mathematical and quantum-channel results of:
* Zeng-Bing Chen,
  "Quantum Neural Network and Soft Quantum Computing",
  arXiv:1810.05025v1 (2018).

Covers:
* **Equation (1) & p. 3 Kraus Channels** (`eq1_p3_kraus_completeness_and_unitality_erratum`):
  - Exact Kraus completeness `∑ M_μᴴ M_μ = I` and trace preservation `Tr(W(ρ)) = Tr(ρ)` for all
    three single-qubit channels introduced on p. 3: depolarizing `W_dp`, phase-damping `W_pd`, and
    amplitude-damping `W_ad` for `0 ≤ p ≤ 1`;
  - Formal erratum (`e001`) for Eq. (1) (p. 2): the paper writes `∑ E_k E_k† ≤ I` (with equality for
    trace-preserving maps) instead of `∑ E_k† E_k ≤ I`; for the paper's own trace-preserving
    amplitude-damping channel with `p > 0`, `(M_0 M_0† + M_1 M_1†)_{0,0} = 1 + p > 1`, refuting
    `∑ E_k E_k† ≤ I`.
* **Equations (2)–(5) (pp. 3–4)** (`eq3_eq5_two_neuron_controlled_kraus`):
  - Exact two-neuron controlled Kraus state `O_{12}(ρ_1 ⊗ ρ_2) = p_1 |0⟩⟨0| ⊗ ρ_2 + q_1 |1⟩⟨1| ⊗ W(ρ_2)`
    (Eq. (5)), reduced output channel `ρ_2^{out} = p_1 ρ_2 + q_1 W(ρ_2)` (Eq. (3)), computational-basis
    invariance on neuron 1, and trace preservation.
* **Equation (6) & Classical-Quantum Discord Structure (p. 4)**
  (`eq6_classical_quantum_commutativity_and_discord_witness`):
  - Necessary commutativity criterion for classical-classicality (Eq. (6)): if
    `p_1 |0⟩⟨0| ⊗ A + q_1 |1⟩⟨1| ⊗ B` (`p_1, q_1 ≠ 0`) is diagonal in `|i⟩_1 ⊗ U |j⟩_2` for some
    unitary `U`, then `A` and `B` must commute (`A * B = B * A`);
  - Explicit non-classicality witness matching Refs. [19–20]: amplitude damping (`0 < p < 1`) on
    `ρ_2 = |+⟩⟨+|` gives `[ρ_2, W_ad(ρ_2)] ≠ 0`, ruling out any Eq. (6) classical-classical form;
  - Formal precision erratum (`e002`) for p. 4 ("as far as `W_{12}(ρ_2^{in})` and `ρ_2^{in}` are
    nonorthogonal"): for `ρ_2 = |0⟩⟨0|` and depolarizing channel `W_dp(p)` (`0 < p < 1`),
    `Tr(ρ_2 W_dp(ρ_2)) = 1 - 2p/3 ≠ 0` (nonorthogonal) yet `ρ_{12}^{out}` is strictly diagonal in the
    computational product basis and satisfies Eq. (6) with nonnegative probabilities summing to 1.
* **Equation (7) Three-Neuron Ordered Composition & Noncommuting Witness (p. 4)**
  (`eq7_three_neuron_order_and_noncommuting_witness`):
  - Exact 4-branch expansion for `O_{13} ∘ O_{23}` vs `O_{23} ∘ O_{13}` on `ρ_1 ⊗ ρ_2 ⊗ ρ_3`,
    exact reduced difference `(q_1 q_2) • (W_{13}(W_{23}(ρ_3)) - W_{23}(W_{13}(ρ_3)))`, and explicit
    CPTP witness (`bitFlipChan`, `resetZeroChan`) separating the two orders under Pauli `Z` by
    `-2 q_1 q_2`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SoftQNN18

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Single-Qubit Matrices & p. 3 Kraus Channels (Eq. (1)) -/

/-- Single-qubit Pauli matrices `X, Y, Z` and computational-basis projector `|k⟩⟨k|`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def projBit (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = k ∧ j = k then 1 else 0

/-- Depolarizing Kraus operators (p. 3): `M_0 = √(1-p) I`, `M_k = √(p/3) σ_k`. -/
noncomputable def depolKraus (p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pauliX
  | 2 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pauliY
  | 3 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pauliZ

/-- Depolarizing channel `W_dp(p)(ρ) = ∑_{μ=0}^3 M_μ ρ M_μ†`. -/
noncomputable def depolChan (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ μ : Fin 4, depolKraus p μ * ρ * (depolKraus p μ)ᴴ

/-- Phase-damping Kraus operators (p. 3):
`M_0 = √(1-p) I`, `M_1 = (√p / 2)(I + σ_3)`, `M_2 = (√p / 2)(I - σ_3)`. -/
noncomputable def phaseDampKraus (p : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1 => ((Real.sqrt p / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliZ)
  | 2 => ((Real.sqrt p / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliZ)

/-- Phase-damping channel `W_pd(p)(ρ) = ∑_{μ=0}^2 M_μ ρ M_μ†`. -/
noncomputable def phaseDampChan (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ μ : Fin 3, phaseDampKraus p μ * ρ * (phaseDampKraus p μ)ᴴ

/-- Amplitude-damping Kraus operators (p. 3):
`M_0 = |0⟩⟨0| + √(1-p) |1⟩⟨1|`, `M_1 = √p |0⟩⟨1|`. -/
noncomputable def ampDampKraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, ((Real.sqrt (1 - p) : ℝ) : ℂ)]
  | 1 => !![0, ((Real.sqrt p : ℝ) : ℂ); 0, 0]

/-- Amplitude-damping channel `W_ad(p)(ρ) = ∑_{μ=0}^1 M_μ ρ M_μ†`. -/
noncomputable def ampDampChan (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ μ : Fin 2, ampDampKraus p μ * ρ * (ampDampKraus p μ)ᴴ

private lemma ofReal_sqrt_sq {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hx

/-- **Kraus Completeness, Trace Preservation, & Eq. (1) Unitality Erratum (`e001`, pp. 2–3)**:
For every `p ∈ [0, 1]`:
(i) The depolarizing, phase-damping, and amplitude-damping Kraus sets on p. 3 all satisfy the
    correct trace-preservation identity `∑ M_μᴴ M_μ = 1` and preserve `Matrix.trace`;
(ii) **Eq. (1) erratum (`e001`)**: the paper states `∑ E_k E_k† ≤ I` (with equality for
     trace-preserving maps) on p. 2, confusing `E_k† E_k` with `E_k E_k†`. For the paper's own
     trace-preserving amplitude-damping channel,
     `∑_{μ=0}^1 M_μ M_μᴴ = !![1 + p, 0; 0, 1 - p]`, whose `(0, 0)` entry has real part `1 + p > 1`
     whenever `p > 0`, refuting `∑ E_k E_k† ≤ I`. -/
theorem eq1_p3_kraus_completeness_and_unitality_erratum (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ μ : Fin 4, (depolKraus p μ)ᴴ * depolKraus p μ = 1) ∧
    (∑ μ : Fin 3, (phaseDampKraus p μ)ᴴ * phaseDampKraus p μ = 1) ∧
    (∑ μ : Fin 2, (ampDampKraus p μ)ᴴ * ampDampKraus p μ = 1) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (depolChan p ρ) = Matrix.trace ρ ∧
      Matrix.trace (phaseDampChan p ρ) = Matrix.trace ρ ∧
      Matrix.trace (ampDampChan p ρ) = Matrix.trace ρ) ∧
    (∑ μ : Fin 2, ampDampKraus p μ * (ampDampKraus p μ)ᴴ =
      !![(1 : ℂ) + (p : ℂ), 0; 0, (1 : ℂ) - (p : ℂ)]) ∧
    (0 < p → 1 < ((∑ μ : Fin 2, ampDampKraus p μ * (ampDampKraus p μ)ᴴ) 0 0).re) := by
  have h1mp : 0 ≤ 1 - p := by linarith
  have hsq1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) :=
    ofReal_sqrt_sq h1mp
  have hsqp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) :=
    ofReal_sqrt_sq hp0
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = (3 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  have hdp_term : ((Real.sqrt p : ℝ) : ℂ) ^ 2 * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = (p : ℂ) / 3 := by
    field_simp [hsq3_ne]
    linear_combination 3 * hsqp - (p : ℂ) * hsq3
  have hdp : ∑ μ : Fin 4, (depolKraus p μ)ᴴ * depolKraus p μ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, depolKraus, pauliX, pauliY, pauliZ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      push_cast at hsq1 ⊢ <;>
      linear_combination hsq1 + 3 * hdp_term -
        (((Real.sqrt p : ℝ) : ℂ) ^ 2 * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2) * Complex.I_sq
  have hpd : ∑ μ : Fin 3, (phaseDampKraus p μ)ᴴ * phaseDampKraus p μ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, phaseDampKraus, pauliZ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat] <;>
      push_cast at hsq1 hsqp ⊢ <;>
      linear_combination hsq1 + hsqp
  have had : ∑ μ : Fin 2, (ampDampKraus p μ)ᴴ * ampDampKraus p μ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, ampDampKraus, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast at hsq1 hsqp ⊢
    linear_combination hsq1 + hsqp
  have htp_of_compl : ∀ {n : ℕ} (K : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (∑ μ : Fin n, (K μ)ᴴ * K μ = 1) →
      ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.trace (∑ μ : Fin n, K μ * ρ * (K μ)ᴴ) = Matrix.trace ρ := by
    intro n K hK ρ
    rw [Matrix.trace_sum]
    have hstep : ∀ μ : Fin n, Matrix.trace (K μ * ρ * (K μ)ᴴ) = Matrix.trace ((K μ)ᴴ * K μ * ρ) := by
      intro μ
      rw [Matrix.trace_mul_comm (K μ * ρ) (K μ)ᴴ, Matrix.mul_assoc]
    simp_rw [hstep, ← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul]
  have htp : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (depolChan p ρ) = Matrix.trace ρ ∧
      Matrix.trace (phaseDampChan p ρ) = Matrix.trace ρ ∧
      Matrix.trace (ampDampChan p ρ) = Matrix.trace ρ := by
    intro ρ
    exact ⟨htp_of_compl (depolKraus p) hdp ρ,
           htp_of_compl (phaseDampKraus p) hpd ρ,
           htp_of_compl (ampDampKraus p) had ρ⟩
  have hnonunital : ∑ μ : Fin 2, ampDampKraus p μ * (ampDampKraus p μ)ᴴ =
      !![(1 : ℂ) + (p : ℂ), 0; 0, (1 : ℂ) - (p : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, ampDampKraus, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct]
    · linear_combination hsqp
    · push_cast at hsq1 ⊢; linear_combination hsq1
  refine ⟨hdp, hpd, had, htp, hnonunital, ?_⟩
  intro hppos
  rw [hnonunital]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  linarith

/-! ## Section 2: Controlled Kraus Operations & Two-Neuron Output Channel (Eqs. (2)–(5)) -/

/-- Kronecker product `A ⊗ B` of two finite matrices. -/
def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Partial trace over the first subsystem `α` of an operator on `α × β`. -/
def trLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : α, M (a, b₁) (a, b₂)

/-- Single-qubit controlled Kraus superoperator Eq. (2) acting on `(control : Fin 2, target : α)`:
`O_W(M) = |0⟩⟨0| ⊗ M_{0,0} + |1⟩⟨1| ⊗ W(M_{1,1})`. -/
def ctrlKraus {α : Type*} (W : Matrix α α ℂ → Matrix α α ℂ)
    (M : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  kron (projBit 0) (Matrix.of fun a b => M (0, a) (0, b)) +
    kron (projBit 1) (W (Matrix.of fun a b => M (1, a) (1, b)))

/-- **Two-Neuron Controlled Kraus State & Reduced Output Channel (Eqs. (2)–(5), pp. 3–4)**:
For any homogeneous channel `W` (`W (c • X) = c • W X`), any control state `ρ₁` with populations
`p₁ = ρ₁ 0 0` and `q₁ = ρ₁ 1 1`, and any target state `ρ₂`:
(i) Eq. (5): `ctrlKraus W (kron ρ₁ ρ₂) = p₁ • kron (projBit 0) ρ₂ + q₁ • kron (projBit 1) (W ρ₂)`;
(ii) Eq. (3): tracing out neuron 1 gives `trLeft (ctrlKraus W (kron ρ₁ ρ₂)) = p₁ • ρ₂ + q₁ • W ρ₂`;
(iii) Classical-quantum invariance on neuron 1: applying computational-basis dephasing
      `ctrlKraus id` to the output state leaves it unchanged;
(iv) Trace preservation: if `p₁ + q₁ = 1`, `Tr(ρ₂) = 1`, and `Tr(W ρ₂) = 1`, then
     `Tr(trLeft (ctrlKraus W (kron ρ₁ ρ₂))) = 1`. -/
theorem eq3_eq5_two_neuron_controlled_kraus {α : Type*} [Fintype α]
    (W : Matrix α α ℂ → Matrix α α ℂ) (hW_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W (c • X) = c • W X)
    (ρ₁ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₂ : Matrix α α ℂ) :
    let p₁ := ρ₁ 0 0
    let q₁ := ρ₁ 1 1
    ctrlKraus W (kron ρ₁ ρ₂) =
      p₁ • kron (projBit 0) ρ₂ + q₁ • kron (projBit 1) (W ρ₂) ∧
    trLeft (ctrlKraus W (kron ρ₁ ρ₂)) = p₁ • ρ₂ + q₁ • W ρ₂ ∧
    ctrlKraus id (ctrlKraus W (kron ρ₁ ρ₂)) = ctrlKraus W (kron ρ₁ ρ₂) ∧
    (p₁ + q₁ = 1 → Matrix.trace ρ₂ = 1 → Matrix.trace (W ρ₂) = 1 →
      Matrix.trace (trLeft (ctrlKraus W (kron ρ₁ ρ₂))) = 1) := by
  dsimp only
  have hblk0 : (Matrix.of fun a b : α => kron ρ₁ ρ₂ (0, a) (0, b)) = ρ₁ 0 0 • ρ₂ := by
    ext a b; simp [kron]
  have hblk1 : (Matrix.of fun a b : α => kron ρ₁ ρ₂ (1, a) (1, b)) = ρ₁ 1 1 • ρ₂ := by
    ext a b; simp [kron]
  have hstate : ctrlKraus W (kron ρ₁ ρ₂) =
      ρ₁ 0 0 • kron (projBit 0) ρ₂ + ρ₁ 1 1 • kron (projBit 1) (W ρ₂) := by
    unfold ctrlKraus
    rw [hblk0, hblk1, hW_smul]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [kron, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hred : trLeft (ctrlKraus W (kron ρ₁ ρ₂)) = ρ₁ 0 0 • ρ₂ + ρ₁ 1 1 • W ρ₂ := by
    rw [hstate]
    ext a b
    simp [trLeft, kron, projBit, Fin.sum_univ_two]
  have hcq : ctrlKraus id (ctrlKraus W (kron ρ₁ ρ₂)) = ctrlKraus W (kron ρ₁ ρ₂) := by
    rw [hstate]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;>
      simp [ctrlKraus, kron, projBit]
  refine ⟨hstate, hred, hcq, ?_⟩
  intro hsum htr2 htrW
  rw [hred, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr2, htrW, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, hsum]

/-! ## Section 3: Classical-Quantum vs Classical-Classical Structure (Eq. (6), p. 4) -/

/-- Plus-state density matrix `|+⟩⟨+| = !![1/2, 1/2; 1/2, 1/2]`. -/
noncomputable def plusState : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- A classical-classical bipartite state of Eq. (6) with qubit-1 computational basis and qubit-2
rotated orthonormal basis given by unitary `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`) and weights `w i j`. -/
def classicalClassicalState (U : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, w i j • kron (projBit i) (U * projBit j * Uᴴ)

/-- **Eq. (6) Classical-Classical Commutativity Criterion, Discord Witness, & Nonorthogonality Precision Erratum (`e002`, p. 4)**:
(i) **Necessary commutativity condition**: if `p₁ |0⟩⟨0| ⊗ A + q₁ |1⟩⟨1| ⊗ B` with `p₁ ≠ 0` and
    `q₁ ≠ 0` equals a classical-classical state `classicalClassicalState U w` (Eq. (6)) for some
    unitary `U` (`Uᴴ * U = 1`), then `A` and `B` must commute (`A * B = B * A`).
(ii) **Quantum-discord witness (Refs. [19, 20], p. 4)**: for `ρ₂ = |+⟩⟨+|` and the paper's
     amplitude-damping channel `ampDampChan p` with `0 < p < 1`, the `(0, 0)` entry of the
     commutator `[ρ₂, ampDampChan p ρ₂]` is `p / 4 ≠ 0` (actually `(0, 1)` entry is `-p / 2 ≠ 0`),
     so `ρ₂` and `ampDampChan p ρ₂` do not commute, hence `ctrlKraus (ampDampChan p) (kron ρ₁ ρ₂)`
     cannot be written as any classical-classical state of Eq. (6) whenever `ρ₁ 0 0 ≠ 0` and
     `ρ₁ 1 1 ≠ 0`.
(iii) **Nonorthogonality erratum (`e002`, p. 4)**: the paper claims `ρ_{12}^{out}` is quantum
      correlated "as far as `W_{12}(ρ₂^{in})` and `ρ₂^{in}` are nonorthogonal". For `ρ₂ = |0⟩⟨0|`
      and the paper's depolarizing channel `depolChan p` (`0 < p < 1`),
      `Tr(ρ₂ * depolChan p ρ₂) = 1 - 2p/3 ≠ 0` (strictly nonorthogonal), yet `ρ₂` and
      `depolChan p ρ₂` commute and `ctrlKraus (depolChan p) (kron ρ₁ ρ₂)` IS an exact Eq. (6)
      classical-classical state with `U = 1`. -/
theorem eq6_classical_quantum_commutativity_and_discord_witness
    (p₁ q₁ : ℂ) (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) :
    (∀ (A B U : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → Fin 2 → ℂ),
      Uᴴ * U = 1 →
      p₁ • kron (projBit 0) A + q₁ • kron (projBit 1) B = classicalClassicalState U w →
      A * B = B * A) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      plusState * ampDampChan p plusState ≠ ampDampChan p plusState * plusState) ∧
    (∀ (p : ℝ) (ρ₁ : Matrix (Fin 2) (Fin 2) ℂ), 0 < p → p < 1 →
      Matrix.trace (projBit 0 * depolChan p (projBit 0)) = 1 - (2 * p / 3 : ℂ) ∧
      Matrix.trace (projBit 0 * depolChan p (projBit 0)) ≠ 0 ∧
      ∃ w : Fin 2 → Fin 2 → ℂ,
        ctrlKraus (depolChan p) (kron ρ₁ (projBit 0)) = classicalClassicalState 1 w) := by
  have hcomm : ∀ (A B U : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → Fin 2 → ℂ),
      Uᴴ * U = 1 →
      p₁ • kron (projBit 0) A + q₁ • kron (projBit 1) B = classicalClassicalState U w →
      A * B = B * A := by
    intro A B U w hU heq
    have hblock : ∀ (k : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
        c ≠ 0 →
        (∀ a b : Fin 2, c * X a b = (classicalClassicalState U w) (k, a) (k, b)) →
        X = U * Matrix.diagonal (fun j => w k j / c) * Uᴴ := by
      intro k X c hc hk
      ext a b
      have hkab := hk a b
      have hdiag : (U * Matrix.diagonal (fun j => w k j / c) * Uᴴ) a b =
          ∑ j : Fin 2, (w k j / c) * (U * projBit j * Uᴴ) a b := by
        simp [Matrix.mul_apply, Matrix.diagonal, projBit, Fin.sum_univ_two]
        ring
      rw [hdiag]
      have hcc : (classicalClassicalState U w) (k, a) (k, b) =
          ∑ j : Fin 2, w k j * (U * projBit j * Uᴴ) a b := by
        fin_cases k <;>
          simp [classicalClassicalState, kron, projBit, Fin.sum_univ_two]
      rw [hcc] at hkab
      have hmul : c * (∑ j : Fin 2, (w k j / c) * (U * projBit j * Uᴴ) a b) =
          ∑ j : Fin 2, w k j * (U * projBit j * Uᴴ) a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hc]
      exact mul_left_cancel₀ hc (hkab.trans hmul.symm)
    have hA_eq : A = U * Matrix.diagonal (fun j => w 0 j / p₁) * Uᴴ := by
      refine hblock 0 A p₁ hp₁ fun a b => ?_
      have h := congrFun (congrFun heq (0, a)) (0, b)
      simpa [kron, projBit] using h
    have hB_eq : B = U * Matrix.diagonal (fun j => w 1 j / q₁) * Uᴴ := by
      refine hblock 1 B q₁ hq₁ fun a b => ?_
      have h := congrFun (congrFun heq (1, a)) (1, b)
      simpa [kron, projBit] using h
    rw [hA_eq, hB_eq]
    have hmul1 : (U * Matrix.diagonal (fun j => w 0 j / p₁) * Uᴴ) *
        (U * Matrix.diagonal (fun j => w 1 j / q₁) * Uᴴ) =
        U * (Matrix.diagonal (fun j => w 0 j / p₁) * Matrix.diagonal (fun j => w 1 j / q₁)) * Uᴴ := by
      calc (U * Matrix.diagonal (fun j => w 0 j / p₁) * Uᴴ) *
            (U * Matrix.diagonal (fun j => w 1 j / q₁) * Uᴴ)
          = U * Matrix.diagonal (fun j => w 0 j / p₁) * (Uᴴ * U) *
            Matrix.diagonal (fun j => w 1 j / q₁) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun j => w 0 j / p₁) * Matrix.diagonal (fun j => w 1 j / q₁)) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hmul2 : (U * Matrix.diagonal (fun j => w 1 j / q₁) * Uᴴ) *
        (U * Matrix.diagonal (fun j => w 0 j / p₁) * Uᴴ) =
        U * (Matrix.diagonal (fun j => w 1 j / q₁) * Matrix.diagonal (fun j => w 0 j / p₁)) * Uᴴ := by
      calc (U * Matrix.diagonal (fun j => w 1 j / q₁) * Uᴴ) *
            (U * Matrix.diagonal (fun j => w 0 j / p₁) * Uᴴ)
          = U * Matrix.diagonal (fun j => w 1 j / q₁) * (Uᴴ * U) *
            Matrix.diagonal (fun j => w 0 j / p₁) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun j => w 1 j / q₁) * Matrix.diagonal (fun j => w 0 j / p₁)) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul1, hmul2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; simp [mul_comm]
  have hdisc : ∀ (p : ℝ), 0 < p → p < 1 →
      plusState * ampDampChan p plusState ≠ ampDampChan p plusState * plusState := by
    intro p hp0 hp1 hEq
    have h01 := congrFun (congrFun hEq 0) 1
    have h1mp : 0 ≤ 1 - p := by linarith
    have hsq1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) :=
      ofReal_sqrt_sq h1mp
    have hsqp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) :=
      ofReal_sqrt_sq (le_of_lt hp0)
    have had_plus : ampDampChan p plusState =
        !![((1 + p) / 2 : ℂ), ((Real.sqrt (1 - p) : ℝ) : ℂ) / 2;
           ((Real.sqrt (1 - p) : ℝ) : ℂ) / 2, ((1 - p) / 2 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ampDampChan, ampDampKraus, plusState, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]
      · linear_combination (1 / 2 : ℂ) * hsqp
      · ring
      · ring
      · push_cast at hsq1 ⊢; linear_combination (1 / 2 : ℂ) * hsq1
    rw [had_plus] at h01
    simp only [plusState, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    have hpC : (p : ℂ) = 0 := by linear_combination -2 * h01
    have hpR : p = 0 := by exact_mod_cast hpC
    linarith
  have hnonorth : ∀ (p : ℝ) (ρ₁ : Matrix (Fin 2) (Fin 2) ℂ), 0 < p → p < 1 →
      Matrix.trace (projBit 0 * depolChan p (projBit 0)) = 1 - (2 * p / 3 : ℂ) ∧
      Matrix.trace (projBit 0 * depolChan p (projBit 0)) ≠ 0 ∧
      ∃ w : Fin 2 → Fin 2 → ℂ,
        ctrlKraus (depolChan p) (kron ρ₁ (projBit 0)) = classicalClassicalState 1 w := by
    intro p ρ₁ hp0 hp1
    have h1mp : 0 ≤ 1 - p := by linarith
    have hsq1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) :=
      ofReal_sqrt_sq h1mp
    have hsqp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) :=
      ofReal_sqrt_sq (le_of_lt hp0)
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = (3 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsq3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
    have hdp_term : ((Real.sqrt p : ℝ) : ℂ) ^ 2 * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = (p : ℂ) / 3 := by
      field_simp [hsq3_ne]
      linear_combination 3 * hsqp - (p : ℂ) * hsq3
    have hdep0 : depolChan p (projBit 0) =
        ((1 - 2 * p / 3 : ℝ) : ℂ) • projBit 0 + ((2 * p / 3 : ℝ) : ℂ) • projBit 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [depolChan, depolKraus, projBit, pauliX, pauliY, pauliZ, Fin.sum_univ_four,
          Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail]
      · push_cast at hsq1 ⊢; linear_combination hsq1 + hdp_term
      · push_cast at hsq1 ⊢
        linear_combination 2 * hdp_term -
          (((Real.sqrt p : ℝ) : ℂ) ^ 2 * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2) * Complex.I_sq
    have htr : Matrix.trace (projBit 0 * depolChan p (projBit 0)) = 1 - (2 * p / 3 : ℂ) := by
      rw [hdep0]
      simp [projBit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    have hne : Matrix.trace (projBit 0 * depolChan p (projBit 0)) ≠ 0 := by
      rw [htr]
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.zero_re] at hre
      linarith
    have hdp_smul : ∀ (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
        depolChan p (c • X) = c • depolChan p X := by
      intro c X
      unfold depolChan
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp
    refine ⟨htr, hne, fun i j =>
      if i = 0 then (if j = 0 then ρ₁ 0 0 else 0)
      else (if j = 0 then ρ₁ 1 1 * ((1 - 2 * p / 3 : ℝ) : ℂ) else ρ₁ 1 1 * ((2 * p / 3 : ℝ) : ℂ)), ?_⟩
    have hst := (eq3_eq5_two_neuron_controlled_kraus (depolChan p) hdp_smul ρ₁ (projBit 0)).1
    rw [hst, hdep0]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [classicalClassicalState, kron, projBit, Fin.sum_univ_two]
  exact ⟨hcomm, hdisc, hnonorth⟩

/-! ## Section 4: Three-Neuron Ordered Composition & Noncommuting Control Separation (Eq. (7)) -/

/-- Controlled Kraus operation from neuron 1 (first factor of `(Fin 2 × Fin 2) × α`) onto neuron 3 (`α`). -/
def ctrlKraus13 {α : Type*} (W₁₃ : Matrix α α ℂ → Matrix α α ℂ)
    (M : Matrix ((Fin 2 × Fin 2) × α) ((Fin 2 × Fin 2) × α) ℂ) :
    Matrix ((Fin 2 × Fin 2) × α) ((Fin 2 × Fin 2) × α) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = 0 ∧ q.1.1 = 0 then M p q
    else if p.1.1 = 1 ∧ q.1.1 = 1 then
      W₁₃ (Matrix.of fun a b => M ((1, p.1.2), a) ((1, q.1.2), b)) p.2 q.2
    else 0

/-- Controlled Kraus operation from neuron 2 (second factor of `(Fin 2 × Fin 2) × α`) onto neuron 3 (`α`). -/
def ctrlKraus23 {α : Type*} (W₂₃ : Matrix α α ℂ → Matrix α α ℂ)
    (M : Matrix ((Fin 2 × Fin 2) × α) ((Fin 2 × Fin 2) × α) ℂ) :
    Matrix ((Fin 2 × Fin 2) × α) ((Fin 2 × Fin 2) × α) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = 0 ∧ q.1.2 = 0 then M p q
    else if p.1.2 = 1 ∧ q.1.2 = 1 then
      W₂₃ (Matrix.of fun a b => M ((p.1.1, 1), a) ((q.1.1, 1), b)) p.2 q.2
    else 0

/-- Bit-flip CPTP channel `W_X(ρ) = X ρ X`. -/
def bitFlipChan (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliX * ρ * pauliX

/-- Reset-to-`|0⟩` (complete amplitude damping `p = 1`) CPTP channel `W_reset(ρ) = Tr(ρ) • |0⟩⟨0|`. -/
def resetZeroChan (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.trace ρ • projBit 0

private lemma ctrlKraus13_ctrlKraus23_kron {α : Type*}
    (W₁₃ W₂₃ : Matrix α α ℂ → Matrix α α ℂ)
    (h13_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₁₃ (c • X) = c • W₁₃ X)
    (h23_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₂₃ (c • X) = c • W₂₃ X)
    (h13_zero : W₁₃ 0 = 0)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₃ : Matrix α α ℂ) :
    ctrlKraus13 W₁₃ (ctrlKraus23 W₂₃ (kron (kron ρ₁ ρ₂) ρ₃)) =
      (ρ₁ 0 0 * ρ₂ 0 0) • kron (kron (projBit 0) (projBit 0)) ρ₃ +
      (ρ₁ 0 0 * ρ₂ 1 1) • kron (kron (projBit 0) (projBit 1)) (W₂₃ ρ₃) +
      (ρ₁ 1 1 * ρ₂ 0 0) • kron (kron (projBit 1) (projBit 0)) (W₁₃ ρ₃) +
      (ρ₁ 1 1 * ρ₂ 1 1) • kron (kron (projBit 1) (projBit 1)) (W₁₃ (W₂₃ ρ₃)) := by
  have hscal : ∀ (c : ℂ), (Matrix.of fun x y : α => c * ρ₃ x y) = c • ρ₃ := fun c => by
    ext x y; rfl
  have hzero : (Matrix.of fun _ _ : α => (0 : ℂ)) = (0 : Matrix α α ℂ) := by ext x y; rfl
  ext ⟨⟨i1, i2⟩, a⟩ ⟨⟨j1, j2⟩, b⟩
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
  all_goals
    simp only [ctrlKraus13, ctrlKraus23, kron, projBit, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, mul_one]
  · rw [hscal, h23_smul]; rfl
  · rw [hscal, h13_smul]; rfl
  · rw [hzero, h13_zero]; rfl
  · rw [hzero, h13_zero]; rfl
  · have hinner : (Matrix.of fun x y : α =>
        W₂₃ (Matrix.of fun x₁ y₁ => ρ₁ 1 1 * ρ₂ 1 1 * ρ₃ x₁ y₁) x y) =
        (ρ₁ 1 1 * ρ₂ 1 1) • W₂₃ ρ₃ := by
      rw [hscal, h23_smul]; ext x y; rfl
    rw [hinner, h13_smul]; rfl

private lemma ctrlKraus23_ctrlKraus13_kron {α : Type*}
    (W₁₃ W₂₃ : Matrix α α ℂ → Matrix α α ℂ)
    (h13_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₁₃ (c • X) = c • W₁₃ X)
    (h23_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₂₃ (c • X) = c • W₂₃ X)
    (h23_zero : W₂₃ 0 = 0)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₃ : Matrix α α ℂ) :
    ctrlKraus23 W₂₃ (ctrlKraus13 W₁₃ (kron (kron ρ₁ ρ₂) ρ₃)) =
      (ρ₁ 0 0 * ρ₂ 0 0) • kron (kron (projBit 0) (projBit 0)) ρ₃ +
      (ρ₁ 0 0 * ρ₂ 1 1) • kron (kron (projBit 0) (projBit 1)) (W₂₃ ρ₃) +
      (ρ₁ 1 1 * ρ₂ 0 0) • kron (kron (projBit 1) (projBit 0)) (W₁₃ ρ₃) +
      (ρ₁ 1 1 * ρ₂ 1 1) • kron (kron (projBit 1) (projBit 1)) (W₂₃ (W₁₃ ρ₃)) := by
  have hscal : ∀ (c : ℂ), (Matrix.of fun x y : α => c * ρ₃ x y) = c • ρ₃ := fun c => by
    ext x y; rfl
  have hzero : (Matrix.of fun _ _ : α => (0 : ℂ)) = (0 : Matrix α α ℂ) := by ext x y; rfl
  ext ⟨⟨i1, i2⟩, a⟩ ⟨⟨j1, j2⟩, b⟩
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
  all_goals
    simp only [ctrlKraus13, ctrlKraus23, kron, projBit, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, mul_one]
  · rw [hscal, h23_smul]; rfl
  · rw [hzero, h23_zero]; rfl
  · rw [hzero, h23_zero]; rfl
  · rw [hscal, h13_smul]; rfl
  · have hinner : (Matrix.of fun x y : α =>
        W₁₃ (Matrix.of fun x₁ y₁ => ρ₁ 1 1 * ρ₂ 1 1 * ρ₃ x₁ y₁) x y) =
        (ρ₁ 1 1 * ρ₂ 1 1) • W₁₃ ρ₃ := by
      rw [hscal, h13_smul]; ext x y; rfl
    rw [hinner, h23_smul]; rfl

private lemma trLeft_order_diff {α : Type*} [Fintype α]
    (W₁₃ W₂₃ : Matrix α α ℂ → Matrix α α ℂ)
    (h13_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₁₃ (c • X) = c • W₁₃ X)
    (h23_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₂₃ (c • X) = c • W₂₃ X)
    (h13_zero : W₁₃ 0 = 0) (h23_zero : W₂₃ 0 = 0)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₃ : Matrix α α ℂ) :
    trLeft (ctrlKraus13 W₁₃ (ctrlKraus23 W₂₃ (kron (kron ρ₁ ρ₂) ρ₃))) -
      trLeft (ctrlKraus23 W₂₃ (ctrlKraus13 W₁₃ (kron (kron ρ₁ ρ₂) ρ₃))) =
      (ρ₁ 1 1 * ρ₂ 1 1) • (W₁₃ (W₂₃ ρ₃) - W₂₃ (W₁₃ ρ₃)) := by
  rw [ctrlKraus13_ctrlKraus23_kron W₁₃ W₂₃ h13_smul h23_smul h13_zero,
      ctrlKraus23_ctrlKraus13_kron W₁₃ W₂₃ h13_smul h23_smul h23_zero]
  ext a b
  simp [trLeft, kron, projBit, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- **Three-Neuron Ordered Two-Branch Expansion & Noncommuting Control Separation (Eq. (7), p. 4)**:
For any homogeneous zero-preserving channels `W₁₃, W₂₃`, control states `ρ₁, ρ₂`, and target `ρ₃`:
(i) Exact Eq. (7) 4-branch expansion for both orders `O₁₃ ∘ O₂₃` and `O₂₃ ∘ O₁₃`;
(ii) Exact reduced order-difference `(ρ₁ 1 1 * ρ₂ 1 1) • (W₁₃ (W₂₃ ρ₃) - W₂₃ (W₁₃ ρ₃))`;
(iii) Explicit trace-preserving noncommuting CPTP witness (`bitFlipChan`, `resetZeroChan`) on
      `ρ₃ = |0⟩⟨0|` separated under Pauli `Z` by exact expectation gap `-2 * (ρ₁ 1 1 * ρ₂ 1 1)`. -/
theorem eq7_three_neuron_order_and_noncommuting_witness {α : Type*} [Fintype α]
    (W₁₃ W₂₃ : Matrix α α ℂ → Matrix α α ℂ)
    (h13_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₁₃ (c • X) = c • W₁₃ X)
    (h23_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), W₂₃ (c • X) = c • W₂₃ X)
    (h13_zero : W₁₃ 0 = 0) (h23_zero : W₂₃ 0 = 0)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₃ : Matrix α α ℂ) :
    let p₁ := ρ₁ 0 0; let q₁ := ρ₁ 1 1
    let p₂ := ρ₂ 0 0; let q₂ := ρ₂ 1 1
    let init := kron (kron ρ₁ ρ₂) ρ₃
    let out12 := ctrlKraus13 W₁₃ (ctrlKraus23 W₂₃ init)
    let out21 := ctrlKraus23 W₂₃ (ctrlKraus13 W₁₃ init)
    (out12 =
      (p₁ * p₂) • kron (kron (projBit 0) (projBit 0)) ρ₃ +
      (p₁ * q₂) • kron (kron (projBit 0) (projBit 1)) (W₂₃ ρ₃) +
      (q₁ * p₂) • kron (kron (projBit 1) (projBit 0)) (W₁₃ ρ₃) +
      (q₁ * q₂) • kron (kron (projBit 1) (projBit 1)) (W₁₃ (W₂₃ ρ₃))) ∧
    (out21 =
      (p₁ * p₂) • kron (kron (projBit 0) (projBit 0)) ρ₃ +
      (p₁ * q₂) • kron (kron (projBit 0) (projBit 1)) (W₂₃ ρ₃) +
      (q₁ * p₂) • kron (kron (projBit 1) (projBit 0)) (W₁₃ ρ₃) +
      (q₁ * q₂) • kron (kron (projBit 1) (projBit 1)) (W₂₃ (W₁₃ ρ₃))) ∧
    (trLeft out12 - trLeft out21 = (q₁ * q₂) • (W₁₃ (W₂₃ ρ₃) - W₂₃ (W₁₃ ρ₃))) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (bitFlipChan X) = Matrix.trace X ∧
      Matrix.trace (resetZeroChan X) = Matrix.trace X) ∧
    (let initW := kron (kron ρ₁ ρ₂) (projBit 0)
     let o12 := trLeft (ctrlKraus13 bitFlipChan (ctrlKraus23 resetZeroChan initW))
     let o21 := trLeft (ctrlKraus23 resetZeroChan (ctrlKraus13 bitFlipChan initW))
     Matrix.trace (pauliZ * (o12 - o21)) = -2 * (q₁ * q₂)) := by
  dsimp only
  have h12 := ctrlKraus13_ctrlKraus23_kron W₁₃ W₂₃ h13_smul h23_smul h13_zero ρ₁ ρ₂ ρ₃
  have h21 := ctrlKraus23_ctrlKraus13_kron W₁₃ W₂₃ h13_smul h23_smul h23_zero ρ₁ ρ₂ ρ₃
  have hdiff := trLeft_order_diff W₁₃ W₂₃ h13_smul h23_smul h13_zero h23_zero ρ₁ ρ₂ ρ₃
  have htp : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (bitFlipChan X) = Matrix.trace X ∧
      Matrix.trace (resetZeroChan X) = Matrix.trace X := by
    intro X
    constructor
    · simp [bitFlipChan, pauliX, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct]
      ring
    · simp [resetZeroChan, projBit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hbf_smul : ∀ (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ), bitFlipChan (c • X) = c • bitFlipChan X := by
    intro c X; unfold bitFlipChan; simp
  have hrz_smul : ∀ (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ), resetZeroChan (c • X) = c • resetZeroChan X := by
    intro c X; unfold resetZeroChan; rw [Matrix.trace_smul, smul_eq_mul, mul_smul]
  have hbf_zero : bitFlipChan 0 = 0 := by unfold bitFlipChan; simp
  have hrz_zero : resetZeroChan 0 = 0 := by unfold resetZeroChan; simp
  have hsep : Matrix.trace (pauliZ *
      (trLeft (ctrlKraus13 bitFlipChan (ctrlKraus23 resetZeroChan (kron (kron ρ₁ ρ₂) (projBit 0)))) -
       trLeft (ctrlKraus23 resetZeroChan (ctrlKraus13 bitFlipChan (kron (kron ρ₁ ρ₂) (projBit 0)))))) =
      -2 * (ρ₁ 1 1 * ρ₂ 1 1) := by
    rw [trLeft_order_diff bitFlipChan resetZeroChan hbf_smul hrz_smul hbf_zero hrz_zero ρ₁ ρ₂ (projBit 0),
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hval : Matrix.trace (pauliZ * (bitFlipChan (resetZeroChan (projBit 0)) -
        resetZeroChan (bitFlipChan (projBit 0)))) = -2 := by
      have hbf0 : bitFlipChan (projBit 0) = projBit 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [bitFlipChan, pauliX, projBit, Matrix.vecHead, Matrix.vecTail]
      have hrz0 : resetZeroChan (projBit 0) = projBit 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [resetZeroChan, projBit, Matrix.trace, Matrix.diag]
      have hrz1 : resetZeroChan (projBit 1) = projBit 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [resetZeroChan, projBit, Matrix.trace, Matrix.diag]
      rw [hrz0, hbf0, hrz1]
      simp [pauliZ, projBit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hval]; ring
  exact ⟨h12, h21, hdiff, htp, hsep⟩

end QatlibQuantumMachineLearning.Papers.SoftQNN18
