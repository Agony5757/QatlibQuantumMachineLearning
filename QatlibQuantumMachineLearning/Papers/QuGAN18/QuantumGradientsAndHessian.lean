module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Quantum Generative Adversarial Networks (QuGANs):
# Cost Function, Exact Quantum Gradients, Ancilla Measurement Circuit, Ordered Hessian, and Limit-Case Errata

Formalization of the mathematical and quantum-circuit results of:
* Pierre-Luc Dallaire-Demers and Nathan Killoran,
  "Quantum generative adversarial networks",
  Phys. Rev. A 98, 012324 (2018) / arXiv:1804.08641v2 (2018).

Covers:
* **Section II.A.3–II.A.4 Eqs. (11)–(12), (14) (p. 4)**:
  - Biased-coin QuGAN cost `V_φ` reduces at fair coin `φ = π / 4` to
    `V = 1/2 + (1 / (4 Λ)) ∑_λ Tr((ρ^{DR}_λ - ρ^{DG}_λ) Z)` (Eq. (12)), and equals `1/2`
    identically whenever `ρ^{DG}_λ = ρ^{DR}_λ` (ideal generator equilibrium).
* **Section II.B Eqs. (22)–(27) & Fig. 5(a) (pp. 5–6)**:
  - Exact derivative of circuit expectation `⟨P(θ)⟩ = Tr(ρ₀ U(θ)ᴴ P U(θ))` with respect to any
    Hamiltonian-generated gate `U_j'(θ_j) = -(i/2) h_j U_j(θ_j)` (`h_j = h_jᴴ`):
    `∂_{θ_j} ⟨P(θ)⟩ = -(i/2) Tr(ρ₀ U_{1:j}ᴴ [U_{j+1:N}ᴴ P U_{N:j+1}, h_j] U_{j:1})` (Eq. (25));
  - Exact ancilla-qubit gradient measurement circuit (Eqs. (26)–(27), Fig. 5(a)): using the
    single-qubit gate `W = (1/√2) !![1, -i; -i, 1]`, `|1⟩`-controlled `h_j`, `U_{N:j+1}`,
    `|0⟩`-controlled `P`, and final Hadamard `H` on ancilla `Grad`, the expectation `⟨Z⟩_Grad`
    equals `∂_{θ_j} ⟨P(θ)⟩` identically.
* **Section II.C Eqs. (30)–(31) (p. 6)**:
  - Exact discriminator gradient `∂_{θ_{D,j}} V` (Eq. (30), factor `-(i / (8 Λ))` on `ρ^R_λ - ρ^G_λ`)
    and generator gradient `∂_{θ_{G,j}} V` (Eq. (31), sign-flipped `+(i / (8 Λ))` with effective
    observable `U_Dᴴ Z U_D`).
* **Section II.B Eq. (28) & Fig. 5(b) (p. 6)**:
  - Exact second derivatives (Hessian) with explicit time-ordered nested commutators:
    for `k < j` (`U_k` applied before `U_j`), `h_j` sits in the inner commutator with `U_3ᴴ P U_3`
    and `h_k` in the outer commutator, giving
    `∂_{θ_k} ∂_{θ_j} ⟨P⟩ = -(1/4) Tr(ρ₀ U_{k:1}ᴴ [U_{j:k+1}ᴴ [U_3ᴴ P U_3, h_j] U_{j:k+1}, h_k] U_{k:1})`,
    and for `k = j`, `-(1/4) Tr(ρ₀ U_{j:1}ᴴ [[U_postᴴ P U_post, h_j], h_j] U_{j:1})`.
* **Confirmed Errata `e001` (Eq. (16), p. 4) & `e002` (Eq. (17), p. 4)**:
  - `e001`: Eq. (16) claims `(1/2) C ≤ Pr(Success D | θ_G) ≤ 1 - (1/2) C` where `C = Tr(ρ^R ρ^G)`;
    violated on both sides by pure 1-qubit states `|0⟩` and `(√3/2)|0⟩ + (1/2)|1⟩` (`C = 3/4`,
    optimal discriminator gives `3/4 > 5/8 = 1 - C/2` and inverted discriminator gives `1/4 < 3/8 = C/2`).
  - `e002`: Eq. (17) claims `C(θ_G) ≤ Tr((ρ^R)²)`; violated by `ρ^R = diag(3/4, 1/4)` and
    `ρ^G = diag(1, 0)`, where `C = 3/4 > 5/8 = Tr((ρ^R)²)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QuGAN18

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: QuGAN Cost Function & Fair-Coin Equilibrium (Eqs. (11)–(12)) -/

/-- Biased-coin QuGAN cost function `V_φ` (Eq. (11)). -/
noncomputable def quganCost {α : Type*} [Fintype α] (Λ : ℕ) (φ : ℝ)
    (ρDR ρDG : Fin Λ → Matrix α α ℂ) (Z : Matrix α α ℂ) : ℂ :=
  (1 / 2 : ℂ) + (1 / (2 * (Λ : ℂ))) *
    ∑ lam : Fin Λ,
      (((Real.cos φ ^ 2 : ℝ) : ℂ) * Matrix.trace (Z * ρDR lam) -
       ((Real.sin φ ^ 2 : ℝ) : ℂ) * Matrix.trace (Z * ρDG lam))

/-- **Fair-Coin Reduction & Ideal Generator Equilibrium (Eqs. (11)–(12), (14))**:
At fair coin `φ = π / 4`:
(i) `quganCost Λ (π / 4) ρDR ρDG Z` equals Eq. (12):
    `1 / 2 + (1 / (4 Λ)) ∑_λ Tr((ρDR λ - ρDG λ) * Z)`;
(ii) Whenever `ρDG λ = ρDR λ` for all `λ` (ideal generator matching `R`), `quganCost Λ (π / 4) = 1 / 2`
     identically. -/
theorem eq11_eq12_qugan_cost_and_equilibrium {α : Type*} [Fintype α] (Λ : ℕ)
    (ρDR ρDG : Fin Λ → Matrix α α ℂ) (Z : Matrix α α ℂ) :
    quganCost Λ (Real.pi / 4) ρDR ρDG Z =
      (1 / 2 : ℂ) + (1 / (4 * (Λ : ℂ))) *
        ∑ lam : Fin Λ, Matrix.trace ((ρDR lam - ρDG lam) * Z) ∧
    ((∀ lam, ρDG lam = ρDR lam) → quganCost Λ (Real.pi / 4) ρDR ρDG Z = (1 / 2 : ℂ)) := by
  have hcos : ((Real.cos (Real.pi / 4) ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Real.cos_pi_div_four]
    have h : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h]; norm_num
  have hsin : ((Real.sin (Real.pi / 4) ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Real.sin_pi_div_four]
    have h : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h]; norm_num
  have h12 : quganCost Λ (Real.pi / 4) ρDR ρDG Z =
      (1 / 2 : ℂ) + (1 / (4 * (Λ : ℂ))) *
        ∑ lam : Fin Λ, Matrix.trace ((ρDR lam - ρDG lam) * Z) := by
    unfold quganCost
    rw [hcos, hsin]
    have hsum :
        ∑ lam : Fin Λ, ((1 / 2 : ℂ) * Matrix.trace (Z * ρDR lam) -
          (1 / 2 : ℂ) * Matrix.trace (Z * ρDG lam)) =
        (1 / 2 : ℂ) * ∑ lam : Fin Λ, Matrix.trace ((ρDR lam - ρDG lam) * Z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam _
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (ρDR lam) Z,
        Matrix.trace_mul_comm (ρDG lam) Z]
      ring
    rw [hsum]
    ring
  refine ⟨h12, fun heq => ?_⟩
  rw [h12]
  have hz : ∑ lam : Fin Λ, Matrix.trace ((ρDR lam - ρDG lam) * Z) = 0 := by
    apply Finset.sum_eq_zero; intro lam _
    rw [heq lam, sub_self, Matrix.zero_mul, Matrix.trace_zero]
  rw [hz, mul_zero, add_zero]

/-! ## Section 2: Matrix-Trace Differentiation Helper & Exact Circuit Gradient (Eqs. (22)–(27)) -/

/-- Entrywise differentiability of a matrix-valued curve `t ↦ A t` at `θ` with derivative `A'`. -/
def HasMatDerivAt {α : Type*} (A : ℝ → Matrix α α ℂ) (A' : Matrix α α ℂ) (θ : ℝ) : Prop :=
  ∀ i j : α, HasDerivAt (fun t : ℝ => A t i j) (A' i j) θ

private lemma hasMatDerivAt_mul {α : Type*} [Fintype α]
    {A B : ℝ → Matrix α α ℂ} {A' B' : Matrix α α ℂ} {θ : ℝ}
    (hA : HasMatDerivAt A A' θ) (hB : HasMatDerivAt B B' θ) :
    HasMatDerivAt (fun t => A t * B t) (A' * B θ + A θ * B') θ := by
  intro i j
  have hfun : (fun t => (A t * B t) i j) = fun t => ∑ k : α, A t i k * B t k j := by
    funext t; simp [Matrix.mul_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun t => ∑ k : α, A t i k * B t k j)
      (∑ k : α, (A' i k * B θ k j + A θ i k * B' k j)) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hA i k).mul (hB k j))
  convert hsum using 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasMatDerivAt_const {α : Type*} (C : Matrix α α ℂ) (θ : ℝ) :
    HasMatDerivAt (fun _ : ℝ => C) 0 θ :=
  fun i j => hasDerivAt_const θ (C i j)

private lemma hasDerivAt_trace {α : Type*} [Fintype α]
    {A : ℝ → Matrix α α ℂ} {A' : Matrix α α ℂ} {θ : ℝ}
    (hA : HasMatDerivAt A A' θ) :
    HasDerivAt (fun t => Matrix.trace (A t)) (Matrix.trace A') θ := by
  have hfun : (fun t => Matrix.trace (A t)) = fun t => ∑ i : α, A t i i := by
    funext t; simp [Matrix.trace, Matrix.diag]
  rw [hfun]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hA i i)

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def matComm {α : Type*} [Fintype α] (A B : Matrix α α ℂ) : Matrix α α ℂ :=
  A * B - B * A

/-- Expectation value `⟨P(t)⟩ = Tr(ρ₀ * U(t)ᴴ * P * U(t))` (Eq. (24)) for a circuit factored as
`U(t) = U_post * U_j(t) * U_pre`. -/
def circuitExp {α : Type*} [Fintype α] (ρ₀ P U_post U_pre : Matrix α α ℂ)
    (Uj : ℝ → Matrix α α ℂ) (t : ℝ) : ℂ :=
  Matrix.trace (ρ₀ * (U_post * Uj t * U_pre)ᴴ * P * (U_post * Uj t * U_pre))

/-- Core circuit-expectation derivative lemma (Eq. (25)). -/
private lemma hasDerivAt_circuitExp {α : Type*} [Fintype α]
    (ρ₀ P U_post U_pre h_j : Matrix α α ℂ) (Uj : ℝ → Matrix α α ℂ) (θ : ℝ)
    (hUj : HasMatDerivAt Uj ((-(Complex.I / 2)) • (h_j * Uj θ)) θ)
    (hUj_dag : HasMatDerivAt (fun t => (Uj t)ᴴ) ((Complex.I / 2) • ((Uj θ)ᴴ * h_j)) θ) :
    HasDerivAt (circuitExp ρ₀ P U_post U_pre Uj)
      (-(Complex.I / 2) * Matrix.trace (ρ₀ * (Uj θ * U_pre)ᴴ *
        matComm (U_postᴴ * P * U_post) h_j * (Uj θ * U_pre))) θ := by
  have h1 : HasMatDerivAt (fun t => U_post * Uj t * U_pre)
      ((-(Complex.I / 2)) • (U_post * h_j * (Uj θ * U_pre))) θ := by
    have ha := hasMatDerivAt_mul (hasMatDerivAt_const U_post θ) hUj
    have hb := hasMatDerivAt_mul ha (hasMatDerivAt_const U_pre θ)
    convert hb using 1
    simp [Matrix.mul_assoc]
  have h2 : HasMatDerivAt (fun t => (U_post * Uj t * U_pre)ᴴ)
      ((Complex.I / 2) • ((Uj θ * U_pre)ᴴ * h_j * U_postᴴ)) θ := by
    have heq : (fun t => (U_post * Uj t * U_pre)ᴴ) = fun t => U_preᴴ * (Uj t)ᴴ * U_postᴴ := by
      funext t; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]
    have ha := hasMatDerivAt_mul (hasMatDerivAt_const U_preᴴ θ) hUj_dag
    have hb := hasMatDerivAt_mul ha (hasMatDerivAt_const U_postᴴ θ)
    convert hb using 1
    simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]
  have hprod : HasMatDerivAt
      (fun t => ρ₀ * (U_post * Uj t * U_pre)ᴴ * P * (U_post * Uj t * U_pre))
      ((-(Complex.I / 2)) • (ρ₀ * (Uj θ * U_pre)ᴴ *
        matComm (U_postᴴ * P * U_post) h_j * (Uj θ * U_pre))) θ := by
    have hA := hasMatDerivAt_mul (hasMatDerivAt_const ρ₀ θ) h2
    have hB := hasMatDerivAt_mul hA (hasMatDerivAt_const P θ)
    have hC := hasMatDerivAt_mul hB h1
    convert hC using 1
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, matComm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold circuitExp
  have := hasDerivAt_trace hprod
  rwa [Matrix.trace_smul, smul_eq_mul] at this

/-- Single-qubit `W = (1/√2) !![1, -i; -i, 1]` gate (Eq. (26)). -/
noncomputable def wGate : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  !![s, -Complex.I * s; -Complex.I * s, s]

/-- Single-qubit Hadamard gate `H = (1/√2) !![1, 1; 1, -1]`. -/
noncomputable def hGate : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  !![s, s; s, -s]

/-- Single-qubit Pauli-Z gate `Z = !![1, 0; 0, -1]`. -/
def zGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- 2×2 block matrix on `Fin 2 × α` built from four `α × α` blocks. -/
def block2 {α : Type*} (M00 M01 M10 M11 : Matrix α α ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  Matrix.of fun p q =>
    match p.1, q.1 with
    | 0, 0 => M00 p.2 q.2
    | 0, 1 => M01 p.2 q.2
    | 1, 0 => M10 p.2 q.2
    | 1, 1 => M11 p.2 q.2

private lemma block2_mul {α : Type*} [Fintype α]
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix α α ℂ) :
    block2 A00 A01 A10 A11 * block2 B00 B01 B10 B11 =
      block2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
             (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext ⟨b1, i⟩ ⟨b2, j⟩
  fin_cases b1 <;> fin_cases b2 <;>
    simp [block2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma block2_conjTranspose {α : Type*} (M00 M01 M10 M11 : Matrix α α ℂ) :
    (block2 M00 M01 M10 M11)ᴴ = block2 M00ᴴ M10ᴴ M01ᴴ M11ᴴ := by
  ext ⟨b1, i⟩ ⟨b2, j⟩
  fin_cases b1 <;> fin_cases b2 <;> simp [block2, Matrix.conjTranspose_apply]

private lemma block2_trace {α : Type*} [Fintype α] (M00 M01 M10 M11 : Matrix α α ℂ) :
    Matrix.trace (block2 M00 M01 M10 M11) = Matrix.trace M00 + Matrix.trace M11 := by
  simp [Matrix.trace, Matrix.diag, block2, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Kronecker product `A ⊗ B` on `Fin 2 × α`. -/
def ancKron {α : Type*} (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix α α ℂ) :
    Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  block2 (A 0 0 • B) (A 0 1 • B) (A 1 0 • B) (A 1 1 • B)

/-- `|1⟩`-controlled operator `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ O` on `Fin 2 × α`. -/
def ctrl1 {α : Type*} [DecidableEq α] (O : Matrix α α ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  block2 1 0 0 O

/-- `|0⟩`-controlled operator `|0⟩⟨0| ⊗ O + |1⟩⟨1| ⊗ I` on `Fin 2 × α`. -/
def ctrl0 {α : Type*} [DecidableEq α] (O : Matrix α α ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  block2 O 0 0 1

/-- Full Fig. 5(a) gradient-measurement operator on `Grad ⊗ System`:
`V = (H ⊗ I) * C₀(P) * (I ⊗ U_post) * C₁(h_j) * (W ⊗ U_{j:1})`. -/
noncomputable def gradCircuitOp {α : Type*} [Fintype α] [DecidableEq α]
    (P h_j U_post U_j1 : Matrix α α ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  ancKron hGate 1 * ctrl0 P * ancKron 1 U_post * ctrl1 h_j * ancKron wGate U_j1

/-- Initial ancilla-plus-system state `|0⟩⟨0| ⊗ ρ₀`. -/
def ancInitState {α : Type*} (ρ₀ : Matrix α α ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  block2 ρ₀ 0 0 0

/-- **Exact Circuit Gradient & Ancilla Measurement Circuit (Eqs. (22)–(27), Fig. 5(a))**:
For any parametrized gate `U_j` satisfying `U_j'(θ) = -(i/2) h_j U_j(θ)` and
`(U_jᴴ)'(θ) = (i/2) U_j(θ)ᴴ h_j` (Eq. (22)), arbitrary pre/post unitaries `U_pre, U_post`,
Hermitian generator `h_j = h_jᴴ` and observable `P = Pᴴ`, and any initial state `ρ₀`:
(i) The expectation `circuitExp ρ₀ P U_post U_pre Uj` has exact derivative Eq. (25):
    `-(i / 2) * Tr(ρ₀ * U_{j:1}ᴴ * [U_postᴴ * P * U_post, h_j] * U_{j:1})`;
(ii) The Fig. 5(a) ancilla circuit `V = gradCircuitOp P h_j U_post U_{j:1}` produces expectation
     `Tr((Z ⊗ I) * V * (|0⟩⟨0| ⊗ ρ₀) * Vᴴ)` identically equal to that exact derivative Eq. (27). -/
theorem eq25_eq27_circuit_gradient_and_ancilla {α : Type*} [Fintype α] [DecidableEq α]
    (ρ₀ P h_j U_post U_pre : Matrix α α ℂ)
    (hP_herm : Pᴴ = P) (hh_herm : h_jᴴ = h_j)
    (Uj : ℝ → Matrix α α ℂ) (θ : ℝ)
    (hUj : HasMatDerivAt Uj ((-(Complex.I / 2)) • (h_j * Uj θ)) θ)
    (hUj_dag : HasMatDerivAt (fun t => (Uj t)ᴴ) ((Complex.I / 2) • ((Uj θ)ᴴ * h_j)) θ) :
    let U_j1 := Uj θ * U_pre
    let gradVal := -(Complex.I / 2) *
      Matrix.trace (ρ₀ * U_j1ᴴ * matComm (U_postᴴ * P * U_post) h_j * U_j1)
    HasDerivAt (circuitExp ρ₀ P U_post U_pre Uj) gradVal θ ∧
    Matrix.trace (ancKron zGate 1 *
      (gradCircuitOp P h_j U_post U_j1 * ancInitState ρ₀ * (gradCircuitOp P h_j U_post U_j1)ᴴ)) =
      gradVal := by
  dsimp only
  set U_j1 := Uj θ * U_pre
  refine ⟨hasDerivAt_circuitExp ρ₀ P U_post U_pre h_j Uj θ hUj hUj_dag, ?_⟩
  set s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    have h2' : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinv : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, h2']; norm_num
    simp only [s]; rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hinv]; norm_num
  set A : Matrix α α ℂ := P * U_post * U_j1
  set B : Matrix α α ℂ := U_post * h_j * U_j1
  have hV_block :
      gradCircuitOp P h_j U_post U_j1 =
        block2 ((1 / 2 : ℂ) • (A - Complex.I • B))
               ((1 / 2 : ℂ) • (-Complex.I • A + B))
               ((1 / 2 : ℂ) • (A + Complex.I • B))
               ((1 / 2 : ℂ) • (-Complex.I • A - B)) := by
    have hh : ancKron hGate (1 : Matrix α α ℂ) = block2 (s • 1) (s • 1) (s • 1) ((-s) • 1) := by
      unfold ancKron hGate; simp [Matrix.of_apply, s]
    have hw : ancKron wGate U_j1 =
        block2 (s • U_j1) ((-Complex.I * s) • U_j1) ((-Complex.I * s) • U_j1) (s • U_j1) := by
      unfold ancKron wGate; simp [Matrix.of_apply, s]
    have h1 : ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) U_post = block2 U_post 0 0 U_post := by
      unfold ancKron; simp
    unfold gradCircuitOp ctrl0 ctrl1
    rw [hh, hw, h1]
    simp only [block2_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have hsi : (-Complex.I * s) * s = -(Complex.I * (1 / 2 : ℂ)) := by
      calc (-Complex.I * s) * s = -(Complex.I * (s * s)) := by ring
        _ = -(Complex.I * (1 / 2 : ℂ)) := by rw [hs_sq]
    have hnsi : (-Complex.I * s) * (-s) = Complex.I * (1 / 2 : ℂ) := by
      calc (-Complex.I * s) * (-s) = Complex.I * (s * s) := by ring
        _ = Complex.I * (1 / 2 : ℂ) := by rw [hs_sq]
    have hns : s * (-s) = -(1 / 2 : ℂ) := by
      calc s * (-s) = -(s * s) := by ring
        _ = -(1 / 2 : ℂ) := by rw [hs_sq]
    congr 1
    · ext i j
      simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_assoc]
      rw [hs_sq, hsi]; ring
    · ext i j
      simp only [A, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      rw [hs_sq, hsi]; ring
    · ext i j
      simp only [A, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      rw [hs_sq, hnsi]; ring
    · ext i j
      simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_assoc]
      rw [hsi, hns]; ring
  set V00 : Matrix α α ℂ := (1 / 2 : ℂ) • (A - Complex.I • B)
  set V10 : Matrix α α ℂ := (1 / 2 : ℂ) • (A + Complex.I • B)
  have htr : Matrix.trace (ancKron zGate 1 *
      (gradCircuitOp P h_j U_post U_j1 * ancInitState ρ₀ * (gradCircuitOp P h_j U_post U_j1)ᴴ)) =
      Matrix.trace (V00 * ρ₀ * V00ᴴ - V10 * ρ₀ * V10ᴴ) := by
    rw [hV_block]
    have hz : ancKron zGate (1 : Matrix α α ℂ) = block2 1 0 0 (-1) := by
      unfold ancKron zGate
      simp [Matrix.of_apply]
    rw [hz]
    unfold ancInitState
    simp only [block2_conjTranspose, block2_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.one_mul, Matrix.neg_mul, block2_trace, Matrix.trace_neg, Matrix.trace_sub]
    rfl
  rw [htr]
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  have hstar_I : star Complex.I = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  have halg : V00 * ρ₀ * V00ᴴ - V10 * ρ₀ * V10ᴴ =
      (-(Complex.I / 2)) • (B * ρ₀ * Aᴴ - A * ρ₀ * Bᴴ) := by
    simp only [V00, V10, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_add, hstar_half, hstar_I, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, neg_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [halg, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub,
    Matrix.trace_mul_comm (B * ρ₀) Aᴴ, Matrix.trace_mul_comm (A * ρ₀) Bᴴ]
  have hBA : Aᴴ * (B * ρ₀) = (U_j1ᴴ * (U_postᴴ * P * U_post * h_j) * U_j1) * ρ₀ := by
    simp only [A, B, Matrix.conjTranspose_mul, hP_herm, Matrix.mul_assoc]
  have hAB : Bᴴ * (A * ρ₀) = (U_j1ᴴ * (h_j * (U_postᴴ * P * U_post)) * U_j1) * ρ₀ := by
    simp only [A, B, Matrix.conjTranspose_mul, hh_herm, Matrix.mul_assoc]
  rw [hBA, hAB, ← Matrix.trace_sub, ← Matrix.sub_mul, Matrix.trace_mul_comm _ ρ₀]
  congr 1
  simp only [matComm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ## Section 3: QuGAN Discriminator & Generator Gradients (Eqs. (30)–(31)) -/

/-- **Discriminator & Generator Gradient Formulas (Eqs. (30)–(31))**:
Differentiating the fair-coin QuGAN cost function Eq. (12):
(i) **Discriminator gradient (Eq. (30))**: with respect to gate `U_{D,j}` inside `U_D`,
    `∂_{θ_{D,j}} V = -(i / (8 Λ)) ∑_λ Tr((ρ^R_λ - ρ^G_λ) * U_{D,j1}ᴴ * [U_{D,post}ᴴ Z U_{D,post}, h^D_j] * U_{D,j1})`;
(ii) **Generator gradient (Eq. (31))**: with respect to gate `U_{G,j}` inside `U_G` (fixing `U_D`),
     `∂_{θ_{G,j}} V = (i / (8 Λ)) ∑_λ Tr(ρ^0_λ * U_{G,j1}ᴴ * [U_{G,post}ᴴ (U_Dᴴ Z U_D) U_{G,post}, h^G_j] * U_{G,j1})`. -/
theorem eq30_eq31_qugan_discriminator_and_generator_gradients {α : Type*} [Fintype α] [DecidableEq α]
    (Λ : ℕ) (Z : Matrix α α ℂ)
    (ρR ρG : Fin Λ → Matrix α α ℂ)
    (hD_j U_D_post U_D_pre : Matrix α α ℂ) (UDj : ℝ → Matrix α α ℂ) (θD : ℝ)
    (hUDj : HasMatDerivAt UDj ((-(Complex.I / 2)) • (hD_j * UDj θD)) θD)
    (hUDj_dag : HasMatDerivAt (fun t => (UDj t)ᴴ) ((Complex.I / 2) • ((UDj θD)ᴴ * hD_j)) θD)
    (ρ0 : Fin Λ → Matrix α α ℂ) (U_D : Matrix α α ℂ)
    (hG_j U_G_post U_G_pre : Matrix α α ℂ) (UGj : ℝ → Matrix α α ℂ) (θG : ℝ)
    (hUGj : HasMatDerivAt UGj ((-(Complex.I / 2)) • (hG_j * UGj θG)) θG)
    (hUGj_dag : HasMatDerivAt (fun t => (UGj t)ᴴ) ((Complex.I / 2) • ((UGj θG)ᴴ * hG_j)) θG) :
    let U_Dj1 := UDj θD * U_D_pre
    let U_Gj1 := UGj θG * U_G_pre
    HasDerivAt
      (fun t => (1 / 2 : ℂ) + (1 / (4 * (Λ : ℂ))) *
        ∑ lam : Fin Λ,
          (circuitExp (ρR lam) Z U_D_post U_D_pre UDj t -
           circuitExp (ρG lam) Z U_D_post U_D_pre UDj t))
      (-(Complex.I / (8 * (Λ : ℂ))) *
        ∑ lam : Fin Λ, Matrix.trace ((ρR lam - ρG lam) * U_Dj1ᴴ *
          matComm (U_D_postᴴ * Z * U_D_post) hD_j * U_Dj1)) θD ∧
    HasDerivAt
      (fun t => (1 / 2 : ℂ) + (1 / (4 * (Λ : ℂ))) *
        ∑ lam : Fin Λ,
          (Matrix.trace (ρR lam * U_Dᴴ * Z * U_D) -
           circuitExp (ρ0 lam) (U_Dᴴ * Z * U_D) U_G_post U_G_pre UGj t))
      ((Complex.I / (8 * (Λ : ℂ))) *
        ∑ lam : Fin Λ, Matrix.trace (ρ0 lam * U_Gj1ᴴ *
          matComm (U_G_postᴴ * (U_Dᴴ * Z * U_D) * U_G_post) hG_j * U_Gj1)) θG := by
  dsimp only
  constructor
  · have hsum : HasDerivAt
        (fun t => ∑ lam : Fin Λ,
          (circuitExp (ρR lam) Z U_D_post U_D_pre UDj t -
           circuitExp (ρG lam) Z U_D_post U_D_pre UDj t))
        (∑ lam : Fin Λ,
          (-(Complex.I / 2) * Matrix.trace (ρR lam * (UDj θD * U_D_pre)ᴴ *
              matComm (U_D_postᴴ * Z * U_D_post) hD_j * (UDj θD * U_D_pre)) -
           -(Complex.I / 2) * Matrix.trace (ρG lam * (UDj θD * U_D_pre)ᴴ *
              matComm (U_D_postᴴ * Z * U_D_post) hD_j * (UDj θD * U_D_pre)))) θD :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun lam _ =>
        (hasDerivAt_circuitExp (ρR lam) Z U_D_post U_D_pre hD_j UDj θD hUDj hUDj_dag).sub
        (hasDerivAt_circuitExp (ρG lam) Z U_D_post U_D_pre hD_j UDj θD hUDj hUDj_dag))
    have hfull := (hsum.const_mul (1 / (4 * (Λ : ℂ)))).const_add (1 / 2 : ℂ)
    convert hfull using 1
    have hlin : ∑ lam : Fin Λ,
        (-(Complex.I / 2) * Matrix.trace (ρR lam * (UDj θD * U_D_pre)ᴴ *
            matComm (U_D_postᴴ * Z * U_D_post) hD_j * (UDj θD * U_D_pre)) -
         -(Complex.I / 2) * Matrix.trace (ρG lam * (UDj θD * U_D_pre)ᴴ *
            matComm (U_D_postᴴ * Z * U_D_post) hD_j * (UDj θD * U_D_pre))) =
        -(Complex.I / 2) * ∑ lam : Fin Λ, Matrix.trace ((ρR lam - ρG lam) * (UDj θD * U_D_pre)ᴴ *
            matComm (U_D_postᴴ * Z * U_D_post) hD_j * (UDj θD * U_D_pre)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam _
      simp only [Matrix.sub_mul, Matrix.trace_sub]; ring
    rw [hlin]; ring
  · have hsum : HasDerivAt
        (fun t => ∑ lam : Fin Λ,
          (Matrix.trace (ρR lam * U_Dᴴ * Z * U_D) -
           circuitExp (ρ0 lam) (U_Dᴴ * Z * U_D) U_G_post U_G_pre UGj t))
        (∑ lam : Fin Λ,
          (0 - -(Complex.I / 2) * Matrix.trace (ρ0 lam * (UGj θG * U_G_pre)ᴴ *
              matComm (U_G_postᴴ * (U_Dᴴ * Z * U_D) * U_G_post) hG_j * (UGj θG * U_G_pre)))) θG :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun lam _ =>
        (hasDerivAt_const θG (Matrix.trace (ρR lam * U_Dᴴ * Z * U_D))).sub
        (hasDerivAt_circuitExp (ρ0 lam) (U_Dᴴ * Z * U_D) U_G_post U_G_pre hG_j UGj θG hUGj hUGj_dag))
    have hfull := (hsum.const_mul (1 / (4 * (Λ : ℂ)))).const_add (1 / 2 : ℂ)
    convert hfull using 1
    have hlin : ∑ lam : Fin Λ,
        (0 - -(Complex.I / 2) * Matrix.trace (ρ0 lam * (UGj θG * U_G_pre)ᴴ *
            matComm (U_G_postᴴ * (U_Dᴴ * Z * U_D) * U_G_post) hG_j * (UGj θG * U_G_pre))) =
        (Complex.I / 2) * ∑ lam : Fin Λ, Matrix.trace (ρ0 lam * (UGj θG * U_G_pre)ᴴ *
            matComm (U_G_postᴴ * (U_Dᴴ * Z * U_D) * U_G_post) hG_j * (UGj θG * U_G_pre)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam _; ring
    rw [hlin]; ring

/-! ## Section 4: Second Derivative (Hessian) with Explicit Generator Ordering (Eq. (28)) -/

/-- **Ordered Hessian Formula (Eq. (28), Fig. 5(b))**:
For a circuit `U(s, t) = U_3 * U_j(t) * U_2 * U_k(s) * U_1` with gate `k` strictly preceding gate `j`
(`k < j`):
(i) Differentiating the `θ_j`-gradient Eq. (25) with respect to the earlier parameter `s = θ_k` yields
    the time-ordered nested commutator with `h_j` inside and `h_k` outside:
    `-(1 / 4) * Tr(ρ₀ * U_{k:1}ᴴ * [U_{j:k+1}ᴴ * [U_3ᴴ * P * U_3, h_j] * U_{j:k+1}, h_k] * U_{k:1})`;
(ii) Differentiating the `θ_j`-gradient with respect to `θ_j` itself (diagonal Hessian `k = j`)
     yields the double commutator:
    `-(1 / 4) * Tr(ρ₀ * U_{j:1}ᴴ * [[U_3ᴴ * P * U_3, h_j], h_j] * U_{j:1})`. -/
theorem eq28_hessian_ordered_commutators {α : Type*} [Fintype α] [DecidableEq α]
    (ρ₀ P h_k h_j U_1 U_2 U_3 : Matrix α α ℂ)
    (Uk Uj : ℝ → Matrix α α ℂ) (θk θj : ℝ)
    (hUk : HasMatDerivAt Uk ((-(Complex.I / 2)) • (h_k * Uk θk)) θk)
    (hUk_dag : HasMatDerivAt (fun s => (Uk s)ᴴ) ((Complex.I / 2) • ((Uk θk)ᴴ * h_k)) θk)
    (hUj : HasMatDerivAt Uj ((-(Complex.I / 2)) • (h_j * Uj θj)) θj)
    (hUj_dag : HasMatDerivAt (fun t => (Uj t)ᴴ) ((Complex.I / 2) • ((Uj θj)ᴴ * h_j)) θj) :
    let U_k1 := Uk θk * U_1
    let U_jk := Uj θj * U_2
    let gradJ_of_s := fun s => -(Complex.I / 2) *
      circuitExp ρ₀ (matComm (U_3ᴴ * P * U_3) h_j) U_jk U_1 Uk s
    let gradJ_of_t := fun t => -(Complex.I / 2) *
      circuitExp ρ₀ (matComm (U_3ᴴ * P * U_3) h_j) 1 (U_2 * U_k1) Uj t
    HasDerivAt gradJ_of_s
      (-(1 / 4 : ℂ) * Matrix.trace (ρ₀ * U_k1ᴴ *
        matComm (U_jkᴴ * matComm (U_3ᴴ * P * U_3) h_j * U_jk) h_k * U_k1)) θk ∧
    HasDerivAt gradJ_of_t
      (-(1 / 4 : ℂ) * Matrix.trace (ρ₀ * (Uj θj * (U_2 * U_k1))ᴴ *
        matComm (matComm (U_3ᴴ * P * U_3) h_j) h_j * (Uj θj * (U_2 * U_k1)))) θj := by
  dsimp only
  have hcoef : -(Complex.I / 2) * (-(Complex.I / 2)) = -(1 / 4 : ℂ) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (1 / 4 : ℂ) * hI2
  constructor
  · have h := (hasDerivAt_circuitExp ρ₀ (matComm (U_3ᴴ * P * U_3) h_j) (Uj θj * U_2) U_1 h_k Uk θk hUk hUk_dag).const_mul (-(Complex.I / 2))
    convert h using 1
    rw [← hcoef, mul_assoc]
  · have h := (hasDerivAt_circuitExp ρ₀ (matComm (U_3ᴴ * P * U_3) h_j) 1 (U_2 * (Uk θk * U_1)) h_j Uj θj hUj hUj_dag).const_mul (-(Complex.I / 2))
    convert h using 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [← hcoef, mul_assoc]

/-! ## Section 5: Confirmed Errata `e001` (Eq. (16)) and `e002` (Eq. (17)) -/

/-- **Confirmed Erratum `e001` (Section II.A.4, Eq. (16), p. 4)**:
Eq. (16) claims `(1/2) C ≤ Pr(Success D | θ_G) ≤ 1 - (1/2) C` where `C = Tr(ρ^R ρ^G)`.
For 1-qubit pure states `ρ^R = |0⟩⟨0|` and `ρ^G = |ψ⟩⟨ψ|` (`|ψ⟩ = (√3/2)|0⟩ + (1/2)|1⟩`):
`C = 3/4`, so Eq. (16) asserts `3/8 ≤ Pr(Success) ≤ 5/8`. Yet the projective discriminator
`Pproj = |φ⟩⟨φ|` (`|φ⟩ = (√3/2)|0⟩ - (1/2)|1⟩`) achieves `Pr(Success) = 3/4 > 5/8 = 1 - C/2`
(matching the true Helstrom bound `(1 + √(1 - C))/2 = 3/4`), and its complement `1 - Pproj` achieves
`Pr(Success) = 1/4 < 3/8 = C/2`, violating both sides of Eq. (16). -/
theorem erratum_e001_eq16_helstrom_vs_purity_witness :
    let r3 : ℝ := Real.sqrt 3
    let ρR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let ρG : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, r3 / 4; r3 / 4, 1 / 4]
    let Pproj : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, -(r3 / 4); -(r3 / 4), 1 / 4]
    let C : ℝ := Matrix.trace (ρR * ρG)
    let prOpt : ℝ := (1 / 2) * Matrix.trace (Pproj * ρR) + (1 / 2) * (1 - Matrix.trace (Pproj * ρG))
    let prFlip : ℝ := (1 / 2) * Matrix.trace ((1 - Pproj) * ρR) + (1 / 2) * (1 - Matrix.trace ((1 - Pproj) * ρG))
    Matrix.trace ρR = 1 ∧
    Matrix.trace ρG = 1 ∧
    Pproj * Pproj = Pproj ∧
    C = 3 / 4 ∧
    prOpt = 3 / 4 ∧
    1 - (1 / 2) * C < prOpt ∧
    prFlip = 1 / 4 ∧
    prFlip < (1 / 2) * C := by
  dsimp only
  have hr3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have htrR : Matrix.trace (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htrG : Matrix.trace (!![3 / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, 1 / 4] :
      Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hProj : (!![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] =
      !![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (1 / 16 : ℝ) * hr3 | ring
  have hC : Matrix.trace ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![3 / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, 1 / 4]) = 3 / 4 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hPR : Matrix.trace ((!![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] :
      Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0]) = 3 / 4 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hPG : Matrix.trace ((!![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] :
      Matrix (Fin 2) (Fin 2) ℝ) * !![3 / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, 1 / 4]) = 1 / 4 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -(1 / 8 : ℝ) * hr3
  have h1PR : Matrix.trace (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      !![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4]) * !![1, 0; 0, 0]) = 1 / 4 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrR, hPR]; norm_num
  have h1PG : Matrix.trace (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      !![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4]) *
      !![3 / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, 1 / 4]) = 3 / 4 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrG, hPG]; norm_num
  have hOpt : (1 / 2 : ℝ) * Matrix.trace ((!![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] :
      Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0]) +
      (1 / 2) * (1 - Matrix.trace ((!![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4] :
      Matrix (Fin 2) (Fin 2) ℝ) * !![3 / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, 1 / 4])) = 3 / 4 := by
    rw [hPR, hPG]; norm_num
  have hFlip : (1 / 2 : ℝ) * Matrix.trace (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      !![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4]) * !![1, 0; 0, 0]) +
      (1 / 2) * (1 - Matrix.trace (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      !![3 / 4, -(Real.sqrt 3 / 4); -(Real.sqrt 3 / 4), 1 / 4]) *
      !![3 / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, 1 / 4])) = 1 / 4 := by
    rw [h1PR, h1PG]; norm_num
  refine ⟨htrR, htrG, hProj, hC, hOpt, ?_, hFlip, ?_⟩
  · rw [hC, hOpt]; norm_num
  · rw [hC, hFlip]; norm_num

/-- **Confirmed Erratum `e002` (Section II.A.4, Eq. (17), p. 4)**:
Eq. (17) claims `r_min ≤ C(θ_G) ≤ Tr((ρ^R)²)`. For `ρ^R = diag(3/4, 1/4)` and `ρ^G = diag(1, 0)`,
both are valid unit-trace positive semidefinite density matrices, yet
`C = Tr(ρ^R ρ^G) = 3/4 > 5/8 = Tr((ρ^R)²)` (the true tight upper bound over all density matrices
`ρ^G` is the maximal eigenvalue `r_max = 3/4`, not the purity `Tr((ρ^R)²)`). -/
theorem erratum_e002_eq17_purity_upper_bound_witness :
    let ρR : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 0; 0, 1 / 4]
    let ρG : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    Matrix.trace ρR = 1 ∧
    Matrix.trace ρG = 1 ∧
    Matrix.trace (ρR * ρG) = 3 / 4 ∧
    Matrix.trace (ρR * ρR) = 5 / 8 ∧
    Matrix.trace (ρR * ρR) < Matrix.trace (ρR * ρG) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

end QatlibQuantumMachineLearning.Papers.QuGAN18
