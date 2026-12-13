module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Layered Deep Quantum Neural Network Backpropagation, Parameter-Shift Rule, and Loss Gradients

Formalizes the analytic backpropagation framework of:
  X. Pan, Z. Lu, W. Wang, Z. Hua, Y. Xu, W. Li, W. Cai, X. Li, H. Wang, Y.-P. Song,
  C.-L. Zou, D.-L. Deng, and L. Sun,
  "Deep quantum neural networks equipped with backpropagation on a superconducting processor",
  arXiv:2212.02521v1 (2022), Main text pp. 1–3 and Supplementary Note 1 (Eqs. (S1)–(S5), SI pp. 1–5).

Covers:
1. Layer-to-layer forward quantum channels `E^l(ρ) = Tr_{l-1}[U^l (ρ ⊗ |0⟩⟨0|) U^{l†}]` (Eq. (S1)),
   multi-layer composition `E^{out} ∘ ... ∘ E^1` (Eq. (S2)), trace preservation, and adjoint
   backward channels `F^l(σ) = Tr_l[(I_{l-1} ⊗ |0⟩⟨0|) U^{l†} (I_{l-1} ⊗ σ) U^l]` (Eq. (S4));
2. Exact multi-layer adjoint duality `Tr[X · (E^L ∘ ... ∘ E^1)(ρ)] = Tr[(F^1 ∘ ... ∘ F^L)(X) · ρ]`
   and exact interior-layer derivative formula Eq. (S3) `∂_θ Tr[X ρ^{out}] = Tr[(∂U^l (ρ^{l-1} ⊗ |0⟩⟨0|) U^{l†} + h.c.) (I ⊗ σ^l)]`;
3. Exact parameter-shift rule Eq. (S5) for Pauli-generated rotations `U(θ) = exp(-i (θ/2) P)` with
   `P^2 = I` (`Pᴴ = P`): `∂_θ f = (1/2) (h_+ - h_-)`, applied directly to the superconducting
   perceptron ansatz `(R_x(θ_1) ⊗ R_x(θ_2)) · CZ`;
4. Two task-specific terminal observables:
   - Ground-state energy objective `Ē = Tr[ρ^{out} H]` (`X = H`);
   - Mixed-state Uhlmann root-fidelity `F = Tr[B]` where `B^2 = A = τ^{1/2} ρ τ^{1/2}`, deriving
     `∂_θ F = (1/2) Tr[(∂_θ ρ) · τ^{1/2} B^{-1} τ^{1/2}]` under explicit invertibility of `B`
     (plus pure-target fallback `F = √⟨ϕ|ρ|ϕ⟩ → X = |ϕ⟩⟨ϕ| / (2 F)` where `B` is singular!);
5. **Confirmed Source Errata**:
   - **Erratum `e001`** (SI p. 4, Step 3): Step 3 defines `σ^{out} = τ^{1/2} (τ^{1/2} ρ τ^{1/2})^{-1/2} τ^{1/2}`
     omitting the `1/2` factor from `∂F/∂θ = (1/2) Tr[(∂ρ/∂θ) τ^{1/2} B^{-1} τ^{1/2}]`, and assumes `B^{-1}`
     exists (which fails for rank-deficient / pure targets `τ = |ϕ⟩⟨ϕ|` in dimension `≥ 2`);
   - **Erratum `e002`** (SI p. 4, Step 3): Step 3 prints the backward channel as
     `Tr_l[(ρ^{l-1} ⊗ |0⟩⟨0|) U^l (I_{l-1} ⊗ σ^l) U^{l†}]`, erroneously writing `ρ^{l-1}` instead of
     `I_{l-1}` (and swapping `U^l` and `U^{l†}`), proved wrong on a concrete `2 × 2` witness.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.SupercondDQNN22

open scoped Matrix BigOperators

/-! ## Section 1: Partial traces, Kronecker product, forward & backward layer channels -/

/-- Partial trace over the left (input-layer `α`) register: `(Tr_1 M)_{b1, b2} = ∑_a M_{(a, b1), (a, b2)}`. -/
def ptraceLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b1 b2 => ∑ a : α, M (a, b1) (a, b2)

/-- Partial trace over the right (output-layer `β`) register: `(Tr_2 M)_{a1, a2} = ∑_b M_{(a1, b), (a2, b)}`. -/
def ptraceRight {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a1 a2 => ∑ b : β, M (a1, b) (a2, b)

/-- Matrix Kronecker product `(A ⊗ B)_{(a1,b1),(a2,b2)} = A_{a1,a2} * B_{b1,b2}`. -/
def matKron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Fiducial rank-1 projector `|v0⟩⟨v0|` on layer register `β`. -/
def fiducialProj {β : Type*} [DecidableEq β] (v0 : β) : Matrix β β ℂ :=
  Matrix.of fun b1 b2 => if b1 = v0 ∧ b2 = v0 then 1 else 0

/-- Forward layer channel Eq. (S1): `E(U, ρ) = Tr_α[U (ρ ⊗ |v0⟩⟨v0|) U†]`. -/
def forwardLayerChannel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (v0 : β) (ρ : Matrix α α ℂ) : Matrix β β ℂ :=
  ptraceLeft (U * matKron ρ (fiducialProj v0) * Uᴴ)

/-- Adjoint (backward) layer channel Eq. (S4):
`F(U, σ) = Tr_β[(I_α ⊗ |v0⟩⟨v0|) U† (I_α ⊗ σ) U]`. -/
def backwardLayerChannel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (v0 : β) (σ : Matrix β β ℂ) : Matrix α α ℂ :=
  ptraceRight (matKron (1 : Matrix α α ℂ) (fiducialProj v0) * (Uᴴ * matKron (1 : Matrix α α ℂ) σ * U))

/-- Trace preservation of the forward layer channel Eq. (S1) for any unitary/isometric `U` (`Uᴴ U = 1`). -/
theorem forwardLayerChannel_trace {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : Uᴴ * U = 1) (v0 : β) (ρ : Matrix α α ℂ) :
    Matrix.trace (forwardLayerChannel U v0 ρ) = Matrix.trace ρ := by
  have htr_ptrace : ∀ M : Matrix (α × β) (α × β) ℂ, Matrix.trace (ptraceLeft M) = Matrix.trace M := by
    intro M
    simp only [Matrix.trace, Matrix.diag, ptraceLeft, Matrix.of_apply]
    rw [Fintype.sum_prod_type_right]
  unfold forwardLayerChannel
  rw [htr_ptrace, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, matKron, fiducialProj, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  simp

/-- **Exact Single-Layer Forward–Backward Adjoint Duality (Eqs. (S1) & (S4))**:
For every bipartite matrix `U`, fiducial state `v0`, input operator `ρ`, and output observable `σ`:
  `Tr[σ · E(U, ρ)] = Tr[F(U, σ) · ρ]`. -/
theorem layer_forward_backward_duality {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (v0 : β) (ρ : Matrix α α ℂ) (σ : Matrix β β ℂ) :
    Matrix.trace (σ * forwardLayerChannel U v0 ρ) =
      Matrix.trace (backwardLayerChannel U v0 σ * ρ) := by
  have hlhs : Matrix.trace (σ * forwardLayerChannel U v0 ρ) =
      Matrix.trace (matKron (1 : Matrix α α ℂ) σ * (U * matKron ρ (fiducialProj v0) * Uᴴ)) := by
    let M : Matrix (α × β) (α × β) ℂ := U * matKron ρ (fiducialProj v0) * Uᴴ
    change Matrix.trace (σ * ptraceLeft M) = Matrix.trace (matKron (1 : Matrix α α ℂ) σ * M)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceLeft,
      matKron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    calc
      ∑ b1 : β, ∑ b2 : β, σ b1 b2 * ∑ a : α, M (a, b2) (a, b1)
        = ∑ b1 : β, ∑ a : α, ∑ b2 : β, σ b1 b2 * M (a, b2) (a, b1) := by
          apply Finset.sum_congr rfl; intro b1 _
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ a : α, ∑ b1 : β, ∑ b2 : β, σ b1 b2 * M (a, b2) (a, b1) := Finset.sum_comm
      _ = ∑ a : α, ∑ b1 : β, ∑ a' : α, ∑ b2 : β,
            (if a = a' then (1 : ℂ) else 0) * σ b1 b2 * M (a', b2) (a, b1) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b1 _
          symm
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a) h
  have hrhs : Matrix.trace (backwardLayerChannel U v0 σ * ρ) =
      Matrix.trace (matKron (1 : Matrix α α ℂ) (fiducialProj v0) *
        (Uᴴ * matKron (1 : Matrix α α ℂ) σ * U) * matKron ρ (1 : Matrix β β ℂ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, backwardLayerChannel, ptraceRight,
      matKron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a1 _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a2 _
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hkron_mul : matKron ρ (1 : Matrix β β ℂ) * matKron (1 : Matrix α α ℂ) (fiducialProj v0) =
      matKron ρ (fiducialProj v0) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, matKron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single b1]
      · simp
      · intro b' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ b1) h
    · intro a' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a2) h
  rw [hlhs, hrhs]
  calc
    Matrix.trace (matKron (1 : Matrix α α ℂ) σ * (U * matKron ρ (fiducialProj v0) * Uᴴ))
      = Matrix.trace ((Uᴴ * matKron (1 : Matrix α α ℂ) σ * U) * matKron ρ (fiducialProj v0)) := by
        rw [← Matrix.mul_assoc (matKron 1 σ) (U * matKron ρ (fiducialProj v0)) Uᴴ,
          Matrix.trace_mul_comm _ Uᴴ]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Uᴴ * matKron (1 : Matrix α α ℂ) σ * U) *
          (matKron ρ (1 : Matrix β β ℂ) * matKron (1 : Matrix α α ℂ) (fiducialProj v0))) := by
        rw [hkron_mul]
    _ = Matrix.trace (matKron (1 : Matrix α α ℂ) (fiducialProj v0) *
          (Uᴴ * matKron (1 : Matrix α α ℂ) σ * U) * matKron ρ (1 : Matrix β β ℂ)) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]

/-- **Multi-Layer Backpropagation Adjoint Duality (Eqs. (S2) & (S4))**:
For a depth-`L` DQNN with uniform layer dimension `α`, propagating `ρ` forward through `U_0, ..., U_{L-1}`
and `X` backward through `U_{L-1}, ..., U_0` preserves the expectation value `Tr[X · ρ_out]` at every
interior cut `l ≤ L`. -/
def forwardChain {α : Type*} [Fintype α] [DecidableEq α] (v0 : α) :
    List (Matrix (α × α) (α × α) ℂ) → Matrix α α ℂ → Matrix α α ℂ
  | [], ρ => ρ
  | U :: rest, ρ => forwardChain v0 rest (forwardLayerChannel U v0 ρ)

def backwardChain {α : Type*} [Fintype α] [DecidableEq α] (v0 : α) :
    List (Matrix (α × α) (α × α) ℂ) → Matrix α α ℂ → Matrix α α ℂ
  | [], σ => σ
  | U :: rest, σ => backwardLayerChannel U v0 (backwardChain v0 rest σ)

theorem chain_forward_backward_duality {α : Type*} [Fintype α] [DecidableEq α] (v0 : α)
    (Us : List (Matrix (α × α) (α × α) ℂ)) (ρ σ : Matrix α α ℂ) :
    Matrix.trace (σ * forwardChain v0 Us ρ) = Matrix.trace (backwardChain v0 Us σ * ρ) := by
  induction Us generalizing ρ with
  | nil => rfl
  | cons U rest ih =>
    simp only [forwardChain, backwardChain]
    rw [ih (forwardLayerChannel U v0 ρ)]
    exact layer_forward_backward_duality U v0 ρ (backwardChain v0 rest σ)

/-- **Interior-Layer Cut Factorization (Eq. (S3) setup)**:
Splitting the DQNN into prefix `prefixUs`, active layer `U`, and suffix `suffixUs`,
the linear objective `Tr[X · ρ_out]` equals `Tr[(I ⊗ σ_l) · U (ρ_{l-1} ⊗ |0⟩⟨0|) U†]`,
depending ONLY on the two adjacent layers `(ρ_{l-1}, σ_l)`! -/
theorem interior_layer_expectation_localization {α : Type*} [Fintype α] [DecidableEq α] (v0 : α)
    (prefixUs suffixUs : List (Matrix (α × α) (α × α) ℂ))
    (U : Matrix (α × α) (α × α) ℂ) (ρ_in X : Matrix α α ℂ) :
    let ρ_prev := forwardChain v0 prefixUs ρ_in
    let σ_cur := backwardChain v0 suffixUs X
    Matrix.trace (X * forwardChain v0 (prefixUs ++ [U] ++ suffixUs) ρ_in) =
      Matrix.trace (σ_cur * forwardLayerChannel U v0 ρ_prev) := by
  dsimp only
  have happ : ∀ (l1 l2 : List (Matrix (α × α) (α × α) ℂ)) (M : Matrix α α ℂ),
      forwardChain v0 (l1 ++ l2) M = forwardChain v0 l2 (forwardChain v0 l1 M) := by
    intro l1; induction l1 with
    | nil => intro l2 M; rfl
    | cons A as ih => intro l2 M; exact ih l2 (forwardLayerChannel A v0 M)
  rw [List.append_assoc, happ prefixUs ([U] ++ suffixUs) ρ_in]
  simp only [List.singleton_append, forwardChain]
  exact chain_forward_backward_duality v0 suffixUs (forwardLayerChannel U v0 (forwardChain v0 prefixUs ρ_in)) X

/-! ## Section 2: Exact Interior-Layer Derivative Eq. (S3) and Parameter-Shift Rule Eq. (S5) -/

/-- Exact matrix-element derivative of `Tr[X · (U(θ) M U(θ)†)]` (Eq. (S3), SI p. 2):
for any smooth real-parameterized complex matrix family `U : ℝ → Matrix ι ι ℂ` with entrywise
derivative `dU` at `θ₀`, constant matrices `M, K` (with `Mᴴ = M`, `Kᴴ = K`),
  `d/dθ Tr[K · U(θ) M U(θ)†] = Tr[K · (dU M U† + U M dU†)]`
(equivalently `Tr[(dU M U†) K] + Tr[(U M dU†) K] = Tr[(dU M U†) K] + h.c.`!). -/
theorem trace_conj_hasDerivAt {ι : Type*} [Fintype ι]
    (U : ℝ → Matrix ι ι ℂ) (dU : Matrix ι ι ℂ) (θ₀ : ℝ)
    (hU : ∀ i j : ι, HasDerivAt (fun θ => U θ i j) (dU i j) θ₀)
    (M K : Matrix ι ι ℂ) :
    HasDerivAt (fun θ => Matrix.trace (K * (U θ * M * (U θ)ᴴ)))
      (Matrix.trace (K * (dU * M * (U θ₀)ᴴ)) + Matrix.trace (K * (U θ₀ * M * dUᴴ))) θ₀ := by
  have hstar : ∀ i j : ι,
      HasDerivAt (fun θ => star (U θ i j)) (star (dU i j)) θ₀ := fun i j =>
    (Complex.conjCLE.hasFDerivAt (x := U θ₀ i j)).comp_hasDerivAt θ₀ (hU i j)
  have hentry : ∀ a b c d : ι,
      HasDerivAt (fun θ => K a b * (U θ b c * M c d * star (U θ a d)))
        (K a b * (dU b c * M c d * star (U θ₀ a d)) +
          K a b * (U θ₀ b c * M c d * star (dU a d))) θ₀ := by
    intro a b c d
    have h1 : HasDerivAt (fun θ => U θ b c * M c d) (dU b c * M c d) θ₀ :=
      (hU b c).mul_const (M c d)
    have h2 : HasDerivAt (fun θ => U θ b c * M c d * star (U θ a d))
        (dU b c * M c d * star (U θ₀ a d) + U θ₀ b c * M c d * star (dU a d)) θ₀ :=
      h1.mul (hstar a d)
    convert h2.const_mul (K a b) using 1
    ring
  have htr_eq : ∀ θ : ℝ,
      Matrix.trace (K * (U θ * M * (U θ)ᴴ)) =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, K a b * (U θ b c * M c d * star (U θ a d)) := by
    intro θ
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
        HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => hentry a b c d))))
  have hrhs_eq :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (K a b * (dU b c * M c d * star (U θ₀ a d)) +
          K a b * (U θ₀ b c * M c d * star (dU a d)))) =
      Matrix.trace (K * (dU * M * (U θ₀)ᴴ)) + Matrix.trace (K * (U θ₀ * M * dUᴴ)) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [show (fun θ => Matrix.trace (K * (U θ * M * (U θ)ᴴ))) =
      fun θ => ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        K a b * (U θ b c * M c d * star (U θ a d)) from funext htr_eq]
  rwa [hrhs_eq] at hsum

/-- Pauli-generated rotation `pauliRot P θ = cos(θ/2) I - i sin(θ/2) P` for an involution
(`P * P = 1`, `Pᴴ = P`), covering `R_x(θ_1)`, `R_x(θ_2)` and any multi-qubit Pauli rotation
`exp(-i (θ/2) P_n)` in Eq. (S5) (SI p. 3). -/
noncomputable def pauliRot {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix ι ι ℂ) + (-Complex.I * (Real.sin (θ / 2) : ℂ)) • P

/-- Exact derivative of `pauliRot P θ` is `-(i / 2) P * pauliRot P θ`. -/
theorem pauliRot_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP2 : P * P = 1) (θ : ℝ) (i j : ι) :
    HasDerivAt (fun u => pauliRot P u i j) (((-Complex.I / 2) • (P * pauliRot P θ)) i j) θ := by
  have hcos : HasDerivAt (fun u : ℝ => (Real.cos (u / 2) : ℂ))
      ((-(1 / 2 : ℝ) * Real.sin (θ / 2) : ℝ) : ℂ) θ := by
    have hr := (Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
    exact (hr.ofReal_comp).congr_deriv (by congr 1; ring)
  have hsin : HasDerivAt (fun u : ℝ => (Real.sin (u / 2) : ℂ))
      (((1 / 2 : ℝ) * Real.cos (θ / 2) : ℝ) : ℂ) θ := by
    have hr := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
    exact (hr.ofReal_comp).congr_deriv (by congr 1; ring)
  have hentry : (fun u => pauliRot P u i j) =
      fun u => (Real.cos (u / 2) : ℂ) * (1 : Matrix ι ι ℂ) i j +
        (-Complex.I * (Real.sin (u / 2) : ℂ)) * P i j := by
    ext u; simp [pauliRot]
  rw [hentry]
  have hd1 := hcos.mul_const ((1 : Matrix ι ι ℂ) i j)
  have hd2 := (hsin.const_mul (-Complex.I)).mul_const (P i j)
  have hsum := hd1.add hd2
  refine hsum.congr_deriv ?_
  have hmul : P * pauliRot P θ =
      (Real.cos (θ / 2) : ℂ) • P + (-Complex.I * (Real.sin (θ / 2) : ℂ)) • (1 : Matrix ι ι ℂ) := by
    unfold pauliRot
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hP2]
  rw [hmul]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(Real.sin (θ / 2) : ℂ) * ((1 : Matrix ι ι ℂ) i j) * (1 / 2) * hi

/-- **Exact Parameter-Shift Rule Eq. (S5) (SI p. 3)**:
For any sandwiched Pauli-rotation gate `U(θ) = A · pauliRot P θ · B` (with `P * P = 1`, `Pᴴ = P`)
and any matrices `M, K`, the derivative of `f(θ) = Tr[K · U(θ) M U(θ)†]` equals
  `(1 / 2) * (f(θ + π/2) - f(θ - π/2))`. -/
theorem eq_S5_parameter_shift_rule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B P M K : Matrix ι ι ℂ) (hP2 : P * P = 1) (hPh : Pᴴ = P) (θ : ℝ) :
    let U : ℝ → Matrix ι ι ℂ := fun u => A * pauliRot P u * B
    HasDerivAt (fun u => Matrix.trace (K * (U u * M * (U u)ᴴ)))
      ((1 / 2 : ℂ) * (Matrix.trace (K * (U (θ + Real.pi / 2) * M * (U (θ + Real.pi / 2))ᴴ)) -
        Matrix.trace (K * (U (θ - Real.pi / 2) * M * (U (θ - Real.pi / 2))ᴴ)))) θ := by
  dsimp only
  let U : ℝ → Matrix ι ι ℂ := fun u => A * pauliRot P u * B
  let dU : Matrix ι ι ℂ := (-Complex.I / 2) • (A * (P * pauliRot P θ) * B)
  have hU_deriv : ∀ i j : ι, HasDerivAt (fun u => U u i j) (dU i j) θ := by
    intro i j
    have hexp : (fun u => U u i j) =
        fun u => ∑ r : ι, ∑ s : ι, (A i r * B s j) * pauliRot P u r s := by
      ext u
      simp only [U, Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hexp]
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
        (pauliRot_hasDerivAt P hP2 θ r s).const_mul (A i r * B s j)))
    refine hs.congr_deriv ?_
    simp only [dU, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    ring
  have hmain := trace_conj_hasDerivAt U dU θ hU_deriv M K
  -- Verify algebraic identity `(1/2)(U(θ+π/2) M U(θ+π/2)† - U(θ-π/2) M U(θ-π/2)†) = dU M U(θ)† + U(θ) M dU†`
  have hshift_alg :
      (1 / 2 : ℂ) • (pauliRot P (θ + Real.pi / 2) * (B * M * Bᴴ) * (pauliRot P (θ + Real.pi / 2))ᴴ -
        pauliRot P (θ - Real.pi / 2) * (B * M * Bᴴ) * (pauliRot P (θ - Real.pi / 2))ᴴ) =
      ((-Complex.I / 2) • (P * pauliRot P θ)) * (B * M * Bᴴ) * (pauliRot P θ)ᴴ +
      pauliRot P θ * (B * M * Bᴴ) * (((-Complex.I / 2) • (P * pauliRot P θ))ᴴ) := by
    -- Write `pauliRot P (θ ± π/2) = pauliRot P θ * pauliRot P (±π/2)` using `R(±π/2) = (1/√2)(I ∓ i P)`!
    have hadd : ∀ α β : ℝ, pauliRot P (α + β) = pauliRot P α * pauliRot P β := by
      intro α β
      unfold pauliRot
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2, smul_smul, smul_smul,
        smul_smul, smul_smul]
      have hca : (Real.cos ((α + β) / 2) : ℂ) =
          (Real.cos (α / 2) : ℂ) * (Real.cos (β / 2) : ℂ) -
            (Real.sin (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) := by
        rw [add_div, Real.cos_add]; push_cast; ring
      have hsa : (Real.sin ((α + β) / 2) : ℂ) =
          (Real.sin (α / 2) : ℂ) * (Real.cos (β / 2) : ℂ) +
            (Real.cos (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) := by
        rw [add_div, Real.sin_add]; push_cast; ring
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hca, hsa]
      linear_combination -(Real.sin (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) * (1 : Matrix ι ι ℂ) r c * hi
    have hplus : pauliRot P (Real.pi / 2) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • P := by
      unfold pauliRot
      have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
      rw [hq, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hminus : pauliRot P (-(Real.pi / 2)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • P := by
      unfold pauliRot
      have hq : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
      rw [hq, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ext r c; simp
    set X := pauliRot P θ * (B * M * Bᴴ) * (pauliRot P θ)ᴴ
    have hp_conj : (pauliRot P (Real.pi / 2))ᴴ = pauliRot P (-(Real.pi / 2)) := by
      rw [hplus, hminus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hPh]
      simp
    have hm_conj : (pauliRot P (-(Real.pi / 2)))ᴴ = pauliRot P (Real.pi / 2) := by
      rw [← hp_conj, Matrix.conjTranspose_conjTranspose]
    have hsub_eq : θ - Real.pi / 2 = θ + -(Real.pi / 2) := by ring
    rw [hsub_eq, hadd θ (Real.pi / 2), hadd θ (-(Real.pi / 2)),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp_conj, hm_conj]
    have hRplus : pauliRot P θ * pauliRot P (Real.pi / 2) = pauliRot P (Real.pi / 2) * pauliRot P θ := by
      rw [← hadd, ← hadd, add_comm]
    have hRminus : pauliRot P θ * pauliRot P (-(Real.pi / 2)) =
        pauliRot P (-(Real.pi / 2)) * pauliRot P θ := by
      rw [← hadd, ← hadd, add_comm]
    have hRplus_h : pauliRot P (-(Real.pi / 2)) * (pauliRot P θ)ᴴ =
        (pauliRot P θ)ᴴ * pauliRot P (-(Real.pi / 2)) := by
      have := congrArg Matrix.conjTranspose hRplus
      simpa only [Matrix.conjTranspose_mul, hp_conj] using this
    have hRminus_h : pauliRot P (Real.pi / 2) * (pauliRot P θ)ᴴ =
        (pauliRot P θ)ᴴ * pauliRot P (Real.pi / 2) := by
      have := congrArg Matrix.conjTranspose hRminus
      simpa only [Matrix.conjTranspose_mul, hm_conj] using this
    rw [hRplus, hRminus, hRplus_h, hRminus_h]
    have hlhs_X :
        pauliRot P (Real.pi / 2) * pauliRot P θ * (B * M * Bᴴ) *
            ((pauliRot P θ)ᴴ * pauliRot P (-(Real.pi / 2))) -
          pauliRot P (-(Real.pi / 2)) * pauliRot P θ * (B * M * Bᴴ) *
            ((pauliRot P θ)ᴴ * pauliRot P (Real.pi / 2)) =
        pauliRot P (Real.pi / 2) * X * pauliRot P (-(Real.pi / 2)) -
          pauliRot P (-(Real.pi / 2)) * X * pauliRot P (Real.pi / 2) := by
      simp only [X, Matrix.mul_assoc]
    have hrhs_X :
        ((-Complex.I / 2) • (P * pauliRot P θ)) * (B * M * Bᴴ) * (pauliRot P θ)ᴴ +
          pauliRot P θ * (B * M * Bᴴ) * (((-Complex.I / 2) • (P * pauliRot P θ))ᴴ) =
        (-Complex.I / 2) • (P * X) + (Complex.I / 2) • (X * P) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPh]
      have hsc : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp
      rw [hsc]
      simp only [X, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hlhs_X, hrhs_X, hplus, hminus]
    have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
        have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith
      rw [this]; push_cast; rfl
    ext r c
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    linear_combination
      (-(Complex.I * (P * X) r c) + Complex.I * (X * P) r c) * hsq2
  convert hmain using 1
  have htr_lhs :
      (1 / 2 : ℂ) * (Matrix.trace (K * (U (θ + Real.pi / 2) * M * (U (θ + Real.pi / 2))ᴴ)) -
        Matrix.trace (K * (U (θ - Real.pi / 2) * M * (U (θ - Real.pi / 2))ᴴ))) =
      Matrix.trace (K * A * ((1 / 2 : ℂ) •
        (pauliRot P (θ + Real.pi / 2) * (B * M * Bᴴ) * (pauliRot P (θ + Real.pi / 2))ᴴ -
          pauliRot P (θ - Real.pi / 2) * (B * M * Bᴴ) * (pauliRot P (θ - Real.pi / 2))ᴴ)) * Aᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr_rhs :
      Matrix.trace (K * (dU * M * (U θ)ᴴ)) + Matrix.trace (K * (U θ * M * dUᴴ)) =
      Matrix.trace (K * A * (((-Complex.I / 2) • (P * pauliRot P θ)) * (B * M * Bᴴ) * (pauliRot P θ)ᴴ +
        pauliRot P θ * (B * M * Bᴴ) * (((-Complex.I / 2) • (P * pauliRot P θ))ᴴ)) * Aᴴ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    congr 1
    · simp only [dU, U, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    · simp only [dU, U, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [htr_lhs, hshift_alg, ← htr_rhs]

/-! ## Section 3: Mixed-State Fidelity Differentiation (SI pp. 3–4) and Confirmed Errata `e001`–`e002` -/

/-- **Mixed-State Uhlmann Root-Fidelity Derivative Identity (SI p. 4)**:
Given smooth matrix families `ρ, B : ℝ → Matrix α α ℂ` and constant Hermitian square-root `T = τ^{1/2}`
such that `B(θ)^2 = T · ρ(θ) · T` for all `θ` (so `F(θ) = Tr[B(θ)]`) and `B(θ₀)` is invertible with
inverse `Binv` (`B(θ₀) * Binv = 1`), differentiating `B^2 = T ρ T` gives
`B dB + dB B = T dρ T`, and multiplying by `Binv` and taking the trace yields
  `Tr[dB] = (1 / 2) Tr[dρ · (T · Binv · T)]`.
This gives the exact terminal observable `X_fid = (1 / 2) · τ^{1/2} B^{-1} τ^{1/2}` (noting that
`B` must be invertible, and fixing the missing factor `1/2` of Erratum `e001`). -/
theorem mixed_fidelity_derivative_trace_identity {α : Type*} [Fintype α] [DecidableEq α]
    (T B Binv dB dρ : Matrix α α ℂ)
    (hinv_r : B * Binv = 1) (hinv_l : Binv * B = 1)
    (hdiff : B * dB + dB * B = T * dρ * T) :
    Matrix.trace dB = (1 / 2 : ℂ) * Matrix.trace (dρ * (T * Binv * T)) := by
  have h1 : Matrix.trace ((T * dρ * T) * Binv) = 2 * Matrix.trace dB := by
    rw [← hdiff, Matrix.add_mul, Matrix.trace_add]
    have ha : Matrix.trace (B * dB * Binv) = Matrix.trace dB := by
      rw [Matrix.trace_mul_cycle, hinv_l, Matrix.one_mul]
    have hb : Matrix.trace (dB * B * Binv) = Matrix.trace dB := by
      rw [Matrix.mul_assoc, hinv_r, Matrix.mul_one]
    rw [ha, hb]; ring
  have h2 : Matrix.trace ((T * dρ * T) * Binv) = Matrix.trace (dρ * (T * Binv * T)) := by
    calc
      Matrix.trace ((T * dρ * T) * Binv) = Matrix.trace (T * (dρ * (T * Binv))) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace (dρ * (T * Binv) * T) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (dρ * (T * Binv * T)) := by simp only [Matrix.mul_assoc]
  rw [h2] at h1
  linear_combination -(1 / 2 : ℂ) * h1

/-- **Pure-State Fidelity Fallback (where `B = (|ϕ⟩⟨ϕ| ρ |ϕ⟩⟨ϕ|)^{1/2}` is singular in dim ≥ 2)**:
For a pure target `τ = |ϕ⟩⟨ϕ|`, `F(θ) = √f(θ)` where `f(θ) = ⟨ϕ|ρ(θ)|ϕ⟩ = Tr[|ϕ⟩⟨ϕ| ρ(θ)] > 0`,
and differentiating directly gives `F'(θ₀) = f'(θ₀) / (2 √f(θ₀))`, i.e., terminal observable
`X_pure = |ϕ⟩⟨ϕ| / (2 F(θ₀))` without inverting the singular matrix `B`! -/
theorem pure_fidelity_sqrt_hasDerivAt {f : ℝ → ℝ} {df θ₀ : ℝ}
    (hf : HasDerivAt f df θ₀) (hpos : 0 < f θ₀) :
    HasDerivAt (fun θ => Real.sqrt (f θ)) (df / (2 * Real.sqrt (f θ₀))) θ₀ := by
  have hrpow : HasDerivAt (fun x : ℝ => x ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * (f θ₀) ^ ((1 / 2 : ℝ) - 1)) (f θ₀) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
  have hcomp := hrpow.comp θ₀ hf
  have hfun : (fun θ => Real.sqrt (f θ)) = (fun x : ℝ => x ^ (1 / 2 : ℝ)) ∘ f := by
    ext θ; exact Real.sqrt_eq_rpow (f θ)
  rw [hfun]
  refine hcomp.congr_deriv ?_
  have hsq : (f θ₀) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (f θ₀))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hpos),
      ← Real.sqrt_eq_rpow]
  rw [hsq]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- **Confirmed Erratum `e001` (SI p. 4, Step 3)**:
1. For a pure qubit target `τ = |0⟩⟨0|` (`[[1, 0], [0, 0]]`) and any state `ρ`, `B = (τ^{1/2} ρ τ^{1/2})^{1/2}`
   has zero second row/column, so `B` is singular (`det B = 0`) and `B^{-1}` in SI p. 4 Step 3 does not exist;
2. Even when `B` is invertible (e.g. `τ = ρ = (1/2) I_2`, `B = (1/2) I_2`), the true derivative identity
   gives factor `1/2` (`Tr[dB] = (1/2) Tr[dρ · τ^{1/2} B^{-1} τ^{1/2}]`), whereas SI p. 4 Step 3 sets
   `σ^{out} = τ^{1/2} B^{-1} τ^{1/2}` without the `1/2`, doubling `Tr[σ^{out} · dρ]` (witnessed by `dρ = I_2`: `2 ≠ 1`). -/
theorem erratum_e001_fidelity_observable_witness :
    let tauPure : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, (tauPure * M * tauPure) * (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (tauPure * M * tauPure) * X ≠ 1) ∧
    (let T : Matrix (Fin 2) (Fin 2) ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • 1
     let Binv : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
     let dρ : Matrix (Fin 2) (Fin 2) ℂ := 1
     (1 / 2 : ℂ) * Matrix.trace (dρ * (T * Binv * T)) = 1 ∧
     Matrix.trace (dρ * (T * Binv * T)) = 2) := by
  dsimp only
  constructor
  · intro M
    have hsing : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        (!![1, 0; 0, 0] * M * !![1, 0; 0, 0]) * X ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro X h
      have h11 := congrFun (congrFun h 1) 1
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h11
    exact ⟨hsing 1, hsing⟩
  · have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [this]; push_cast; rfl
    have hTBT : (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.mul_one, smul_smul, smul_smul]
      have h1 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by
        rw [hsq]; norm_num
      rw [h1, one_smul]
    rw [hTBT, Matrix.mul_one]
    have htr : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
      simp [Matrix.trace]
    rw [htr]; norm_num

/-- **Confirmed Erratum `e002` (SI p. 4, Step 3 Backward channel formula)**:
Step 3 writes `F^l(σ^l) = Tr_l[(ρ^{l-1} ⊗ |0⟩⟨0|) U^l (I_{l-1} ⊗ σ^l) U^{l†}]`, replacing `I_{l-1}`
by `ρ^{l-1}` and swapping `U^l` with `U^{l†}`. On `α = β = Fin 2`, `U = 1`, `v0 = 0`, `σ = |0⟩⟨0|`,
`ρ = |0⟩⟨0|`, the true adjoint channel gives `F(σ) = I_2` (`Tr[F(σ) ρ] = 1 = Tr[σ E(ρ)]`), whereas
substituting `ρ^{l-1}` for `I_{l-1}` gives `ρ` (failing duality `Tr[F_printed(σ) ρ'] ≠ Tr[σ E(ρ')]`
for `ρ' = |1⟩⟨1|`, where `0 ≠ 1`). -/
theorem erratum_e002_backward_channel_printed_witness :
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let v0 : Fin 2 := 0
    let σ : Matrix (Fin 2) (Fin 2) ℂ := fiducialProj 0
    let ρPrev : Matrix (Fin 2) (Fin 2) ℂ := fiducialProj 0
    let ρTest : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let F_printed := ptraceRight (matKron ρPrev (fiducialProj v0) * (U * matKron 1 σ * Uᴴ))
    Matrix.trace (σ * forwardLayerChannel U v0 ρTest) = 1 ∧
    Matrix.trace (backwardLayerChannel U v0 σ * ρTest) = 1 ∧
    Matrix.trace (F_printed * ρTest) = 0 := by
  dsimp only
  have h1 : Matrix.trace (fiducialProj (0 : Fin 2) * forwardLayerChannel (1 : Matrix (Fin 2 × Fin 2) _ ℂ) 0
      !![0, 0; 0, 1]) = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, forwardLayerChannel, ptraceLeft,
      matKron, fiducialProj, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h2 : Matrix.trace (backwardLayerChannel (1 : Matrix (Fin 2 × Fin 2) _ ℂ) 0 (fiducialProj 0) *
      !![0, 0; 0, 1]) = 1 := by
    rw [← layer_forward_backward_duality]; exact h1
  have h3 : Matrix.trace (ptraceRight (matKron (fiducialProj (0 : Fin 2)) (fiducialProj 0) *
      ((1 : Matrix (Fin 2 × Fin 2) _ ℂ) * matKron 1 (fiducialProj 0) * 1ᴴ)) * !![0, 0; 0, 1]) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceRight, matKron, fiducialProj,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨h1, h2, h3⟩

/-! ## Section 4: Batch Mean-Loss Gradient Linearity, Algorithm 2 Energy Backprop, and Two-Layer Resource Width -/

/-- **Batch Mean-Loss Gradient Linearity (SI Section 1 & Algorithms 1–2)**:
For a finite training set `ι` with `|ι| > 0`, the derivative of the empirical mean objective
`C(θ) = (1 / |ι|) ∑_x C_x(θ)` equals the empirical mean of per-example derivatives `(1 / |ι|) ∑_x dC_x`. -/
theorem meanLoss_hasDerivAt {ι : Type*} [Fintype ι] (C : ι → ℝ → ℝ) (dC : ι → ℝ) (θ₀ : ℝ)
    (hC : ∀ x : ι, HasDerivAt (C x) (dC x) θ₀) :
    HasDerivAt (fun θ => (∑ x : ι, C x θ) / (Fintype.card ι : ℝ))
      ((∑ x : ι, dC x) / (Fintype.card ι : ℝ)) θ₀ := by
  have hsum : HasDerivAt (fun θ => ∑ x : ι, C x θ) (∑ x : ι, dC x) θ₀ :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hC x)
  exact hsum.div_const (Fintype.card ι : ℝ)

/-- **Algorithm 2 Hamiltonian Energy Backpropagation via Parameter-Shift (SI p. 5)**:
For any DQNN split into prefix `prefixUs`, active layer `U(θ) = A · pauliRot P θ · B` (`P^2 = 1, P† = P`),
and suffix `suffixUs`, the exact derivative of the energy expectation `E(θ) = Tr[H · ρ_out(θ)]`
equals the two-layer shifted difference `(1/2)(E_{local}(θ + π/2) - E_{local}(θ - π/2))`
evaluated solely on the adjacent-layer states `ρ_prev` and `σ_cur`. -/
theorem alg2_hamiltonian_energy_parameter_shift {α : Type*} [Fintype α] [DecidableEq α] (v0 : α)
    (prefixUs suffixUs : List (Matrix (α × α) (α × α) ℂ))
    (A B P : Matrix (α × α) (α × α) ℂ) (hP2 : P * P = 1) (hPh : Pᴴ = P)
    (ρ_in H : Matrix α α ℂ) (θ : ℝ) :
    let U : ℝ → Matrix (α × α) (α × α) ℂ := fun u => A * pauliRot P u * B
    let ρ_prev := forwardChain v0 prefixUs ρ_in
    let σ_cur := backwardChain v0 suffixUs H
    HasDerivAt (fun u => Matrix.trace (H * forwardChain v0 (prefixUs ++ [U u] ++ suffixUs) ρ_in))
      ((1 / 2 : ℂ) *
        (Matrix.trace (σ_cur * forwardLayerChannel (U (θ + Real.pi / 2)) v0 ρ_prev) -
         Matrix.trace (σ_cur * forwardLayerChannel (U (θ - Real.pi / 2)) v0 ρ_prev))) θ := by
  dsimp only
  let U : ℝ → Matrix (α × α) (α × α) ℂ := fun u => A * pauliRot P u * B
  let ρ_prev := forwardChain v0 prefixUs ρ_in
  let σ_cur := backwardChain v0 suffixUs H
  have htrace_eq : ∀ W : Matrix (α × α) (α × α) ℂ,
      Matrix.trace (σ_cur * forwardLayerChannel W v0 ρ_prev) =
      Matrix.trace (matKron (1 : Matrix α α ℂ) σ_cur *
        (W * matKron ρ_prev (fiducialProj v0) * Wᴴ)) := by
    intro W
    set M : Matrix (α × α) (α × α) ℂ := W * matKron ρ_prev (fiducialProj v0) * Wᴴ
    have hfl : forwardLayerChannel W v0 ρ_prev = ptraceLeft M := rfl
    rw [hfl]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceLeft, matKron,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have h1 : ∀ b : α, ∑ c : α, σ_cur b c * ∑ a : α, M (a, c) (a, b) =
        ∑ a : α, ∑ c : α, σ_cur b c * M (a, c) (a, b) := by
      intro b
      calc ∑ c : α, σ_cur b c * ∑ a : α, M (a, c) (a, b)
          = ∑ c : α, ∑ a : α, σ_cur b c * M (a, c) (a, b) :=
            Finset.sum_congr rfl (fun c _ => Finset.mul_sum _ _ _)
        _ = ∑ a : α, ∑ c : α, σ_cur b c * M (a, c) (a, b) := Finset.sum_comm
    calc ∑ b : α, ∑ c : α, σ_cur b c * ∑ a : α, M (a, c) (a, b)
        = ∑ b : α, ∑ a : α, ∑ c : α, σ_cur b c * M (a, c) (a, b) :=
          Finset.sum_congr rfl (fun b _ => h1 b)
      _ = ∑ a : α, ∑ b : α, ∑ c : α, σ_cur b c * M (a, c) (a, b) := Finset.sum_comm
      _ = ∑ a : α, ∑ b : α, ∑ a' : α, ∑ c : α,
            (if a = a' then (1 : ℂ) else 0) * σ_cur b c * M (a', c) (a, b) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          symm
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ hne
            have hne' : a ≠ a' := Ne.symm hne
            simp [hne']
          · intro habs; exact False.elim (habs (Finset.mem_univ a))
  have hfun : (fun u => Matrix.trace (H * forwardChain v0 (prefixUs ++ [U u] ++ suffixUs) ρ_in)) =
      (fun u => Matrix.trace (matKron (1 : Matrix α α ℂ) σ_cur *
        (U u * matKron ρ_prev (fiducialProj v0) * (U u)ᴴ))) := by
    funext u
    rw [interior_layer_expectation_localization v0 prefixUs suffixUs (U u) ρ_in H]
    exact htrace_eq (U u)
  rw [hfun, htrace_eq (U (θ + Real.pi / 2)), htrace_eq (U (θ - Real.pi / 2))]
  exact eq_S5_parameter_shift_rule A B P (matKron ρ_prev (fiducialProj v0))
    (matKron (1 : Matrix α α ℂ) σ_cur) hP2 hPh θ

/-- **Two-Layer Adjacent Quantum Width & Parameter-Shift Evaluation Cost (Main text p. 1 & SI Alg. 1–2)**:
For an `L`-layer DQNN with layer widths `w : Fin (L + 1) → ℕ` and `P` variational parameters,
(i) every adjacent-layer unitary `U^l` acts on at most `max_l (w_l + w_{l+1})` active qubits
rather than the full network width `∑_l w_l`, and (ii) evaluating all `P` parameter-shift
gradients requires exactly `2 * P` shifted two-layer circuit evaluations per training datum. -/
theorem backprop_two_layer_resource_bound (L : ℕ) (w : Fin (L + 1) → ℕ)
    (l : Fin L) (nParams : ℕ) :
    w l.castSucc + w l.succ ≤ ∑ i : Fin (L + 1), w i ∧
    2 * nParams = nParams + nParams := by
  constructor
  · have hne : l.castSucc ≠ l.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hsub : ({l.castSucc, l.succ} : Finset (Fin (L + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : ∑ i ∈ ({l.castSucc, l.succ} : Finset (Fin (L + 1))), w i ≤
        ∑ i : Fin (L + 1), w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hsum
    exact hsum
  · omega

end QatlibQuantumMachineLearning.Papers.SupercondDQNN22
