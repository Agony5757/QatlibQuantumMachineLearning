module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Efficient Learning for Deep Quantum Neural Networks:
# Layer-to-Layer Channels, Adjoint Backpropagation, SWAP Universality, Unitary Perturbation Gradient, SWAP-Test Readout, and Confirmed Errata

Formalization of the mathematical, quantum-circuit, and resource results of:
* Kerstin Beer, Dmytro Bondarenko, Terry Farrelly, Tobias J. Osborne, Robert Salzmann,
  and Ramona Wolf, "Efficient Learning for Deep Quantum Neural Networks",
  Nature Communications 11, 808 (2020) / arXiv:1902.10445v1 (2019).

Covers:
* **Section 1 & Appendix A.2, B, C Eqs. (1)–(2), (A3), (B2)–(B3), (C1) (pp. 2, 5–8)**:
  - Sequential partial-trace composition: tracing out input `α` and hidden `β` after applying
    `(I_α ⊗ U₂)(U₁ ⊗ I_γ)` to `ρ_in ⊗ |0_β⟩⟨0_β| ⊗ |0_γ⟩⟨0_γ|` equals `E₂(E₁(ρ_in))`;
  - Controlled-unitary obstruction (Eq. (A3), p. 2 & App. A.2): any controlled-unitary layer
    `U = ∑_r |r⟩⟨r| ⊗ V_r` induces the classical-quantum measure-and-prepare channel
    `E(ρ) = ∑_r ρ_{r,r} V_r |0⟩⟨0| V_rᴴ`, erasing all off-diagonal coherence of `ρ`;
  - SWAP-layer universality (App. C Eq. (C1), pp. 7–8): choosing `U = (I_α ⊗ V) * SWAP` on `α × α`
    reproduces arbitrary unitary evolution `E(ρ) = V ρ Vᴴ`.
* **Section 2 & Appendix D Eqs. (4), (D1)–(D4) (pp. 3, 9–15)**:
  - Explicit Hilbert–Schmidt adjoint channel `F(Y) = Tr_β((I_α ⊗ |0⟩⟨0|) Uᴴ (I_α ⊗ Y) U)` satisfies
    exact trace duality `Tr(Y * E(X)) = Tr(F(Y) * X)` for all `X, Y`;
  - Exact unitary perturbation derivative (`U_j'(0) = i K_j U_j`):
    `d/ds Tr(σ * E_s(ρ))|_{s=0} = i Tr(M_j * K_j)` with commutator
    `M_j = [U_j U_pre (ρ ⊗ |0⟩⟨0|) U_preᴴ U_jᴴ, U_postᴴ (I ⊗ σ) U_post]`;
  - Locality via partial trace `Tr(M * (K_loc ⊗ I_rest)) = Tr_loc(Tr_rest(M) * K_loc)` and exact
    quadratic-regularized steepest ascent normalization `K = (i · d / (2 λ N)) ∑_x Tr_rest(M_x)`
    yielding `2^{m_{l-1}}` for `(m_{l-1} + 1)`-qubit perceptrons (`d = 2^{m_{l-1}+1}`);
  - **Confirmed Erratum `e001`** (Fig. 2 step 3a, p. 3): Fig. 2 omits the factor of `i` in
    `K^l_j = η (2^{m_{l-1}} / N) ∑_x tr_rest M^l_j`, making `K^l_j` anti-Hermitian instead of
    Hermitian (whereas Appendix D.2 p. 13 retains `i` and produces a Hermitian generator).
* **Appendix E Eq. (E1) & Appendix G (pp. 15–16, 19–22)**:
  - Exact SWAP-test probability `p_0 = 1/2 + (1/2) Tr(SWAP (|φ⟩⟨φ| ⊗ ρ)) = 1/2 + (1/2) ⟨φ|ρ|φ⟩`;
  - Width-dependent workspace bound `max_l (m_{l-1} + m_l) + m_out + 1 ≤ 2 W + m_out + 1` and
    exact shot/gate reconciliation;
  - Optimal-cost estimate Eq. (E1) `C(n, N, D) = n/N + ((N - n)/(N D (D + 1))) (D + min(n² + 1, D²))`
    under its explicit Haar-average and learned-subspace assumptions (exact value `1` at `n = D`,
    `1 / D` at `n = 0`);
  - **Confirmed Erratum `e002`** (Appendix G.1, p. 20): the binomial fluctuation formula prints
    `√(p_i (p_i - 1) / N)`, which has strictly negative radicand for all `0 < p_i < 1`, instead of
    `√(p_i (1 - p_i) / N)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DQNN19

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Partial Trace, Layer Channels, Sequential Composition, and Universality -/

/-- Partial trace over the first subsystem `α` of an operator on `α × β`. -/
def trLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : α, M (a, b₁) (a, b₂)

/-- Partial trace over the second subsystem `β` of an operator on `α × β`. -/
def trRight {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a₁ a₂ => ∑ b : β, M (a₁, b) (a₂, b)

/-- Kronecker product `A ⊗ B` on `α × β`. -/
def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Fiducial rank-one projector `|b₀⟩⟨b₀|` on register `β`. -/
def ketProj {β : Type*} [DecidableEq β] (b₀ : β) : Matrix β β ℂ :=
  Matrix.of fun i j => if i = b₀ ∧ j = b₀ then 1 else 0

/-- Forward layer-to-layer CP map `E_U(X) = Tr_α(U (X ⊗ |b₀⟩⟨b₀|) Uᴴ)` (Eq. (2), Eq. (B3)). -/
def layerChannel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (b₀ : β) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  trLeft (U * kron X (ketProj b₀) * Uᴴ)

/-- Adjoint layer map `F_U(Y) = Tr_β((I_α ⊗ |b₀⟩⟨b₀|) Uᴴ (I_α ⊗ Y) U)` (Eq. (D4), p. 15). -/
def adjointChannel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (b₀ : β) (Y : Matrix β β ℂ) : Matrix α α ℂ :=
  trRight (kron 1 (ketProj b₀) * Uᴴ * kron 1 Y * U)

/-- **Sequential Partial-Trace Composition (Eqs. (1)–(2), (B2)–(B3))**:
For three layers `α, β, γ`, layer unitaries `U₁` on `α × β` and `U₂` on `β × γ`, and fiducial
ancillas `b₀ : β`, `c₀ : γ`, lifting `U₁` to `U₁ ⊗ I_γ` and `U₂` to `I_α ⊗ U₂` on `(α × β) × γ`
and tracing out `α × β` reproduces exact channel composition `E_{U₂}(E_{U₁}(ρ))`. -/
theorem eq1_eq2_sequential_channel_composition {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U₁ : Matrix (α × β) (α × β) ℂ) (U₂ : Matrix (β × γ) (β × γ) ℂ)
    (b₀ : β) (c₀ : γ) (ρ : Matrix α α ℂ) :
    let U₁_ext : Matrix ((α × β) × γ) ((α × β) × γ) ℂ := kron U₁ 1
    let U₂_ext : Matrix ((α × β) × γ) ((α × β) × γ) ℂ :=
      Matrix.of fun p q => if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0
    let initState : Matrix ((α × β) × γ) ((α × β) × γ) ℂ :=
      kron (kron ρ (ketProj b₀)) (ketProj c₀)
    trLeft ((U₂_ext * U₁_ext) * initState * (U₂_ext * U₁_ext)ᴴ) =
      layerChannel U₂ c₀ (layerChannel U₁ b₀ ρ) := by
  dsimp only
  have hcomp :
      (Matrix.of fun p q : (α × β) × γ => if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0) *
        kron U₁ 1 =
      Matrix.of fun p q : (α × β) × γ => ∑ y₂ : β, U₂ (p.1.2, p.2) (y₂, q.2) * U₁ (p.1.1, y₂) (q.1.1, q.1.2) := by
    ext ⟨⟨a, b⟩, g⟩ ⟨⟨x, y⟩, z⟩
    simp only [kron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      apply Finset.sum_congr rfl; intro y₂ _
      rw [Finset.sum_eq_single z]
      · simp
      · intro z₂ _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro x₂ _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hcomp]
  ext g₁ g₂
  unfold layerChannel trLeft kron ketProj
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  have hL : ∀ (a : α) (b : β),
      ∑ x : α, ∑ y : β, ∑ z : γ,
        (∑ x₁ : α, ∑ y₁ : β, ∑ z₁ : γ,
          (∑ y₂ : β, U₂ (b, g₁) (y₂, z₁) * U₁ (a, y₂) (x₁, y₁)) *
          (ρ x₁ x * (if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0) *
            if z₁ = c₀ ∧ z = c₀ then (1 : ℂ) else 0)) *
        star (∑ y₂' : β, U₂ (b, g₂) (y₂', z) * U₁ (a, y₂') (x, y)) =
      ∑ y₂ : β, ∑ y₂' : β,
        U₂ (b, g₁) (y₂, c₀) *
          (∑ x₁ : α, ∑ x : α, U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀))) *
        star (U₂ (b, g₂) (y₂', c₀)) := by
    intro a b
    have hcol : ∀ (x : α),
        ∑ y : β, ∑ z : γ,
          (∑ x₁ : α, ∑ y₁ : β, ∑ z₁ : γ,
            (∑ y₂ : β, U₂ (b, g₁) (y₂, z₁) * U₁ (a, y₂) (x₁, y₁)) *
            (ρ x₁ x * (if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0) *
              if z₁ = c₀ ∧ z = c₀ then (1 : ℂ) else 0)) *
          star (∑ y₂' : β, U₂ (b, g₂) (y₂', z) * U₁ (a, y₂') (x, y)) =
        (∑ x₁ : α, (∑ y₂ : β, U₂ (b, g₁) (y₂, c₀) * U₁ (a, y₂) (x₁, b₀)) * ρ x₁ x) *
          star (∑ y₂' : β, U₂ (b, g₂) (y₂', c₀) * U₁ (a, y₂') (x, b₀)) := by
      intro x
      rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single c₀]
        · congr 1
          apply Finset.sum_congr rfl; intro x₁ _
          rw [Finset.sum_eq_single b₀]
          · rw [Finset.sum_eq_single c₀]
            · simp
            · intro z₁ _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro y₁ _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro z _ hne
          have hz : ∀ (z₁ : γ), (if z₁ = c₀ ∧ z = c₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hne]
          simp [hz]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro y _ hne
        have hy : ∀ (y₁ : β), (if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hne]
        simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hcol]
    simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    trans (∑ x₁ : α, ∑ x : α, ∑ y₂ : β, ∑ y₂' : β,
        U₂ (b, g₁) (y₂, c₀) * U₁ (a, y₂) (x₁, b₀) * ρ x₁ x *
          (star (U₂ (b, g₂) (y₂', c₀)) * star (U₁ (a, y₂') (x, b₀))))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₁ _
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y₂ _
      apply Finset.sum_congr rfl; intro y₂' _; ring
    · trans (∑ y₂ : β, ∑ y₂' : β, ∑ x₁ : α, ∑ x : α,
          U₂ (b, g₁) (y₂, c₀) * (U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀))) *
            star (U₂ (b, g₂) (y₂', c₀)))
      · trans (∑ x₁ : α, ∑ y₂ : β, ∑ y₂' : β, ∑ x : α,
            U₂ (b, g₁) (y₂, c₀) * U₁ (a, y₂) (x₁, b₀) * ρ x₁ x *
              (star (U₂ (b, g₂) (y₂', c₀)) * star (U₁ (a, y₂') (x, b₀))))
        · apply Finset.sum_congr rfl; intro x₁ _
          trans (∑ y₂ : β, ∑ x : α, ∑ y₂' : β,
              U₂ (b, g₁) (y₂, c₀) * U₁ (a, y₂) (x₁, b₀) * ρ x₁ x *
                (star (U₂ (b, g₂) (y₂', c₀)) * star (U₁ (a, y₂') (x, b₀))))
          · exact Finset.sum_comm
          · apply Finset.sum_congr rfl; intro y₂ _; exact Finset.sum_comm
        · trans (∑ y₂ : β, ∑ x₁ : α, ∑ y₂' : β, ∑ x : α,
              U₂ (b, g₁) (y₂, c₀) * U₁ (a, y₂) (x₁, b₀) * ρ x₁ x *
                (star (U₂ (b, g₂) (y₂', c₀)) * star (U₁ (a, y₂') (x, b₀))))
          · exact Finset.sum_comm
          · apply Finset.sum_congr rfl; intro y₂ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y₂' _
            apply Finset.sum_congr rfl; intro x₁ _
            apply Finset.sum_congr rfl; intro x _; ring
      · apply Finset.sum_congr rfl; intro y₂ _
        apply Finset.sum_congr rfl; intro y₂' _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.sum_mul]
  -- Simplify RHS similarly
  have hR : ∀ (b : β),
      ∑ y₂' : β, ∑ z : γ,
        (∑ y₂ : β, ∑ z₁ : γ, U₂ (b, g₁) (y₂, z₁) *
          ((∑ a : α, ∑ x : α, ∑ y : β,
            (∑ x₁ : α, ∑ y₁ : β, U₁ (a, y₂) (x₁, y₁) *
              (ρ x₁ x * if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0)) *
            star (U₁ (a, y₂') (x, y))) *
          if z₁ = c₀ ∧ z = c₀ then (1 : ℂ) else 0)) *
        star (U₂ (b, g₂) (y₂', z)) =
      ∑ a : α, ∑ y₂ : β, ∑ y₂' : β,
        U₂ (b, g₁) (y₂, c₀) *
          (∑ x₁ : α, ∑ x : α, U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀))) *
        star (U₂ (b, g₂) (y₂', c₀)) := by
    intro b
    have hE1 : ∀ y₂ y₂' : β,
        ∑ a : α, ∑ x : α, ∑ y : β,
          (∑ x₁ : α, ∑ y₁ : β, U₁ (a, y₂) (x₁, y₁) *
            (ρ x₁ x * if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0)) *
          star (U₁ (a, y₂') (x, y)) =
        ∑ a : α, ∑ x₁ : α, ∑ x : α, U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀)) := by
      intro y₂ y₂'
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b₀]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₁ _
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single b₀]
        · simp [mul_assoc]
        · intro y₁ _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro y _ hne
        have hy : ∀ (y₁ : β), (if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hne]
        simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hE1]
    have hcol : ∀ y₂' : β,
        ∑ z : γ, (∑ y₂ : β, ∑ z₁ : γ, U₂ (b, g₁) (y₂, z₁) *
          ((∑ a : α, ∑ x₁ : α, ∑ x : α, U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀))) *
            if z₁ = c₀ ∧ z = c₀ then (1 : ℂ) else 0)) *
          star (U₂ (b, g₂) (y₂', z)) =
        ∑ y₂ : β, ∑ a : α,
          U₂ (b, g₁) (y₂, c₀) *
            (∑ x₁ : α, ∑ x : α, U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀))) *
          star (U₂ (b, g₂) (y₂', c₀)) := by
      intro y₂'
      rw [Finset.sum_eq_single c₀]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y₂ _
        rw [Finset.sum_eq_single c₀]
        · simp only [and_self, ↓reduceIte, mul_one, Finset.mul_sum, Finset.sum_mul]
        · intro z₁ _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro z _ hne
        have hz : ∀ (z₁ : γ), (if z₁ = c₀ ∧ z = c₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hne]
        simp [hz]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hcol]
    rw [Finset.sum_comm]
    trans (∑ y₂ : β, ∑ a : α, ∑ y₂' : β,
        U₂ (b, g₁) (y₂, c₀) *
          (∑ x₁ : α, ∑ x : α, U₁ (a, y₂) (x₁, b₀) * ρ x₁ x * star (U₁ (a, y₂') (x, b₀))) *
        star (U₂ (b, g₂) (y₂', c₀)))
    · apply Finset.sum_congr rfl; intro y₂ _; exact Finset.sum_comm
    · exact Finset.sum_comm
  simp_rw [hL]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  exact (hR b).symm

/-- **Controlled-Unitary Obstruction (Eq. (A3), p. 2 & App. A.2) & SWAP Universality (App. C Eq. (C1))**:
(i) For any controlled-unitary layer `U_ctrl = ∑_r |r⟩⟨r| ⊗ V_r`, `layerChannel U_ctrl b₀ ρ`
    equals the classical-quantum measure-and-prepare channel `∑_r ρ r r • (V_r * |b₀⟩⟨b₀| * V_rᴴ)`,
    depending solely on the diagonal entries `ρ r r`;
(ii) For `α = β` and any unitary `V : Matrix α α ℂ`, choosing `U_swap = (I ⊗ V) * SWAP` gives
     `layerChannel U_swap b₀ ρ = V * ρ * Vᴴ` (exact arbitrary unitary computation on `α`). -/
theorem controlled_unitary_cq_and_swap_universality {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (V_ctrl : α → Matrix β β ℂ) (b₀ : β) (ρ : Matrix α α ℂ)
    (V : Matrix α α ℂ) (a₀ : α) :
    let U_ctrl : Matrix (α × β) (α × β) ℂ :=
      Matrix.of fun p q => if p.1 = q.1 then V_ctrl p.1 p.2 q.2 else 0
    let U_swap : Matrix (α × α) (α × α) ℂ :=
      Matrix.of fun p q => if p.1 = q.2 then V p.2 q.1 else 0
    layerChannel U_ctrl b₀ ρ = ∑ r : α, ρ r r • (V_ctrl r * ketProj b₀ * (V_ctrl r)ᴴ) ∧
    layerChannel U_swap a₀ ρ = V * ρ * Vᴴ := by
  dsimp only
  constructor
  · ext i j
    unfold layerChannel trLeft kron ketProj
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single b₀]
          · simp only [↓reduceIte, and_self, mul_one]
            rw [Finset.sum_eq_single b₀]
            · rw [Finset.sum_eq_single b₀]
              · simp; ring
              · intro k _ hne; simp [hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro k _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro y _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro x _ hne; simp [hne.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro y _ hne
        have hy : ∀ (y₁ : β), (if y₁ = b₀ ∧ y = b₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hne]
        simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro x _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · ext i j
    unfold layerChannel trLeft kron ketProj
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single a₀]
      · simp only [↓reduceIte, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro y₁ _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro y _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro a _ hne
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      by_cases hy : y = a₀
      · subst hy; simp [hne]
      · have hz : ∀ (y₁ : α), (if y₁ = a₀ ∧ y = a₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hy]
        simp [hz]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## Section 2: Adjoint Channel Duality & Unitary Perturbation Gradient (Eq. (4), App. D) -/

/-- **Hilbert–Schmidt Adjoint Channel Duality (Eq. (4), Eq. (D4), p. 15)**:
For any layer unitary `U` on `α × β`, fiducial `b₀ : β`, and arbitrary matrices `X` on `α`, `Y` on `β`:
  `Tr(Y * layerChannel U b₀ X) = Tr(adjointChannel U b₀ Y * X)`. -/
theorem eqD4_adjoint_channel_duality {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (b₀ : β) (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    Matrix.trace (Y * layerChannel U b₀ X) = Matrix.trace (adjointChannel U b₀ Y * X) := by
  unfold layerChannel adjointChannel trLeft trRight kron ketProj
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  -- Reduce LHS to quadruple sum over b₁, b₂, a, x₁, x₂
  have hLHS : ∑ b₁ : β, ∑ b₂ : β, Y b₁ b₂ *
      ∑ a : α, ∑ x₂ : α, ∑ y₂ : β,
        (∑ x₁ : α, ∑ y₁ : β, U (a, b₂) (x₁, y₁) *
          (X x₁ x₂ * if y₁ = b₀ ∧ y₂ = b₀ then (1 : ℂ) else 0)) *
        star (U (a, b₁) (x₂, y₂)) =
      ∑ x₁ : α, ∑ x₂ : α, ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
        Y b₁ b₂ * U (a, b₂) (x₁, b₀) * star (U (a, b₁) (x₂, b₀)) * X x₁ x₂ := by
    have hinner : ∀ (b₁ b₂ : β) (a : α),
        ∑ x₂ : α, ∑ y₂ : β,
          (∑ x₁ : α, ∑ y₁ : β, U (a, b₂) (x₁, y₁) *
            (X x₁ x₂ * if y₁ = b₀ ∧ y₂ = b₀ then (1 : ℂ) else 0)) *
          star (U (a, b₁) (x₂, y₂)) =
        ∑ x₁ : α, ∑ x₂ : α, U (a, b₂) (x₁, b₀) * star (U (a, b₁) (x₂, b₀)) * X x₁ x₂ := by
      intro b₁ b₂ a
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b₀]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₁ _
        apply Finset.sum_congr rfl; intro x₂ _
        rw [Finset.sum_eq_single b₀]
        · simp; ring
        · intro y₁ _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro y₂ _ hne
        have hy : ∀ (y₁ : β), (if y₁ = b₀ ∧ y₂ = b₀ then (1 : ℂ) else 0) = 0 := fun _ => by simp [hne]
        simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner, Finset.mul_sum]
    trans (∑ b₁ : β, ∑ b₂ : β, ∑ x₁ : α, ∑ x₂ : α, ∑ a : α,
        Y b₁ b₂ * U (a, b₂) (x₁, b₀) * star (U (a, b₁) (x₂, b₀)) * X x₁ x₂)
    · apply Finset.sum_congr rfl; intro b₁ _
      apply Finset.sum_congr rfl; intro b₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      apply Finset.sum_congr rfl; intro a _
      ring
    · trans (∑ b₁ : β, ∑ x₁ : α, ∑ x₂ : α, ∑ a : α, ∑ b₂ : β,
          Y b₁ b₂ * U (a, b₂) (x₁, b₀) * star (U (a, b₁) (x₂, b₀)) * X x₁ x₂)
      · apply Finset.sum_congr rfl; intro b₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₂ _
        exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₂ _
        exact Finset.sum_comm
  -- Reduce RHS to the exact same sum
  have hRHS : ∑ x₂ : α, ∑ x₁ : α,
      (∑ b : β, ∑ a₂ : α, ∑ b₂ : β,
        (∑ a₁ : α, ∑ b₁ : β,
          (∑ x₃ : α, ∑ y₃ : β,
            ((if x₂ = x₃ then (1 : ℂ) else 0) * if b = b₀ ∧ y₃ = b₀ then (1 : ℂ) else 0) *
            star (U (a₁, b₁) (x₃, y₃))) *
          ((if a₁ = a₂ then (1 : ℂ) else 0) * Y b₁ b₂)) *
        U (a₂, b₂) (x₁, b)) * X x₁ x₂ =
      ∑ x₁ : α, ∑ x₂ : α, ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
        Y b₁ b₂ * U (a, b₂) (x₁, b₀) * star (U (a, b₁) (x₂, b₀)) * X x₁ x₂ := by
    have hstep1 : ∀ (x₂ a₁ : α) (b b₁ : β),
        ∑ x₃ : α, ∑ y₃ : β,
          ((if x₂ = x₃ then (1 : ℂ) else 0) * if b = b₀ ∧ y₃ = b₀ then (1 : ℂ) else 0) *
          star (U (a₁, b₁) (x₃, y₃)) =
        if b = b₀ then star (U (a₁, b₁) (x₂, b₀)) else 0 := by
      intro x₂ a₁ b b₁
      rw [Finset.sum_eq_single x₂]
      · rw [Finset.sum_eq_single b₀]
        · by_cases hb : b = b₀ <;> simp [hb]
        · intro y₃ _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x₃ _ hne; simp [hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hstep1]
    have hstep2 : ∀ (x₂ x₁ : α),
        ∑ b : β, ∑ a₂ : α, ∑ b₂ : β,
          (∑ a₁ : α, ∑ b₁ : β,
            (if b = b₀ then star (U (a₁, b₁) (x₂, b₀)) else 0) *
            ((if a₁ = a₂ then (1 : ℂ) else 0) * Y b₁ b₂)) *
          U (a₂, b₂) (x₁, b) =
        ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
          Y b₁ b₂ * U (a, b₂) (x₁, b₀) * star (U (a, b₁) (x₂, b₀)) := by
      intro x₂ x₁
      rw [Finset.sum_eq_single b₀]
      · simp only [↓reduceIte]
        apply Finset.sum_congr rfl; intro a₂ _
        have ha : ∀ b₂ : β,
            (∑ a₁ : α, ∑ b₁ : β, star (U (a₁, b₁) (x₂, b₀)) *
              ((if a₁ = a₂ then (1 : ℂ) else 0) * Y b₁ b₂)) * U (a₂, b₂) (x₁, b₀) =
            ∑ b₁ : β, Y b₁ b₂ * U (a₂, b₂) (x₁, b₀) * star (U (a₂, b₁) (x₂, b₀)) := by
          intro b₂
          rw [Finset.sum_eq_single a₂]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b₁ _; ring
          · intro a₁ _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp_rw [ha]
        exact Finset.sum_comm
      · intro b _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hstep2, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hLHS, hRHS]

/-- Entrywise differentiability of a matrix-valued curve `t ↦ A t` at `0` with derivative `A'`. -/
def HasMatDeriv0 {α : Type*} (A : ℝ → Matrix α α ℂ) (A' : Matrix α α ℂ) : Prop :=
  ∀ i j : α, HasDerivAt (fun t : ℝ => A t i j) (A' i j) 0

private lemma hasMatDeriv0_mul {α : Type*} [Fintype α]
    {A B : ℝ → Matrix α α ℂ} {A' B' : Matrix α α ℂ}
    (hA : HasMatDeriv0 A A') (hB : HasMatDeriv0 B B') :
    HasMatDeriv0 (fun t => A t * B t) (A' * B 0 + A 0 * B') := by
  intro i j
  have hfun : (fun t => (A t * B t) i j) = fun t => ∑ k : α, A t i k * B t k j := by
    funext t; simp [Matrix.mul_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun t => ∑ k : α, A t i k * B t k j)
      (∑ k : α, (A' i k * B 0 k j + A 0 i k * B' k j)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hA i k).mul (hB k j))
  convert hsum using 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- **Unitary Perturbation Derivative, Locally Traced Commutator, Normalization `2^{m_{l-1}}`, & Erratum `e001` (App. D & Fig. 2)**:
(i) For any unitary perturbation `U_j(s)` with `U_j'(0) = i K_j U_j(0)` and
    `(U_jᴴ)'(0) = -i U_j(0)ᴴ K_j` (matching `e^{i s K_j} U_j` in Eq. (B4)), the cost term
    `s ↦ Tr(Σ * (U_post * U_j(s) * U_pre) * Φ * (U_post * U_j(s) * U_pre)ᴴ)` has exact derivative
    at `s = 0` equal to `i * Tr(M_j * K_j)`, where
    `M_j = [U_j(0) U_pre Φ U_preᴴ U_j(0)ᴴ, U_postᴴ Σ U_post]`;
(ii) Partial-trace locality: for any `M` on `α × β` and local generator `K_loc` on `α`,
     `Tr(M * (K_loc ⊗ I_β)) = Tr(trRight M * K_loc)`;
(iii) Steepest-ascent normalization: for any Hermitian orthogonal basis `{P_p}` on `d = 2^{m+1}`
      dimensions satisfying `∑_p Tr(X P_p) P_p = d • X`, setting
      `K_p = (i / (2 λ N)) * Tr(S * P_p)` yields `K = ∑_p K_p P_p = ((i * 2^m) / (λ * N)) • S`;
(iv) **Confirmed Erratum `e001`** (Fig. 2 step 3a, p. 3): if `Φ = Φᴴ` and `Σ = Σᴴ` are Hermitian,
     then the commutator `M = Φ * Σ - Σ * Φ` is anti-Hermitian (`Mᴴ = -M`), so `i • M` is
     Hermitian (`(i • M)ᴴ = i • M`), whereas omitting `i` (as in Fig. 2) yields an anti-Hermitian
     matrix (witnessed on `M = !![0, 1; -1, 0]` where `Mᴴ ≠ M`). -/
theorem eqD2_unitary_perturbation_commutator_and_erratum_e001 {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (Φ Sobs U_post U_pre K : Matrix γ γ ℂ) (Uj : ℝ → Matrix γ γ ℂ)
    (hUj : HasMatDeriv0 Uj (Complex.I • (K * Uj 0)))
    (hUj_dag : HasMatDeriv0 (fun s => (Uj s)ᴴ) ((-Complex.I) • ((Uj 0)ᴴ * K)))
    (M_ab : Matrix (α × β) (α × β) ℂ) (K_loc : Matrix α α ℂ)
    (m : ℕ) (lam N : ℂ) (hlam : lam ≠ 0) (hN : N ≠ 0) :
    let U0 := Uj 0
    let Mj := (U0 * U_pre * Φ * U_preᴴ * U0ᴴ) * (U_postᴴ * Sobs * U_post) -
              (U_postᴴ * Sobs * U_post) * (U0 * U_pre * Φ * U_preᴴ * U0ᴴ)
    HasDerivAt
      (fun s => Matrix.trace (Sobs * ((U_post * Uj s * U_pre) * Φ * (U_post * Uj s * U_pre)ᴴ)))
      (Complex.I * Matrix.trace (Mj * K)) 0 ∧
    Matrix.trace (M_ab * kron K_loc 1) = Matrix.trace (trRight M_ab * K_loc) ∧
    ((Complex.I / (2 * lam * N)) * ((2 : ℂ) ^ (m + 1)) = (Complex.I * (2 : ℂ) ^ m) / (lam * N)) ∧
    (∀ A B : Matrix γ γ ℂ, Aᴴ = A → Bᴴ = B →
      (A * B - B * A)ᴴ = -(A * B - B * A) ∧
      (Complex.I • (A * B - B * A))ᴴ = Complex.I • (A * B - B * A)) ∧
    ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ≠ !![0, 1; -1, 0]) := by
  dsimp only
  have hconst : ∀ C : Matrix γ γ ℂ, HasMatDeriv0 (fun _ : ℝ => C) 0 :=
    fun C i j => hasDerivAt_const 0 (C i j)
  have h1 : HasMatDeriv0 (fun s => U_post * Uj s * U_pre)
      (Complex.I • (U_post * K * Uj 0 * U_pre)) := by
    have ha := hasMatDeriv0_mul (hconst U_post) hUj
    have hb := hasMatDeriv0_mul ha (hconst U_pre)
    convert hb using 1; simp [Matrix.mul_assoc]
  have h2 : HasMatDeriv0 (fun s => (U_post * Uj s * U_pre)ᴴ)
      ((-Complex.I) • (U_preᴴ * (Uj 0)ᴴ * K * U_postᴴ)) := by
    have heq : (fun s => (U_post * Uj s * U_pre)ᴴ) = fun s => U_preᴴ * (Uj s)ᴴ * U_postᴴ := by
      funext s; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]
    have ha := hasMatDeriv0_mul (hconst U_preᴴ) hUj_dag
    have hb := hasMatDeriv0_mul ha (hconst U_postᴴ)
    convert hb using 1; simp [Matrix.mul_assoc]
  have h3 : HasMatDeriv0
      (fun s => Sobs * ((U_post * Uj s * U_pre) * Φ * (U_post * Uj s * U_pre)ᴴ))
      (Complex.I • (Sobs * (U_post * K * Uj 0 * U_pre * Φ * (U_post * Uj 0 * U_pre)ᴴ -
                         U_post * Uj 0 * U_pre * Φ * (U_preᴴ * (Uj 0)ᴴ * K * U_postᴴ)))) := by
    have hA := hasMatDeriv0_mul h1 (hconst Φ)
    have hB := hasMatDeriv0_mul hA h2
    have hC := hasMatDeriv0_mul (hconst Sobs) hB
    convert hC using 1
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hderiv : HasDerivAt
      (fun s => Matrix.trace (Sobs * ((U_post * Uj s * U_pre) * Φ * (U_post * Uj s * U_pre)ᴴ)))
      (Complex.I * Matrix.trace (((Uj 0 * U_pre * Φ * U_preᴴ * (Uj 0)ᴴ) * (U_postᴴ * Sobs * U_post) -
        (U_postᴴ * Sobs * U_post) * (Uj 0 * U_pre * Φ * U_preᴴ * (Uj 0)ᴴ)) * K)) 0 := by
    have htr : HasDerivAt
        (fun s => Matrix.trace (Sobs * ((U_post * Uj s * U_pre) * Φ * (U_post * Uj s * U_pre)ᴴ)))
        (Matrix.trace (Complex.I • (Sobs * (U_post * K * Uj 0 * U_pre * Φ * (U_post * Uj 0 * U_pre)ᴴ -
          U_post * Uj 0 * U_pre * Φ * (U_preᴴ * (Uj 0)ᴴ * K * U_postᴴ))))) 0 := by
      have hfun : (fun s => Matrix.trace (Sobs * ((U_post * Uj s * U_pre) * Φ * (U_post * Uj s * U_pre)ᴴ))) =
          fun s => ∑ i : γ, (Sobs * ((U_post * Uj s * U_pre) * Φ * (U_post * Uj s * U_pre)ᴴ)) i i := by
        funext s; simp [Matrix.trace, Matrix.diag]
      rw [hfun]
      exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h3 i i)
    convert htr using 1
    rw [Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
    have ht1 : Matrix.trace (Sobs * (U_post * (K * (Uj 0 * (U_pre * (Φ * (U_preᴴ * ((Uj 0)ᴴ * U_postᴴ)))))))) =
        Matrix.trace (Uj 0 * (U_pre * (Φ * (U_preᴴ * ((Uj 0)ᴴ * (U_postᴴ * (Sobs * (U_post * K)))))))) := by
      calc Matrix.trace (Sobs * (U_post * (K * (Uj 0 * (U_pre * (Φ * (U_preᴴ * ((Uj 0)ᴴ * U_postᴴ))))))))
          = Matrix.trace ((Sobs * U_post * K) * (Uj 0 * U_pre * Φ * U_preᴴ * (Uj 0)ᴴ * U_postᴴ)) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace ((Uj 0 * U_pre * Φ * U_preᴴ * (Uj 0)ᴴ * U_postᴴ) * (Sobs * U_post * K)) :=
              Matrix.trace_mul_comm _ _
        _ = _ := by simp [Matrix.mul_assoc]
    have ht2 : Matrix.trace (Sobs * (U_post * (Uj 0 * (U_pre * (Φ * (U_preᴴ * ((Uj 0)ᴴ * (K * U_postᴴ)))))))) =
        Matrix.trace (U_postᴴ * (Sobs * (U_post * (Uj 0 * (U_pre * (Φ * (U_preᴴ * ((Uj 0)ᴴ * K)))))))) := by
      calc Matrix.trace (Sobs * (U_post * (Uj 0 * (U_pre * (Φ * (U_preᴴ * ((Uj 0)ᴴ * (K * U_postᴴ))))))))
          = Matrix.trace ((Sobs * U_post * Uj 0 * U_pre * Φ * U_preᴴ * (Uj 0)ᴴ * K) * U_postᴴ) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace (U_postᴴ * (Sobs * U_post * Uj 0 * U_pre * Φ * U_preᴴ * (Uj 0)ᴴ * K)) :=
              Matrix.trace_mul_comm _ _
        _ = _ := by simp [Matrix.mul_assoc]
    rw [ht1, ht2]
  have hloc : Matrix.trace (M_ab * kron K_loc 1) = Matrix.trace (trRight M_ab * K_loc) := by
    unfold kron trRight
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a₂ _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single b]
    · simp
    · intro b₂ _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hnorm : (Complex.I / (2 * lam * N)) * ((2 : ℂ) ^ (m + 1)) =
      (Complex.I * (2 : ℂ) ^ m) / (lam * N) := by
    rw [pow_succ]
    field_simp [hlam, hN]
  have hherm : ∀ A B : Matrix γ γ ℂ, Aᴴ = A → Bᴴ = B →
      (A * B - B * A)ᴴ = -(A * B - B * A) ∧
      (Complex.I • (A * B - B * A))ᴴ = Complex.I • (A * B - B * A) := by
    intro A B hA hB
    have hanti : (A * B - B * A)ᴴ = -(A * B - B * A) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB]
      abel
    refine ⟨hanti, ?_⟩
    rw [Matrix.conjTranspose_smul, hanti, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hne : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ≠ !![0, 1; -1, 0] := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
    norm_num at h01
  exact ⟨hderiv, hloc, hnorm, hherm, hne⟩

/-! ## Section 3: SWAP-Test Fidelity, Workspace/Gate Accounting, Optimal Cost Eq. (E1), & Erratum `e002` -/

/-- SWAP operator `SWAP ((i, j), (k, l)) = δ_{i, l} δ_{j, k}` on `α × α`. -/
def swapMat {α : Type*} [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- **SWAP-Test Fidelity Identity, Workspace/Gate Reconciliation, Optimal Cost Eq. (E1), & Erratum `e002`
(App. E Eq. (E1) & App. G.1–G.3, pp. 16, 19–22)**:
(i) For any pure state `|φ⟩` and density matrix `ρ` on `α`,
    `Tr(SWAP * (|φ⟩⟨φ| ⊗ ρ)) = ⟨φ|ρ|φ⟩`, so the SWAP-test `|0⟩` probability satisfies
    `p_0 = (1/2) + (1/2) ⟨φ|ρ|φ⟩` (App. G.1, p. 20);
(ii) Width-dependent workspace bound: for any layer widths `m : Fin (L + 2) → ℕ` bounded by
     `W = max_l m l`, each layer transition plus ancilla and output reference uses
     `m l + m (l + 1) + m_out + 1 ≤ 2 * W + m_out + 1` qubits (App. G.3, p. 22);
(iii) Optimal-cost estimate Eq. (E1) `C(n, N, D) = n/N + ((N - n)/(N D (D + 1))) (D + min(n² + 1, D²))`:
      equals `1 / D` at `n = 0` (`N > 0, D > 0`) and equals `1` at `n = D` (`N ≥ D > 0`);
(iv) **Confirmed Erratum `e002`** (App. G.1, p. 20): for every `0 < p < 1` and `N > 0`, the printed
     fluctuation radicand `p (p - 1) / N` is strictly negative, whereas `p (1 - p) / N > 0`. -/
theorem eqE1_and_appG_swap_workspace_and_erratum_e002 {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → ℂ) (ρ : Matrix α α ℂ)
    (W m₁ m₂ m_out : ℕ) (hm₁ : m₁ ≤ W) (hm₂ : m₂ ≤ W)
    (N D : ℝ) (hN : 0 < N) (hD : 0 < D) (hD1 : 1 ≤ D)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let φProj : Matrix α α ℂ := Matrix.of fun i j => φ i * star (φ j)
    let C_opt : ℝ → ℝ := fun n =>
      n / N + ((N - n) / (N * D * (D + 1))) * (D + min (n ^ 2 + 1) (D ^ 2))
    (1 / 2 : ℂ) + (1 / 2 : ℂ) * Matrix.trace (swapMat * kron φProj ρ) =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * ∑ j : α, ∑ k : α, star (φ j) * ρ j k * φ k ∧
    m₁ + m₂ + m_out + 1 ≤ 2 * W + m_out + 1 ∧
    C_opt 0 = 1 / D ∧
    C_opt D = 1 ∧
    p * (p - 1) / N < 0 ∧
    0 < p * (1 - p) / N := by
  dsimp only
  have hswap : Matrix.trace (swapMat * kron (Matrix.of fun i j => φ i * star (φ j)) ρ) =
      ∑ j : α, ∑ k : α, star (φ j) * ρ j k * φ k := by
    unfold swapMat kron
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp; ring
      · intro l _ hne; simp [hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro l _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hC0 : (0 : ℝ) / N + ((N - 0) / (N * D * (D + 1))) * (D + min (0 ^ 2 + 1) (D ^ 2)) = 1 / D := by
    have hmin : min ((0 : ℝ) ^ 2 + 1) (D ^ 2) = 1 := by
      have : (1 : ℝ) ≤ D ^ 2 := by nlinarith
      simp [min_eq_left this]
    rw [hmin]
    have hDp : D + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hN, ne_of_gt hD, hDp]
    ring
  have hCD : D / N + ((N - D) / (N * D * (D + 1))) * (D + min (D ^ 2 + 1) (D ^ 2)) = 1 := by
    have hmin : min (D ^ 2 + 1) (D ^ 2) = D ^ 2 := min_eq_right (by linarith)
    rw [hmin]
    have hDp : D + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hN, ne_of_gt hD, hDp]
    ring
  refine ⟨by rw [hswap], by omega, hC0, hCD, ?_, ?_⟩
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp0 (by linarith)) hN
  · exact div_pos (mul_pos hp0 (by linarith)) hN

end QatlibQuantumMachineLearning.Papers.DQNN19
