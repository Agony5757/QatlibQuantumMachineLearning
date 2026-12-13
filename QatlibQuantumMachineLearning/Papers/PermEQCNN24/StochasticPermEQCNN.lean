module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Permutation-Equivariant Quantum Convolutional Neural Networks:
# Spatial Embedding Symmetries, Eq. (8) Quarter-Turn vs Half-Turn Audit,
# Appendix A Stochastic Pooling Channel & Pauli-Z Readout, S_4 Permutation Invariance, and Branch Counts

Formalization of the mathematical and circuit results of:
* Sreetama Das and Filippo Caruso,
  "Permutation-equivariant quantum convolutional neural networks",
  arXiv:2404.18198v1 (2024).

Covers:
* **Equation (2) & Spatial Embedding Symmetries (Eqs. (3)–(12), Figs. 1–3)**
  (`eq2_equivariance_and_spatial_embeddings`):
  - Operator-commutation equivariance (Eq. (2)): if `R` is unitary (`Rᴴ R = 1`), `R U = U R`, and
    `R M = M R`, then `Tr(M U (R ρ Rᴴ) Uᴴ) = Tr(M U ρ Uᴴ)` for every operator `ρ`;
  - Exact 4×4 image pixel-to-qubit reflection bijection `π : Fin 16 ≃ Fin 16` conjugating the
    natural-order reflection Eq. (3) (`(r, c) ↦ (r, 3 - c)`) into the reversal involution
    `k ↦ 15 - k` (Eq. (4)), with strict closure and faithful `ℤ₂` action along the entire pooling
    chain `{0..15} → {4..11} → {5,6,9,10} → {6,9}` (Eqs. (5)–(7));
  - **Confirmed erratum (`e001`, Eq. (8) & §II.C.2, p. 5)**: the permutation `σ_8(k) = 15 - k`
    (`SWAP_{1,16} ... SWAP_{8,9}`) written in Eq. (8) as "$\pi/2$-rotation" is actually the
    **order-2 $\pi$ (180°) half-turn** `(r, c) ↦ (3 - r, 3 - c)`, NOT a 90° quarter-turn
    `(r, c) ↦ (c, 3 - r)` (which has order 4, maps pixel `(0, 0)` to `(0, 3)` rather than `(3, 3)`,
    and does NOT preserve the first-pooling subset `{5..12}`). Under the true Klein four-group
    `⟨R_ref, σ_8⟩ ≅ ℤ₂ × ℤ₂`, the pooling chain `{0..15} → {4..11} → {4,7,8,11}` (Eqs. (9)–(12))
    is strictly invariant and row-boundary nearest-neighbor edges `{3,4}, {7,8}, {11,12}` map under
    reflection to 7th-neighbor edges `{0,7}, {4,11}, {8,15}` (Fig. 3).
* **Appendix A (Eqs. (A1)–(A4)) Controlled Mixture, Partial Trace, & Pauli-`Z` Readout**
  (`appendixA_controlled_mixture_and_readout`):
  - Exact derivation for arbitrary finite branch set (`Fin 12` ordered surviving-pair + output-qubit
    choices `((i, j), k)` on 4 qubits) from uniform auxiliary superposition
    `|Ψ_{A1}⟩ = (1/√12) ∑_{α : Fin 12} |α⟩` and readout ancilla `A_2 = |0⟩`:
    (i) Tracing out `A_1` after controlled `C_2^{ij}` yields Eq. (A2) `(1/6) ∑_{p : Fin 6} C_2^p ρ_1 (C_2^p)ᴴ`;
    (ii) Controlled-SWAP with `A_2` and tracing out `A_1` yields Eq. (A3)
         `ρ_3' = (1/12) ∑_{α : Fin 12} S_{0, k(α)} (C_2^{p(α)} ρ_1 (C_2^{p(α)})ᴴ ⊗ |0⟩⟨0|) S_{0, k(α)}ᴴ`;
    (iii) Measuring `σ_z^{(0)} ⊗ I` on `A_2` yields Eq. (A4) exact Pauli-`Z` average
          `m = (1/12) ∑_{α : Fin 12} Tr(M_{k(α)} C_2^{p(α)} ρ_1 (C_2^{p(α)})ᴴ)`.
* **`S_4`-Permutation Invariance by Uniform Subset Reindexing (`s4_stochastic_qcnn_permutation_invariance`)**:
  - For any `S_4`-equivariant first layer `C_1` (`P_π C_1 P_πᴴ = C_1`) and covariant symmetric
    two-qubit layer `C_2` (`P_π C_2(i, j) P_πᴴ = C_2(π i, π j)` and `C_2(j, i) = C_2(i, j)`),
    with covariant local observables `P_π M(k) P_πᴴ = M(π k)`, reindexing the 12 ordered choices
    `{ (i, j, k) | i < j ∧ (k = i ∨ k = j) }` (equivalently the 12 ordered pairs `(k, ℓ)` with
    `k ≠ ℓ`!) proves exact `S_4`-invariance `m(P_π ρ P_πᴴ) = m(ρ)` for every `π ∈ Equiv.Perm (Fin 4)`.
* **Pooling Branch Counts under Halving & Constant-Drop Schedules (Eq. (13), §II.C.3, pp. 6–7)**
  (`eq13_pooling_branch_counts_and_scaling`):
  - Exact Eq. (13) halving count `P_half(r) = ∏_{t=0}^{r-1} C(2^{r-t}, 2^{r-t-1})`:
    `P_half(1) = 2`, `P_half(2) = 12` (and `24` with controlled-rotation direction choices, Fig. 4),
    `P_half(3) = 840`;
  - Exponential lower bound `2 ^ (2 ^ r - 1) ≤ P_half(r)` for all `r ≥ 1` (confirming exponential
    scaling in `n = 2^r`, p. 6);
  - Polynomial upper bound for constant-drop pooling (`k` rounds dropping `m` qubits each):
    `P_const(n, m, k) ≤ n ^ (k * m)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.PermEQCNN24

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Eq. (2) Equivariance & 4×4 Spatial Embedding Symmetries (Eqs. (3)–(12), e001) -/

/-- Natural-order 4×4 pixel vertical reflection Eq. (3): `(r, c) ↦ (r, 3 - c)` on `Fin 16`. -/
def reflNat : Equiv.Perm (Fin 16) where
  toFun k := ⟨4 * (k.1 / 4) + (3 - k.1 % 4), by omega⟩
  invFun k := ⟨4 * (k.1 / 4) + (3 - k.1 % 4), by omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv k := by ext; dsimp; omega

/-- Index-reversal involution Eq. (4) / Eq. (8): `k ↦ 15 - k` on `Fin 16`. -/
def rev16 : Equiv.Perm (Fin 16) where
  toFun k := ⟨15 - k.1, by omega⟩
  invFun k := ⟨15 - k.1, by omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv k := by ext; dsimp; omega

/-- Pixel-to-qubit embedding bijection `π : Fin 16 ≃ Fin 16` pairing reflected columns into
symmetric index pairs `(k, 15 - k)` (Fig. 2 / Eq. (4)). -/
def reflEmbedFun (k : Fin 16) : Fin 16 :=
  (![0, 1, 4, 5, 8, 9, 12, 13, 14, 15, 10, 11, 6, 7, 2, 3] : Fin 16 → Fin 16) k

def reflEmbedInvFun (k : Fin 16) : Fin 16 :=
  (![0, 1, 14, 15, 2, 3, 12, 13, 4, 5, 10, 11, 6, 7, 8, 9] : Fin 16 → Fin 16) k

/-- The reflection-reordering permutation `π : Equiv.Perm (Fin 16)`. -/
def reflEmbed : Equiv.Perm (Fin 16) where
  toFun := reflEmbedFun
  invFun := reflEmbedInvFun
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- True 90° clockwise quarter-turn `(r, c) ↦ (c, 3 - r)` on the 4×4 pixel grid (`Fin 16`). -/
def rotQuarterCW : Equiv.Perm (Fin 16) where
  toFun k := ⟨4 * (k.1 % 4) + (3 - k.1 / 4), by omega⟩
  invFun k := ⟨4 * (3 - k.1 % 4) + (k.1 / 4), by omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv k := by ext; dsimp; omega

/-- **Eq. (2) Equivariance Criterion, Spatial Embedding Conjugation, & Eq. (8) Erratum (`e001`)**:
(i) **Eq. (2) label invariance**: for any finite index `α`, unitary `R` (`Rᴴ R = 1`), and
    operators `U, M, ρ` with `R * U = U * R` and `R * M = M * R`,
    `Tr(M * (U * (R * ρ * Rᴴ) * Uᴴ)) = Tr(M * (U * ρ * Uᴴ))`;
(ii) **Eqs. (3)–(7) reflection embedding**: `reflEmbed⁻¹ ∘ reflNat ∘ reflEmbed = rev16`, `rev16` is
     an involution, and the pooling subsets `{4..11}`, `{5,6,9,10}`, and `{6,9}` (1-indexed
     `{5..12}`, `{6,7,10,11}`, `{7,10}`) are each closed under `rev16` with non-trivial action;
(iii) **Eq. (8) erratum (`e001`)**: `rev16` is the exact order-2 180° (`π`) half-turn
      `(r, c) ↦ (3 - r, 3 - c)` (`rev16² = 1`, `rev16 0 = 15`), whereas the true 90° (`π/2`)
      quarter-turn `rotQuarterCW` has order 4 (`rotQuarterCW² = rev16 ≠ 1`, `rotQuarterCW 0 = 3 ≠ 15`)
      and maps pixel `4` (1-indexed `5 ∈ {5..12}`) to pixel `2` (1-indexed `3 ∉ {5..12}`), so
      the Fig. 3 pooling subset `{4..11}` is NOT invariant under a `π/2`-rotation;
(iv) **Klein four-group (`ℤ₂ × ℤ₂`) equivariance of Eqs. (9)–(12) & Fig. 3 7th-neighbor edges**:
     `reflNat` and `rev16` commute, preserve both `{4..11}` (Eqs. (9)–(10)) and `{4, 7, 8, 11}`
     (Eqs. (11)–(12)), and `reflNat` maps the row-boundary nearest-neighbor pairs `{3, 4}`, `{7, 8}`,
     `{11, 12}` bijectively to the 7th-neighbor pairs `{0, 7}`, `{4, 11}`, `{8, 15}`. -/
theorem eq2_equivariance_and_spatial_embeddings :
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (R U M ρ : Matrix α α ℂ),
      Rᴴ * R = 1 → R * U = U * R → R * M = M * R →
      Matrix.trace (M * (U * (R * ρ * Rᴴ) * Uᴴ)) = Matrix.trace (M * (U * ρ * Uᴴ))) ∧
    ((∀ k : Fin 16, reflEmbed.symm (reflNat (reflEmbed k)) = rev16 k) ∧
     (∀ k : Fin 16, rev16 (rev16 k) = k) ∧
     (∀ k : Fin 16, (4 ≤ k.1 ∧ k.1 ≤ 11) → (4 ≤ (rev16 k).1 ∧ (rev16 k).1 ≤ 11)) ∧
     (∀ k : Fin 16, (k.1 ∈ ({5, 6, 9, 10} : Finset ℕ)) → ((rev16 k).1 ∈ ({5, 6, 9, 10} : Finset ℕ))) ∧
     (∀ k : Fin 16, (k.1 ∈ ({6, 9} : Finset ℕ)) → ((rev16 k).1 ∈ ({6, 9} : Finset ℕ)))) ∧
    ((∀ k : Fin 16, rotQuarterCW (rotQuarterCW k) = rev16 k) ∧
     (rotQuarterCW ⟨0, by omega⟩ = ⟨3, by omega⟩ ∧ rev16 ⟨0, by omega⟩ = ⟨15, by omega⟩) ∧
     (rotQuarterCW ⟨4, by omega⟩ = ⟨2, by omega⟩)) ∧
    ((∀ k : Fin 16, reflNat (rev16 k) = rev16 (reflNat k)) ∧
     (∀ k : Fin 16, (4 ≤ k.1 ∧ k.1 ≤ 11) → (4 ≤ (reflNat k).1 ∧ (reflNat k).1 ≤ 11)) ∧
     (∀ k : Fin 16, (k.1 ∈ ({4, 7, 8, 11} : Finset ℕ)) →
       (reflNat k).1 ∈ ({4, 7, 8, 11} : Finset ℕ) ∧ (rev16 k).1 ∈ ({4, 7, 8, 11} : Finset ℕ)) ∧
     (reflNat ⟨3, by omega⟩ = ⟨0, by omega⟩ ∧ reflNat ⟨4, by omega⟩ = ⟨7, by omega⟩ ∧
      reflNat ⟨7, by omega⟩ = ⟨4, by omega⟩ ∧ reflNat ⟨8, by omega⟩ = ⟨11, by omega⟩ ∧
      reflNat ⟨11, by omega⟩ = ⟨8, by omega⟩ ∧ reflNat ⟨12, by omega⟩ = ⟨15, by omega⟩)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ _ R U M ρ hR hRU hRM
    have hURH : Rᴴ * Uᴴ = Uᴴ * Rᴴ := by
      have h := congrArg Matrix.conjTranspose hRU
      simpa [Matrix.conjTranspose_mul] using h.symm
    calc Matrix.trace (M * (U * (R * ρ * Rᴴ) * Uᴴ))
        = Matrix.trace ((M * U * R * ρ) * (Rᴴ * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((M * U * R * ρ) * (Uᴴ * Rᴴ)) := by rw [hURH]
      _ = Matrix.trace ((M * U * R * ρ * Uᴴ) * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Rᴴ * (M * U * R * ρ * Uᴴ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Rᴴ * (M * (U * R) * ρ * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Rᴴ * (M * (R * U) * ρ * Uᴴ)) := by rw [← hRU]
      _ = Matrix.trace (Rᴴ * ((M * R) * U * ρ * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Rᴴ * ((R * M) * U * ρ * Uᴴ)) := by rw [← hRM]
      _ = Matrix.trace ((Rᴴ * R) * (M * (U * ρ * Uᴴ))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M * (U * ρ * Uᴴ)) := by rw [hR, Matrix.one_mul]
  · refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, ⟨rfl, rfl⟩, rfl⟩
  · refine ⟨by decide, by decide, by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## Section 2: Appendix A (Eqs. (A1)–(A4)) Controlled Mixture, Partial Trace, & Pauli-Z Readout -/

/-- Uniform superposition density matrix `|Ψ_A1⟩⟨Ψ_A1| = (1/m) J_m` on a selector register `Fin m`. -/
noncomputable def unifSelector (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun _ _ => (1 / (m : ℂ))

/-- Kronecker product `A ⊗ B` of two finite matrices. -/
def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Partial trace over the selector register `α` of an operator on `α × β`. -/
def trLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : α, M (a, b₁) (a, b₂)

/-- Block-diagonal controlled unitary `∑_{a : α} |a⟩⟨a| ⊗ U_a` acting on `α × β`. -/
def ctrlUnitary {α β : Type*} [DecidableEq α] (U : α → Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then U p.1 p.2 q.2 else 0

/-- Single-qubit `|0⟩⟨0|` projector on readout ancilla `A_2`. -/
def ancZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Single-qubit Pauli `Z` on readout ancilla `A_2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma trLeft_ctrlUnitary_unif {m : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (W : Fin m → Matrix γ γ ℂ) (σ : Matrix γ γ ℂ) :
    trLeft (ctrlUnitary W * kron (unifSelector m) σ * (ctrlUnitary W)ᴴ) =
      (1 / (m : ℂ)) • ∑ a : Fin m, W a * σ * (W a)ᴴ := by
  ext b₁ b₂
  simp only [trLeft, ctrlUnitary, kron, unifSelector, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ y : γ, (∑ a' : Fin m, ∑ x : γ,
      (if a = a' then W a b₁ x else 0) * ((1 / (m : ℂ)) * σ x y)) =
      (1 / (m : ℂ)) * ∑ x : γ, W a b₁ x * σ x y := by
    intro y
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · intro a' _ hne; simp [Ne.symm hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  · intro a'' _ hne; simp [Ne.symm hne]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Appendix A (Eqs. (A1)–(A4)) Controlled Mixture, Partial Trace, & Pauli-`Z` Readout**:
For any selector dimension `m : ℕ`, finite target Hilbert space `β`, family of branch unitaries
`V : Fin m → Matrix β β ℂ`, ancilla-swap unitaries `S : Fin m → Matrix (β × Fin 2) (β × Fin 2) ℂ`,
and local target observables `M : Fin m → Matrix β β ℂ` satisfying the swap-readout relation
`S aᴴ * kron 1 pauliZ * S a = kron (M a) 1` (Eq. (A4)):
(i) Tracing out `A_1` after `ctrlUnitary V` applied to `|Ψ_{A1}⟩⟨Ψ_{A1}| ⊗ ρ₁` produces the exact
    uniform classical mixture `(1/m) ∑_{a : Fin m} V a * ρ₁ * (V a)ᴴ` (Eqs. (A2)/(A3));
(ii) Applying controlled `S_a (V_a ⊗ I_2)` to `|Ψ_{A1}⟩⟨Ψ_{A1}| ⊗ (ρ₁ ⊗ |0⟩⟨0|)` and tracing out
     `A_1` yields the exact Eq. (A3) state
     `ρ₃' = (1/m) ∑_a S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero * (S a)ᴴ`;
(iii) Measuring `I_β ⊗ σ_z` on `A_2` yields the exact Eq. (A4) average
      `Tr(ρ₃' * kron 1 pauliZ) = (1/m) ∑_a Tr(M a * (V a * ρ₁ * (V a)ᴴ))`. -/
theorem appendixA_controlled_mixture_and_readout {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (V : Fin m → Matrix β β ℂ)
    (S : Fin m → Matrix (β × Fin 2) (β × Fin 2) ℂ)
    (M : Fin m → Matrix β β ℂ)
    (hswap : ∀ a : Fin m, (S a)ᴴ * kron (1 : Matrix β β ℂ) pauliZ * S a = kron (M a) 1)
    (ρ₁ : Matrix β β ℂ) :
    (trLeft (ctrlUnitary V * kron (unifSelector m) ρ₁ * (ctrlUnitary V)ᴴ) =
      (1 / (m : ℂ)) • ∑ a : Fin m, V a * ρ₁ * (V a)ᴴ) ∧
    (let ρ₃' := trLeft (ctrlUnitary (fun a => S a * kron (V a) 1) *
        kron (unifSelector m) (kron ρ₁ ancZero) *
        (ctrlUnitary (fun a => S a * kron (V a) 1))ᴴ)
     ρ₃' = (1 / (m : ℂ)) • ∑ a : Fin m, S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero * (S a)ᴴ ∧
     Matrix.trace (ρ₃' * kron (1 : Matrix β β ℂ) pauliZ) =
       (1 / (m : ℂ)) * ∑ a : Fin m, Matrix.trace (M a * (V a * ρ₁ * (V a)ᴴ))) := by
  have hpart1 := trLeft_ctrlUnitary_unif V ρ₁
  have hkron_mul : ∀ (A₁ A₂ : Matrix β β ℂ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ),
      kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
    intro A₁ A₂ B₁ B₂
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [kron, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hkron_conj : ∀ (A : Matrix β β ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      (kron A B)ᴴ = kron Aᴴ Bᴴ := by
    intro A B; ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp [kron, Matrix.conjTranspose_apply]
  have hρ3 : trLeft (ctrlUnitary (fun a => S a * kron (V a) 1) *
      kron (unifSelector m) (kron ρ₁ ancZero) *
      (ctrlUnitary (fun a => S a * kron (V a) 1))ᴴ) =
      (1 / (m : ℂ)) • ∑ a : Fin m, S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero * (S a)ᴴ := by
    rw [trLeft_ctrlUnitary_unif]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_mul, hkron_conj, Matrix.conjTranspose_one]
    calc S a * kron (V a) 1 * kron ρ₁ ancZero * (kron (V a)ᴴ 1 * (S a)ᴴ)
        = S a * (kron (V a) 1 * kron ρ₁ ancZero * kron (V a)ᴴ 1) * (S a)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero * (S a)ᴴ := by
            rw [hkron_mul, hkron_mul, Matrix.one_mul, Matrix.mul_one]
  have hkron_trace : ∀ (A : Matrix β β ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace (kron A B) = Matrix.trace A * Matrix.trace B := by
    intro A B
    simp only [Matrix.trace, Matrix.diag, kron, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  have htr_anc : Matrix.trace ancZero = 1 := by
    simp [ancZero, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hreadout : Matrix.trace (
      ((1 / (m : ℂ)) • ∑ a : Fin m, S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero * (S a)ᴴ) *
        kron (1 : Matrix β β ℂ) pauliZ) =
      (1 / (m : ℂ)) * ∑ a : Fin m, Matrix.trace (M a * (V a * ρ₁ * (V a)ᴴ)) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    calc Matrix.trace (S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero * (S a)ᴴ * kron 1 pauliZ)
        = Matrix.trace ((S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero) * ((S a)ᴴ * kron 1 pauliZ)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((S a)ᴴ * kron 1 pauliZ) * (S a * kron (V a * ρ₁ * (V a)ᴴ) ancZero)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((S a)ᴴ * kron 1 pauliZ * S a) * kron (V a * ρ₁ * (V a)ᴴ) ancZero) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (kron (M a) 1 * kron (V a * ρ₁ * (V a)ᴴ) ancZero) := by rw [hswap a]
      _ = Matrix.trace (kron (M a * (V a * ρ₁ * (V a)ᴴ)) ancZero) := by
            rw [hkron_mul, Matrix.one_mul]
      _ = Matrix.trace (M a * (V a * ρ₁ * (V a)ᴴ)) * Matrix.trace ancZero := hkron_trace _ _
      _ = Matrix.trace (M a * (V a * ρ₁ * (V a)ᴴ)) := by rw [htr_anc, mul_one]
  refine ⟨hpart1, ?_⟩
  dsimp only
  refine ⟨hρ3, ?_⟩
  rw [hρ3]
  exact hreadout

/-! ## Section 3: S_4-Permutation Invariance via Uniform Subset Reindexing -/

/-- The 12 ordered choices `(k, ℓ) ∈ Fin 4 × Fin 4` with `k ≠ ℓ`: choosing an unordered surviving
pair `{k, ℓ}` (6 choices) together with the measured output qubit `k ∈ {k, ℓ}` (2 choices). -/
def branches4 : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

private lemma branches4_card : branches4.card = 12 := by
  have hdisj : Disjoint branches4 (Finset.image (fun i : Fin 4 => (i, i)) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [branches4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hp hq
    rcases hq with ⟨i, _, rfl⟩
    exact hp rfl
  have hunion : branches4 ∪ Finset.image (fun i : Fin 4 => (i, i)) Finset.univ = Finset.univ := by
    ext ⟨a, b⟩
    simp only [branches4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq, iff_true]
    by_cases h : a = b
    · right; exact ⟨a, rfl, h⟩
    · left; exact h
  have hcard_union : branches4.card +
      (Finset.image (fun i : Fin 4 => (i, i)) Finset.univ).card = 16 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hdiag : (Finset.image (fun i : Fin 4 => (i, i)) Finset.univ).card = 4 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  omega

/-- **Exact `S_4`-Permutation Invariance of the Stochastic `S_4`-EQCNN Readout**:
There are exactly `12` branches in `branches4`, and for any unitary `S_4`-representation
`P : Equiv.Perm (Fin 4) → Matrix β β ℂ`, any `S_4`-equivariant first convolutional layer `C₁`,
any symmetric covariant shared two-qubit convolutional layer `C₂ : Fin 4 → Fin 4 → Matrix β β ℂ`
(`C₂ i j = C₂ j i` and `P π * C₂ i j * (P π)ᴴ = C₂ (π i) (π j)`), and covariant single-qubit
readout observables `M : Fin 4 → Matrix β β ℂ` (`P π * M k * (P π)ᴴ = M (π k)`), the 12-branch
average Eq. (A4) readout
`m(ρ) = (1/12) ∑_{(k, ℓ) ∈ branches4} Tr(M k * (C₂ k ℓ * (C₁ * ρ * C₁ᴴ) * (C₂ k ℓ)ᴴ))`
is strictly `S_4`-invariant: `m(P π * ρ * (P π)ᴴ) = m(ρ)` for every `π ∈ Equiv.Perm (Fin 4)`. -/
theorem s4_stochastic_qcnn_permutation_invariance {β : Type*} [Fintype β] [DecidableEq β]
    (P : Equiv.Perm (Fin 4) → Matrix β β ℂ)
    (hP_unit : ∀ π, (P π)ᴴ * P π = 1)
    (C₁ : Matrix β β ℂ)
    (hC₁ : ∀ π, P π * C₁ = C₁ * P π)
    (C₂ : Fin 4 → Fin 4 → Matrix β β ℂ)
    (hC₂_cov : ∀ π i j, P π * C₂ i j = C₂ (π i) (π j) * P π)
    (M : Fin 4 → Matrix β β ℂ)
    (hM_cov : ∀ π k, P π * M k = M (π k) * P π)
    (ρ : Matrix β β ℂ) (π : Equiv.Perm (Fin 4)) :
    branches4.card = 12 ∧
    (1 / (12 : ℂ)) * ∑ p ∈ branches4,
        Matrix.trace (M p.1 * (C₂ p.1 p.2 * (C₁ * (P π * ρ * (P π)ᴴ) * C₁ᴴ) * (C₂ p.1 p.2)ᴴ)) =
      (1 / (12 : ℂ)) * ∑ p ∈ branches4,
        Matrix.trace (M p.1 * (C₂ p.1 p.2 * (C₁ * ρ * C₁ᴴ) * (C₂ p.1 p.2)ᴴ)) := by
  refine ⟨branches4_card, ?_⟩
  refine congrArg ((1 / (12 : ℂ)) * ·) ?_
  -- Termwise conjugation pulls P π⁻¹ across C₁, C₂, and M onto the indices
  have hterm : ∀ p : Fin 4 × Fin 4,
      Matrix.trace (M p.1 * (C₂ p.1 p.2 * (C₁ * (P π * ρ * (P π)ᴴ) * C₁ᴴ) * (C₂ p.1 p.2)ᴴ)) =
      Matrix.trace (M (π.symm p.1) *
        (C₂ (π.symm p.1) (π.symm p.2) * (C₁ * ρ * C₁ᴴ) * (C₂ (π.symm p.1) (π.symm p.2))ᴴ)) := by
    intro ⟨k, ℓ⟩
    set k' := π.symm k
    set ℓ' := π.symm ℓ
    have hk : π k' = k := π.apply_symm_apply k
    have hℓ : π ℓ' = ℓ := π.apply_symm_apply ℓ
    have hC1H : (P π)ᴴ * C₁ᴴ = C₁ᴴ * (P π)ᴴ := by
      have h := congrArg Matrix.conjTranspose (hC₁ π)
      simpa [Matrix.conjTranspose_mul] using h.symm
    have hC2_eq : P π * C₂ k' ℓ' = C₂ k ℓ * P π := by simpa [hk, hℓ] using hC₂_cov π k' ℓ'
    have hC2H : (P π)ᴴ * (C₂ k ℓ)ᴴ = (C₂ k' ℓ')ᴴ * (P π)ᴴ := by
      have h := congrArg Matrix.conjTranspose hC2_eq
      simpa [Matrix.conjTranspose_mul] using h.symm
    have hM_eq : P π * M k' = M k * P π := by simpa [hk] using hM_cov π k'
    calc Matrix.trace (M k * (C₂ k ℓ * (C₁ * (P π * ρ * (P π)ᴴ) * C₁ᴴ) * (C₂ k ℓ)ᴴ))
        = Matrix.trace (M k * C₂ k ℓ * (C₁ * P π) * ρ * ((P π)ᴴ * C₁ᴴ) * (C₂ k ℓ)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M k * C₂ k ℓ * (P π * C₁) * ρ * (C₁ᴴ * (P π)ᴴ) * (C₂ k ℓ)ᴴ) := by
            rw [← hC₁ π, hC1H]
      _ = Matrix.trace (M k * (C₂ k ℓ * P π) * C₁ * ρ * C₁ᴴ * ((P π)ᴴ * (C₂ k ℓ)ᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M k * (P π * C₂ k' ℓ') * C₁ * ρ * C₁ᴴ * ((C₂ k' ℓ')ᴴ * (P π)ᴴ)) := by
            rw [← hC2_eq, hC2H]
      _ = Matrix.trace ((M k * P π) * C₂ k' ℓ' * C₁ * ρ * C₁ᴴ * (C₂ k' ℓ')ᴴ * (P π)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((P π * M k') * C₂ k' ℓ' * C₁ * ρ * C₁ᴴ * (C₂ k' ℓ')ᴴ * (P π)ᴴ) := by
            rw [← hM_eq]
      _ = Matrix.trace ((P π)ᴴ * (P π * M k' * C₂ k' ℓ' * C₁ * ρ * C₁ᴴ * (C₂ k' ℓ')ᴴ)) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (((P π)ᴴ * P π) * (M k' * (C₂ k' ℓ' * (C₁ * ρ * C₁ᴴ) * (C₂ k' ℓ')ᴴ))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M k' * (C₂ k' ℓ' * (C₁ * ρ * C₁ᴴ) * (C₂ k' ℓ')ᴴ)) := by
            rw [hP_unit π, Matrix.one_mul]
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  refine Finset.sum_bij (fun p _ => (π.symm p.1, π.symm p.2)) ?_ ?_ ?_ ?_
  · intro ⟨k, ℓ⟩ hp
    simp only [branches4, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro hEq; exact hp (π.symm.injective hEq)
  · intro ⟨k₁, ℓ₁⟩ _ ⟨k₂, ℓ₂⟩ _ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    exact Prod.ext (π.symm.injective h1) (π.symm.injective h2)
  · intro ⟨k', ℓ'⟩ hp
    refine ⟨(π k', π ℓ'), ?_, by simp⟩
    simp only [branches4, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro hEq; exact hp (π.injective hEq)
  · intro _ _; rfl

/-! ## Section 4: Pooling Branch Counts under Halving & Constant-Drop Schedules (Eq. (13)) -/

/-- Exact number of pooling-branch QCNNs `P_half(r) = ∏_{t=0}^{r-1} C(2^{r-t}, 2^{r-t-1})`
for `n = 2^r` qubits under the halving pooling schedule (Eq. (13)). -/
def halvingBranches : ℕ → ℕ
  | 0 => 1
  | r + 1 => Nat.choose (2 ^ (r + 1)) (2 ^ r) * halvingBranches r

/-- Exact number of pooling-branch QCNNs under the constant-drop schedule (`k` pooling layers,
dropping `m` qubits at each step starting from `n` qubits, p. 6). -/
def constDropBranches (n m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.choose (n - k * m) m * constDropBranches n m k

/-- **Eq. (13) Pooling Branch Counts, Exponential Scaling, & Constant-Drop Polynomial Bound**:
(i) Exact concrete counts: `halvingBranches 1 = 2`, `halvingBranches 2 = 12` (and `2 * 12 = 24`
    when ordered two-qubit pooling control/target orientation is included, Fig. 4 / p. 6),
    `halvingBranches 3 = 840`;
(ii) Exponential lower bound in `n = 2^r`: `2 ^ (2 ^ r - 1) ≤ halvingBranches r` for every `r ≥ 1`;
(iii) Polynomial upper bound under constant-drop pooling (p. 6): for all `n, m, k : ℕ`,
      `constDropBranches n m k ≤ n ^ (k * m)`. -/
theorem eq13_pooling_branch_counts_and_scaling :
    (halvingBranches 1 = 2 ∧ halvingBranches 2 = 12 ∧ 2 * halvingBranches 2 = 24 ∧
     halvingBranches 3 = 840) ∧
    (∀ r : ℕ, 1 ≤ r → 2 ^ (2 ^ r - 1) ≤ halvingBranches r) ∧
    (∀ n m k : ℕ, constDropBranches n m k ≤ n ^ (k * m)) := by
  have hvals : halvingBranches 1 = 2 ∧ halvingBranches 2 = 12 ∧ 2 * halvingBranches 2 = 24 ∧
      halvingBranches 3 = 840 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hchoose_ge : ∀ a : ℕ, 1 ≤ a → 2 ^ a ≤ Nat.choose (2 * a) a := by
    intro a ha
    induction a with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ j =>
        have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
        have hih := ih hk
        -- Use exact central-binomial identity: (j + 2) * C(2j + 4, j + 2) = 2 * (2j + 3) * C(2j + 2, j + 1)
        have hrel : (j + 2) * Nat.choose (2 * (j + 2)) (j + 2) =
            2 * (2 * j + 3) * Nat.choose (2 * (j + 1)) (j + 1) := by
          have h1 : (j + 2) * Nat.choose (2 * j + 4) (j + 2) =
              (2 * j + 4) * Nat.choose (2 * j + 3) (j + 1) := by
            have h := Nat.add_one_mul_choose_eq (2 * j + 3) (j + 1)
            linarith
          have h2 : (j + 2) * Nat.choose (2 * j + 3) (j + 1) =
              (2 * j + 3) * Nat.choose (2 * j + 2) (j + 1) := by
            have hsym : Nat.choose (2 * j + 2) (j + 1) * (2 * j + 3) =
                Nat.choose (2 * j + 3) (j + 2) * (j + 2) := by
              have h3 := Nat.add_one_mul_choose_eq (2 * j + 2) (j + 1)
              linarith
            have hcsym : Nat.choose (2 * j + 3) (j + 2) = Nat.choose (2 * j + 3) (j + 1) := by
              have h := Nat.choose_symm (show j + 1 ≤ 2 * j + 3 by omega)
              simpa [show 2 * j + 3 - (j + 1) = j + 2 by omega] using h
            rw [hcsym] at hsym
            linarith
          have hstep : (j + 2) * ((j + 2) * Nat.choose (2 * j + 4) (j + 2)) =
              (j + 2) * (2 * (2 * j + 3) * Nat.choose (2 * j + 2) (j + 1)) := by
            calc (j + 2) * ((j + 2) * Nat.choose (2 * j + 4) (j + 2))
                = (j + 2) * ((2 * j + 4) * Nat.choose (2 * j + 3) (j + 1)) := by rw [h1]
              _ = (2 * j + 4) * ((j + 2) * Nat.choose (2 * j + 3) (j + 1)) := by ring
              _ = (2 * j + 4) * ((2 * j + 3) * Nat.choose (2 * j + 2) (j + 1)) := by rw [h2]
              _ = (j + 2) * (2 * (2 * j + 3) * Nat.choose (2 * j + 2) (j + 1)) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 2) hstep
        have hstep2 : 2 * Nat.choose (2 * (j + 1)) (j + 1) ≤ Nat.choose (2 * (j + 2)) (j + 2) := by
          have hmul_le : (j + 2) * (2 * Nat.choose (2 * (j + 1)) (j + 1)) ≤
              (j + 2) * Nat.choose (2 * (j + 2)) (j + 2) := by
            rw [hrel]
            have hcoef : (j + 2) * 2 ≤ 2 * (2 * j + 3) := by omega
            calc (j + 2) * (2 * Nat.choose (2 * (j + 1)) (j + 1))
                = ((j + 2) * 2) * Nat.choose (2 * (j + 1)) (j + 1) := by ring
              _ ≤ (2 * (2 * j + 3)) * Nat.choose (2 * (j + 1)) (j + 1) :=
                  Nat.mul_le_mul_right _ hcoef
          exact Nat.le_of_mul_le_mul_left hmul_le (by omega : 0 < j + 2)
        calc 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
          _ ≤ 2 * Nat.choose (2 * (j + 1)) (j + 1) := Nat.mul_le_mul_left 2 hih
          _ ≤ Nat.choose (2 * (j + 2)) (j + 2) := hstep2
  have hexp : ∀ r : ℕ, 1 ≤ r → 2 ^ (2 ^ r - 1) ≤ halvingBranches r := by
    intro r hr
    induction r with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ j =>
        have hih := ih (Nat.succ_le_succ (Nat.zero_le j))
        have hpow_pos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hcb : 2 ^ (2 ^ (j + 1)) ≤ Nat.choose (2 ^ (j + 2)) (2 ^ (j + 1)) := by
          simpa [pow_succ, mul_comm] using hchoose_ge (2 ^ (j + 1)) hpow_pos
        have hexp_eq : 2 ^ (j + 2) - 1 = 2 ^ (j + 1) + (2 ^ (j + 1) - 1) := by
          have : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
          omega
        rw [halvingBranches, hexp_eq, pow_add]
        exact Nat.mul_le_mul hcb hih
  have hchoose_pow : ∀ (a b : ℕ), Nat.choose a b ≤ a ^ b := by
    intro a b
    induction b generalizing a with
    | zero => simp
    | succ b ih =>
      cases a with
      | zero => simp
      | succ a =>
        have h1 : (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
          have h := Nat.add_one_mul_choose_eq a b
          linarith
        have h2 : Nat.choose (a + 1) (b + 1) ≤ (a + 1) * Nat.choose a b := by
          calc Nat.choose (a + 1) (b + 1)
              ≤ (b + 1) * Nat.choose (a + 1) (b + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
            _ = (a + 1) * Nat.choose a b := h1
        calc Nat.choose (a + 1) (b + 1)
            ≤ (a + 1) * Nat.choose a b := h2
          _ ≤ (a + 1) * a ^ b := Nat.mul_le_mul_left _ (ih a)
          _ ≤ (a + 1) * (a + 1) ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) b)
          _ = (a + 1) ^ (b + 1) := by rw [pow_succ']
  have hpoly : ∀ n m k : ℕ, constDropBranches n m k ≤ n ^ (k * m) := by
    intro n m k
    induction k with
    | zero => simp [constDropBranches]
    | succ j ih =>
      rw [constDropBranches]
      have h1 : Nat.choose (n - j * m) m ≤ (n - j * m) ^ m := hchoose_pow _ _
      have h2 : (n - j * m) ^ m ≤ n ^ m := Nat.pow_le_pow_left (Nat.sub_le _ _) m
      have hstep : Nat.choose (n - j * m) m ≤ n ^ m := le_trans h1 h2
      calc Nat.choose (n - j * m) m * constDropBranches n m j
          ≤ n ^ m * n ^ (j * m) := Nat.mul_le_mul hstep ih
        _ = n ^ ((j + 1) * m) := by rw [← pow_add]; congr 1; ring
  exact ⟨hvals, hexp, hpoly⟩

end QatlibQuantumMachineLearning.Papers.PermEQCNN24
