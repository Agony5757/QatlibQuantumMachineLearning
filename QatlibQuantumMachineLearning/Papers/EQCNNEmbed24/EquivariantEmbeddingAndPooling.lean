module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The Role of Data Embedding in Equivariant Quantum Convolutional Neural Networks:
# Invariant Readout, Partial-Trace Symmetry Reduction, Basis-Permuted Amplitude Embeddings, and Simultaneous Compatibility

Formalization of the mathematical and quantum-circuit results of:
* Sreetama Das, Stefano Martina, and Filippo Caruso,
  "The role of data embedding in equivariant quantum convolutional neural networks",
  arXiv:2312.13250v2 (2024).

Covers:
* **Section II.B Eqs. (1)–(3) & Pooling Partial Trace (pp. 3–4)**:
  - Commuting layers and observables (`[R(g), U] = 0`, `[R(g), M] = 0`) imply `[R(g), Uᴴ M U] = 0`
    (Eq. (2)) and exact label-invariant readout `Tr(M (U (R(g) ρ R(g)ᴴ) Uᴴ)) = Tr(M (U ρ Uᴴ))`
    (Eq. (1)) for every state `ρ`;
  - Exact partial-trace equivariance under factorized representations `R_A ⊗ R_B`:
    `Tr_B((R_A ⊗ R_B) ρ (R_A ⊗ R_B)ᴴ) = R_A (Tr_B ρ) R_Aᴴ`, and collapse to the trivial
    representation `I` when `R_A = I` (as in AE 2 after tracing out the odd-indexed qubits);
  - **Confirmed Erratum `e001`** (Eq. (3), p. 3): Eq. (3) states that `(U, M)` forms an EQNN
    *"if and only if"* `[R(g), U] = 0` and `[R(g), M] = 0`; in fact Eq. (3) is sufficient for
    Eq. (2) but not necessary, witnessed on 1 qubit by `R = X`, `U = H` (Hadamard), `M = Z`
    (`Uᴴ M U = X` commutes with `R = X`, yet `[X, H] ≠ 0` and `[X, Z] ≠ 0`).
* **Section II.C & Section III Eqs. (6)–(14) (pp. 4–6)**:
  - Standard amplitude embedding of `2^{n₁} × 2^{n₂}` images: vertical reflection acts by
    `I_{2^{n₁}} ⊗ X^{⊗ n₂}` (Eqs. (9)–(10)) and 180° rotation acts by `X^{⊗(n₁ + n₂)}` (Eq. (11));
  - **Basis-Permuted AE 1 (Eqs. (12)–(13)) & Simultaneous Compatibility**: explicit involution
    permutation `A₁` (transversal CNOT `(r, c) ↦ (r ⊕ c, c)`) on square `2^m × 2^m` images
    simultaneously satisfies `A₁ R_ref A₁ᴴ = R_rot = X^{⊗2m}` AND `A₁ R_rot A₁ᴴ = R_ref = I^{⊗m} ⊗ X^{⊗m}`;
    moreover, any invertible `A` satisfying `A R_ref A⁻¹ = R_rot` satisfies `A⁻¹ R_rot A = R_ref`;
  - **Basis-Permuted AE 2 (Eq. (14)) & Simultaneous Incompatibility**: explicit basis permutations
    `A_ref` (bit-interleaving) and `A_rot = A_ref A₁` intertwine `R_ref` and `R_rot` respectively
    to the alternating Pauli-X operator `I_1 ⊗ X_2 ⊗ … ⊗ I_{2m-1} ⊗ X_{2m}`, while for every
    `m ≥ 1` no single invertible matrix `A` can simultaneously map both `R_ref` and `R_rot` to the
    same target operator (since `R_ref ≠ R_rot`);
  - **Confirmed Erratum `e002`** (Eqs. (7)–(8), p. 5): constructing `A = N M⁻¹` from arbitrary
    eigenvector matrices `M, N` of `R(g), R'(g)` preserves similarity `A R A⁻¹ = R'` but does
    not in general yield a basis-permutation matrix (explicit 2-qubit witness for `R = I ⊗ X`,
    `R' = X ⊗ X` where `N M⁻¹` has entries `A 0 2 = 1/2` and `A 1 3 = -1`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.EQCNNEmbed24

open scoped BigOperators Matrix
open Matrix

/-! ## Section 1: Equivariant Readout & Partial-Trace Reduction (Eqs. (1)–(3)) -/

/-- Partial trace over the second subsystem `β` of an operator `ρ` on `α × β`. -/
def partialTraceB {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ∑ b : β, ρ (i, b) (j, b)

/-- Kronecker (tensor) product matrix `(A ⊗ B) ((i, k), (j, l)) = A i j * B k l`. -/
def kronMat {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- **Invariant Readout from Commuting Layers and Observables (Eqs. (1)–(3))**:
For any unitary representation operator `R` (`Rᴴ * R = 1`), any operator `U` commuting with `R`
(`R * U = U * R`), and any observable `M` commuting with `R` (`R * M = M * R`):
(i) The Heisenberg-evolved observable `Uᴴ * M * U` commutes with `R` (Eq. (2));
(ii) For every density operator `ρ`, the readout expectation is strictly group-invariant (Eq. (1)):
     `Tr(M * (U * (R * ρ * Rᴴ) * Uᴴ)) = Tr(M * (U * ρ * Uᴴ))`. -/
theorem eq1_eq2_eq3_invariant_readout {α : Type*} [Fintype α] [DecidableEq α]
    (R U M ρ : Matrix α α ℂ)
    (hR : Rᴴ * R = 1) (hR' : R * Rᴴ = 1) (hRU : R * U = U * R) (hRM : R * M = M * R) :
    R * (Uᴴ * M * U) = (Uᴴ * M * U) * R ∧
    Matrix.trace (M * (U * (R * ρ * Rᴴ) * Uᴴ)) = Matrix.trace (M * (U * ρ * Uᴴ)) := by
  have hRUdag : R * Uᴴ = Uᴴ * R := by
    have h1 : Uᴴ * Rᴴ = Rᴴ * Uᴴ := by
      have := congrArg Matrix.conjTranspose hRU
      simpa [Matrix.conjTranspose_mul] using this
    calc R * Uᴴ = R * Uᴴ * 1 := by simp
      _ = R * Uᴴ * (Rᴴ * R) := by rw [hR]
      _ = R * (Uᴴ * Rᴴ) * R := by simp [Matrix.mul_assoc]
      _ = R * (Rᴴ * Uᴴ) * R := by rw [h1]
      _ = (R * Rᴴ) * Uᴴ * R := by simp [Matrix.mul_assoc]
      _ = 1 * Uᴴ * R := by rw [hR']
      _ = Uᴴ * R := by simp
  have hEq2 : R * (Uᴴ * M * U) = (Uᴴ * M * U) * R := by
    calc R * (Uᴴ * M * U) = (R * Uᴴ) * M * U := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * R) * M * U := by rw [hRUdag]
      _ = Uᴴ * (R * M) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (M * R) * U := by rw [hRM]
      _ = Uᴴ * M * (R * U) := by simp [Matrix.mul_assoc]
      _ = Uᴴ * M * (U * R) := by rw [hRU]
      _ = (Uᴴ * M * U) * R := by simp [Matrix.mul_assoc]
  refine ⟨hEq2, ?_⟩
  calc Matrix.trace (M * (U * (R * ρ * Rᴴ) * Uᴴ))
      = Matrix.trace ((M * U * R) * (ρ * Rᴴ * Uᴴ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((R * (M * U)) * (ρ * Rᴴ * Uᴴ)) := by
        have h : M * U * R = R * (M * U) := by
          calc M * U * R = M * (U * R) := by simp [Matrix.mul_assoc]
            _ = M * (R * U) := by rw [← hRU]
            _ = (M * R) * U := by simp [Matrix.mul_assoc]
            _ = (R * M) * U := by rw [← hRM]
            _ = R * (M * U) := by simp [Matrix.mul_assoc]
        rw [h]
    _ = Matrix.trace (R * (M * U * ρ * Rᴴ * Uᴴ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((M * U * ρ * Rᴴ * Uᴴ) * R) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (M * U * ρ * (Rᴴ * (Uᴴ * R))) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (M * U * ρ * (Rᴴ * (R * Uᴴ))) := by rw [← hRUdag]
    _ = Matrix.trace (M * U * ρ * ((Rᴴ * R) * Uᴴ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (M * (U * ρ * Uᴴ)) := by rw [hR]; simp [Matrix.mul_assoc]

/-- **Partial-Trace Equivariance & Trivialization under Pooling (Section II.B & III)**:
For any bipartite register `α × β`, density operator `ρ`, kept-register operator `R_A`, and
unitary traced-out symmetry `R_B` (`R_Bᴴ * R_B = 1`):
(i) `Tr_B((R_A ⊗ R_B) ρ (R_A ⊗ R_B)ᴴ) = R_A * (Tr_B ρ) * R_Aᴴ`;
(ii) When `R_A = 1` (e.g., tracing out all `X`-acted qubits in AE 2), the reduced state is
     strictly invariant: `Tr_B((1 ⊗ R_B) ρ (1 ⊗ R_B)ᴴ) = Tr_B ρ`. -/
theorem partialTraceB_factorized_symmetry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (R_A : Matrix α α ℂ) (R_B : Matrix β β ℂ) (hRB : R_Bᴴ * R_B = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (kronMat R_A R_B * ρ * (kronMat R_A R_B)ᴴ) =
      R_A * partialTraceB ρ * R_Aᴴ ∧
    (R_A = 1 → partialTraceB (kronMat R_A R_B * ρ * (kronMat R_A R_B)ᴴ) = partialTraceB ρ) := by
  have hmain : partialTraceB (kronMat R_A R_B * ρ * (kronMat R_A R_B)ᴴ) =
      R_A * partialTraceB ρ * R_Aᴴ := by
    ext i j
    unfold partialTraceB kronMat
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_mul]
    have hB : ∀ b₁ b₂ : β, ∑ b : β, R_B b b₁ * star (R_B b b₂) = if b₂ = b₁ then 1 else 0 := by
      intro b₁ b₂
      have h := congrFun (congrFun hRB b₂) b₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      calc ∑ b : β, R_B b b₁ * star (R_B b b₂)
          = ∑ b : β, star (R_B b b₂) * R_B b b₁ :=
              Finset.sum_congr rfl (fun b _ => mul_comm _ _)
        _ = if b₂ = b₁ then 1 else 0 := h
    calc ∑ b : β, ∑ a₂ : α, ∑ b₂ : β,
          (∑ a₁ : α, ∑ b₁ : β, R_A i a₁ * R_B b b₁ * ρ (a₁, b₁) (a₂, b₂)) *
            (star (R_B b b₂) * star (R_A j a₂))
        = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
            R_A i a₁ * ρ (a₁, b₁) (a₂, b₂) * star (R_A j a₂) *
              (∑ b : β, R_B b b₁ * star (R_B b b₂)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans (∑ a₂ : α, ∑ b : β, ∑ b₂ : β, ∑ a₁ : α, ∑ b₁ : β,
              R_A i a₁ * R_B b b₁ * ρ (a₁, b₁) (a₂, b₂) * (star (R_B b b₂) * star (R_A j a₂)))
          · rfl
          · trans (∑ a₁ : α, ∑ a₂ : α, ∑ b : β, ∑ b₂ : β, ∑ b₁ : β,
                R_A i a₁ * R_B b b₁ * ρ (a₁, b₁) (a₂, b₂) * (star (R_B b b₂) * star (R_A j a₂)))
            · rw [Finset.sum_comm]
              trans (∑ a₂ : α, ∑ a₁ : α, ∑ b : β, ∑ b₂ : β, ∑ b₁ : β,
                  R_A i a₁ * R_B b b₁ * ρ (a₁, b₁) (a₂, b₂) * (star (R_B b b₂) * star (R_A j a₂)))
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro a₂ _
                trans (∑ b : β, ∑ a₁ : α, ∑ b₂ : β, ∑ b₁ : β,
                    R_A i a₁ * R_B b b₁ * ρ (a₁, b₁) (a₂, b₂) * (star (R_B b b₂) * star (R_A j a₂)))
                · apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
                · exact Finset.sum_comm
              · exact Finset.sum_comm
            · apply Finset.sum_congr rfl; intro a₁ _
              apply Finset.sum_congr rfl; intro a₂ _
              trans (∑ b : β, ∑ b₁ : β, ∑ b₂ : β,
                  R_A i a₁ * R_B b b₁ * ρ (a₁, b₁) (a₂, b₂) * (star (R_B b b₂) * star (R_A j a₂)))
              · apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro b₁ _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro b₂ _
                apply Finset.sum_congr rfl; intro b _; ring
      _ = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β,
            R_A i a₁ * ρ (a₁, b₁) (a₂, b₁) * star (R_A j a₂) := by
          apply Finset.sum_congr rfl; intro a₁ _
          apply Finset.sum_congr rfl; intro a₂ _
          apply Finset.sum_congr rfl; intro b₁ _
          simp_rw [hB]
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ b₁))
      _ = ∑ a₂ : α, (∑ a₁ : α, R_A i a₁ * ∑ b : β, ρ (a₁, b) (a₂, b)) * star (R_A j a₂) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a₂ _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a₁ _
          rw [Finset.mul_sum, Finset.sum_mul]
  refine ⟨hmain, fun h1 => ?_⟩
  rw [hmain, h1]; simp

/-! ## Section 2: Basis Permutations, Standard AE, AE 1 & AE 2 Intertwining (Eqs. (6)–(14)) -/

/-- Permutation matrix `P_σ` associated with a bijection `σ : α ≃ α`: `(P_σ)_{i, j} = δ_{i, σ j}`,
so `(P_σ v)_{σ j} = v_j` (moves amplitude at basis index `j` to `σ j`). -/
def permMat {α : Type*} [DecidableEq α] (σ : α ≃ α) : Matrix α α ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma permMat_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : α ≃ α) :
    permMat σ * permMat τ = permMat (τ.trans σ) := by
  ext i j
  unfold permMat
  simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp; rfl
  · intro k _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma permMat_conjTranspose {α : Type*} [DecidableEq α] (σ : α ≃ α) :
    (permMat σ)ᴴ = permMat σ.symm := by
  ext i j
  unfold permMat
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : j = σ i
  · subst h; simp
  · have h' : i ≠ σ.symm j := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
    simp [h, h']

private lemma permMat_unitary {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) :
    (permMat σ)ᴴ * permMat σ = 1 ∧ permMat σ * (permMat σ)ᴴ = 1 := by
  have h1 : permMat (Equiv.refl α) = 1 := by
    ext i j; unfold permMat; simp [Matrix.one_apply]; rfl
  rw [permMat_conjTranspose, permMat_mul, permMat_mul]
  constructor
  · simpa [Equiv.self_trans_symm] using h1
  · simpa [Equiv.symm_trans_self] using h1

private lemma permMat_conj_eq {α : Type*} [Fintype α] [DecidableEq α] (A_σ g_σ : α ≃ α) :
    permMat A_σ * permMat g_σ * (permMat A_σ)ᴴ =
      permMat ((A_σ.symm.trans g_σ).trans A_σ) := by
  rw [permMat_conjTranspose, permMat_mul, permMat_mul]
  rfl

/-- Vertical reflection on `2^{n₁} × 2^{n₂}` images: preserves row bits `r`, flips column bits `c`
(Standard AE Eq. (9)–(10): `I^{⊗ n₁} ⊗ X^{⊗ n₂}`). -/
def reflEquiv (n₁ n₂ : ℕ) : ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) where
  toFun p := (p.1, fun j => !(p.2 j))
  invFun p := (p.1, fun j => !(p.2 j))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- 180° rotation on `2^{n₁} × 2^{n₂}` images: flips all row and column bits
(Standard AE Eq. (11): `X^{⊗ (n₁ + n₂)}`). -/
def rotEquiv (n₁ n₂ : ℕ) : ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ ((Fin n₁ → Bool) × (Fin n₂ → Bool)) where
  toFun p := (fun i => !(p.1 i), fun j => !(p.2 j))
  invFun p := (fun i => !(p.1 i), fun j => !(p.2 j))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Explicit AE 1 basis permutation on square `2^m × 2^m` images: transversal CNOT `(r, c) ↦ (r ⊕ c, c)`
(an involution: `ae1Equiv m = (ae1Equiv m).symm`). -/
def ae1Equiv (m : ℕ) : ((Fin m → Bool) × (Fin m → Bool)) ≃ ((Fin m → Bool) × (Fin m → Bool)) where
  toFun p := (fun i => xor (p.1 i) (p.2 i), p.2)
  invFun p := (fun i => xor (p.1 i) (p.2 i), p.2)
  left_inv p := by
    ext i
    · dsimp only; cases p.1 i <;> cases p.2 i <;> rfl
    · rfl
  right_inv p := by
    ext i
    · dsimp only; cases p.1 i <;> cases p.2 i <;> rfl
    · rfl

/-- Bit-interleaving bijection `(Fin m → Bool) × (Fin m → Bool) ≃ (Fin (2 * m) → Bool)`:
even qubit `2i` holds `r i`, odd qubit `2i + 1` holds `c i`. -/
def interleaveEquiv (m : ℕ) : ((Fin m → Bool) × (Fin m → Bool)) ≃ (Fin (2 * m) → Bool) where
  toFun p k := if k.val % 2 = 0 then p.1 ⟨k.val / 2, by omega⟩ else p.2 ⟨k.val / 2, by omega⟩
  invFun f := (fun i => f ⟨2 * i.val, by omega⟩, fun i => f ⟨2 * i.val + 1, by omega⟩)
  left_inv p := by
    ext i
    · simp [show (2 * i.val) % 2 = 0 by omega, show (2 * i.val) / 2 = i.val by omega]
    · simp [show (2 * i.val + 1) / 2 = i.val by omega]
  right_inv f := by
    ext k
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1; ext; simp; omega
    · simp only [h, ↓reduceIte]
      congr 1; ext; simp; omega

/-- Alternating Pauli-X action `I_1 ⊗ X_2 ⊗ … ⊗ I_{2m-1} ⊗ X_{2m}` (Eq. (14)) on `2m` qubits
(flips odd-indexed qubits `k.val % 2 = 1`, leaves even-indexed qubits unchanged). -/
def altXEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin (2 * m) → Bool) where
  toFun f k := if k.val % 2 = 0 then f k else !(f k)
  invFun f k := if k.val % 2 = 0 then f k else !(f k)
  left_inv f := by
    ext k; by_cases h : k.val % 2 = 0 <;> simp [h]
  right_inv f := by
    ext k; by_cases h : k.val % 2 = 0 <;> simp [h]

/-- **Standard AE Symmetry Operators & AE 1 Simultaneous Intertwining (Eqs. (6), (9)–(13))**:
On a square `2^m × 2^m` image (`n = 2m`), let `R_ref = permMat (reflEquiv m m)` (`I^{⊗ m} ⊗ X^{⊗ m}`),
`R_rot = permMat (rotEquiv m m)` (`X^{⊗ 2m}`), and `A₁ = permMat (ae1Equiv m)` (transversal CNOT):
(i) `A₁` is a Hermitian unitary basis-permutation matrix (`A₁ᴴ = A₁`, `A₁ * A₁ = 1`);
(ii) `A₁` **simultaneously** intertwines BOTH reflection and 180° rotation:
     `A₁ * R_ref * A₁ᴴ = R_rot` (Eq. (12)) AND `A₁ * R_rot * A₁ᴴ = R_ref` (Eq. (13));
(iii) For *any* invertible matrix `A` (`A_inv * A = 1`, `A * A_inv = 1`), if
      `A * R_ref * A_inv = R_rot` then automatically `A_inv * R_rot * A = R_ref`. -/
theorem ae1_simultaneous_intertwining (m : ℕ) :
    let R_ref := permMat (reflEquiv m m)
    let R_rot := permMat (rotEquiv m m)
    let A₁ := permMat (ae1Equiv m)
    A₁ᴴ = A₁ ∧
    A₁ * A₁ = 1 ∧
    A₁ * R_ref * A₁ᴴ = R_rot ∧
    A₁ * R_rot * A₁ᴴ = R_ref ∧
    (∀ A A_inv : Matrix ((Fin m → Bool) × (Fin m → Bool)) ((Fin m → Bool) × (Fin m → Bool)) ℂ,
      A_inv * A = 1 → A * A_inv = 1 → A * R_ref * A_inv = R_rot → A_inv * R_rot * A = R_ref) := by
  dsimp only
  have hsymm : (ae1Equiv m).symm = ae1Equiv m := rfl
  have hH : (permMat (ae1Equiv m))ᴴ = permMat (ae1Equiv m) := by
    rw [permMat_conjTranspose, hsymm]
  have hsq : permMat (ae1Equiv m) * permMat (ae1Equiv m) = 1 := by
    simpa [hH] using (permMat_unitary (ae1Equiv m)).1
  have h1 : permMat (ae1Equiv m) * permMat (reflEquiv m m) * (permMat (ae1Equiv m))ᴴ =
      permMat (rotEquiv m m) := by
    rw [permMat_conj_eq]
    congr 1; ext ⟨r, c⟩ i
    · show xor (xor (r i) (c i)) (!(c i)) = !(r i)
      cases r i <;> cases c i <;> rfl
    · rfl
  have h2 : permMat (ae1Equiv m) * permMat (rotEquiv m m) * (permMat (ae1Equiv m))ᴴ =
      permMat (reflEquiv m m) := by
    rw [permMat_conj_eq]
    congr 1; ext ⟨r, c⟩ i
    · show xor (!(xor (r i) (c i))) (!(c i)) = r i
      cases r i <;> cases c i <;> rfl
    · rfl
  refine ⟨hH, hsq, h1, h2, ?_⟩
  intro A A_inv hL hR hconj
  calc A_inv * permMat (rotEquiv m m) * A
      = A_inv * (A * permMat (reflEquiv m m) * A_inv) * A := by rw [← hconj]
    _ = (A_inv * A) * permMat (reflEquiv m m) * (A_inv * A) := by simp [Matrix.mul_assoc]
    _ = permMat (reflEquiv m m) := by rw [hL]; simp

/-- Rectangular basis permutation matrix `B_σ` between two finite index types `α ≃ β`:
`(B_σ)_{y, x} = δ_{y, σ x}`. -/
def bijMat {α β : Type*} [DecidableEq β] (σ : α ≃ β) : Matrix β α ℂ :=
  Matrix.of fun y x => if y = σ x then 1 else 0

/-- **Basis-Permuted AE 2 Intertwining & Simultaneous Incompatibility (Eq. (14))**:
For every square `2^m × 2^m` image (`m ≥ 1`), let `R_ref = permMat (reflEquiv m m)`,
`R_rot = permMat (rotEquiv m m)`, `AltX = permMat (altXEquiv m)`, and `P_int = bijMat (interleaveEquiv m)`:
(i) `P_int` is unitary (`P_int * P_intᴴ = 1`, `P_intᴴ * P_int = 1`) and intertwines `R_ref` to `AltX`:
    `P_int * R_ref * P_intᴴ = AltX`;
(ii) `P_rot := P_int * permMat (ae1Equiv m)` is unitary and intertwines `R_rot` to `AltX`:
     `P_rot * R_rot * P_rotᴴ = AltX`;
(iii) **Simultaneous incompatibility**: for `m ≥ 1`, `R_ref ≠ R_rot`, and therefore NO single
      invertible matrix `A` (`A_inv * A = 1`, `A * A_inv = 1`) can simultaneously satisfy BOTH
      `A * R_ref * A_inv = AltX` and `A * R_rot * A_inv = AltX`. -/
theorem ae2_intertwining_and_incompatibility (m : ℕ) (hm : 1 ≤ m) :
    let R_ref := permMat (reflEquiv m m)
    let R_rot := permMat (rotEquiv m m)
    let AltX := permMat (altXEquiv m)
    let P_int := bijMat (interleaveEquiv m)
    let P_rot := P_int * permMat (ae1Equiv m)
    P_int * R_ref * P_intᴴ = AltX ∧
    P_rot * R_rot * P_rotᴴ = AltX ∧
    R_ref ≠ R_rot ∧
    (∀ (A : Matrix (Fin (2 * m) → Bool) ((Fin m → Bool) × (Fin m → Bool)) ℂ)
       (A_inv : Matrix ((Fin m → Bool) × (Fin m → Bool)) (Fin (2 * m) → Bool) ℂ),
       A_inv * A = 1 → A * A_inv = 1 →
       ¬ (A * R_ref * A_inv = AltX ∧ A * R_rot * A_inv = AltX)) := by
  dsimp only
  have hInt : bijMat (interleaveEquiv m) * permMat (reflEquiv m m) *
      (bijMat (interleaveEquiv m))ᴴ = permMat (altXEquiv m) := by
    ext y₁ y₂
    unfold bijMat permMat
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single ((interleaveEquiv m).symm y₂)]
    · rw [Finset.sum_eq_single (reflEquiv m m ((interleaveEquiv m).symm y₂))]
      · have heq : (interleaveEquiv m) (reflEquiv m m ((interleaveEquiv m).symm y₂)) =
            altXEquiv m y₂ := by
          ext k
          simp only [interleaveEquiv, reflEquiv, altXEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          by_cases hk : k.val % 2 = 0
          · simp only [hk, ↓reduceIte]; congr 1; ext; simp; omega
          · simp only [hk, ↓reduceIte]; congr 1; congr 1; ext; simp; omega
        simp [heq]
      · intro x _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro x _ hne
      have hne' : y₂ ≠ interleaveEquiv m x := fun heq => hne (by rw [heq, Equiv.symm_apply_apply])
      simp [hne']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hRot : (bijMat (interleaveEquiv m) * permMat (ae1Equiv m)) * permMat (rotEquiv m m) *
      (bijMat (interleaveEquiv m) * permMat (ae1Equiv m))ᴴ = permMat (altXEquiv m) := by
    have hA1 := (ae1_simultaneous_intertwining m).2.2.2.1
    rw [Matrix.conjTranspose_mul]
    calc bijMat (interleaveEquiv m) * permMat (ae1Equiv m) * permMat (rotEquiv m m) *
          ((permMat (ae1Equiv m))ᴴ * (bijMat (interleaveEquiv m))ᴴ)
        = bijMat (interleaveEquiv m) *
            (permMat (ae1Equiv m) * permMat (rotEquiv m m) * (permMat (ae1Equiv m))ᴴ) *
            (bijMat (interleaveEquiv m))ᴴ := by simp [Matrix.mul_assoc]
      _ = bijMat (interleaveEquiv m) * permMat (reflEquiv m m) * (bijMat (interleaveEquiv m))ᴴ := by
          rw [hA1]
      _ = permMat (altXEquiv m) := hInt
  have hne : permMat (reflEquiv m m) ≠ permMat (rotEquiv m m) := by
    intro heq
    let p₀ : (Fin m → Bool) × (Fin m → Bool) := (fun _ => false, fun _ => false)
    have h := congrFun (congrFun heq (reflEquiv m m p₀)) p₀
    simp only [permMat, Matrix.of_apply, ↓reduceIte] at h
    have hneq : reflEquiv m m p₀ ≠ rotEquiv m m p₀ := by
      intro hpair
      have h0 := congrFun (congrArg Prod.fst hpair) ⟨0, by omega⟩
      simp [reflEquiv, rotEquiv, p₀] at h0
    simp [hneq] at h
  refine ⟨hInt, hRot, hne, ?_⟩
  intro A A_inv hL hR ⟨h1, h2⟩
  apply hne
  calc permMat (reflEquiv m m)
      = (A_inv * A) * permMat (reflEquiv m m) * (A_inv * A) := by rw [hL]; simp
    _ = A_inv * (A * permMat (reflEquiv m m) * A_inv) * A := by simp [Matrix.mul_assoc]
    _ = A_inv * permMat (altXEquiv m) * A := by rw [h1]
    _ = A_inv * (A * permMat (rotEquiv m m) * A_inv) * A := by rw [← h2]
    _ = (A_inv * A) * permMat (rotEquiv m m) * (A_inv * A) := by simp [Matrix.mul_assoc]
    _ = permMat (rotEquiv m m) := by rw [hL]; simp

/-! ## Section 3: Confirmed Errata `e001` (Eq. (3) "iff") and `e002` (Eqs. (7)–(8) non-permutation `N M⁻¹`) -/

/-- **Confirmed Erratum `e001` (Section II.B, Eq. (3), p. 3)**:
Eq. (3) claims that `(U_θ, M)` forms an EQNN *"if and only if"* `[R(g), U_θ] = 0` and
`[R(g), M] = 0`. On 1 qubit with `R = X`, `U = H` (Hadamard), and `M = Z`:
`R` and `U` are unitary, `Uᴴ M U = X` satisfies Eq. (2) (`[R, Uᴴ M U] = 0`) and exact label
invariance Eq. (1), YET BOTH `[R, U] ≠ 0` and `[R, M] ≠ 0`. -/
theorem erratum_e001_eq3_not_necessary_witness :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![s, s; s, -s]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    Rᴴ * R = 1 ∧
    Uᴴ * U = 1 ∧
    Uᴴ * M * U = R ∧
    R * (Uᴴ * M * U) = (Uᴴ * M * U) * R ∧
    R * U ≠ U * R ∧
    R * M ≠ M * R := by
  dsimp only
  set s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hs_conj : (starRingEnd ℂ) s = s := by
    simp [s]
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinv : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, h2]; norm_num
    simp only [s]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hinv]
    norm_num
  have hs_ne : s ≠ 0 := by
    intro h
    have : s * s = 0 := by rw [h]; ring
    rw [hs_sq] at this
    norm_num at this
  have hR_u : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hU_u : (!![s, s; s, -s] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![s, s; s, -s] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs_conj] <;>
      linear_combination 2 * hs_sq
  have hUMU : (!![s, s; s, -s] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![1, 0; 0, -1] * !![s, s; s, -s] =
      !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs_conj] <;>
      linear_combination 2 * hs_sq
  have hRU_ne : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![s, s; s, -s] ≠
      !![s, s; s, -s] * !![0, 1; 1, 0] := by
    intro heq
    have h := congrFun (congrFun heq 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact hs_ne (by linear_combination -h / 2)
  have hRM_ne : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] ≠
      !![1, 0; 0, -1] * !![0, 1; 1, 0] := by
    intro heq
    have h := congrFun (congrFun heq 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    norm_num at h
  exact ⟨hR_u, hU_u, hUMU, by rw [hUMU], hRU_ne, hRM_ne⟩

/-- **Confirmed Erratum `e002` (Section II.C, Eqs. (7)–(8), p. 5)**:
Eqs. (7)–(8) claim that forming `A = N M⁻¹` from eigenvector matrices `M` of `R(g)` and `N` of
`R'(g)` with `M⁻¹ R M = N⁻¹ R' N` yields the desired basis-permuting matrix `A`.
On 2 qubits with `R = I ⊗ X` and `R' = X ⊗ X`, the explicit eigenvector matrices `M, N`
(whose columns are eigenvectors of `R` and `R'` with matching eigenvalue order `+1, +1, -1, -1`)
satisfy `M⁻¹ R M = N⁻¹ R' N` and `(N M⁻¹) R (N M⁻¹)⁻¹ = R'`, YET `A = N M⁻¹` has entries
`A 0 2 = 1/2` and `A 1 3 = -1 ∉ {0, 1}` and is therefore NOT a permutation matrix. -/
theorem erratum_e002_eq8_eigenvector_ratio_not_permutation :
    let R : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 0, 0;
         1, 0, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, 0]
    let R' : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 0, 0, 1;
         0, 0, 1, 0;
         0, 1, 0, 0;
         1, 0, 0, 0]
    let D : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, -1, 0;
         0, 0, 0, -1]
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 0, 1, 0;
         1, 0, -1, 0;
         0, 1, 0, 1;
         0, 1, 0, -1]
    let M_inv : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1/2, 1/2, 0, 0;
         0, 0, 1/2, 1/2;
         1/2, -1/2, 0, 0;
         0, 0, 1/2, -1/2]
    let N : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 1, 1, 0;
         1, -1, 0, 1;
         1, -1, 0, -1;
         1, 1, -1, 0]
    let A : Matrix (Fin 4) (Fin 4) ℂ := N * M_inv
    M_inv * M = 1 ∧
    M * M_inv = 1 ∧
    R * M = M * D ∧
    R' * N = N * D ∧
    A * R = R' * A ∧
    A 0 2 = (1 / 2 : ℂ) ∧
    A 1 3 = -(1 : ℂ) ∧
    (A 1 3 ≠ 0 ∧ A 1 3 ≠ 1) := by
  dsimp only
  have h1 : (!![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1/2, -1/2, 0, 0; 0, 0, 1/2, -1/2] :
      Matrix (Fin 4) (Fin 4) ℂ) *
      !![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have h2 : (!![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1] :
      Matrix (Fin 4) (Fin 4) ℂ) *
      !![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1/2, -1/2, 0, 0; 0, 0, 1/2, -1/2] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have h3 : (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) *
      !![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1] =
      !![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1] *
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h4 : (!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℂ) *
      !![1, 1, 1, 0; 1, -1, 0, 1; 1, -1, 0, -1; 1, 1, -1, 0] =
      !![1, 1, 1, 0; 1, -1, 0, 1; 1, -1, 0, -1; 1, 1, -1, 0] *
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h5 : ((!![1, 1, 1, 0; 1, -1, 0, 1; 1, -1, 0, -1; 1, 1, -1, 0] : Matrix (Fin 4) (Fin 4) ℂ) *
      !![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1/2, -1/2, 0, 0; 0, 0, 1/2, -1/2]) *
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] =
      !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] *
      (!![1, 1, 1, 0; 1, -1, 0, 1; 1, -1, 0, -1; 1, 1, -1, 0] *
      !![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1/2, -1/2, 0, 0; 0, 0, 1/2, -1/2]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have h6 : (((!![1, 1, 1, 0; 1, -1, 0, 1; 1, -1, 0, -1; 1, 1, -1, 0] : Matrix (Fin 4) (Fin 4) ℂ) *
      !![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1/2, -1/2, 0, 0; 0, 0, 1/2, -1/2]) : Matrix (Fin 4) (Fin 4) ℂ) 0 2 =
      (1 / 2 : ℂ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h7 : (((!![1, 1, 1, 0; 1, -1, 0, 1; 1, -1, 0, -1; 1, 1, -1, 0] : Matrix (Fin 4) (Fin 4) ℂ) *
      !![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1/2, -1/2, 0, 0; 0, 0, 1/2, -1/2]) : Matrix (Fin 4) (Fin 4) ℂ) 1 3 =
      -(1 : ℂ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · rw [h7]; norm_num
  · rw [h7]; norm_num

end QatlibQuantumMachineLearning.Papers.EQCNNEmbed24
