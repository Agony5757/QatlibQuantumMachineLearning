module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Quantum Convolutional Neural Networks (`CongQCNN19`):
# Exact 1D Cluster-State Heisenberg Algebra, Confirmed Errata `e001` (Eq. (9) Signs) & `e002` (Rydberg Per-Layer Factor of 3), QEC Pauli-Channel Fidelity, and Parameter Scaling

Formalization of the mathematical, quantum-circuit, asymptotic, and resource results of:
* Iris Cong, Soonwon Choi, and Mikhail D. Lukin,
  "Quantum Convolutional Neural Networks",
  Nature Physics 15, 1273–1278 (2019) / arXiv:1810.03787v2 (2019).

Covers:
* **Fig. 2b, Fig. 3, Methods Eqs. (7)–(9), (12)–(14) (pp. 4–5, 8–10)**:
  - Exact algebraic realization of the Rydberg-blockade gates Eq. (12) `C_z Z_{ij}`,
    Eq. (13) `C_x Z_{ij}`, and Eq. (14) `C_x C_x X_{ijk}` on ANY finite register `Matrix α α ℂ`
    carrying canonical 1D Pauli operators `X_j, Z_j`: each gate is Hermitian and unitary (`G² = 1`).
  - **Exact Heisenberg Eq. (8)** for arbitrary system size `N`:
    `U_CP† X_i U_CP = X_{ĩ-2} X_ĩ X_{ĩ+2}` (all adjacent-bond `Z` factors cancel identically).
  - **Exact Corrected Heisenberg Eq. (9) & Confirmed Erratum `e001`**:
    Under the paper's actual circuit `U_CP` built from Eqs. (12)–(14),
    `U_CP† Z_i U_CP = (1/2) (Z_ĩ + Z_{ĩ-2} X_{ĩ-1} + X_{ĩ+1} Z_{ĩ+2} - Z_{ĩ-2} X_{ĩ-1} Z_ĩ X_{ĩ+1} Z_{ĩ+2})`.
    Its syndrome multiplier `(1/2)(1 + λ₁ + λ₃ - λ₁ λ₃)` equals `+1` on `(λ₁, λ₃) ∈ {(+1,+1), (-1,+1), (+1,-1)}`
    and `-1` exclusively on `(-1, -1)` (the exact syndrome of a single-qubit `X_ĩ` error, canceling
    `X_ĩ Z_ĩ = -Z_ĩ X_ĩ` for QEC!). By contrast, Methods Eq. (9) (p. 8) prints minus signs on the
    two middle terms (`(1/2)(Z_ĩ - Z_{ĩ-2} X_{ĩ-1} - X_{ĩ+1} Z_{ĩ+2} - Z_{ĩ-2} X_{ĩ-1} Z_ĩ X_{ĩ+1} Z_{ĩ+2})`),
    whose multiplier `(1/2)(1 - λ₁ - λ₃ - λ₁ λ₃)` gives `-1` on the error-free cluster state `(+1, +1)`
    and `+1` on the single-error syndrome `(-1, +1)` (a wrong relative phase flip that breaks QEC for `X_{ĩ-2}`).
* **Eq. (5), Eq. (15), & Methods p. 11 (QEC 6-state Pauli-eigenstate overlap)**:
  - For any anisotropic single-qubit Pauli channel
    `N_1(ρ) = (1 - p_x - p_y - p_z) ρ + p_x X ρ X + p_y Y ρ Y + p_z Z ρ Z`,
    the average overlap over the 6 Pauli eigenstates `{|±x⟩, |±y⟩, |±z⟩}` equals
    `f̄_q = 1 - (2/3)(p_x + p_y + p_z)`, justifying the exact inversion `p_tot = (3/2)(1 - f̄_q)`.
* **Methods Experimental Resource Analysis (pp. 7, 10) & QEC Parameter Count (pp. 6, 11) — Confirmed Erratum `e002`**:
  - Summing `7 N / 3^k` multi-qubit gates per convolution-pooling unit (`k = 1, …, d - 1`, i.e., `7`
    gates per 3-spin block: `4 C_z Z + 1 C_x C_x X + 2 C_x Z`) plus `N / 3^{d-1}` FC `C_z Z` gates
    yields the paper's exact total `(7N/2)(1 - 3^{1-d}) + N 3^{1-d}` (`O(N)` multi-qubit gates, `4d`
    single-qubit depth).
  - **Confirmed Erratum `e002`**: Methods p. 10 prints the `k`-th unit gate counts as `4N/3^{k-1}`,
    `N/3^{k-1}`, and `2N/3^{k-1}` (an index off-by-one `3^{k-1}` vs `3^k`), whose sum over
    `k = 1, …, d - 1` equals `(21N/2)(1 - 3^{1-d})`, strictly `3×` larger than the paper's printed
    total `(7N/2)(1 - 3^{1-d})` for every `d ≥ 2, N > 0`.
  - Two-layer `N = 9` QEC QCNN Gell-Mann count: `2 * (4^3 - 1) = 126` variational parameters.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CongQCNN19

open scoped BigOperators Matrix

/-! ## Section 1: Abstract 1D Cluster-QCNN Gate Algebra (Eqs. (8)–(9), (12)–(14)) -/

/-- Two-qubit phase gate `exp(i π (-1 + A)(-1 + B) / 4) = (1/2)(1 + A + B - A B)` for commuting
Hermitian involutions `A, B` (unifying Eq. (12) `C_z Z` and Eq. (13) `C_x Z`). -/
noncomputable def phaseGate2 {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) : Matrix α α ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) + A + B - A * B)

/-- Three-qubit Toffoli gate in the `X` basis
`exp(i π (-1 + A)(-1 + B)(-1 + C) / 8) = 1 - (1/4)(1 - A)(1 - B)(1 - C)` (Eq. (14) `C_x C_x X`). -/
noncomputable def phaseGate3 {α : Type*} [Fintype α] [DecidableEq α] (A B C : Matrix α α ℂ) : Matrix α α ℂ :=
  (1 : Matrix α α ℂ) - (1 / 4 : ℂ) • (((1 : Matrix α α ℂ) - A) * ((1 : Matrix α α ℂ) - B) *
    ((1 : Matrix α α ℂ) - C))

/-- Syndrome multiplier of the exact corrected Eq. (9) conjugation of `Z_i`. -/
noncomputable def correctedEq9Mult (s₁ s₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + s₁ + s₃ - s₁ * s₃)

/-- Syndrome multiplier of the printed Eq. (9) expression on p. 8 (with two minus signs). -/
noncomputable def printedEq9Mult (s₁ s₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - s₁ - s₃ - s₁ * s₃)

/-! ## Internal algebraic lemmas for commuting/anticommuting Hermitian involutions -/

private lemma phaseGate2_herm_inv {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A) :
    (phaseGate2 A B)ᴴ = phaseGate2 A B ∧ phaseGate2 A B * phaseGate2 A B = 1 := by
  constructor
  · unfold phaseGate2
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hAh, hBh, hAB]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hc]
  · unfold phaseGate2
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : ((1 : Matrix α α ℂ) + A + B - A * B) * ((1 : Matrix α α ℂ) + A + B - A * B) =
        (4 : ℂ) • (1 : Matrix α α ℂ) := by
      have h1 : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
      have h2 : B * (A * B) = A := by rw [← Matrix.mul_assoc, ← hAB, Matrix.mul_assoc, hB2, Matrix.mul_one]
      have h3 : (A * B) * A = B := by rw [Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc, hA2, Matrix.one_mul]
      have h4 : (A * B) * B = A := by rw [Matrix.mul_assoc, hB2, Matrix.mul_one]
      have h5 : (A * B) * (A * B) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B A B, ← hAB,
        Matrix.mul_assoc A B B, hB2, Matrix.mul_one, hA2]
      have hBA : B * A = A * B := hAB.symm
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hA2, hB2, hBA, h1, h2, h3, h4, h5]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul, smul_smul]
    norm_num

private lemma phaseGate2_conj_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A B M : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A)
    (hMA : A * M = M * A) (hMB : B * M = M * B) :
    (phaseGate2 A B)ᴴ * M * phaseGate2 A B = M := by
  have ⟨hh, hsq⟩ := phaseGate2_herm_inv A B hAh hBh hA2 hB2 hAB
  rw [hh]
  have hcomm : phaseGate2 A B * M = M * phaseGate2 A B := by
    unfold phaseGate2
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hMA, hMB]
    rw [Matrix.mul_assoc A B M, hMB, ← Matrix.mul_assoc A M B, hMA, Matrix.mul_assoc M A B]
  rw [hcomm, Matrix.mul_assoc, hsq, Matrix.mul_one]

private lemma phaseGate2_conj_anti_left {α : Type*} [Fintype α] [DecidableEq α]
    (A B M : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A)
    (hMA : A * M = -(M * A)) (hMB : B * M = M * B) :
    (phaseGate2 A B)ᴴ * M * phaseGate2 A B = M * B := by
  have ⟨hh, _⟩ := phaseGate2_herm_inv A B hAh hBh hA2 hB2 hAB
  rw [hh]
  unfold phaseGate2
  have hpush : ((1 : Matrix α α ℂ) + A + B - A * B) * M =
      M * ((1 : Matrix α α ℂ) - A + B + A * B) := by
    have hABM : A * B * M = -(M * (A * B)) := by
      rw [Matrix.mul_assoc, hMB, ← Matrix.mul_assoc, hMA, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hMA, hMB, hABM]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  rw [Matrix.smul_mul, hpush, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc M]
  have hprod : ((1 : Matrix α α ℂ) - A + B + A * B) * ((1 : Matrix α α ℂ) + A + B - A * B) =
      (4 : ℂ) • B := by
    have h1 : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
    have h2 : B * (A * B) = A := by rw [← Matrix.mul_assoc, ← hAB, Matrix.mul_assoc, hB2, Matrix.mul_one]
    have h3 : (A * B) * A = B := by rw [Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc, hA2, Matrix.one_mul]
    have h4 : (A * B) * B = A := by rw [Matrix.mul_assoc, hB2, Matrix.mul_one]
    have h5 : (A * B) * (A * B) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B A B, ← hAB,
      Matrix.mul_assoc A B B, hB2, Matrix.mul_one, hA2]
    have hBA : B * A = A * B := hAB.symm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hA2, hB2, hBA, h1, h2, h3, h4, h5]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hprod, Matrix.mul_smul, smul_smul]
  norm_num

private lemma phaseGate2_symm {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ)
    (hAB : A * B = B * A) : phaseGate2 A B = phaseGate2 B A := by
  unfold phaseGate2
  rw [hAB]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

private lemma phaseGate2_conj_anti_right {α : Type*} [Fintype α] [DecidableEq α]
    (A B M : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A)
    (hMA : A * M = M * A) (hMB : B * M = -(M * B)) :
    (phaseGate2 A B)ᴴ * M * phaseGate2 A B = M * A := by
  rw [phaseGate2_symm A B hAB]
  exact phaseGate2_conj_anti_left B A M hBh hAh hB2 hA2 hAB.symm hMB hMA

private lemma herm_inv_conj_mul {α : Type*} [Fintype α] [DecidableEq α]
    (U M N : Matrix α α ℂ) (hUh : Uᴴ = U) (hU2 : U * U = 1) :
    Uᴴ * (M * N) * U = (Uᴴ * M * U) * (Uᴴ * N * U) := by
  rw [hUh]
  calc U * (M * N) * U = U * M * (1 * N) * U := by simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = U * M * ((U * U) * N) * U := by rw [hU2]
    _ = (U * M * U) * (U * N * U) := by simp only [Matrix.mul_assoc]

private lemma herm_inv_conj_one {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hUh : Uᴴ = U) (hU2 : U * U = 1) :
    Uᴴ * (1 : Matrix α α ℂ) * U = 1 := by
  rw [hUh, Matrix.mul_one, hU2]

private lemma conj_comp {α : Type*} [Fintype α] [DecidableEq α]
    (V W M : Matrix α α ℂ) :
    (V * W)ᴴ * M * (V * W) = Wᴴ * (Vᴴ * M * V) * W := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma conj_add {α : Type*} [Fintype α] [DecidableEq α]
    (U M N : Matrix α α ℂ) :
    Uᴴ * (M + N) * U = Uᴴ * M * U + Uᴴ * N * U := by
  rw [Matrix.mul_add, Matrix.add_mul]

private lemma conj_sub {α : Type*} [Fintype α] [DecidableEq α]
    (U M N : Matrix α α ℂ) :
    Uᴴ * (M - N) * U = Uᴴ * M * U - Uᴴ * N * U := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

private lemma conj_smul {α : Type*} [Fintype α] [DecidableEq α]
    (U M : Matrix α α ℂ) (c : ℂ) :
    Uᴴ * (c • M) * U = c • (Uᴴ * M * U) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma phaseGate3_herm_inv {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B) (hCh : Cᴴ = C)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hC2 : C * C = 1)
    (hAB : A * B = B * A) (hAC : A * C = C * A) (hBC : B * C = C * B) :
    (phaseGate3 A B C)ᴴ = phaseGate3 A B C ∧ phaseGate3 A B C * phaseGate3 A B C = 1 := by
  let P : Matrix α α ℂ := (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) - A)
  let Q : Matrix α α ℂ := (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) - B)
  let R : Matrix α α ℂ := (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) - C)
  have hPh : Pᴴ = P := by
    dsimp only [P]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hAh]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hc]
  have hQh : Qᴴ = Q := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hBh]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hc]
  have hRh : Rᴴ = R := by
    dsimp only [R]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hCh]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hc]
  have hP2 : P * P = P := by
    dsimp only [P]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hA2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hB2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR2 : R * R = R := by
    dsimp only [R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hC2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcPQ : P * Q = Q * P := by
    dsimp only [P, Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hAB]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcPR : P * R = R * P := by
    dsimp only [P, R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hAC]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcQR : Q * R = R * Q := by
    dsimp only [Q, R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hBC]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hform : phaseGate3 A B C = (1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * R) := by
    unfold phaseGate3
    dsimp only [P, Q, R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  have hEh : (P * Q * R)ᴴ = P * Q * R := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh, hQh, hPh]
    calc R * (Q * P) = R * (P * Q) := by rw [← hcPQ]
      _ = (R * P) * Q := by rw [Matrix.mul_assoc]
      _ = (P * R) * Q := by rw [← hcPR]
      _ = P * (R * Q) := by rw [Matrix.mul_assoc]
      _ = P * (Q * R) := by rw [← hcQR]
      _ = P * Q * R := by rw [Matrix.mul_assoc]
  have hE2 : (P * Q * R) * (P * Q * R) = P * Q * R := by
    calc (P * Q * R) * (P * Q * R)
        = P * Q * (R * P) * Q * R := by simp only [Matrix.mul_assoc]
      _ = P * Q * (P * R) * Q * R := by rw [← hcPR]
      _ = P * (Q * P) * (R * Q) * R := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * (Q * R) * R := by rw [← hcPQ, ← hcQR]
      _ = (P * P) * (Q * Q) * (R * R) := by simp only [Matrix.mul_assoc]
      _ = P * Q * R := by rw [hP2, hQ2, hR2]
  rw [hform]
  constructor
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hEh]
    have hc : star (2 : ℂ) = (2 : ℂ) := by norm_num
    rw [hc]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hE2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma phaseGate3_conj_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A B C M : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B) (hCh : Cᴴ = C)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hC2 : C * C = 1)
    (hAB : A * B = B * A) (hAC : A * C = C * A) (hBC : B * C = C * B)
    (hMA : A * M = M * A) (hMB : B * M = M * B) (hMC : C * M = M * C) :
    (phaseGate3 A B C)ᴴ * M * phaseGate3 A B C = M := by
  have ⟨hh, hsq⟩ := phaseGate3_herm_inv A B C hAh hBh hCh hA2 hB2 hC2 hAB hAC hBC
  rw [hh]
  have h1A : (1 - A) * M = M * (1 - A) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hMA]
  have h1B : (1 - B) * M = M * (1 - B) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hMB]
  have h1C : (1 - C) * M = M * (1 - C) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hMC]
  have hcomm : phaseGate3 A B C * M = M * phaseGate3 A B C := by
    have hEM : (1 - A) * (1 - B) * (1 - C) * M = M * ((1 - A) * (1 - B) * (1 - C)) := by
      calc (1 - A) * (1 - B) * (1 - C) * M
          = (1 - A) * (1 - B) * ((1 - C) * M) := by rw [Matrix.mul_assoc]
        _ = (1 - A) * (1 - B) * (M * (1 - C)) := by rw [h1C]
        _ = (1 - A) * ((1 - B) * M) * (1 - C) := by simp only [Matrix.mul_assoc]
        _ = (1 - A) * (M * (1 - B)) * (1 - C) := by rw [h1B]
        _ = ((1 - A) * M) * (1 - B) * (1 - C) := by simp only [Matrix.mul_assoc]
        _ = (M * (1 - A)) * (1 - B) * (1 - C) := by rw [h1A]
        _ = M * ((1 - A) * (1 - B) * (1 - C)) := by simp only [Matrix.mul_assoc]
    unfold phaseGate3
    calc ((1 : Matrix α α ℂ) - (1 / 4 : ℂ) • ((1 - A) * (1 - B) * (1 - C))) * M
        = M - (1 / 4 : ℂ) • (((1 - A) * (1 - B) * (1 - C)) * M) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = M - (1 / 4 : ℂ) • (M * ((1 - A) * (1 - B) * (1 - C))) := by rw [hEM]
      _ = M * ((1 : Matrix α α ℂ) - (1 / 4 : ℂ) • ((1 - A) * (1 - B) * (1 - C))) := by
            rw [Matrix.mul_sub M 1, Matrix.mul_one, Matrix.mul_smul]
  rw [hcomm, Matrix.mul_assoc, hsq, Matrix.mul_one]

private lemma phaseGate3_conj_anti_third {α : Type*} [Fintype α] [DecidableEq α]
    (A B C M : Matrix α α ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B) (hCh : Cᴴ = C)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hC2 : C * C = 1)
    (hAB : A * B = B * A) (hAC : A * C = C * A) (hBC : B * C = C * B)
    (hMA : A * M = M * A) (hMB : B * M = M * B) (hMC : C * M = -(M * C)) :
    (phaseGate3 A B C)ᴴ * M * phaseGate3 A B C =
      (1 / 2 : ℂ) • (M * ((1 : Matrix α α ℂ) + A + B - A * B)) := by
  have ⟨hh, _⟩ := phaseGate3_herm_inv A B C hAh hBh hCh hA2 hB2 hC2 hAB hAC hBC
  rw [hh]
  let P : Matrix α α ℂ := (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) - A)
  let Q : Matrix α α ℂ := (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) - B)
  let R : Matrix α α ℂ := (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) - C)
  have hP2 : P * P = P := by
    dsimp only [P]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hA2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hB2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR2 : R * R = R := by
    dsimp only [R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hC2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcPQ : P * Q = Q * P := by
    dsimp only [P, Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hAB]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcPR : P * R = R * P := by
    dsimp only [P, R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hAC]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcQR : Q * R = R * Q := by
    dsimp only [Q, R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hBC]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPM : P * M = M * P := by
    dsimp only [P]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hMA]
  have hQM : Q * M = M * Q := by
    dsimp only [Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hMB]
  have hRM : R * M = M * (1 - R) := by
    dsimp only [R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hMC]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hform : phaseGate3 A B C = (1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * R) := by
    unfold phaseGate3
    dsimp only [P, Q, R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  have hPQRM : (P * Q * R) * M = M * (P * Q * (1 - R)) := by
    rw [Matrix.mul_assoc (P * Q) R M, hRM, ← Matrix.mul_assoc (P * Q) M (1 - R),
      Matrix.mul_assoc P Q M, hQM, ← Matrix.mul_assoc P M Q, hPM, Matrix.mul_assoc M P Q,
      Matrix.mul_assoc M (P * Q) (1 - R)]
  have hcross : (P * Q * (1 - R)) * (P * Q * R) = 0 := by
    have h1RR : (1 - R) * R = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hR2, sub_self]
    have h1RP : (1 - R) * P = P * (1 - R) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcPR]
    have h1RQ : (1 - R) * Q = Q * (1 - R) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcQR]
    calc (P * Q * (1 - R)) * (P * Q * R)
        = P * Q * ((1 - R) * P) * Q * R := by simp only [Matrix.mul_assoc]
      _ = P * Q * (P * (1 - R)) * Q * R := by rw [h1RP]
      _ = P * Q * P * ((1 - R) * Q) * R := by simp only [Matrix.mul_assoc]
      _ = P * Q * P * (Q * (1 - R)) * R := by rw [h1RQ]
      _ = P * Q * P * Q * ((1 - R) * R) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1RR, Matrix.mul_zero]
  have hsum : P * Q * (1 - R) + P * Q * R = P * Q := by
    rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  rw [hform]
  have hstep1 : ((1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * R)) * M =
      M * ((1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * (1 - R))) := by
    calc ((1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * R)) * M
        = M - (2 : ℂ) • ((P * Q * R) * M) := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = M - (2 : ℂ) • (M * (P * Q * (1 - R))) := by rw [hPQRM]
      _ = M * ((1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * (1 - R))) := by
            rw [Matrix.mul_sub M 1, Matrix.mul_one, Matrix.mul_smul M (2 : ℂ)]
  rw [hstep1, Matrix.mul_assoc M]
  have hstep2 : ((1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * (1 - R))) *
      ((1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q * R)) =
      (1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q) := by
    set X : Matrix α α ℂ := P * Q * (1 - R)
    set Y : Matrix α α ℂ := P * Q * R
    calc ((1 : Matrix α α ℂ) - (2 : ℂ) • X) * ((1 : Matrix α α ℂ) - (2 : ℂ) • Y)
        = (1 : Matrix α α ℂ) * ((1 : Matrix α α ℂ) - (2 : ℂ) • Y) -
            ((2 : ℂ) • X) * ((1 : Matrix α α ℂ) - (2 : ℂ) • Y) := by rw [Matrix.sub_mul]
      _ = ((1 : Matrix α α ℂ) - (2 : ℂ) • Y) -
            ((2 : ℂ) • X - (2 : ℂ) • ((2 : ℂ) • (X * Y))) := by
            rw [Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_smul, smul_sub]
      _ = (1 : Matrix α α ℂ) - (2 : ℂ) • Y - (2 : ℂ) • X := by
            rw [hcross, smul_zero, smul_zero, sub_zero]
      _ = (1 : Matrix α α ℂ) - (2 : ℂ) • (X + Y) := by
            rw [sub_sub, ← smul_add, add_comm Y X]
      _ = (1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q) := by rw [hsum]
  rw [hstep2]
  have hstep3 : (1 : Matrix α α ℂ) - (2 : ℂ) • (P * Q) =
      (1 / 2 : ℂ) • ((1 : Matrix α α ℂ) + A + B - A * B) := by
    dsimp only [P, Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hstep3, Matrix.mul_smul]

/-- Canonical 1D cluster-QCNN 5-site + boundary Pauli stencil on an arbitrary finite Hilbert space
`α` (sites `L = ĩ - 3`, `0 = ĩ - 2`, `1 = ĩ - 1`, `2 = ĩ`, `3 = ĩ + 1`, `4 = ĩ + 2`, `R = ĩ + 3`). -/
structure ClusterStencil (α : Type*) [Fintype α] [DecidableEq α] where
  ZL : Matrix α α ℂ
  X0 : Matrix α α ℂ
  Z0 : Matrix α α ℂ
  X1 : Matrix α α ℂ
  Z1 : Matrix α α ℂ
  X2 : Matrix α α ℂ
  Z2 : Matrix α α ℂ
  X3 : Matrix α α ℂ
  Z3 : Matrix α α ℂ
  X4 : Matrix α α ℂ
  Z4 : Matrix α α ℂ
  ZR : Matrix α α ℂ

/-- Canonical Pauli algebra axioms (Hermiticity, involutivity, same-site anticommutation, and
cross-site commutation) for a 5-site + boundary `ClusterStencil`. -/
def ClusterStencil.Valid {α : Type*} [Fintype α] [DecidableEq α] (S : ClusterStencil α) : Prop :=
  S.ZLᴴ = S.ZL ∧ S.X0ᴴ = S.X0 ∧ S.Z0ᴴ = S.Z0 ∧ S.X1ᴴ = S.X1 ∧ S.Z1ᴴ = S.Z1 ∧
  S.X2ᴴ = S.X2 ∧ S.Z2ᴴ = S.Z2 ∧ S.X3ᴴ = S.X3 ∧ S.Z3ᴴ = S.Z3 ∧ S.X4ᴴ = S.X4 ∧
  S.Z4ᴴ = S.Z4 ∧ S.ZRᴴ = S.ZR ∧
  S.ZL * S.ZL = 1 ∧ S.X0 * S.X0 = 1 ∧ S.Z0 * S.Z0 = 1 ∧ S.X1 * S.X1 = 1 ∧ S.Z1 * S.Z1 = 1 ∧
  S.X2 * S.X2 = 1 ∧ S.Z2 * S.Z2 = 1 ∧ S.X3 * S.X3 = 1 ∧ S.Z3 * S.Z3 = 1 ∧ S.X4 * S.X4 = 1 ∧
  S.Z4 * S.Z4 = 1 ∧ S.ZR * S.ZR = 1 ∧
  S.Z0 * S.X0 = -(S.X0 * S.Z0) ∧ S.Z1 * S.X1 = -(S.X1 * S.Z1) ∧ S.Z2 * S.X2 = -(S.X2 * S.Z2) ∧
  S.Z3 * S.X3 = -(S.X3 * S.Z3) ∧ S.Z4 * S.X4 = -(S.X4 * S.Z4) ∧
  (∀ P Q, P ∈ ([S.ZL] : List _) → Q ∈ ([S.X0, S.Z0, S.X1, S.Z1, S.X2, S.Z2, S.X3, S.Z3, S.X4, S.Z4, S.ZR] : List _) → P * Q = Q * P) ∧
  (∀ P Q, P ∈ ([S.X0, S.Z0] : List _) → Q ∈ ([S.X1, S.Z1, S.X2, S.Z2, S.X3, S.Z3, S.X4, S.Z4, S.ZR] : List _) → P * Q = Q * P) ∧
  (∀ P Q, P ∈ ([S.X1, S.Z1] : List _) → Q ∈ ([S.X2, S.Z2, S.X3, S.Z3, S.X4, S.Z4, S.ZR] : List _) → P * Q = Q * P) ∧
  (∀ P Q, P ∈ ([S.X2, S.Z2] : List _) → Q ∈ ([S.X3, S.Z3, S.X4, S.Z4, S.ZR] : List _) → P * Q = Q * P) ∧
  (∀ P Q, P ∈ ([S.X3, S.Z3] : List _) → Q ∈ ([S.X4, S.Z4, S.ZR] : List _) → P * Q = Q * P) ∧
  (∀ P Q, P ∈ ([S.X4, S.Z4] : List _) → Q ∈ ([S.ZR] : List _) → P * Q = Q * P)

/-- Exact Fig. 2b / Eqs. (12)–(14) local convolution-pooling unitary `U_CP` on the 5-site+boundary
stencil: disentangling `C_z Z` on all 6 bonds, re-entangling `C_z Z` on surviving bonds `(L,2),(2,R)`,
pooling `C_x Z` from `(0→2),(4→2)`, and Toffoli `C_x C_x X` on `(1,3,2)`. -/
noncomputable def clusterUCP {α : Type*} [Fintype α] [DecidableEq α]
    (S : ClusterStencil α) : Matrix α α ℂ :=
  phaseGate3 S.X1 S.X3 S.X2 *
  phaseGate2 S.X4 S.Z2 *
  phaseGate2 S.X0 S.Z2 *
  phaseGate2 S.Z2 S.ZR *
  phaseGate2 S.ZL S.Z2 *
  phaseGate2 S.Z4 S.ZR *
  phaseGate2 S.Z3 S.Z4 *
  phaseGate2 S.Z2 S.Z3 *
  phaseGate2 S.Z1 S.Z2 *
  phaseGate2 S.Z0 S.Z1 *
  phaseGate2 S.ZL S.Z0

/-- **Methods Eqs. (8)–(9), Eqs. (12)–(14) & Fig. 2b–3: Exact Heisenberg Recursion, QEC Syndrome
Table, and Confirmed Erratum `e001` in Eq. (9).**
For ANY finite Hilbert space `α` and canonical 1D cluster stencil `S : ClusterStencil α`:
(i) **Exact Eq. (8)**: `(clusterUCP S)ᴴ * S.X2 * clusterUCP S = S.X0 * S.X2 * S.X4`;
(ii) **Exact Corrected Eq. (9)**:
     `(clusterUCP S)ᴴ * S.Z2 * clusterUCP S =
       (1/2) • (S.Z2 + S.Z0 * S.X1 + S.X3 * S.Z4 - S.Z0 * S.X1 * S.Z2 * S.X3 * S.Z4)`;
(iii) **Fixed-point & Single-`X` QEC Syndrome Table vs Printed Eq. (9) Erratum `e001`**:
      - Corrected Eq. (9) multiplier `correctedEq9Mult λ₁ λ₃ = (1/2)(1 + λ₁ + λ₃ - λ₁ λ₃)` evaluates
        to `+1` on `(+1, +1)` (fixed point), `(-1, +1)` (`X₀` error), and `(+1, -1)` (`X₄` error),
        and `-1` exclusively on `(-1, -1)` (`X₂` error, canceling `X₂ Z₂ = -Z₂ X₂`);
      - Printed Eq. (9) multiplier `printedEq9Mult λ₁ λ₃ = (1/2)(1 - λ₁ - λ₃ - λ₁ λ₃)` instead
        evaluates to `-1` on `(+1, +1)` and `+1` on `(-1, +1)` (contradicting QEC on single `X₀`
        error and differing from `correctedEq9Mult 1 1 = 1`). -/
theorem eq8_eq9_cluster_qcnn_heisenberg_and_erratum_e001
    {α : Type*} [Fintype α] [DecidableEq α] (S : ClusterStencil α) (hS : S.Valid) :
    (clusterUCP S)ᴴ * S.X2 * clusterUCP S = S.X0 * S.X2 * S.X4 ∧
    (clusterUCP S)ᴴ * S.Z2 * clusterUCP S =
      (1 / 2 : ℂ) • (S.Z2 + S.Z0 * S.X1 + S.X3 * S.Z4 - S.Z0 * S.X1 * S.Z2 * S.X3 * S.Z4) ∧
    (correctedEq9Mult 1 1 = 1 ∧ correctedEq9Mult (-1) 1 = 1 ∧
     correctedEq9Mult 1 (-1) = 1 ∧ correctedEq9Mult (-1) (-1) = -1) ∧
    (printedEq9Mult 1 1 = -1 ∧ printedEq9Mult (-1) 1 = 1 ∧
     correctedEq9Mult 1 1 ≠ printedEq9Mult 1 1) := by
  rcases hS with ⟨hZLh, hX0h, hZ0h, hX1h, hZ1h, hX2h, hZ2h, hX3h, hZ3h, hX4h, hZ4h, hZRh,
    hZL2, hX02, hZ02, hX12, hZ12, hX22, hZ22, hX32, hZ32, hX42, hZ42, hZR2,
    hXZ0, hXZ1, hXZ2, hXZ3, hXZ4, hComm, hComm0, hComm1, hComm2, hComm3, hComm4⟩
  -- Extract pairwise commutators from the stencil.
  have cZL_X0 : S.ZL * S.X0 = S.X0 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_Z0 : S.ZL * S.Z0 = S.Z0 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_X1 : S.ZL * S.X1 = S.X1 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_Z1 : S.ZL * S.Z1 = S.Z1 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_X2 : S.ZL * S.X2 = S.X2 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_Z2 : S.ZL * S.Z2 = S.Z2 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_X3 : S.ZL * S.X3 = S.X3 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_Z3 : S.ZL * S.Z3 = S.Z3 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_X4 : S.ZL * S.X4 = S.X4 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_Z4 : S.ZL * S.Z4 = S.Z4 * S.ZL := hComm _ _ (by simp) (by simp)
  have cZL_ZR : S.ZL * S.ZR = S.ZR * S.ZL := hComm _ _ (by simp) (by simp)
  have cX0_X1 : S.X0 * S.X1 = S.X1 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_Z1 : S.X0 * S.Z1 = S.Z1 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_X2 : S.X0 * S.X2 = S.X2 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_Z2 : S.X0 * S.Z2 = S.Z2 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_X3 : S.X0 * S.X3 = S.X3 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_Z3 : S.X0 * S.Z3 = S.Z3 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_X4 : S.X0 * S.X4 = S.X4 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_Z4 : S.X0 * S.Z4 = S.Z4 * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cX0_ZR : S.X0 * S.ZR = S.ZR * S.X0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_X1 : S.Z0 * S.X1 = S.X1 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_Z1 : S.Z0 * S.Z1 = S.Z1 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_X2 : S.Z0 * S.X2 = S.X2 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_Z2 : S.Z0 * S.Z2 = S.Z2 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_X3 : S.Z0 * S.X3 = S.X3 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_Z3 : S.Z0 * S.Z3 = S.Z3 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_X4 : S.Z0 * S.X4 = S.X4 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_Z4 : S.Z0 * S.Z4 = S.Z4 * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cZ0_ZR : S.Z0 * S.ZR = S.ZR * S.Z0 := hComm0 _ _ (by simp) (by simp)
  have cX1_X2 : S.X1 * S.X2 = S.X2 * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cX1_Z2 : S.X1 * S.Z2 = S.Z2 * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cX1_X3 : S.X1 * S.X3 = S.X3 * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cX1_Z3 : S.X1 * S.Z3 = S.Z3 * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cX1_X4 : S.X1 * S.X4 = S.X4 * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cX1_Z4 : S.X1 * S.Z4 = S.Z4 * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cX1_ZR : S.X1 * S.ZR = S.ZR * S.X1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_X2 : S.Z1 * S.X2 = S.X2 * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_Z2 : S.Z1 * S.Z2 = S.Z2 * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_X3 : S.Z1 * S.X3 = S.X3 * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_Z3 : S.Z1 * S.Z3 = S.Z3 * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_X4 : S.Z1 * S.X4 = S.X4 * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_Z4 : S.Z1 * S.Z4 = S.Z4 * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cZ1_ZR : S.Z1 * S.ZR = S.ZR * S.Z1 := hComm1 _ _ (by simp) (by simp)
  have cX2_X3 : S.X2 * S.X3 = S.X3 * S.X2 := hComm2 _ _ (by simp) (by simp)
  have cX2_Z3 : S.X2 * S.Z3 = S.Z3 * S.X2 := hComm2 _ _ (by simp) (by simp)
  have cX2_X4 : S.X2 * S.X4 = S.X4 * S.X2 := hComm2 _ _ (by simp) (by simp)
  have cX2_Z4 : S.X2 * S.Z4 = S.Z4 * S.X2 := hComm2 _ _ (by simp) (by simp)
  have cX2_ZR : S.X2 * S.ZR = S.ZR * S.X2 := hComm2 _ _ (by simp) (by simp)
  have cZ2_X3 : S.Z2 * S.X3 = S.X3 * S.Z2 := hComm2 _ _ (by simp) (by simp)
  have cZ2_Z3 : S.Z2 * S.Z3 = S.Z3 * S.Z2 := hComm2 _ _ (by simp) (by simp)
  have cZ2_X4 : S.Z2 * S.X4 = S.X4 * S.Z2 := hComm2 _ _ (by simp) (by simp)
  have cZ2_Z4 : S.Z2 * S.Z4 = S.Z4 * S.Z2 := hComm2 _ _ (by simp) (by simp)
  have cZ2_ZR : S.Z2 * S.ZR = S.ZR * S.Z2 := hComm2 _ _ (by simp) (by simp)
  have cX3_X4 : S.X3 * S.X4 = S.X4 * S.X3 := hComm3 _ _ (by simp) (by simp)
  have cX3_Z4 : S.X3 * S.Z4 = S.Z4 * S.X3 := hComm3 _ _ (by simp) (by simp)
  have cX3_ZR : S.X3 * S.ZR = S.ZR * S.X3 := hComm3 _ _ (by simp) (by simp)
  have cZ3_X4 : S.Z3 * S.X4 = S.X4 * S.Z3 := hComm3 _ _ (by simp) (by simp)
  have cZ3_Z4 : S.Z3 * S.Z4 = S.Z4 * S.Z3 := hComm3 _ _ (by simp) (by simp)
  have cZ3_ZR : S.Z3 * S.ZR = S.ZR * S.Z3 := hComm3 _ _ (by simp) (by simp)
  have cX4_ZR : S.X4 * S.ZR = S.ZR * S.X4 := hComm4 _ _ (by simp) (by simp)
  have cZ4_ZR : S.Z4 * S.ZR = S.ZR * S.Z4 := hComm4 _ _ (by simp) (by simp)
  have aX2_Z2 : S.X2 * S.Z2 = -(S.Z2 * S.X2) := by rw [hXZ2, neg_neg]
  -- Hermitian involutivity of each 2-qubit gate in `clusterUCP S`.
  have hi10 := phaseGate2_herm_inv S.X4 S.Z2 hX4h hZ2h hX42 hZ22 cZ2_X4.symm
  have hi9 := phaseGate2_herm_inv S.X0 S.Z2 hX0h hZ2h hX02 hZ22 cX0_Z2
  have hi8 := phaseGate2_herm_inv S.Z2 S.ZR hZ2h hZRh hZ22 hZR2 cZ2_ZR
  have hi7 := phaseGate2_herm_inv S.ZL S.Z2 hZLh hZ2h hZL2 hZ22 cZL_Z2
  have hi6 := phaseGate2_herm_inv S.Z4 S.ZR hZ4h hZRh hZ42 hZR2 cZ4_ZR
  have hi5 := phaseGate2_herm_inv S.Z3 S.Z4 hZ3h hZ4h hZ32 hZ42 cZ3_Z4
  have hi4 := phaseGate2_herm_inv S.Z2 S.Z3 hZ2h hZ3h hZ22 hZ32 cZ2_Z3
  have hi3 := phaseGate2_herm_inv S.Z1 S.Z2 hZ1h hZ2h hZ12 hZ22 cZ1_Z2
  have hi2 := phaseGate2_herm_inv S.Z0 S.Z1 hZ0h hZ1h hZ02 hZ12 cZ0_Z1
  have hi1 := phaseGate2_herm_inv S.ZL S.Z0 hZLh hZ0h hZL2 hZ02 cZL_Z0
  -- Convenience shorthand for the 11 gates of `clusterUCP S`.
  set G11 := phaseGate3 S.X1 S.X3 S.X2
  set G10 := phaseGate2 S.X4 S.Z2
  set G9 := phaseGate2 S.X0 S.Z2
  set G8 := phaseGate2 S.Z2 S.ZR
  set G7 := phaseGate2 S.ZL S.Z2
  set G6 := phaseGate2 S.Z4 S.ZR
  set G5 := phaseGate2 S.Z3 S.Z4
  set G4 := phaseGate2 S.Z2 S.Z3
  set G3 := phaseGate2 S.Z1 S.Z2
  set G2 := phaseGate2 S.Z0 S.Z1
  set G1 := phaseGate2 S.ZL S.Z0
  have hUCP : clusterUCP S = G11 * G10 * G9 * G8 * G7 * G6 * G5 * G4 * G3 * G2 * G1 := rfl
  -- Part (i): Exact Eq. (8): `U_CP† X2 U_CP = X0 X2 X4`.
  have hX2_eq8 : (clusterUCP S)ᴴ * S.X2 * clusterUCP S = S.X0 * S.X2 * S.X4 := by
    rw [hUCP]
    simp only [conj_comp]
    -- G11: X2 commutes with X1, X3, X2
    have s11 : G11ᴴ * S.X2 * G11 = S.X2 :=
      phaseGate3_conj_comm S.X1 S.X3 S.X2 S.X2 hX1h hX3h hX2h hX12 hX32 hX22
        cX1_X3 cX1_X2 cX2_X3.symm cX1_X2 cX2_X3.symm rfl
    rw [s11]
    -- G10: CXZ(X4, Z2) maps X2 -> X2 * X4
    have s10 : G10ᴴ * S.X2 * G10 = S.X2 * S.X4 :=
      phaseGate2_conj_anti_right S.X4 S.Z2 S.X2 hX4h hZ2h hX42 hZ22
        cZ2_X4.symm cX2_X4.symm hXZ2
    rw [s10]
    -- G9: CXZ(X0, Z2) maps X2 -> X2 * X0, X4 -> X4
    have s9 : G9ᴴ * (S.X2 * S.X4) * G9 = S.X0 * S.X2 * S.X4 := by
      rw [herm_inv_conj_mul G9 _ _ hi9.1 hi9.2]
      have h9_X2 : G9ᴴ * S.X2 * G9 = S.X2 * S.X0 :=
        phaseGate2_conj_anti_right S.X0 S.Z2 S.X2 hX0h hZ2h hX02 hZ22
          cX0_Z2 cX0_X2 hXZ2
      have h9_X4 : G9ᴴ * S.X4 * G9 = S.X4 :=
        phaseGate2_conj_comm S.X0 S.Z2 S.X4 hX0h hZ2h hX02 hZ22
          cX0_Z2 cX0_X4 cZ2_X4
      rw [h9_X2, h9_X4, cX0_X2]
    rw [s9]
    -- G8: CZ(Z2, ZR) maps X0 -> X0, X2 -> X2 * ZR, X4 -> X4
    have s8 : G8ᴴ * (S.X0 * S.X2 * S.X4) * G8 = S.X0 * (S.X2 * S.ZR) * S.X4 := by
      rw [herm_inv_conj_mul G8 _ _ hi8.1 hi8.2, herm_inv_conj_mul G8 _ _ hi8.1 hi8.2]
      have h8_X0 : G8ᴴ * S.X0 * G8 = S.X0 :=
        phaseGate2_conj_comm S.Z2 S.ZR S.X0 hZ2h hZRh hZ22 hZR2
          cZ2_ZR cX0_Z2.symm cX0_ZR.symm
      have h8_X2 : G8ᴴ * S.X2 * G8 = S.X2 * S.ZR :=
        phaseGate2_conj_anti_left S.Z2 S.ZR S.X2 hZ2h hZRh hZ22 hZR2
          cZ2_ZR hXZ2 cX2_ZR.symm
      have h8_X4 : G8ᴴ * S.X4 * G8 = S.X4 :=
        phaseGate2_conj_comm S.Z2 S.ZR S.X4 hZ2h hZRh hZ22 hZR2
          cZ2_ZR cZ2_X4 cX4_ZR.symm
      rw [h8_X0, h8_X2, h8_X4]
    rw [s8]
    -- G7: CZ(ZL, Z2) maps X2 -> X2 * ZL, others fixed
    have s7 : G7ᴴ * (S.X0 * (S.X2 * S.ZR) * S.X4) * G7 = S.X0 * (S.X2 * S.ZL) * S.ZR * S.X4 := by
      rw [herm_inv_conj_mul G7 _ _ hi7.1 hi7.2, herm_inv_conj_mul G7 _ _ hi7.1 hi7.2,
        herm_inv_conj_mul G7 _ _ hi7.1 hi7.2]
      have h7_X0 : G7ᴴ * S.X0 * G7 = S.X0 :=
        phaseGate2_conj_comm S.ZL S.Z2 S.X0 hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_X0 cX0_Z2.symm
      have h7_X2 : G7ᴴ * S.X2 * G7 = S.X2 * S.ZL :=
        phaseGate2_conj_anti_right S.ZL S.Z2 S.X2 hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_X2 hXZ2
      have h7_ZR : G7ᴴ * S.ZR * G7 = S.ZR :=
        phaseGate2_conj_comm S.ZL S.Z2 S.ZR hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_ZR cZ2_ZR
      have h7_X4 : G7ᴴ * S.X4 * G7 = S.X4 :=
        phaseGate2_conj_comm S.ZL S.Z2 S.X4 hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_X4 cZ2_X4
      rw [h7_X0, h7_X2, h7_ZR, h7_X4]
      simp only [Matrix.mul_assoc]
    rw [s7]
    -- G6: CZ(Z4, ZR) maps X4 -> X4 * ZR, canceling ZR * ZR = 1!
    have s6 : G6ᴴ * (S.X0 * (S.X2 * S.ZL) * S.ZR * S.X4) * G6 = S.X0 * S.X2 * S.ZL * S.X4 := by
      rw [herm_inv_conj_mul G6 _ _ hi6.1 hi6.2, herm_inv_conj_mul G6 _ _ hi6.1 hi6.2,
        herm_inv_conj_mul G6 _ _ hi6.1 hi6.2, herm_inv_conj_mul G6 _ _ hi6.1 hi6.2]
      have h6_X0 : G6ᴴ * S.X0 * G6 = S.X0 :=
        phaseGate2_conj_comm S.Z4 S.ZR S.X0 hZ4h hZRh hZ42 hZR2 cZ4_ZR cX0_Z4.symm cX0_ZR.symm
      have h6_X2 : G6ᴴ * S.X2 * G6 = S.X2 :=
        phaseGate2_conj_comm S.Z4 S.ZR S.X2 hZ4h hZRh hZ42 hZR2 cZ4_ZR cX2_Z4.symm cX2_ZR.symm
      have h6_ZL : G6ᴴ * S.ZL * G6 = S.ZL :=
        phaseGate2_conj_comm S.Z4 S.ZR S.ZL hZ4h hZRh hZ42 hZR2 cZ4_ZR cZL_Z4.symm cZL_ZR.symm
      have h6_ZR : G6ᴴ * S.ZR * G6 = S.ZR :=
        phaseGate2_conj_comm S.Z4 S.ZR S.ZR hZ4h hZRh hZ42 hZR2 cZ4_ZR cZ4_ZR rfl
      have h6_X4 : G6ᴴ * S.X4 * G6 = S.X4 * S.ZR :=
        phaseGate2_conj_anti_left S.Z4 S.ZR S.X4 hZ4h hZRh hZ42 hZR2 cZ4_ZR hXZ4 cX4_ZR.symm
      rw [h6_X0, h6_X2, h6_ZL, h6_ZR, h6_X4]
      calc S.X0 * (S.X2 * S.ZL) * S.ZR * (S.X4 * S.ZR)
          = S.X0 * S.X2 * S.ZL * (S.ZR * S.X4) * S.ZR := by simp only [Matrix.mul_assoc]
        _ = S.X0 * S.X2 * S.ZL * (S.X4 * S.ZR) * S.ZR := by rw [← cX4_ZR]
        _ = S.X0 * S.X2 * S.ZL * S.X4 * (S.ZR * S.ZR) := by simp only [Matrix.mul_assoc]
        _ = S.X0 * S.X2 * S.ZL * S.X4 := by rw [hZR2, Matrix.mul_one]
    rw [s6]
    -- G5: CZ(Z3, Z4) maps X4 -> X4 * Z3
    have s5 : G5ᴴ * (S.X0 * S.X2 * S.ZL * S.X4) * G5 = S.X0 * S.X2 * S.ZL * (S.X4 * S.Z3) := by
      rw [herm_inv_conj_mul G5 _ _ hi5.1 hi5.2, herm_inv_conj_mul G5 _ _ hi5.1 hi5.2,
        herm_inv_conj_mul G5 _ _ hi5.1 hi5.2]
      have h5_X0 : G5ᴴ * S.X0 * G5 = S.X0 :=
        phaseGate2_conj_comm S.Z3 S.Z4 S.X0 hZ3h hZ4h hZ32 hZ42 cZ3_Z4 cX0_Z3.symm cX0_Z4.symm
      have h5_X2 : G5ᴴ * S.X2 * G5 = S.X2 :=
        phaseGate2_conj_comm S.Z3 S.Z4 S.X2 hZ3h hZ4h hZ32 hZ42 cZ3_Z4 cX2_Z3.symm cX2_Z4.symm
      have h5_ZL : G5ᴴ * S.ZL * G5 = S.ZL :=
        phaseGate2_conj_comm S.Z3 S.Z4 S.ZL hZ3h hZ4h hZ32 hZ42 cZ3_Z4 cZL_Z3.symm cZL_Z4.symm
      have h5_X4 : G5ᴴ * S.X4 * G5 = S.X4 * S.Z3 :=
        phaseGate2_conj_anti_right S.Z3 S.Z4 S.X4 hZ3h hZ4h hZ32 hZ42 cZ3_Z4 cZ3_X4 hXZ4
      rw [h5_X0, h5_X2, h5_ZL, h5_X4]
    rw [s5]
    -- G4: CZ(Z2, Z3) maps X2 -> X2 * Z3, canceling Z3 * Z3 = 1!
    have s4 : G4ᴴ * (S.X0 * S.X2 * S.ZL * (S.X4 * S.Z3)) * G4 = S.X0 * S.X2 * S.ZL * S.X4 := by
      rw [herm_inv_conj_mul G4 _ _ hi4.1 hi4.2, herm_inv_conj_mul G4 _ _ hi4.1 hi4.2,
        herm_inv_conj_mul G4 _ _ hi4.1 hi4.2, herm_inv_conj_mul G4 _ _ hi4.1 hi4.2]
      have h4_X0 : G4ᴴ * S.X0 * G4 = S.X0 :=
        phaseGate2_conj_comm S.Z2 S.Z3 S.X0 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cX0_Z2.symm cX0_Z3.symm
      have h4_X2 : G4ᴴ * S.X2 * G4 = S.X2 * S.Z3 :=
        phaseGate2_conj_anti_left S.Z2 S.Z3 S.X2 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 hXZ2 cX2_Z3.symm
      have h4_ZL : G4ᴴ * S.ZL * G4 = S.ZL :=
        phaseGate2_conj_comm S.Z2 S.Z3 S.ZL hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cZL_Z2.symm cZL_Z3.symm
      have h4_X4 : G4ᴴ * S.X4 * G4 = S.X4 :=
        phaseGate2_conj_comm S.Z2 S.Z3 S.X4 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cZ2_X4 cZ3_X4
      have h4_Z3 : G4ᴴ * S.Z3 * G4 = S.Z3 :=
        phaseGate2_conj_comm S.Z2 S.Z3 S.Z3 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cZ2_Z3 rfl
      rw [h4_X0, h4_X2, h4_ZL, h4_X4, h4_Z3]
      calc S.X0 * (S.X2 * S.Z3) * S.ZL * (S.X4 * S.Z3)
          = S.X0 * S.X2 * (S.Z3 * S.ZL) * S.X4 * S.Z3 := by simp only [Matrix.mul_assoc]
        _ = S.X0 * S.X2 * (S.ZL * S.Z3) * S.X4 * S.Z3 := by rw [← cZL_Z3]
        _ = S.X0 * S.X2 * S.ZL * (S.Z3 * S.X4) * S.Z3 := by simp only [Matrix.mul_assoc]
        _ = S.X0 * S.X2 * S.ZL * (S.X4 * S.Z3) * S.Z3 := by rw [cZ3_X4]
        _ = S.X0 * S.X2 * S.ZL * S.X4 * (S.Z3 * S.Z3) := by simp only [Matrix.mul_assoc]
        _ = S.X0 * S.X2 * S.ZL * S.X4 := by rw [hZ32, Matrix.mul_one]
    rw [s4]
    -- G3: CZ(Z1, Z2) maps X2 -> X2 * Z1
    have s3 : G3ᴴ * (S.X0 * S.X2 * S.ZL * S.X4) * G3 = S.X0 * (S.X2 * S.Z1) * S.ZL * S.X4 := by
      rw [herm_inv_conj_mul G3 _ _ hi3.1 hi3.2, herm_inv_conj_mul G3 _ _ hi3.1 hi3.2,
        herm_inv_conj_mul G3 _ _ hi3.1 hi3.2]
      have h3_X0 : G3ᴴ * S.X0 * G3 = S.X0 :=
        phaseGate2_conj_comm S.Z1 S.Z2 S.X0 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cX0_Z1.symm cX0_Z2.symm
      have h3_X2 : G3ᴴ * S.X2 * G3 = S.X2 * S.Z1 :=
        phaseGate2_conj_anti_right S.Z1 S.Z2 S.X2 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZ1_X2 hXZ2
      have h3_ZL : G3ᴴ * S.ZL * G3 = S.ZL :=
        phaseGate2_conj_comm S.Z1 S.Z2 S.ZL hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZL_Z1.symm cZL_Z2.symm
      have h3_X4 : G3ᴴ * S.X4 * G3 = S.X4 :=
        phaseGate2_conj_comm S.Z1 S.Z2 S.X4 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZ1_X4 cZ2_X4
      rw [h3_X0, h3_X2, h3_ZL, h3_X4]
    rw [s3]
    -- G2: CZ(Z0, Z1) maps X0 -> X0 * Z1, canceling Z1 * Z1 = 1!
    have s2 : G2ᴴ * (S.X0 * (S.X2 * S.Z1) * S.ZL * S.X4) * G2 = S.X0 * S.X2 * S.ZL * S.X4 := by
      rw [herm_inv_conj_mul G2 _ _ hi2.1 hi2.2, herm_inv_conj_mul G2 _ _ hi2.1 hi2.2,
        herm_inv_conj_mul G2 _ _ hi2.1 hi2.2, herm_inv_conj_mul G2 _ _ hi2.1 hi2.2]
      have h2_X0 : G2ᴴ * S.X0 * G2 = S.X0 * S.Z1 :=
        phaseGate2_conj_anti_left S.Z0 S.Z1 S.X0 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 hXZ0 cX0_Z1.symm
      have h2_X2 : G2ᴴ * S.X2 * G2 = S.X2 :=
        phaseGate2_conj_comm S.Z0 S.Z1 S.X2 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_X2 cZ1_X2
      have h2_Z1 : G2ᴴ * S.Z1 * G2 = S.Z1 :=
        phaseGate2_conj_comm S.Z0 S.Z1 S.Z1 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_Z1 rfl
      have h2_ZL : G2ᴴ * S.ZL * G2 = S.ZL :=
        phaseGate2_conj_comm S.Z0 S.Z1 S.ZL hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZL_Z0.symm cZL_Z1.symm
      have h2_X4 : G2ᴴ * S.X4 * G2 = S.X4 :=
        phaseGate2_conj_comm S.Z0 S.Z1 S.X4 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_X4 cZ1_X4
      rw [h2_X0, h2_X2, h2_Z1, h2_ZL, h2_X4]
      calc (S.X0 * S.Z1) * (S.X2 * S.Z1) * S.ZL * S.X4
          = S.X0 * (S.Z1 * S.X2) * S.Z1 * S.ZL * S.X4 := by simp only [Matrix.mul_assoc]
        _ = S.X0 * (S.X2 * S.Z1) * S.Z1 * S.ZL * S.X4 := by rw [cZ1_X2]
        _ = S.X0 * S.X2 * (S.Z1 * S.Z1) * S.ZL * S.X4 := by simp only [Matrix.mul_assoc]
        _ = S.X0 * S.X2 * S.ZL * S.X4 := by rw [hZ12, Matrix.mul_one]
    rw [s2]
    -- G1: CZ(ZL, Z0) maps X0 -> X0 * ZL, canceling ZL * ZL = 1!
    rw [herm_inv_conj_mul G1 _ _ hi1.1 hi1.2, herm_inv_conj_mul G1 _ _ hi1.1 hi1.2,
      herm_inv_conj_mul G1 _ _ hi1.1 hi1.2]
    have h1_X0 : G1ᴴ * S.X0 * G1 = S.X0 * S.ZL :=
      phaseGate2_conj_anti_right S.ZL S.Z0 S.X0 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_X0 hXZ0
    have h1_X2 : G1ᴴ * S.X2 * G1 = S.X2 :=
      phaseGate2_conj_comm S.ZL S.Z0 S.X2 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_X2 cZ0_X2
    have h1_ZL : G1ᴴ * S.ZL * G1 = S.ZL :=
      phaseGate2_conj_comm S.ZL S.Z0 S.ZL hZLh hZ0h hZL2 hZ02 cZL_Z0 rfl cZL_Z0.symm
    have h1_X4 : G1ᴴ * S.X4 * G1 = S.X4 :=
      phaseGate2_conj_comm S.ZL S.Z0 S.X4 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_X4 cZ0_X4
    rw [h1_X0, h1_X2, h1_ZL, h1_X4]
    calc (S.X0 * S.ZL) * S.X2 * S.ZL * S.X4
        = S.X0 * (S.ZL * S.X2) * S.ZL * S.X4 := by simp only [Matrix.mul_assoc]
      _ = S.X0 * (S.X2 * S.ZL) * S.ZL * S.X4 := by rw [cZL_X2]
      _ = S.X0 * S.X2 * (S.ZL * S.ZL) * S.X4 := by simp only [Matrix.mul_assoc]
      _ = S.X0 * S.X2 * S.X4 := by rw [hZL2, Matrix.mul_one]
  -- Part (ii): Exact Corrected Eq. (9): `U_CP† Z2 U_CP = (1/2)(Z2 + Z0 X1 + X3 Z4 - Z0 X1 Z2 X3 Z4)`.
  have hZ2_eq9 : (clusterUCP S)ᴴ * S.Z2 * clusterUCP S =
      (1 / 2 : ℂ) • (S.Z2 + S.Z0 * S.X1 + S.X3 * S.Z4 - S.Z0 * S.X1 * S.Z2 * S.X3 * S.Z4) := by
    rw [hUCP]
    simp only [conj_comp]
    -- G11: CCX_X(X1, X3, X2) maps Z2 -> (1/2) • (Z2 * (1 + X1 + X3 - X1 * X3))
    have t11 : G11ᴴ * S.Z2 * G11 = (1 / 2 : ℂ) • (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) :=
      phaseGate3_conj_anti_third S.X1 S.X3 S.X2 S.Z2 hX1h hX3h hX2h hX12 hX32 hX22
        cX1_X3 cX1_X2 cX2_X3.symm cX1_Z2 cZ2_X3.symm aX2_Z2
    rw [t11]
    simp only [conj_smul]
    -- Helper: push any Hermitian involution `G` through `Z2 * (1 + A + B - A * B)`.
    have push_expr : ∀ (G : Matrix α α ℂ), Gᴴ = G → G * G = 1 → ∀ (A B : Matrix α α ℂ),
        Gᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + A + B - A * B)) * G =
          (Gᴴ * S.Z2 * G) * ((1 : Matrix α α ℂ) + (Gᴴ * A * G) + (Gᴴ * B * G) - (Gᴴ * A * G) * (Gᴴ * B * G)) := by
      intro G hGh hG2 A B
      rw [herm_inv_conj_mul G _ _ hGh hG2, conj_sub, conj_add, conj_add,
        herm_inv_conj_one G hGh hG2, herm_inv_conj_mul G A B hGh hG2]
    -- G10, G9, G8, G7, G6 all commute with Z2, X1, X3!
    have t10 : G10ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) * G10 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3) := by
      rw [push_expr G10 hi10.1 hi10.2]
      rw [phaseGate2_conj_comm S.X4 S.Z2 S.Z2 hX4h hZ2h hX42 hZ22 cZ2_X4.symm cZ2_X4.symm rfl,
        phaseGate2_conj_comm S.X4 S.Z2 S.X1 hX4h hZ2h hX42 hZ22 cZ2_X4.symm cX1_X4.symm cX1_Z2.symm,
        phaseGate2_conj_comm S.X4 S.Z2 S.X3 hX4h hZ2h hX42 hZ22 cZ2_X4.symm cX3_X4.symm cZ2_X3]
    rw [t10]
    have t9 : G9ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) * G9 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3) := by
      rw [push_expr G9 hi9.1 hi9.2]
      rw [phaseGate2_conj_comm S.X0 S.Z2 S.Z2 hX0h hZ2h hX02 hZ22 cX0_Z2 cX0_Z2 rfl,
        phaseGate2_conj_comm S.X0 S.Z2 S.X1 hX0h hZ2h hX02 hZ22 cX0_Z2 cX0_X1 cX1_Z2.symm,
        phaseGate2_conj_comm S.X0 S.Z2 S.X3 hX0h hZ2h hX02 hZ22 cX0_Z2 cX0_X3 cZ2_X3]
    rw [t9]
    have t8 : G8ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) * G8 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3) := by
      rw [push_expr G8 hi8.1 hi8.2]
      rw [phaseGate2_conj_comm S.Z2 S.ZR S.Z2 hZ2h hZRh hZ22 hZR2 cZ2_ZR rfl cZ2_ZR.symm,
        phaseGate2_conj_comm S.Z2 S.ZR S.X1 hZ2h hZRh hZ22 hZR2 cZ2_ZR cX1_Z2.symm cX1_ZR.symm,
        phaseGate2_conj_comm S.Z2 S.ZR S.X3 hZ2h hZRh hZ22 hZR2 cZ2_ZR cZ2_X3 cX3_ZR.symm]
    rw [t8]
    have t7 : G7ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) * G7 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3) := by
      rw [push_expr G7 hi7.1 hi7.2]
      rw [phaseGate2_conj_comm S.ZL S.Z2 S.Z2 hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_Z2 rfl,
        phaseGate2_conj_comm S.ZL S.Z2 S.X1 hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_X1 cX1_Z2.symm,
        phaseGate2_conj_comm S.ZL S.Z2 S.X3 hZLh hZ2h hZL2 hZ22 cZL_Z2 cZL_X3 cZ2_X3]
    rw [t7]
    have t6 : G6ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) * G6 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3) := by
      rw [push_expr G6 hi6.1 hi6.2]
      rw [phaseGate2_conj_comm S.Z4 S.ZR S.Z2 hZ4h hZRh hZ42 hZR2 cZ4_ZR cZ2_Z4.symm cZ2_ZR.symm,
        phaseGate2_conj_comm S.Z4 S.ZR S.X1 hZ4h hZRh hZ42 hZR2 cZ4_ZR cX1_Z4.symm cX1_ZR.symm,
        phaseGate2_conj_comm S.Z4 S.ZR S.X3 hZ4h hZRh hZ42 hZR2 cZ4_ZR cX3_Z4.symm cX3_ZR.symm]
    rw [t6]
    -- G5: CZ(Z3, Z4) maps X3 -> X3 * Z4, Z2 and X1 fixed
    have t5 : G5ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + S.X3 - S.X1 * S.X3)) * G5 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + (S.X3 * S.Z4) - S.X1 * (S.X3 * S.Z4)) := by
      rw [push_expr G5 hi5.1 hi5.2]
      rw [phaseGate2_conj_comm S.Z3 S.Z4 S.Z2 hZ3h hZ4h hZ32 hZ42 cZ3_Z4 cZ2_Z3.symm cZ2_Z4.symm,
        phaseGate2_conj_comm S.Z3 S.Z4 S.X1 hZ3h hZ4h hZ32 hZ42 cZ3_Z4 cX1_Z3.symm cX1_Z4.symm,
        phaseGate2_conj_anti_left S.Z3 S.Z4 S.X3 hZ3h hZ4h hZ32 hZ42 cZ3_Z4 hXZ3 cX3_Z4.symm]
    rw [t5]
    -- G4: CZ(Z2, Z3) maps X3 -> X3 * Z2 (so X3 * Z4 -> (X3 * Z2) * Z4), Z2 and X1 fixed
    have t4 : G4ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + (S.X3 * S.Z4) - S.X1 * (S.X3 * S.Z4))) * G4 =
        S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + (S.X3 * S.Z2 * S.Z4) - S.X1 * (S.X3 * S.Z2 * S.Z4)) := by
      rw [push_expr G4 hi4.1 hi4.2]
      have h4_34 : G4ᴴ * (S.X3 * S.Z4) * G4 = S.X3 * S.Z2 * S.Z4 := by
        rw [herm_inv_conj_mul G4 _ _ hi4.1 hi4.2,
          phaseGate2_conj_anti_right S.Z2 S.Z3 S.X3 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cZ2_X3 hXZ3,
          phaseGate2_conj_comm S.Z2 S.Z3 S.Z4 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cZ2_Z4 cZ3_Z4]
      rw [phaseGate2_conj_comm S.Z2 S.Z3 S.Z2 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 rfl cZ2_Z3.symm,
        phaseGate2_conj_comm S.Z2 S.Z3 S.X1 hZ2h hZ3h hZ22 hZ32 cZ2_Z3 cX1_Z2.symm cX1_Z3.symm,
        h4_34]
    rw [t4]
    -- G3: CZ(Z1, Z2) maps X1 -> X1 * Z2, Z2 and X3*Z2*Z4 fixed
    have t3 : G3ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + S.X1 + (S.X3 * S.Z2 * S.Z4) -
          S.X1 * (S.X3 * S.Z2 * S.Z4))) * G3 =
        S.Z2 * ((1 : Matrix α α ℂ) + (S.X1 * S.Z2) + (S.X3 * S.Z2 * S.Z4) -
          (S.X1 * S.Z2) * (S.X3 * S.Z2 * S.Z4)) := by
      rw [push_expr G3 hi3.1 hi3.2]
      have h3_324 : G3ᴴ * (S.X3 * S.Z2 * S.Z4) * G3 = S.X3 * S.Z2 * S.Z4 := by
        rw [herm_inv_conj_mul G3 _ _ hi3.1 hi3.2, herm_inv_conj_mul G3 _ _ hi3.1 hi3.2,
          phaseGate2_conj_comm S.Z1 S.Z2 S.X3 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZ1_X3 cZ2_X3,
          phaseGate2_conj_comm S.Z1 S.Z2 S.Z2 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZ1_Z2 rfl,
          phaseGate2_conj_comm S.Z1 S.Z2 S.Z4 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZ1_Z4 cZ2_Z4]
      rw [phaseGate2_conj_comm S.Z1 S.Z2 S.Z2 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 cZ1_Z2 rfl,
        phaseGate2_conj_anti_left S.Z1 S.Z2 S.X1 hZ1h hZ2h hZ12 hZ22 cZ1_Z2 hXZ1 cX1_Z2.symm,
        h3_324]
    rw [t3]
    -- G2: CZ(Z0, Z1) maps X1 -> X1 * Z0 (so X1 * Z2 -> X1 * Z0 * Z2), others fixed
    have t2 : G2ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + (S.X1 * S.Z2) + (S.X3 * S.Z2 * S.Z4) -
          (S.X1 * S.Z2) * (S.X3 * S.Z2 * S.Z4))) * G2 =
        S.Z2 * ((1 : Matrix α α ℂ) + (S.X1 * S.Z0 * S.Z2) + (S.X3 * S.Z2 * S.Z4) -
          (S.X1 * S.Z0 * S.Z2) * (S.X3 * S.Z2 * S.Z4)) := by
      rw [push_expr G2 hi2.1 hi2.2]
      have h2_12 : G2ᴴ * (S.X1 * S.Z2) * G2 = S.X1 * S.Z0 * S.Z2 := by
        rw [herm_inv_conj_mul G2 _ _ hi2.1 hi2.2,
          phaseGate2_conj_anti_right S.Z0 S.Z1 S.X1 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_X1 hXZ1,
          phaseGate2_conj_comm S.Z0 S.Z1 S.Z2 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_Z2 cZ1_Z2]
      have h2_324 : G2ᴴ * (S.X3 * S.Z2 * S.Z4) * G2 = S.X3 * S.Z2 * S.Z4 := by
        rw [herm_inv_conj_mul G2 _ _ hi2.1 hi2.2, herm_inv_conj_mul G2 _ _ hi2.1 hi2.2,
          phaseGate2_conj_comm S.Z0 S.Z1 S.X3 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_X3 cZ1_X3,
          phaseGate2_conj_comm S.Z0 S.Z1 S.Z2 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_Z2 cZ1_Z2,
          phaseGate2_conj_comm S.Z0 S.Z1 S.Z4 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_Z4 cZ1_Z4]
      rw [phaseGate2_conj_comm S.Z0 S.Z1 S.Z2 hZ0h hZ1h hZ02 hZ12 cZ0_Z1 cZ0_Z2 cZ1_Z2,
        h2_12, h2_324]
    rw [t2]
    -- G1: CZ(ZL, Z0) commutes with Z2, X1, Z0, X3, Z4!
    have t1 : G1ᴴ * (S.Z2 * ((1 : Matrix α α ℂ) + (S.X1 * S.Z0 * S.Z2) + (S.X3 * S.Z2 * S.Z4) -
          (S.X1 * S.Z0 * S.Z2) * (S.X3 * S.Z2 * S.Z4))) * G1 =
        S.Z2 * ((1 : Matrix α α ℂ) + (S.X1 * S.Z0 * S.Z2) + (S.X3 * S.Z2 * S.Z4) -
          (S.X1 * S.Z0 * S.Z2) * (S.X3 * S.Z2 * S.Z4)) := by
      rw [push_expr G1 hi1.1 hi1.2]
      have h1_102 : G1ᴴ * (S.X1 * S.Z0 * S.Z2) * G1 = S.X1 * S.Z0 * S.Z2 := by
        rw [herm_inv_conj_mul G1 _ _ hi1.1 hi1.2, herm_inv_conj_mul G1 _ _ hi1.1 hi1.2,
          phaseGate2_conj_comm S.ZL S.Z0 S.X1 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_X1 cZ0_X1,
          phaseGate2_conj_comm S.ZL S.Z0 S.Z0 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_Z0 rfl,
          phaseGate2_conj_comm S.ZL S.Z0 S.Z2 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_Z2 cZ0_Z2]
      have h1_324 : G1ᴴ * (S.X3 * S.Z2 * S.Z4) * G1 = S.X3 * S.Z2 * S.Z4 := by
        rw [herm_inv_conj_mul G1 _ _ hi1.1 hi1.2, herm_inv_conj_mul G1 _ _ hi1.1 hi1.2,
          phaseGate2_conj_comm S.ZL S.Z0 S.X3 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_X3 cZ0_X3,
          phaseGate2_conj_comm S.ZL S.Z0 S.Z2 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_Z2 cZ0_Z2,
          phaseGate2_conj_comm S.ZL S.Z0 S.Z4 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_Z4 cZ0_Z4]
      rw [phaseGate2_conj_comm S.ZL S.Z0 S.Z2 hZLh hZ0h hZL2 hZ02 cZL_Z0 cZL_Z2 cZ0_Z2,
        h1_102, h1_324]
    rw [t1]
    -- Expand `Z2 * (...)` and cancel `Z2 * Z2 = 1`!
    congr 1
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]
    have hterm1 : S.Z2 * (S.X1 * S.Z0 * S.Z2) = S.Z0 * S.X1 := by
      calc S.Z2 * (S.X1 * S.Z0 * S.Z2)
          = (S.Z2 * S.X1) * S.Z0 * S.Z2 := by simp only [Matrix.mul_assoc]
        _ = (S.X1 * S.Z2) * S.Z0 * S.Z2 := by rw [← cX1_Z2]
        _ = S.X1 * (S.Z2 * S.Z0) * S.Z2 := by simp only [Matrix.mul_assoc]
        _ = S.X1 * (S.Z0 * S.Z2) * S.Z2 := by rw [← cZ0_Z2]
        _ = (S.X1 * S.Z0) * (S.Z2 * S.Z2) := by simp only [Matrix.mul_assoc]
        _ = S.Z0 * S.X1 := by rw [hZ22, Matrix.mul_one, ← cZ0_X1]
    have hterm2 : S.Z2 * (S.X3 * S.Z2 * S.Z4) = S.X3 * S.Z4 := by
      calc S.Z2 * (S.X3 * S.Z2 * S.Z4)
          = (S.Z2 * S.X3) * S.Z2 * S.Z4 := by simp only [Matrix.mul_assoc]
        _ = (S.X3 * S.Z2) * S.Z2 * S.Z4 := by rw [cZ2_X3]
        _ = S.X3 * (S.Z2 * S.Z2) * S.Z4 := by simp only [Matrix.mul_assoc]
        _ = S.X3 * S.Z4 := by rw [hZ22, Matrix.mul_one]
    have hterm3 : S.Z2 * (S.X1 * S.Z0 * S.Z2 * (S.X3 * S.Z2 * S.Z4)) =
        S.Z0 * S.X1 * S.Z2 * S.X3 * S.Z4 := by
      calc S.Z2 * (S.X1 * S.Z0 * S.Z2 * (S.X3 * S.Z2 * S.Z4))
          = (S.Z2 * (S.X1 * S.Z0 * S.Z2)) * (S.X3 * S.Z2 * S.Z4) := by simp only [Matrix.mul_assoc]
        _ = (S.Z0 * S.X1) * (S.X3 * S.Z2 * S.Z4) := by rw [hterm1]
        _ = S.Z0 * S.X1 * (S.X3 * S.Z2) * S.Z4 := by simp only [Matrix.mul_assoc]
        _ = S.Z0 * S.X1 * (S.Z2 * S.X3) * S.Z4 := by rw [← cZ2_X3]
        _ = S.Z0 * S.X1 * S.Z2 * S.X3 * S.Z4 := by simp only [Matrix.mul_assoc]
    rw [hterm1, hterm2, hterm3]
  refine ⟨hX2_eq8, hZ2_eq9, ?_, ?_⟩
  · unfold correctedEq9Mult; norm_num
  · unfold correctedEq9Mult printedEq9Mult; norm_num

/-! ## Section 2: Single-Qubit Pauli Channel Overlap (Eq. (5), Eq. (15), p. 11) -/

/-- Single-qubit Pauli matrices `X, Y, Z`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Anisotropic single-qubit depolarization / Pauli error channel Eq. (15) (p. 11). -/
def pauliChannel (px py pz : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - px - py - pz : ℝ) : ℂ) • ρ +
  (px : ℂ) • (pauliX * ρ * pauliX) +
  (py : ℂ) • (pauliY * ρ * pauliY) +
  (pz : ℂ) • (pauliZ * ρ * pauliZ)

/-- Density matrices `|±x⟩⟨±x|, |±y⟩⟨±y|, |±z⟩⟨±z|` of the 6 Pauli eigenstates. -/
noncomputable def pauliEigenRho : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
  | 1 => !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
  | 2 => !![(1 / 2 : ℂ), -Complex.I / 2; Complex.I / 2, (1 / 2 : ℂ)]
  | 3 => !![(1 / 2 : ℂ), Complex.I / 2; -Complex.I / 2, (1 / 2 : ℂ)]
  | 4 => !![(1 : ℂ), 0; 0, 0]
  | 5 => !![(0 : ℂ), 0; 0, 1]

/-- **Eq. (5), Eq. (15) & p. 11: Exact 6-state Pauli-eigenstate overlap and `p_tot = 1.5 (1 - f̄_q)`.**
For ANY anisotropic Pauli channel `(p_x, p_y, p_z)`:
- `Tr(ρ_{|±x⟩} N_1(ρ_{|±x⟩})) = 1 - p_y - p_z`,
- `Tr(ρ_{|±y⟩} N_1(ρ_{|±y⟩})) = 1 - p_x - p_z`,
- `Tr(ρ_{|±z⟩} N_1(ρ_{|±z⟩})) = 1 - p_x - p_y`,
- The 6-state average overlap equals `f̄_q = 1 - (2/3)(p_x + p_y + p_z)`, and
  `(3/2)(1 - f̄_q) = p_x + p_y + p_z` identically. -/
theorem eq5_eq15_pauli_channel_overlap_and_logical_error (px py pz : ℝ) :
    let overlap : Fin 6 → ℂ := fun k =>
      Matrix.trace (pauliEigenRho k * pauliChannel px py pz (pauliEigenRho k))
    overlap 0 = ((1 - py - pz : ℝ) : ℂ) ∧
    overlap 1 = ((1 - py - pz : ℝ) : ℂ) ∧
    overlap 2 = ((1 - px - pz : ℝ) : ℂ) ∧
    overlap 3 = ((1 - px - pz : ℝ) : ℂ) ∧
    overlap 4 = ((1 - px - py : ℝ) : ℂ) ∧
    overlap 5 = ((1 - px - py : ℝ) : ℂ) ∧
    (1 / 6 : ℂ) * (∑ k : Fin 6, overlap k) = ((1 - (2 / 3 : ℝ) * (px + py + pz) : ℝ) : ℂ) ∧
    (3 / 2 : ℂ) * (1 - (1 / 6 : ℂ) * (∑ k : Fin 6, overlap k)) = ((px + py + pz : ℝ) : ℂ) := by
  dsimp only
  have h0 : Matrix.trace (pauliEigenRho 0 * pauliChannel px py pz (pauliEigenRho 0)) =
      ((1 - py - pz : ℝ) : ℂ) := by
    simp [pauliEigenRho, pauliChannel, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h1 : Matrix.trace (pauliEigenRho 1 * pauliChannel px py pz (pauliEigenRho 1)) =
      ((1 - py - pz : ℝ) : ℂ) := by
    simp [pauliEigenRho, pauliChannel, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h2 : Matrix.trace (pauliEigenRho 2 * pauliChannel px py pz (pauliEigenRho 2)) =
      ((1 - px - pz : ℝ) : ℂ) := by
    simp [pauliEigenRho, pauliChannel, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    ring_nf
    simp only [Complex.I_sq, hI4]
    ring
  have h3 : Matrix.trace (pauliEigenRho 3 * pauliChannel px py pz (pauliEigenRho 3)) =
      ((1 - px - pz : ℝ) : ℂ) := by
    simp [pauliEigenRho, pauliChannel, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    ring_nf
    simp only [Complex.I_sq, hI4]
    ring
  have h4 : Matrix.trace (pauliEigenRho 4 * pauliChannel px py pz (pauliEigenRho 4)) =
      ((1 - px - py : ℝ) : ℂ) := by
    simp [pauliEigenRho, pauliChannel, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
  have h5 : Matrix.trace (pauliEigenRho 5 * pauliChannel px py pz (pauliEigenRho 5)) =
      ((1 - px - py : ℝ) : ℂ) := by
    simp [pauliEigenRho, pauliChannel, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
  have havg : (1 / 6 : ℂ) *
      (∑ k : Fin 6, Matrix.trace (pauliEigenRho k * pauliChannel px py pz (pauliEigenRho k))) =
      ((1 - (2 / 3 : ℝ) * (px + py + pz) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    push_cast
    ring
  refine ⟨h0, h1, h2, h3, h4, h5, havg, ?_⟩
  rw [havg]
  push_cast
  ring

/-! ## Section 3: Rydberg Multi-Qubit Gate Sum, Confirmed Erratum `e002`, and QCNN Parameters -/

/-- Exact multi-qubit gate count in the `k`-th (`0`-indexed) convolution-pooling unit with
`N / 3^{k+1}` three-spin blocks (`4 C_z Z + 1 C_x C_x X + 2 C_x Z = 7` gates per block). -/
noncomputable def rydbergLayerGatesCorrected (N : ℝ) (k : ℕ) : ℝ :=
  (4 * N + N + 2 * N) / (3 : ℝ) ^ (k + 1)

/-- Printed Methods p. 10 multi-qubit gate count for the `(k+1)`-th unit (`7 N / 3^k`,
with `3^{(k+1)-1} = 3^k` instead of `3^{k+1}`). -/
noncomputable def rydbergLayerGatesPrinted (N : ℝ) (k : ℕ) : ℝ :=
  (4 * N + N + 2 * N) / (3 : ℝ) ^ k

/-- **Methods Experimental Resource Analysis (pp. 7, 10) & QEC Parameter Count (pp. 6, 11):
Exact Rydberg Gate Sum, Confirmed Erratum `e002`, and Gell-Mann Parameter Count.**
For any input size `N > 0` and QCNN depth `d ≥ 1`:
(i) Summing the `d - 1` convolution-pooling units with `7 N / 3^{k+1}` gates (`k = 0, …, d - 2`)
    plus `N / 3^{d-1}` FC `C_z Z` gates equals the paper's exact total
    `(7N/2)(1 - 1/3^{d-1}) + N / 3^{d-1}`, which is strictly `< (7/2) N + N` (`O(N)` multi-qubit
    gates with `4d` parallel single-qubit depth);
(ii) **Confirmed Erratum `e002`**: Summing the printed Methods p. 10 per-layer formula
     `4N/3^{j-1} + N/3^{j-1} + 2N/3^{j-1}` over `j = 1, …, d - 1` gives
     `(21N/2)(1 - 1/3^{d-1}) = 3 * ((7N/2)(1 - 1/3^{d-1}))`, strictly exceeding the paper's printed
     total by a factor of `3` for every `d ≥ 2` (e.g. `63 ≠ 21` at `N = 9, d = 2`);
(iii) Two-layer `N = 9` QEC QCNN Gell-Mann count: `2 * (4^3 - 1) = 126` variational parameters. -/
theorem rydberg_gate_counts_erratum_e002_and_qcnn_params (N : ℝ) (hN : 0 < N) (d : ℕ) (_hd : 1 ≤ d) :
    (∑ k ∈ Finset.range (d - 1), rydbergLayerGatesCorrected N k) + N / (3 : ℝ) ^ (d - 1) =
      (7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1)) + N / (3 : ℝ) ^ (d - 1) ∧
    (∑ k ∈ Finset.range (d - 1), rydbergLayerGatesPrinted N k) =
      3 * ((7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1))) ∧
    (2 ≤ d →
      (7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1)) <
        ∑ k ∈ Finset.range (d - 1), rydbergLayerGatesPrinted N k) ∧
    ((∑ k ∈ Finset.range (d - 1), rydbergLayerGatesCorrected N k) + N / (3 : ℝ) ^ (d - 1) ≤
      (9 / 2 : ℝ) * N) ∧
    (2 * (4 ^ 3 - 1 : ℕ) = 126) := by
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((1 / 3 : ℝ) ^ k) =
      (3 / 2 : ℝ) * (1 - 1 / (3 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, one_div_pow, pow_succ]
      have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h3]
      ring
  have hgeom' := hgeom (d - 1)
  have hcorr : ∑ k ∈ Finset.range (d - 1), rydbergLayerGatesCorrected N k =
      (7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1)) := by
    have hterm : ∀ k : ℕ, rydbergLayerGatesCorrected N k = (7 * N / 3) * (1 / 3 : ℝ) ^ k := by
      intro k
      unfold rydbergLayerGatesCorrected
      rw [one_div_pow, pow_succ]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hgeom']
    ring
  have hprint : ∑ k ∈ Finset.range (d - 1), rydbergLayerGatesPrinted N k =
      3 * ((7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1))) := by
    have hterm : ∀ k : ℕ, rydbergLayerGatesPrinted N k = (7 * N) * (1 / 3 : ℝ) ^ k := by
      intro k
      unfold rydbergLayerGatesPrinted
      rw [one_div_pow]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hgeom']
    ring
  refine ⟨by rw [hcorr], hprint, ?_, ?_, by decide⟩
  · intro hd2
    rw [hprint]
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := by
      have h1 : 1 ≤ d - 1 := by omega
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := by ring
        _ ≤ (3 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) h1
    have hinv : 1 / (3 : ℝ) ^ (d - 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpos : 0 < (7 * N / 2) * (1 - 1 / (3 : ℝ) ^ (d - 1)) := by
      have : 0 < 1 - 1 / (3 : ℝ) ^ (d - 1) := by linarith
      nlinarith
    linarith
  · rw [hcorr]
    have hinv_pos : 0 < 1 / (3 : ℝ) ^ (d - 1) := by positivity
    have hinv_le1 : 1 / (3 : ℝ) ^ (d - 1) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
      rw [div_le_one (by positivity)]
      exact h1
    have hdiv : N / (3 : ℝ) ^ (d - 1) = N * (1 / (3 : ℝ) ^ (d - 1)) := by ring
    rw [hdiv]
    nlinarith

end QatlibQuantumMachineLearning.Papers.CongQCNN19
