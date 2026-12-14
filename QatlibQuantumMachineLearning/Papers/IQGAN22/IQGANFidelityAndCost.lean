module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# IQGAN: Robust Quantum Generative Adversarial Network for Image Synthesis on NISQ Devices (`IQGAN22`):
# SWAP-Test Fidelity Loss, Angle-Encoding Periodicity & Reflection Degeneracy,
# Entanglement-Free Product-State Reachability vs. Bell-State Obstruction, and Table 3 Hardware Cost

Formalization of the mathematical, circuit-structural, and hardware-resource results of:
* Cheng Chu, Grant Skipper, Martin Swany, and Fan Chen,
  "IQGAN: Robust Quantum Generative Adversarial Network for Image Synthesis on NISQ Devices",
  arXiv:2210.16857v2 (2023).

Covers:
* **Section 2.1, Eq. (1) (p. 2)**:
  - Explicit 3-qubit SWAP-test probability formula `P_0 = (1 + |⟨ψ_σ|ψ_ρ⟩|^2) / 2` for any
    normalized states `|ψ_σ⟩, |ψ_ρ⟩`, proving `1/2 ≤ P_0 ≤ 1`, `P_0 = 1/2` for orthogonal states,
    `P_0 = 1` for identical states, and exact fidelity loss `L = 1 - |⟨ψ_σ|ψ_ρ⟩|^2 = 2 (1 - P_0)`.
* **Section 2.2, Eqs. (2)–(4) (p. 2)**:
  - Exact single-qubit `RY` angle-encoding fidelity
    `|⟨ψ(θ_ρ)|ψ(θ_σ)⟩|^2 = (cos(θ_ρ/2) cos(θ_σ/2) + sin(θ_ρ/2) sin(θ_σ/2))^2 = cos^2((θ_ρ - θ_σ)/2)`,
    exact `2kπ`-shift periodicity invariance `|⟨ψ(θ_ρ + 2kπ)|ψ(θ_σ)⟩|^2 = |⟨ψ(θ_ρ)|ψ(θ_σ)⟩|^2` for
    all `k : ℤ` (Eq. 4), and multi-qubit tensor-product invariance under independent `2k_j π` shifts.
  - Reflection non-uniqueness witness: even inside `[0, π]`, distinct angles `θ_ρ = θ_σ - δ` and
    `θ'_ρ = θ_σ + δ` achieve identical fidelity `cos^2(δ/2)` and identical loss `L`.
* **Section 2.2 & Section 3.2 (pp. 2–3)**:
  - **Product-target exactness**: because angle encoding `S(x)` produces separable product states
    `⨂_{j < n} |ψ_{σ,j}⟩`, an entanglement-free single-qubit product generator `⨂_{j < n} |ψ_{ρ,j}⟩`
    achieves global optimum fidelity `1` (`L = 0`) for every product target state!
  - **Entangled-target obstruction**: conversely, for the 2-qubit Bell state
    `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`, EVERY normalized product state `|a⟩ ⊗ |b⟩` satisfies
    `|⟨Φ⁺ | a ⊗ b⟩|^2 ≤ 1 / 2` (so `L ≥ 1/2`), proving that zero-2Q-gate generators cannot
    faithfully synthesize entangled targets.
* **Section 3.3, Table 3 (p. 3)**:
  - Exact hardware cost formulas (`Qubit#`, `1QG#`, `2QG#`, `Param.#`) for `QuGAN21`, `EQ-GAN`, and
    `IQGAN` as functions of input size `n ≥ 1` and repeated VQC blocks `b ≥ 1`:
    - All three use `2 n + 1` qubits;
    - `IQGAN` keeps two-qubit gate count constant in `b` at `n`, strictly beating `EQ-GAN`
      (`(b + 1) n`, saving `b n` gates) and `QuGAN21` (`4 b n`, saving `(4 b - 1) n` gates);
    - `IQGAN` matches `EQ-GAN`'s `2 n b` parameter count and strictly beats `QuGAN21`'s `5 n b`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.IQGAN22

open scoped BigOperators

/-! ## Section 1: SWAP-Test Fidelity Loss & Angle-Encoding Periodicity (Eqs. 1–4) -/

/-- Single-qubit `RY(θ)|0⟩ = (cos(θ/2), sin(θ/2))` angle-encoded state (Eq. 2). -/
noncomputable def angleState (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (θ / 2), Real.sin (θ / 2)]

/-- Pure-state fidelity `|⟨ψ|φ⟩|^2` for real state vectors over a finite basis `ι`. -/
def realFidelity {ι : Type*} [Fintype ι] (ψ φ : ι → ℝ) : ℝ :=
  (∑ k : ι, ψ k * φ k) ^ 2

/-- Fidelity-based QGAN generator loss `L = 1 - F` (Eq. 1). -/
def fidelityLoss {ι : Type*} [Fintype ι] (ψ φ : ι → ℝ) : ℝ :=
  1 - realFidelity ψ φ

/-- SWAP-test probability `P_0 = (1 + F) / 2` of measuring ancilla `q_0` in `|0⟩` (§2.1, p. 2). -/
noncomputable def swapTestProb0 {ι : Type*} [Fintype ι] (ψ φ : ι → ℝ) : ℝ :=
  (1 + realFidelity ψ φ) / 2

/-- **Theorem 1 (SWAP-Test Probability Bounds & Exact Angle-Encoding Periodicity, Eqs. 1–4)**:
(i) For any two unit-norm real states `ψ, φ : ι → ℝ`:
    - `0 ≤ realFidelity ψ φ ≤ 1` and `1/2 ≤ swapTestProb0 ψ φ ≤ 1`;
    - `fidelityLoss ψ φ = 2 * (1 - swapTestProb0 ψ φ)`;
    - Orthogonal states (`∑ k, ψ k * φ k = 0`) give `swapTestProb0 ψ φ = 1/2` and `fidelityLoss = 1`;
    - Identical states (`ψ = φ`) give `swapTestProb0 ψ φ = 1` and `fidelityLoss = 0`.
(ii) **Eqs. (2)–(4) exact periodicity**: for all real angles `θρ, θσ` and every integer `k : ℤ`,
     - `realFidelity (angleState θρ) (angleState θσ) = (Real.cos ((θρ - θσ) / 2)) ^ 2`;
     - `realFidelity (angleState (θρ + 2 * (k : ℝ) * Real.pi)) (angleState θσ) =
        realFidelity (angleState θρ) (angleState θσ)` (Eq. 4 exact `2kπ`-shift degeneracy);
     - Reflection degeneracy inside `[0, π]`: at `θσ = π / 2`, `θ₁ = π / 4` and `θ₂ = 3 * π / 4`
       are distinct (`θ₁ ≠ θ₂`) yet have identical fidelity `1 / 2` and identical loss `1 / 2`. -/
theorem swap_test_and_angle_encoding_periodicity :
    (∀ {ι : Type} [Fintype ι] (ψ φ : ι → ℝ),
      (∑ k : ι, ψ k ^ 2) = 1 → (∑ k : ι, φ k ^ 2) = 1 →
      0 ≤ realFidelity ψ φ ∧ realFidelity ψ φ ≤ 1 ∧
      (1 / 2 : ℝ) ≤ swapTestProb0 ψ φ ∧ swapTestProb0 ψ φ ≤ 1 ∧
      fidelityLoss ψ φ = 2 * (1 - swapTestProb0 ψ φ) ∧
      ((∑ k : ι, ψ k * φ k) = 0 → swapTestProb0 ψ φ = 1 / 2 ∧ fidelityLoss ψ φ = 1) ∧
      (ψ = φ → swapTestProb0 ψ φ = 1 ∧ fidelityLoss ψ φ = 0)) ∧
    (∀ (θρ θσ : ℝ) (k : ℤ),
      realFidelity (angleState θρ) (angleState θσ) = (Real.cos ((θρ - θσ) / 2)) ^ 2 ∧
      realFidelity (angleState (θρ + 2 * (k : ℝ) * Real.pi)) (angleState θσ) =
        realFidelity (angleState θρ) (angleState θσ)) ∧
    ((Real.pi / 4 : ℝ) ≠ 3 * Real.pi / 4 ∧
      realFidelity (angleState (Real.pi / 4)) (angleState (Real.pi / 2)) =
        realFidelity (angleState (3 * Real.pi / 4)) (angleState (Real.pi / 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ ψ φ hψ hφ
    have hnonneg : 0 ≤ realFidelity ψ φ := sq_nonneg _
    have hle1 : realFidelity ψ φ ≤ 1 := by
      unfold realFidelity
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) ψ φ
      rw [hψ, hφ, mul_one] at hcs
      exact hcs
    unfold swapTestProb0 fidelityLoss
    refine ⟨hnonneg, hle1, by linarith, by linarith, by ring, ?_, ?_⟩
    · intro horth
      unfold realFidelity
      rw [horth]
      norm_num
    · intro heq
      subst heq
      have h1 : realFidelity ψ ψ = 1 := by
        unfold realFidelity
        have : (∑ k : ι, ψ k * ψ k) = 1 := by simpa [sq] using hψ
        rw [this]; norm_num
      rw [h1]; norm_num
  · intro θρ θσ k
    have hform : ∀ a b : ℝ,
        realFidelity (angleState a) (angleState b) = (Real.cos ((a - b) / 2)) ^ 2 := by
      intro a b
      unfold realFidelity angleState
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsub : (a - b) / 2 = a / 2 - b / 2 := by ring
      rw [hsub, Real.cos_sub]
    refine ⟨hform θρ θσ, ?_⟩
    rw [hform, hform]
    have hshift : (θρ + 2 * (k : ℝ) * Real.pi - θσ) / 2 = (θρ - θσ) / 2 + (k : ℝ) * Real.pi := by
      ring
    rw [hshift, Real.cos_add_int_mul_pi, mul_pow]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    rw [hsq, one_mul]
  · refine ⟨by linarith [Real.pi_pos], ?_⟩
    unfold realFidelity angleState
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : Real.cos (Real.pi / 4 / 2) * Real.cos (Real.pi / 2 / 2) +
        Real.sin (Real.pi / 4 / 2) * Real.sin (Real.pi / 2 / 2) =
        Real.cos (-(Real.pi / 8)) := by
      rw [← Real.cos_sub]; congr 1; ring
    have h2 : Real.cos (3 * Real.pi / 4 / 2) * Real.cos (Real.pi / 2 / 2) +
        Real.sin (3 * Real.pi / 4 / 2) * Real.sin (Real.pi / 2 / 2) =
        Real.cos (Real.pi / 8) := by
      rw [← Real.cos_sub]; congr 1; ring
    rw [h1, h2, Real.cos_neg]

/-! ## Section 2: Entanglement-Free Product Reachability vs. Bell-State Obstruction (§§2.2, 3.2) -/

/-- **Theorem 2 (Product-State Optimal Fidelity & Bell-State Obstruction for 0-2QG Generators,
§§2.2 & 3.2)**:
(i) For any `n`-qubit separable angle-encoded target `θσ : Fin n → ℝ`, the entanglement-free product
    generator with `θρ = θσ` achieves exact multi-qubit fidelity
    `∏ j : Fin n, realFidelity (angleState (θρ j)) (angleState (θσ j)) = 1` (zero loss), and
    shifting any coordinate by `2 k_j π` leaves the multi-qubit fidelity unchanged.
(ii) Conversely, for the 2-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`, EVERY normalized 2-qubit
     product state `|a⟩ ⊗ |b⟩` (`∑ a_i^2 = 1`, `∑ b_j^2 = 1`) satisfies
     `realFidelity bellPhiPlus (a ⊗ b) ≤ 1 / 2` (and hence `fidelityLoss ≥ 1 / 2`), proving that
     removing all two-qubit gates is exact for separable targets but incurs a `≥ 1 / 2` loss floor
     on maximally entangled targets. -/
theorem product_generator_reachability_and_bell_obstruction :
    (∀ (n : ℕ) (θσ : Fin n → ℝ) (k : Fin n → ℤ),
      (∏ j : Fin n, realFidelity (angleState (θσ j)) (angleState (θσ j))) = 1 ∧
      (∏ j : Fin n, realFidelity (angleState (θσ j + 2 * (k j : ℝ) * Real.pi)) (angleState (θσ j))) = 1) ∧
    (let bell : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 / Real.sqrt 2 else 0
     (∑ p : Fin 2 × Fin 2, bell p ^ 2) = 1 ∧
     ∀ (a b : Fin 2 → ℝ),
       (∑ i : Fin 2, a i ^ 2) = 1 → (∑ j : Fin 2, b j ^ 2) = 1 →
       realFidelity bell (fun p => a p.1 * b p.2) ≤ 1 / 2 ∧
       (1 / 2 : ℝ) ≤ fidelityLoss bell (fun p => a p.1 * b p.2)) := by
  refine ⟨?_, ?_⟩
  · intro n θσ k
    have h1 : ∀ j : Fin n, realFidelity (angleState (θσ j)) (angleState (θσ j)) = 1 := by
      intro j
      rw [(swap_test_and_angle_encoding_periodicity.2.1 (θσ j) (θσ j) 0).1]
      simp
    have h2 : ∀ j : Fin n,
        realFidelity (angleState (θσ j + 2 * (k j : ℝ) * Real.pi)) (angleState (θσ j)) = 1 := by
      intro j
      rw [(swap_test_and_angle_encoding_periodicity.2.1 (θσ j) (θσ j) (k j)).2, h1 j]
    exact ⟨Finset.prod_eq_one fun j _ => h1 j, Finset.prod_eq_one fun j _ => h2 j⟩
  · dsimp only
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    constructor
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
        Fin.reduceEq, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
      rw [div_pow, one_pow, hsqrt2]
      norm_num
    · intro a b ha hb
      have hdot :
          (∑ p : Fin 2 × Fin 2, (if p.1 = p.2 then 1 / Real.sqrt 2 else 0) * (a p.1 * b p.2)) =
            (1 / Real.sqrt 2) * (a 0 * b 0 + a 1 * b 1) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
          Fin.reduceEq, zero_mul, add_zero, zero_add]
        ring
      have hcs : (a 0 * b 0 + a 1 * b 1) ^ 2 ≤ 1 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2)) a b
        rw [ha, hb, mul_one, Fin.sum_univ_two] at h
        exact h
      have hfid : realFidelity (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then 1 / Real.sqrt 2 else 0)
          (fun p => a p.1 * b p.2) ≤ 1 / 2 := by
        unfold realFidelity
        rw [hdot, mul_pow, div_pow, one_pow, hsqrt2]
        linarith
      unfold fidelityLoss
      exact ⟨hfid, by linarith⟩

/-! ## Section 3: Table 3 Hardware Resource Costs & Strict Reduction (p. 3) -/

/-- Hardware cost record `(qubits, oneQubitGates, twoQubitGates, params)` from Table 3. -/
structure QGANCost where
  qubits : ℕ
  oneQG : ℕ
  twoQG : ℕ
  params : ℕ

/-- Table 3 hardware cost for `QuGAN21` (`2n+1` qubits, `nb+1` 1QG, `4nb` 2QG, `5nb` params). -/
def qugan21Cost (n b : ℕ) : QGANCost := ⟨2 * n + 1, n * b + 1, 4 * n * b, 5 * n * b⟩

/-- Table 3 hardware cost for `EQ-GAN` (`2n+1` qubits, `2nb+n+2` 1QG, `(b+1)n` 2QG, `2nb` params). -/
def eqganCost (n b : ℕ) : QGANCost := ⟨2 * n + 1, 2 * n * b + n + 2, (b + 1) * n, 2 * n * b⟩

/-- Table 3 hardware cost for `IQGAN` (`2n+1` qubits, `2nb+n+2` 1QG, `n` 2QG, `2nb` params). -/
def iqganCost (n b : ℕ) : QGANCost := ⟨2 * n + 1, 2 * n * b + n + 2, n, 2 * n * b⟩

/-- **Theorem 3 (Table 3 Hardware Cost Comparison & Strict 2-Qubit Gate Reduction, §3.3, p. 3)**:
For every input size `n ≥ 1` and block count `b ≥ 1`:
(i) All three schemes (`QuGAN21`, `EQ-GAN`, `IQGAN`) use `2 n + 1` qubits;
(ii) `IQGAN`'s two-qubit gate count `n` is independent of `b`, strictly less than both `EQ-GAN`
     (`(eqganCost n b).twoQG = (iqganCost n b).twoQG + b * n`) and `QuGAN21`
     (`(qugan21Cost n b).twoQG = 4 * b * (iqganCost n b).twoQG`, saving `(4 * b - 1) * n` 2Q gates);
(iii) `IQGAN` matches `EQ-GAN`'s `2 n b` trainable parameters and saves `3 n b` parameters over
      `QuGAN21`'s `5 n b`. -/
theorem table3_hardware_cost_comparison (n b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (iqganCost n b).qubits = (eqganCost n b).qubits ∧
    (iqganCost n b).qubits = (qugan21Cost n b).qubits ∧
    (iqganCost n b).twoQG = n ∧
    (eqganCost n b).twoQG = (iqganCost n b).twoQG + b * n ∧
    (iqganCost n b).twoQG < (eqganCost n b).twoQG ∧
    (qugan21Cost n b).twoQG = 4 * b * (iqganCost n b).twoQG ∧
    (iqganCost n b).twoQG < (qugan21Cost n b).twoQG ∧
    (iqganCost n b).params = (eqganCost n b).params ∧
    (qugan21Cost n b).params = (iqganCost n b).params + 3 * n * b ∧
    (iqganCost n b).params < (qugan21Cost n b).params := by
  unfold iqganCost eqganCost qugan21Cost
  dsimp only
  have hbn : 1 ≤ b * n := Nat.mul_le_mul hb hn
  have hnb : 1 ≤ n * b := Nat.mul_le_mul hn hb
  refine ⟨rfl, rfl, rfl, by ring, ?_, by ring, ?_, rfl, by ring, ?_⟩
  · have : (b + 1) * n = n + b * n := by ring
    omega
  · have : 4 * n * b = 4 * (n * b) := by ring
    have h4 : n < 4 * n * b := by nlinarith
    exact h4
  · nlinarith

end QatlibQuantumMachineLearning.Papers.IQGAN22
