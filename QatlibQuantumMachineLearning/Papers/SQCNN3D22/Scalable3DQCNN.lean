module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# 3D Scalable Quantum Convolutional Neural Networks for Point Cloud Data Processing (`SQCNN3D22`):
# 3D Reuploading Schedule, Controlled-U Filter Unitarity, RF-Train Bounds & Welch Diversity Floor,
# and Joint Cross-Entropy + Reverse-Fidelity Training Loss Bounds

Formalization of the mathematical, circuit-structural, and resource results of:
* Hankyul Baek, Won Joon Yun, and Joongheon Kim,
  "3D Scalable Quantum Convolutional Neural Networks for Point Cloud Data Processing in
  Classification Applications", arXiv:2210.09728v1 (2022).

Covers:
* **Sections II.B & III.B, Eq. (1) & Fig. 1 (pp. 2–4)**:
  - 3D voxel patch multi-qubit data-reuploading step count `reuploadSteps κ q = ⌈κ^3 / q⌉`
    (verifying Fig. 1's `q = 4, κ = 2` → `2` reuploading layers, and `q = 4, κ = 3` → `7`,
    `q = 4, κ = 4` → `16`), with `q * reuploadSteps κ q ≥ κ^3`.
  - Exact `4 × 4` block-diagonal controlled-`U` gate unitarity (`CUᴴ * CU = 1` whenever `Uᴴ * U = 1`)
    and local Pauli-`Z` observable expectation range `⟨O_k⟩ ∈ [-1, 1]`.
* **Section III.C, Eq. (2) (p. 4)**:
  - Reverse-fidelity (RF-Train) regularizer
    `L_RF = (1 / (M (M - 1))) ∑_{m ≠ m'} |⟨ψ_m | ψ_{m'}⟩|^2` for `M ≥ 2` normalized pure filter
    states in Hilbert dimension `D = 2^q`:
    - Exact range `0 ≤ L_RF ≤ 1` (`L_RF = 1` when all filters coincide up to global phase);
    - **Exact Welch diversity floor**: proving via Frobenius norm-squared of the frame-operator
      deviation `∑_m |ψ_m⟩⟨ψ_m| - (M / D) I_D` that
      `(M - D) / (D * (M - 1)) ≤ L_RF` for EVERY `M ≥ 2` and `D ≥ 1`!
      Consequently, scaling filter count `M > 2^q` at fixed qubit width `q` faces a strict positive
      fidelity floor `L_RF > 0`, whereas `M ≤ 2^q` admits mutually orthogonal filters achieving
      `L_RF = 0`.
* **Section III.C, Eqs. (3)–(4) (p. 4)**:
  - Non-negativity of cross-entropy `L_CE = -(1/C) ∑_c log p_c ≥ 0` for `0 < p_c ≤ 1` (vanishing iff
    all `p_c = 1`), and batch-averaged total loss lower bound
    `L_train ≥ λ * max(0, (M - D) / (D * (M - 1)))`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SQCNN3D22

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: 3D Reuploading Schedule, Controlled-U Unitarity, & Pauli-Z Range (Eq. 1) -/

/-- Number of multi-qubit data-reuploading steps `⌈κ^3 / q⌉` for a `κ × κ × κ` 3D voxel patch on
`q` qubits (Eq. 1 & Fig. 1, pp. 2–3). -/
def reuploadSteps (κ q : ℕ) : ℕ := (κ ^ 3 + q - 1) / q

/-- Block-diagonal controlled-`U` gate `diag(I_2, U)` on `Fin 2 × Fin 2` (§III.B, p. 4). -/
def controlledU (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 0 then (if p.2 = q.2 then 1 else 0) else U p.2 q.2
    else 0

/-- **Theorem 1 (3D Reuploading Steps, Controlled-U Unitarity, & Local Pauli-Z Expectation Range,
Eq. 1 & §§II.B, III.B)**:
(i) For every kernel size `κ` and qubit count `q ≥ 1`, `κ ^ 3 ≤ q * reuploadSteps κ q` and
    `q * reuploadSteps κ q < κ ^ 3 + q`, with Fig. 1 / Fig. 2 values
    `reuploadSteps 2 4 = 2`, `reuploadSteps 3 4 = 7`, `reuploadSteps 4 4 = 16`;
(ii) For every `2 × 2` unitary `U` (`Uᴴ * U = 1`), the two-qubit gate `controlledU U` is unitary
     (`(controlledU U)ᴴ * controlledU U = 1`);
(iii) For any normalized state `ψ : Fin 2 × ι → ℂ` (`∑ ‖ψ p‖^2 = 1`), the local Pauli-`Z`
      observable expectation `⟨O⟩ = ∑_k ‖ψ (0, k)‖^2 - ∑_k ‖ψ (1, k)‖^2` satisfies `-1 ≤ ⟨O⟩ ≤ 1`. -/
theorem reuploading_cu_unitarity_and_observable_range :
    (∀ κ q : ℕ, 1 ≤ q →
      κ ^ 3 ≤ q * reuploadSteps κ q ∧ q * reuploadSteps κ q < κ ^ 3 + q) ∧
    (reuploadSteps 2 4 = 2 ∧ reuploadSteps 3 4 = 7 ∧ reuploadSteps 4 4 = 16) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 → (controlledU U)ᴴ * controlledU U = 1) ∧
    (∀ {ι : Type} [Fintype ι] (ψ : Fin 2 × ι → ℂ),
      (∑ p : Fin 2 × ι, ‖ψ p‖ ^ 2) = 1 →
      let expZ := (∑ k : ι, ‖ψ (0, k)‖ ^ 2) - (∑ k : ι, ‖ψ (1, k)‖ ^ 2);
      (-1 : ℝ) ≤ expZ ∧ expZ ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ q hq
    unfold reuploadSteps
    have hdiv := Nat.div_add_mod (κ ^ 3 + q - 1) q
    have hmod := Nat.mod_lt (κ ^ 3 + q - 1) (by omega : 0 < q)
    omega
  · unfold reuploadSteps; decide
  · intro U hU
    have hUU : ∀ x y : Fin 2, ∑ k : Fin 2, starRingEnd ℂ (U k x) * U k y = if x = y then 1 else 0 := by
      intro x y
      have h := congrFun (congrFun hU x) y
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases b₁
    · fin_cases a₂ <;> fin_cases b₂ <;>
        simp [controlledU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp [controlledU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp [controlledU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp only [controlledU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff, Prod.mk.injEq, true_and]
      simpa [Fin.sum_univ_two] using hUU a₂ b₂
  · intro ι _ ψ hnorm
    dsimp only
    have hsplit : (∑ k : ι, ‖ψ (0, k)‖ ^ 2) + (∑ k : ι, ‖ψ (1, k)‖ ^ 2) = 1 := by
      rw [← hnorm, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : 0 ≤ ∑ k : ι, ‖ψ (0, k)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : 0 ≤ ∑ k : ι, ‖ψ (1, k)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor <;> linarith

/-! ## Section 2: RF-Train Reverse-Fidelity Regularizer & Welch Diversity Floor (Eq. 2) -/

/-- Pure-state fidelity `|⟨ψ|φ⟩|^2` in `ℂ^D`. -/
noncomputable def pureFidelity {D : ℕ} (ψ φ : Fin D → ℂ) : ℝ :=
  ‖∑ i : Fin D, starRingEnd ℂ (ψ i) * φ i‖ ^ 2

/-- RF-Train reverse-fidelity regularizer Eq. (2):
`L_RF = (1 / (M (M - 1))) ∑_{m ≠ m'} |⟨ψ_m | ψ_{m'}⟩|^2`. -/
noncomputable def rfLoss {D M : ℕ} (ψ : Fin M → Fin D → ℂ) : ℝ :=
  ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
    ∑ m : Fin M, ∑ m' : Fin M, if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0

/-- **Theorem 2 (RF-Train Regularizer Bounds, Orthogonality Attainment, & Welch Diversity Floor,
§III.C Eq. 2)**:
For `M ≥ 2` normalized filter pure states `ψ : Fin M → Fin D → ℂ` in Hilbert dimension `D ≥ 1`:
(i) `0 ≤ rfLoss ψ ≤ 1`, and if all filters are identical (`∀ m, ψ m = ψ₀`) then `rfLoss ψ = 1`;
(ii) **Welch diversity floor**:
     `((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)) ≤ rfLoss ψ` ALWAYS!
     In particular, whenever `D < M` (scaling filters past Hilbert dimension `2^q`), `0 < rfLoss ψ`;
(iii) Conversely, when `M ≤ D`, the computational-basis filter family `ψ_m = |m⟩` is normalized
      and achieves exact `rfLoss ψ = 0`. -/
theorem rf_loss_bounds_welch_floor_and_orthogonality :
    (∀ {D M : ℕ} (_hD : 1 ≤ D) (_hM : 2 ≤ M) (ψ : Fin M → Fin D → ℂ),
      (∀ m : Fin M, (∑ i : Fin D, ‖ψ m i‖ ^ 2) = 1) →
      0 ≤ rfLoss ψ ∧ rfLoss ψ ≤ 1 ∧
      (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)) ≤ rfLoss ψ) ∧
      (D < M → 0 < rfLoss ψ)) ∧
    (∀ {D M : ℕ} (_hM : 2 ≤ M) (ψ₀ : Fin D → ℂ),
      (∑ i : Fin D, ‖ψ₀ i‖ ^ 2) = 1 →
      rfLoss (fun _ : Fin M => ψ₀) = 1) ∧
    (∀ {D M : ℕ} (_hMD : M ≤ D),
      let basis : Fin M → Fin D → ℂ := fun m i => if i.1 = m.1 then 1 else 0
      (∀ m : Fin M, (∑ i : Fin D, ‖basis m i‖ ^ 2) = 1) ∧
      rfLoss basis = 0) := by
  have hfid_le1 : ∀ {D : ℕ} (u v : Fin D → ℂ),
      (∑ i : Fin D, ‖u i‖ ^ 2) = 1 → (∑ i : Fin D, ‖v i‖ ^ 2) = 1 →
      pureFidelity u v ≤ 1 := by
    intro D u v hu hv
    unfold pureFidelity
    have htri : ‖∑ i : Fin D, starRingEnd ℂ (u i) * v i‖ ≤ ∑ i : Fin D, ‖u i‖ * ‖v i‖ := by
      calc
        ‖∑ i : Fin D, starRingEnd ℂ (u i) * v i‖
          ≤ ∑ i : Fin D, ‖starRingEnd ℂ (u i) * v i‖ := norm_sum_le _ _
        _ = ∑ i : Fin D, ‖u i‖ * ‖v i‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_mul, RCLike.norm_conj]
    have hsq1 : ‖∑ i : Fin D, starRingEnd ℂ (u i) * v i‖ ^ 2 ≤ (∑ i : Fin D, ‖u i‖ * ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun i => ‖u i‖) (fun i => ‖v i‖)
    rw [hu, hv, mul_one] at hcs
    linarith
  have hfid_self : ∀ {D : ℕ} (u : Fin D → ℂ),
      (∑ i : Fin D, ‖u i‖ ^ 2) = 1 → pureFidelity u u = 1 := by
    intro D u hu
    unfold pureFidelity
    have hsum : (∑ i : Fin D, starRingEnd ℂ (u i) * u i) = (1 : ℂ) := by
      have hterm : ∀ i : Fin D, starRingEnd ℂ (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := fun i => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hu, Complex.ofReal_one]
    rw [hsum]; norm_num
  have hgram_welch : ∀ {D M : ℕ} (hD : 1 ≤ D) (ψ : Fin M → Fin D → ℂ),
      (∀ m : Fin M, (∑ i : Fin D, ‖ψ m i‖ ^ 2) = 1) →
      ((M : ℝ) ^ 2) / (D : ℝ) ≤ ∑ m : Fin M, ∑ m' : Fin M, pureFidelity (ψ m) (ψ m') := by
    intro D M hD ψ hnorm
    let S : Fin D → Fin D → ℂ := fun i j => ∑ m : Fin M, ψ m i * starRingEnd ℂ (ψ m j)
    have htr : ∑ i : Fin D, (S i i).re = (M : ℝ) := by
      have hSii : ∀ i : Fin D, (S i i).re = ∑ m : Fin M, ‖ψ m i‖ ^ 2 := by
        intro i
        dsimp only [S]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hSii]
      rw [Finset.sum_comm]
      simp_rw [hnorm]
      simp
    have hfrob : ∑ i : Fin D, ∑ j : Fin D, ‖S i j‖ ^ 2 =
        ∑ m : Fin M, ∑ m' : Fin M, pureFidelity (ψ m) (ψ m') := by
      have hlhs : ∀ i j : Fin D, ‖S i j‖ ^ 2 =
          ∑ m : Fin M, ∑ m' : Fin M,
            (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re := by
        intro i j
        have hsq : ‖S i j‖ ^ 2 = (starRingEnd ℂ (S i j) * S i j).re := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.mul_re]
        rw [hsq]
        dsimp only [S]
        rw [map_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        congr 1
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have hrhs : ∀ m m' : Fin M, pureFidelity (ψ m) (ψ m') =
          ∑ i : Fin D, ∑ j : Fin D,
            (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re := by
        intro m m'
        unfold pureFidelity
        have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.mul_re]
        rw [hsq, map_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp_rw [hlhs, hrhs]
      calc
        ∑ i : Fin D, ∑ j : Fin D, ∑ m : Fin M, ∑ m' : Fin M,
            (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re
          = ∑ i : Fin D, ∑ m : Fin M, ∑ j : Fin D, ∑ m' : Fin M,
              (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m : Fin M, ∑ i : Fin D, ∑ j : Fin D, ∑ m' : Fin M,
              (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re :=
            Finset.sum_comm
        _ = ∑ m : Fin M, ∑ i : Fin D, ∑ m' : Fin M, ∑ j : Fin D,
              (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m : Fin M, ∑ m' : Fin M, ∑ i : Fin D, ∑ j : Fin D,
              (starRingEnd ℂ (ψ m i) * ψ m' i * (ψ m j * starRingEnd ℂ (ψ m' j))).re :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hdiag : ∑ i : Fin D, (S i i).re ^ 2 ≤ ∑ i : Fin D, ∑ j : Fin D, ‖S i j‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hmem : ‖S i i‖ ^ 2 ≤ ∑ j : Fin D, ‖S i j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (‖S i j‖)) (Finset.mem_univ i)
      have hre : (S i i).re ^ 2 ≤ ‖S i i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg (S i i).im]
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun _ => (1 : ℝ)) (fun i => (S i i).re)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [htr] at hcs
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    rw [div_le_iff₀ hDpos]
    nlinarith [hDpos]
  refine ⟨?_, ?_, ?_⟩
  · intro D M hD hM ψ hnorm
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM1pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hden_pos : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) := mul_pos hMpos hM1pos
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hnonneg : 0 ≤ rfLoss ψ := by
      unfold rfLoss
      refine mul_nonneg (inv_nonneg.mpr hden_pos.le) ?_
      refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun m' _ => ?_
      split_ifs
      · exact sq_nonneg _
      · exact le_refl 0
    have hle1 : rfLoss ψ ≤ 1 := by
      unfold rfLoss
      have hsum_le :
          (∑ m : Fin M, ∑ m' : Fin M, if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0) ≤
            (M : ℝ) * ((M : ℝ) - 1) := by
        calc
          ∑ m : Fin M, ∑ m' : Fin M, (if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0)
            ≤ ∑ m : Fin M, ∑ m' : Fin M, (if m ≠ m' then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => ?_
              split_ifs
              · exact hfid_le1 (ψ m) (ψ m') (hnorm m) (hnorm m')
              · exact le_refl 0
          _ = (M : ℝ) * ((M : ℝ) - 1) := by
              have hrow : ∀ m : Fin M,
                  (∑ m' : Fin M, if m ≠ m' then (1 : ℝ) else 0) = (M : ℝ) - 1 := by
                intro m
                have hsplit : (∑ m' : Fin M, (1 : ℝ)) =
                    (∑ m' : Fin M, if m ≠ m' then (1 : ℝ) else 0) +
                    (∑ m' : Fin M, if m = m' then (1 : ℝ) else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun m' _ => ?_
                  by_cases h : m = m' <;> simp [h]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsplit
                linarith
              simp_rw [hrow]
              simp; ring
      rw [inv_mul_le_iff₀ hden_pos, mul_one]
      exact hsum_le
    have hwelch : ((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)) ≤ rfLoss ψ := by
      have hsplit :
          (∑ m : Fin M, ∑ m' : Fin M, pureFidelity (ψ m) (ψ m')) =
            (M : ℝ) + ∑ m : Fin M, ∑ m' : Fin M, if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0 := by
        have hrow : ∀ m : Fin M,
            (∑ m' : Fin M, pureFidelity (ψ m) (ψ m')) =
              1 + ∑ m' : Fin M, if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0 := by
          intro m
          have hdecomp :
              (∑ m' : Fin M, pureFidelity (ψ m) (ψ m')) =
                (∑ m' : Fin M, if m = m' then pureFidelity (ψ m) (ψ m') else 0) +
                (∑ m' : Fin M, if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m' _ => ?_
            by_cases h : m = m' <;> simp [h]
          rw [hdecomp]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hfid_self (ψ m) (hnorm m)]
        simp_rw [hrow, Finset.sum_add_distrib]
        simp
      have hw := hgram_welch hD ψ hnorm
      rw [hsplit] at hw
      unfold rfLoss
      have hsub : ((M : ℝ) ^ 2) / (D : ℝ) - (M : ℝ) ≤
          ∑ m : Fin M, ∑ m' : Fin M, if m ≠ m' then pureFidelity (ψ m) (ψ m') else 0 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hden_pos.le)
      have heq : ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * (((M : ℝ) ^ 2) / (D : ℝ) - (M : ℝ)) =
          ((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)) := by
        field_simp [hMpos.ne', hM1pos.ne', hDpos.ne']
      linarith
    refine ⟨hnonneg, hle1, hwelch, ?_⟩
    intro hlt
    have hltR : (D : ℝ) < (M : ℝ) := by exact_mod_cast hlt
    have hpos : 0 < ((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)) :=
      div_pos (by linarith) (mul_pos hDpos hM1pos)
    linarith
  · intro D M hM ψ₀ hnorm
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM1pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hden_ne : (M : ℝ) * ((M : ℝ) - 1) ≠ 0 := (mul_pos hMpos hM1pos).ne'
    unfold rfLoss
    simp_rw [hfid_self ψ₀ hnorm]
    have hrow : ∀ m : Fin M, (∑ m' : Fin M, if m ≠ m' then (1 : ℝ) else 0) = (M : ℝ) - 1 := by
      intro m
      have hsplit : (∑ m' : Fin M, (1 : ℝ)) =
          (∑ m' : Fin M, if m ≠ m' then (1 : ℝ) else 0) +
          (∑ m' : Fin M, if m = m' then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        by_cases h : m = m' <;> simp [h]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsplit
      linarith
    simp_rw [hrow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hden_ne]
  · intro D M hMD
    dsimp only
    constructor
    · intro m
      have hm_lt : m.1 < D := lt_of_lt_of_le m.2 hMD
      have hsum : (∑ i : Fin D, ‖(if i.1 = m.1 then (1 : ℂ) else 0)‖ ^ 2) =
          ∑ i : Fin D, if i = ⟨m.1, hm_lt⟩ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = ⟨m.1, hm_lt⟩
        · subst h; simp
        · have hne : i.1 ≠ m.1 := fun heq => h (Fin.ext heq)
          simp [h, hne]
      rw [hsum]
      simp
    · unfold rfLoss
      have hzero : (∑ m : Fin M, ∑ m' : Fin M,
          if m ≠ m' then pureFidelity (fun i : Fin D => if i.1 = m.1 then 1 else 0)
            (fun i : Fin D => if i.1 = m'.1 then 1 else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m' _ => ?_
        split_ifs with hne
        · unfold pureFidelity
          have h0 : (∑ i : Fin D, starRingEnd ℂ (if i.1 = m.1 then (1 : ℂ) else 0) *
              (if i.1 = m'.1 then (1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases h1 : i.1 = m.1
            · have h2 : m.1 ≠ m'.1 := fun heq => hne (Fin.ext heq)
              simp [h1, h2]
            · simp [h1]
          rw [h0]; simp
        · rfl
      rw [hzero, mul_zero]

/-! ## Section 3: Cross-Entropy & Total RF-Train Loss Lower Bound (Eqs. 3–4) -/

/-- Cross-entropy classification loss `L_CE = -(1 / C) ∑_{c < C} log(p_c)` (Eq. 3). -/
noncomputable def crossEntropyLoss {C : ℕ} (p : Fin C → ℝ) : ℝ :=
  -(1 / (C : ℝ)) * ∑ c : Fin C, Real.log (p c)

/-- **Theorem 3 (Cross-Entropy Non-Negativity & Joint RF-Train Loss Lower Bound, Eqs. 3–4)**:
For `C ≥ 1` classes with predicted probabilities `0 < p_c ≤ 1`, batch size `B ≥ 1`, `λ ≥ 0`, and
`M ≥ 2` normalized filters in dimension `D ≥ 1`:
(i) `0 ≤ crossEntropyLoss p`, with `crossEntropyLoss p = 0 ↔ ∀ c, p c = 1`;
(ii) The joint batch-averaged training objective Eq. (4),
     `L_train = (1 / B) ∑_{b < B} (L_CE(p_b) + λ * L_RF(ψ_b))`, satisfies
     `λ * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))) ≤ L_train`. -/
theorem cross_entropy_and_joint_loss_lower_bound
    {C B D M : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hD : 1 ≤ D) (hM : 2 ≤ M)
    (p : Fin B → Fin C → ℝ) (hp_pos : ∀ b c, 0 < p b c) (hp_le1 : ∀ b c, p b c ≤ 1)
    (ψ : Fin B → Fin M → Fin D → ℂ)
    (hnorm : ∀ b m, (∑ i : Fin D, ‖ψ b m i‖ ^ 2) = 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    (∀ b : Fin B, 0 ≤ crossEntropyLoss (p b) ∧
      (crossEntropyLoss (p b) = 0 ↔ ∀ c : Fin C, p b c = 1)) ∧
    lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))) ≤
      (1 / (B : ℝ)) * ∑ b : Fin B, (crossEntropyLoss (p b) + lam * rfLoss (ψ b)) := by
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hce : ∀ b : Fin B, 0 ≤ crossEntropyLoss (p b) ∧
      (crossEntropyLoss (p b) = 0 ↔ ∀ c : Fin C, p b c = 1) := by
    intro b
    have hlog_le0 : ∀ c : Fin C, Real.log (p b c) ≤ 0 := fun c =>
      Real.log_nonpos (hp_pos b c).le (hp_le1 b c)
    have hsum_le0 : ∑ c : Fin C, Real.log (p b c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hlog_le0 c
    unfold crossEntropyLoss
    constructor
    · nlinarith [div_pos (one_pos : (0 : ℝ) < 1) hCpos]
    · constructor
      · intro h0 c
        have hdiv_pos : (0 : ℝ) < 1 / (C : ℝ) := div_pos one_pos hCpos
        have hsum0 : ∑ c' : Fin C, Real.log (p b c') = 0 := by nlinarith
        have hneg_sum0 : ∑ c' : Fin C, (-Real.log (p b c')) = 0 := by
          rw [Finset.sum_neg_distrib, hsum0, neg_zero]
        have hterm0 : -Real.log (p b c) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => by linarith [hlog_le0 c']).mp
            hneg_sum0 c (Finset.mem_univ c)
        have hlog0 : Real.log (p b c) = 0 := by linarith
        have := congrArg Real.exp hlog0
        rw [Real.exp_log (hp_pos b c), Real.exp_zero] at this
        exact this
      · intro hall
        simp [hall]
  refine ⟨hce, ?_⟩
  have hrf_lb : ∀ b : Fin B,
      max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))) ≤ rfLoss (ψ b) := by
    intro b
    have h := rf_loss_bounds_welch_floor_and_orthogonality.1 hD hM (ψ b) (hnorm b)
    exact max_le h.1 h.2.2.1
  have hsum_lb :
      (B : ℝ) * (lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)))) ≤
        ∑ b : Fin B, (crossEntropyLoss (p b) + lam * rfLoss (ψ b)) := by
    calc
      (B : ℝ) * (lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))))
        = ∑ _b : Fin B, (lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1)))) := by
          simp
      _ ≤ ∑ b : Fin B, (crossEntropyLoss (p b) + lam * rfLoss (ψ b)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have h1 := (hce b).1
          have h2 := mul_le_mul_of_nonneg_left (hrf_lb b) hlam
          linarith
  have hBinv : (0 : ℝ) < 1 / (B : ℝ) := div_pos one_pos hBpos
  have hmul := mul_le_mul_of_nonneg_left hsum_lb hBinv.le
  have hcancel : (1 / (B : ℝ)) * ((B : ℝ) * (lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))))) =
      lam * max 0 (((M : ℝ) - (D : ℝ)) / ((D : ℝ) * ((M : ℝ) - 1))) := by
    field_simp [hBpos.ne']
  linarith

end QatlibQuantumMachineLearning.Papers.SQCNN3D22
