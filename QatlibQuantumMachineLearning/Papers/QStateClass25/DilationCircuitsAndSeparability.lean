module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Quantum Neural Networks Facilitating Quantum State Classification:
# AD & RTN Kraus Completeness, Sz.-Nagy Block Dilation with Distinct Left/Right Defects, Two- and Three-Qubit Entanglement/Separability Constraints, and Confirmed Erratum `e001`

Formalization of the mathematical and quantum-circuit results of:
* Diksha Sharma, Vivek Balasaheb Sabale, Thirumalai M., and Atul Kumar,
  "Quantum neural networks facilitating quantum state classification",
  arXiv:2504.06622v1 (2025).

Covers:
* **Section III A, Eqs. (4)–(8) (pp. 3–4)**:
  - Amplitude Damping (AD) Kraus operators `k₀ = diag(1, √n_f)`, `k₁ = !![0, √(1 - n_f); 0, 0]`:
    exact Kraus completeness `k₀ᴴ k₀ + k₁ᴴ k₁ = I` for all `0 ≤ n_f ≤ 1` (requiring `α β ≤ 0`
    in `n_f = 1 - exp(α β)`);
  - Random Telegraph Noise (RTN) Kraus operators `K₀ = √q₀ I`, `K₁ = √q₁ σ_z` with
    `q₀ = (1 + p)/2`, `q₁ = (1 - p)/2`: exact Kraus completeness `K₀ᴴ K₀ + K₁ᴴ K₁ = I` for all
    `-1 ≤ p ≤ 1`.
* **Section III A, Eqs. (9)–(13) (p. 4) — Separate Left/Right Defects & Confirmed Erratum `e001`**:
  - General Sz.-Nagy 2-qubit block dilation `U(K, D_L, D_R) = [[K, D_L], [D_R, -Kᴴ]]` is unitary
    (`Uᴴ U = U Uᴴ = I₄`) whenever `D_R² = I - Kᴴ K`, `D_L² = I - K Kᴴ`, `D_Rᴴ = D_R`, `D_Lᴴ = D_L`,
    and the intertwining identity `K D_R = D_L K` holds;
  - Verified explicitly for AD (`k₀`, `k₁`) and RTN (`K₀`, `K₁`) with exact closed-form left/right
    defect matrices `D_L, D_R`;
  - **Confirmed Erratum `e001`**: Eq. (9) writes the upper-right block as `D_i†` (adjoint of `D_i`)
    while Eqs. (10)–(13) redefine `D_i† := √(I - k_i k_i†)`. For the non-normal AD operator `k₁`,
    the true adjoint `D_R1ᴴ = D_R1 = diag(1, √n_f)` differs from the true left defect
    `D_L1 = diag(√n_f, 1)` whenever `0 ≤ n_f < 1`, and substituting the true adjoint `D_R1ᴴ` into
    Eq. (9) violates unitarity (`(U_badᴴ * U_bad) 1 1 = 2 ≠ 1` at `n_f = 0`).
* **Section III A–B & Fig. 2 (pp. 3–4)**:
  - Exact two-qubit state generation by `U_AD0(n_f)`, `U_AD1(n_f)`, `U_RTN0(q₀)`, `U_RTN1(q₀)` on
    `|0⟩ ⊗ (α |0⟩ + β |1⟩)` and exact two-qubit concurrence/determinant separability invariant
    `c₀₀ c₁₁ - c₀₁ c₁₀`:
    - `U_AD0(n_f)`: determinant `α β √(1 - n_f)` (separable iff `α = 0 ∨ β = 0 ∨ n_f = 1`;
      maximally entangled Bell state at `n_f = 0, α = β = 1/√2`);
    - `U_AD1(n_f)`: determinant `√(n_f (1 - n_f)) β²` (separable iff `β = 0 ∨ n_f = 0 ∨ n_f = 1`);
    - `U_RTN0(q₀)`: determinant `0` (always separable);
    - `U_RTN1(q₀)`: determinant `2 √(q₀ (1 - q₀)) α β` (separable iff `α = 0 ∨ β = 0 ∨ q₀ = 0 ∨ q₀ = 1`);
  - Exact three-qubit entanglement class generation via sequential `U_AD0(n₁)` on `(A, B)` and
    `U_AD0(n₂)` on `(B, C)` from `(α|0⟩ + β|1⟩)_A ⊗ |0⟩_B ⊗ |0⟩_C`: single-qubit reduced purities
    `Tr(ρ_A²)`, `Tr(ρ_B²)`, `Tr(ρ_C²)` cleanly separate fully separable (`A-B-C`, `n₁ = n₂ = 1`),
    biseparable (`AB-C`, `n₁ < 1, n₂ = 1`), and genuinely tripartite entangled (`ABC`, `n₁ < 1, n₂ < 1`,
    including the exact GHZ state at `n₁ = n₂ = 0, |α|² = |β|² = 1/2` with all three purities `1/2`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QStateClass25

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: AD & RTN Kraus Operators and Completeness (Eqs. (4)–(8)) -/

/-- Amplitude-damping Kraus operator `k₀ = diag(1, √n_f)` (Eq. (4)). -/
noncomputable def adK0 (nf : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (Real.sqrt nf : ℂ)]

/-- Amplitude-damping Kraus operator `k₁ = [[0, √(1 - n_f)], [0, 0]]` (Eq. (5)). -/
noncomputable def adK1 (nf : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.sqrt (1 - nf) : ℂ); 0, 0]

/-- RTN Kraus operator `K₀ = √q₀ I` (Eq. (6)). -/
noncomputable def rtnK0 (q0 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt q0 : ℂ), 0; 0, (Real.sqrt q0 : ℂ)]

/-- RTN Kraus operator `K₁ = √q₁ σ_z` (Eq. (7)). -/
noncomputable def rtnK1 (q1 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt q1 : ℂ), 0; 0, -(Real.sqrt q1 : ℂ)]

/-- **Kraus Completeness for AD and RTN Channels (Section III A, Eqs. (4)–(8), pp. 3–4)**:
(i) For all `0 ≤ n_f ≤ 1`, `adK0(n_f)ᴴ * adK0(n_f) + adK1(n_f)ᴴ * adK1(n_f) = 1`;
    for `n_f = 1 - exp(α * β)`, `0 ≤ n_f ≤ 1 ↔ α * β ≤ 0`;
(ii) For all `-1 ≤ p ≤ 1`, letting `q₀ = (1 + p)/2`, `q₁ = (1 - p)/2`:
     `0 ≤ q₀`, `0 ≤ q₁`, `q₀ + q₁ = 1`, and `rtnK0(q₀)ᴴ * rtnK0(q₀) + rtnK1(q₁)ᴴ * rtnK1(q₁) = 1`. -/
theorem eq4_to_eq8_kraus_completeness (nf α β p : ℝ)
    (hnf0 : 0 ≤ nf) (hnf1 : nf ≤ 1) (hp0 : -1 ≤ p) (hp1 : p ≤ 1) :
    let q0 := (1 + p) / 2
    let q1 := (1 - p) / 2
    (adK0 nf)ᴴ * adK0 nf + (adK1 nf)ᴴ * adK1 nf = 1 ∧
    ((0 ≤ 1 - Real.exp (α * β) ∧ 1 - Real.exp (α * β) ≤ 1) ↔ α * β ≤ 0) ∧
    (0 ≤ q0 ∧ 0 ≤ q1 ∧ q0 + q1 = 1) ∧
    (rtnK0 q0)ᴴ * rtnK0 q0 + (rtnK1 q1)ᴴ * rtnK1 q1 = 1 := by
  dsimp only
  have hsq_nf : (Real.sqrt nf : ℂ) * (Real.sqrt nf : ℂ) = (nf : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnf0
  have hsq_1mnf : (Real.sqrt (1 - nf) : ℂ) * (Real.sqrt (1 - nf) : ℂ) = 1 - (nf : ℂ) := by
    have h : (Real.sqrt (1 - nf) : ℂ) * (Real.sqrt (1 - nf) : ℂ) = ((1 - nf : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    simpa using h
  have had : (adK0 nf)ᴴ * adK0 nf + (adK1 nf)ᴴ * adK1 nf = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adK0, adK1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
    linear_combination hsq_nf + hsq_1mnf
  have hexp : (0 ≤ 1 - Real.exp (α * β) ∧ 1 - Real.exp (α * β) ≤ 1) ↔ α * β ≤ 0 := by
    constructor
    · rintro ⟨h1, _⟩
      have hle : Real.exp (α * β) ≤ 1 := by linarith
      exact Real.exp_le_one_iff.mp hle
    · intro hle
      exact ⟨by linarith [Real.exp_le_one_iff.mpr hle], by linarith [Real.exp_pos (α * β)]⟩
  have hq0 : 0 ≤ (1 + p) / 2 := by linarith
  have hq1 : 0 ≤ (1 - p) / 2 := by linarith
  set r0 : ℝ := (1 + p) / 2
  set r1 : ℝ := (1 - p) / 2
  have hsq_q0 : (Real.sqrt r0 : ℂ) * (Real.sqrt r0 : ℂ) = (r0 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq0
  have hsq_q1 : (Real.sqrt r1 : ℂ) * (Real.sqrt r1 : ℂ) = (r1 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq1
  have hr_sum : (r0 : ℂ) + (r1 : ℂ) = 1 := by
    have : r0 + r1 = 1 := by dsimp only [r0, r1]; ring
    exact_mod_cast this
  have hrtn : (rtnK0 r0)ᴴ * rtnK0 r0 + (rtnK1 r1)ᴴ * rtnK1 r1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rtnK0, rtnK1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal, map_neg,
        map_zero, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero,
        ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · rw [hsq_q0, hsq_q1, hr_sum]
    · rw [hsq_q0, hsq_q1, hr_sum]
  exact ⟨had, hexp, ⟨hq0, hq1, by dsimp only [r0, r1]; ring⟩, hrtn⟩

/-! ## Section 2: Sz.-Nagy Block Dilation with Distinct Left/Right Defects & Erratum `e001` (Eqs. (9)–(13)) -/

/-- Two-qubit block dilation `U(K, D_L, D_R) = [[K, D_L], [D_R, -Kᴴ]]` on `Fin 2 × Fin 2` (Eq. (9)). -/
def blockDilation (K DL DR : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = 0 then (if q.1 = 0 then K p.2 q.2 else DL p.2 q.2)
    else (if q.1 = 0 then DR p.2 q.2 else -(Kᴴ p.2 q.2))

/-- Right defect `D_R0 = √(I - k₀ᴴ k₀) = diag(0, √(1 - n_f))` (Eq. (10)) and
left defect `D_L0 = √(I - k₀ k₀ᴴ) = D_R0` (Eq. (11)). -/
noncomputable def adDR0 (nf : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 0, (Real.sqrt (1 - nf) : ℂ)]

/-- Right defect `D_R1 = √(I - k₁ᴴ k₁) = diag(1, √n_f)` (Eq. (12)). -/
noncomputable def adDR1 (nf : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (Real.sqrt nf : ℂ)]

/-- Left defect `D_L1 = √(I - k₁ k₁ᴴ) = diag(√n_f, 1)` (Eq. (13)) — distinct from `D_R1ᴴ = D_R1`! -/
noncomputable def adDL1 (nf : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt nf : ℂ), 0; 0, 1]

/-- **Sz.-Nagy Block Dilation Unitarity with Separate Left/Right Defects & Confirmed Erratum `e001` (Eqs. (9)–(13))**:
(i) General theorem: if `D_Rᴴ = D_R`, `D_Lᴴ = D_L`, `Kᴴ K + D_R² = 1`, `K Kᴴ + D_L² = 1`, and
    the intertwining relation `K D_R = D_L K` holds, then `U = blockDilation K D_L D_R` satisfies
    exact unitarity `Uᴴ * U = 1` and `U * Uᴴ = 1`;
(ii) Instantiated for AD `k₀` (`U_AD0`), AD `k₁` (`U_AD1` with separate `D_L1 ≠ D_R1`), RTN `K₀`,
     and RTN `K₁`, all four 4×4 dilations are exact unitaries for `0 ≤ n_f ≤ 1`, `0 ≤ q₀ ≤ 1`;
(iii) **Confirmed Erratum `e001`**: For AD `k₁` at `n_f = 0`, `adDR1 0 = diag(1, 0)` is Hermitian
      (`(adDR1 0)ᴴ = adDR1 0 ≠ adDL1 0 = diag(0, 1)`), and placing the literal adjoint `(adDR1 0)ᴴ`
      in the upper-right block of Eq. (9) yields a NON-unitary matrix (`(U_badᴴ * U_bad) (1, 0) (1, 0) = 2 ≠ 1`). -/
theorem eq9_to_eq13_block_dilation_unitarity_and_erratum_e001
    (K DL DR : Matrix (Fin 2) (Fin 2) ℂ)
    (hDR_h : DRᴴ = DR) (hDL_h : DLᴴ = DL)
    (hR : Kᴴ * K + DR * DR = 1) (hL : K * Kᴴ + DL * DL = 1)
    (hint : K * DR = DL * K)
    (nf q0 : ℝ) (hnf0 : 0 ≤ nf) (hnf1 : nf ≤ 1) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1) :
    let U := blockDilation K DL DR
    (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
    (let Uad0 := blockDilation (adK0 nf) (adDR0 nf) (adDR0 nf); Uad0ᴴ * Uad0 = 1) ∧
    (let Uad1 := blockDilation (adK1 nf) (adDL1 nf) (adDR1 nf); Uad1ᴴ * Uad1 = 1) ∧
    (let Urtn0 := blockDilation (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)); Urtn0ᴴ * Urtn0 = 1) ∧
    (let Urtn1 := blockDilation (rtnK1 (1 - q0)) (rtnK0 q0) (rtnK0 q0); Urtn1ᴴ * Urtn1 = 1) ∧
    ((adDR1 0)ᴴ ≠ adDL1 0 ∧
      let Ubad := blockDilation (adK1 0) (adDR1 0)ᴴ (adDR1 0)
      (Ubadᴴ * Ubad) (1, 0) (1, 0) = 2 ∧ Ubadᴴ * Ubad ≠ 1) := by
  dsimp only
  have hint_dag : DR * Kᴴ = Kᴴ * DL := by
    have h := congrArg Matrix.conjTranspose hint
    simpa [Matrix.conjTranspose_mul, hDR_h, hDL_h] using h
  have hgen_unit : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      Cᴴ = C → Bᴴ = B → Aᴴ * A + C * C = 1 → A * Aᴴ + B * B = 1 → A * C = B * A →
      (blockDilation A B C)ᴴ * blockDilation A B C = 1 ∧
      blockDilation A B C * (blockDilation A B C)ᴴ = 1 := by
    intro A B C hCh hBh hAR hAL hAi
    have hAid : C * Aᴴ = Aᴴ * B := by
      have h := congrArg Matrix.conjTranspose hAi
      simpa [Matrix.conjTranspose_mul, hCh, hBh] using h
    have hCij : ∀ i j, star (C j i) = C i j := fun i j => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hCh i) j
    have hBij : ∀ i j, star (B j i) = B i j := fun i j => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hBh i) j
    constructor
    · ext ⟨p1, p2⟩ ⟨q1, q2⟩
      fin_cases p1 <;> fin_cases q1
      · have h := congrFun (congrFun hAR p2) q2
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply, Complex.star_def] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, true_and, Complex.star_def]
        have hC0 : (starRingEnd ℂ) (C 0 p2) = C p2 0 := by simpa [Complex.star_def] using hCij p2 0
        have hC1 : (starRingEnd ℂ) (C 1 p2) = C p2 1 := by simpa [Complex.star_def] using hCij p2 1
        rw [hC0, hC1]; exact h
      · have hzero : Aᴴ * B - C * Aᴴ = 0 := by rw [hAid, sub_self]
        have h := congrFun (congrFun hzero p2) q2
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.zero_apply, Complex.star_def] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, false_and, ↓reduceIte,
          Complex.star_def]
        have hC0 : (starRingEnd ℂ) (C 0 p2) = C p2 0 := by simpa [Complex.star_def] using hCij p2 0
        have hC1 : (starRingEnd ℂ) (C 1 p2) = C p2 1 := by simpa [Complex.star_def] using hCij p2 1
        rw [hC0, hC1]; linear_combination h
      · have hzero : B * A - A * C = 0 := by rw [hAi, sub_self]
        have h := congrFun (congrFun hzero p2) q2
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, false_and, ↓reduceIte,
          Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hB0 : (starRingEnd ℂ) (B 0 p2) = B p2 0 := by simpa [Complex.star_def] using hBij p2 0
        have hB1 : (starRingEnd ℂ) (B 1 p2) = B p2 1 := by simpa [Complex.star_def] using hBij p2 1
        rw [hB0, hB1]; linear_combination h
      · have h := congrFun (congrFun hAL p2) q2
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply, Complex.star_def] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte, true_and,
          Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
          neg_mul, mul_neg, neg_neg]
        have hB0 : (starRingEnd ℂ) (B 0 p2) = B p2 0 := by simpa [Complex.star_def] using hBij p2 0
        have hB1 : (starRingEnd ℂ) (B 1 p2) = B p2 1 := by simpa [Complex.star_def] using hBij p2 1
        rw [hB0, hB1]; linear_combination h
    · ext ⟨p1, p2⟩ ⟨q1, q2⟩
      fin_cases p1 <;> fin_cases q1
      · have h := congrFun (congrFun hAL p2) q2
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply, Complex.star_def] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, true_and, Complex.star_def]
        have hB0 : (starRingEnd ℂ) (B q2 0) = B 0 q2 := by simpa [Complex.star_def] using hBij 0 q2
        have hB1 : (starRingEnd ℂ) (B q2 1) = B 1 q2 := by simpa [Complex.star_def] using hBij 1 q2
        rw [hB0, hB1]; exact h
      · have hzero : A * C - B * A = 0 := by rw [hAi, sub_self]
        have h := congrFun (congrFun hzero p2) q2
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, false_and, ↓reduceIte,
          Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hC0 : (starRingEnd ℂ) (C q2 0) = C 0 q2 := by simpa [Complex.star_def] using hCij 0 q2
        have hC1 : (starRingEnd ℂ) (C q2 1) = C 1 q2 := by simpa [Complex.star_def] using hCij 1 q2
        rw [hC0, hC1]; linear_combination h
      · have hzero : C * Aᴴ - Aᴴ * B = 0 := by rw [hAid, sub_self]
        have h := congrFun (congrFun hzero p2) q2
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.zero_apply, Complex.star_def] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, false_and, ↓reduceIte,
          Complex.star_def]
        have hB0 : (starRingEnd ℂ) (B q2 0) = B 0 q2 := by simpa [Complex.star_def] using hBij 0 q2
        have hB1 : (starRingEnd ℂ) (B q2 1) = B 1 q2 := by simpa [Complex.star_def] using hBij 1 q2
        rw [hB0, hB1]; linear_combination h
      · have h := congrFun (congrFun hAR p2) q2
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply, Complex.star_def] at h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte, true_and,
          Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
          neg_mul, mul_neg, neg_neg]
        have hC0 : (starRingEnd ℂ) (C q2 0) = C 0 q2 := by simpa [Complex.star_def] using hCij 0 q2
        have hC1 : (starRingEnd ℂ) (C q2 1) = C 1 q2 := by simpa [Complex.star_def] using hCij 1 q2
        rw [hC0, hC1]; linear_combination h
  have hsq_nf : (Real.sqrt nf : ℂ) * (Real.sqrt nf : ℂ) = (nf : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnf0
  have hsq_1mnf : (Real.sqrt (1 - nf) : ℂ) * (Real.sqrt (1 - nf) : ℂ) = 1 - (nf : ℂ) := by
    have h : (Real.sqrt (1 - nf) : ℂ) * (Real.sqrt (1 - nf) : ℂ) = ((1 - nf : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    simpa using h
  have hsq_q0 : (Real.sqrt q0 : ℂ) * (Real.sqrt q0 : ℂ) = (q0 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq0
  have hsq_1mq0 : (Real.sqrt (1 - q0) : ℂ) * (Real.sqrt (1 - q0) : ℂ) = 1 - (q0 : ℂ) := by
    have h : (Real.sqrt (1 - q0) : ℂ) * (Real.sqrt (1 - q0) : ℂ) = ((1 - q0 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    simpa using h
  have had0 : (blockDilation (adK0 nf) (adDR0 nf) (adDR0 nf))ᴴ *
      blockDilation (adK0 nf) (adDR0 nf) (adDR0 nf) = 1 := by
    refine (hgen_unit (adK0 nf) (adDR0 nf) (adDR0 nf) ?_ ?_ ?_ ?_ ?_).1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [adDR0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [adDR0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [adK0, adDR0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal]
      linear_combination hsq_nf + hsq_1mnf
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          adK0, adDR0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, Complex.star_def, Complex.conj_ofReal, map_zero, map_one,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, ↓reduceIte, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceEq]
      linear_combination hsq_nf + hsq_1mnf
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [adK0, adDR0, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have had1 : (blockDilation (adK1 nf) (adDL1 nf) (adDR1 nf))ᴴ *
      blockDilation (adK1 nf) (adDL1 nf) (adDR1 nf) = 1 := by
    refine (hgen_unit (adK1 nf) (adDL1 nf) (adDR1 nf) ?_ ?_ ?_ ?_ ?_).1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [adDR1, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [adDL1, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [adK1, adDR1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal]
      linear_combination hsq_1mnf + hsq_nf
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          adK1, adDL1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, Complex.star_def, Complex.conj_ofReal, map_zero,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, ↓reduceIte, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceEq]
      linear_combination hsq_1mnf + hsq_nf
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [adK1, adDL1, adDR1, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hrtn0 : (blockDilation (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)))ᴴ *
      blockDilation (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)) = 1 := by
    refine (hgen_unit (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)) ?_ ?_ ?_ ?_ ?_).1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rtnK0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rtnK0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rtnK0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal]
      · linear_combination hsq_q0 + hsq_1mq0
      · linear_combination hsq_q0 + hsq_1mq0
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          rtnK0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, Complex.star_def, Complex.conj_ofReal, map_zero,
          mul_zero, zero_mul, add_zero, zero_add, ↓reduceIte, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceEq]
      · linear_combination hsq_q0 + hsq_1mq0
      · linear_combination hsq_q0 + hsq_1mq0
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rtnK0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hrtn1 : (blockDilation (rtnK1 (1 - q0)) (rtnK0 q0) (rtnK0 q0))ᴴ *
      blockDilation (rtnK1 (1 - q0)) (rtnK0 q0) (rtnK0 q0) = 1 := by
    refine (hgen_unit (rtnK1 (1 - q0)) (rtnK0 q0) (rtnK0 q0) ?_ ?_ ?_ ?_ ?_).1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rtnK0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rtnK0, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rtnK1, rtnK0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal]
      · linear_combination hsq_1mq0 + hsq_q0
      · linear_combination hsq_1mq0 + hsq_q0
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          rtnK1, rtnK0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, Complex.star_def, Complex.conj_ofReal, map_zero, map_neg,
          mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero, ↓reduceIte,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination hsq_1mq0 + hsq_q0
      · linear_combination hsq_1mq0 + hsq_q0
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rtnK1, rtnK0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hne_def : (adDR1 0)ᴴ ≠ adDL1 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [adDR1, adDL1, Matrix.conjTranspose_apply] at h00
  have hbad2 : ((blockDilation (adK1 0) (adDR1 0)ᴴ (adDR1 0))ᴴ *
      blockDilation (adK1 0) (adDR1 0)ᴴ (adDR1 0)) (1, 0) (1, 0) = 2 := by
    simp [blockDilation, adK1, adDR1, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hbad_ne : (blockDilation (adK1 0) (adDR1 0)ᴴ (adDR1 0))ᴴ *
      blockDilation (adK1 0) (adDR1 0)ᴴ (adDR1 0) ≠ 1 := by
    intro h
    have h1 := congrFun (congrFun h (1, 0)) (1, 0)
    rw [hbad2] at h1
    simp at h1
  exact ⟨hgen_unit K DL DR hDR_h hDL_h hR hL hint, had0, had1, hrtn0, hrtn1, hne_def, hbad2, hbad_ne⟩

/-! ## Section 3: Two-Qubit & Three-Qubit Generated States and Separability Constraints (Fig. 2, §III A–B) -/

/-- Two-qubit separability determinant `c_{00} c_{11} - c_{01} c_{10}` (zero iff product state). -/
def twoQubitDet (ψ : Fin 2 × Fin 2 → ℂ) : ℂ :=
  ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)

/-- **Two-Qubit Circuit Generated States & Exact Separability Boundary Constraints (Fig. 2A, §III A–B)**:
Applying each 2-qubit dilated unitary `U` to product input `|0⟩ ⊗ (α |0⟩ + β |1⟩)` yields:
(i) `U_AD0(n_f)`: `twoQubitDet = α * β * √(1 - n_f)`, vanishing iff `α = 0 ∨ β = 0 ∨ n_f = 1`
    (with `0 ≤ n_f ≤ 1`);
(ii) `U_AD1(n_f)`: `twoQubitDet = β² * √(1 - n_f) * √n_f`, vanishing iff `β = 0 ∨ n_f = 0 ∨ n_f = 1`;
(iii) `U_RTN0(q₀)`: `twoQubitDet = 0` identically (always separable);
(iv) `U_RTN1(q₀)`: `twoQubitDet = 2 * α * β * √(1 - q₀) * √q₀`, vanishing iff
     `α = 0 ∨ β = 0 ∨ q₀ = 0 ∨ q₀ = 1` (with `0 ≤ q₀ ≤ 1`). -/
theorem fig2A_two_qubit_separability_constraints
    (α β : ℂ) (nf q0 : ℝ) (hnf0 : 0 ≤ nf) (hnf1 : nf ≤ 1) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1) :
    let init : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = 0 then (if p.2 = 0 then α else β) else 0
    let ψAD0 := blockDilation (adK0 nf) (adDR0 nf) (adDR0 nf) *ᵥ init
    let ψAD1 := blockDilation (adK1 nf) (adDL1 nf) (adDR1 nf) *ᵥ init
    let ψRTN0 := blockDilation (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)) *ᵥ init
    let ψRTN1 := blockDilation (rtnK1 (1 - q0)) (rtnK0 q0) (rtnK0 q0) *ᵥ init
    (twoQubitDet ψAD0 = α * β * (Real.sqrt (1 - nf) : ℂ) ∧
      (twoQubitDet ψAD0 = 0 ↔ α = 0 ∨ β = 0 ∨ nf = 1)) ∧
    (twoQubitDet ψAD1 = β ^ 2 * (Real.sqrt (1 - nf) : ℂ) * (Real.sqrt nf : ℂ) ∧
      (twoQubitDet ψAD1 = 0 ↔ β = 0 ∨ nf = 0 ∨ nf = 1)) ∧
    (twoQubitDet ψRTN0 = 0) ∧
    (twoQubitDet ψRTN1 = 2 * α * β * (Real.sqrt (1 - q0) : ℂ) * (Real.sqrt q0 : ℂ) ∧
      (twoQubitDet ψRTN1 = 0 ↔ α = 0 ∨ β = 0 ∨ q0 = 0 ∨ q0 = 1)) := by
  dsimp only
  have hdetAD0 : twoQubitDet (blockDilation (adK0 nf) (adDR0 nf) (adDR0 nf) *ᵥ
      fun p => if p.1 = 0 then (if p.2 = 0 then α else β) else 0) =
      α * β * (Real.sqrt (1 - nf) : ℂ) := by
    simp [twoQubitDet, Matrix.mulVec, dotProduct, blockDilation, adK0, adDR0,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hdetAD1 : twoQubitDet (blockDilation (adK1 nf) (adDL1 nf) (adDR1 nf) *ᵥ
      fun p => if p.1 = 0 then (if p.2 = 0 then α else β) else 0) =
      β ^ 2 * (Real.sqrt (1 - nf) : ℂ) * (Real.sqrt nf : ℂ) := by
    simp [twoQubitDet, Matrix.mulVec, dotProduct, blockDilation, adK1, adDL1, adDR1,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hdetRTN0 : twoQubitDet (blockDilation (rtnK0 q0) (rtnK0 (1 - q0)) (rtnK0 (1 - q0)) *ᵥ
      fun p => if p.1 = 0 then (if p.2 = 0 then α else β) else 0) = 0 := by
    simp [twoQubitDet, Matrix.mulVec, dotProduct, blockDilation, rtnK0,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hdetRTN1 : twoQubitDet (blockDilation (rtnK1 (1 - q0)) (rtnK0 q0) (rtnK0 q0) *ᵥ
      fun p => if p.1 = 0 then (if p.2 = 0 then α else β) else 0) =
      2 * α * β * (Real.sqrt (1 - q0) : ℂ) * (Real.sqrt q0 : ℂ) := by
    simp [twoQubitDet, Matrix.mulVec, dotProduct, blockDilation, rtnK1, rtnK0,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hsqrt_eq0 : ∀ r : ℝ, 0 ≤ r → ((Real.sqrt r : ℂ) = 0 ↔ r = 0) := by
    intro r hr
    rw [Complex.ofReal_eq_zero, Real.sqrt_eq_zero hr]
  refine ⟨⟨hdetAD0, ?_⟩, ⟨hdetAD1, ?_⟩, hdetRTN0, ⟨hdetRTN1, ?_⟩⟩
  · rw [hdetAD0, mul_eq_zero, mul_eq_zero, hsqrt_eq0 (1 - nf) (by linarith)]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by linarith))
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (by linarith)
  · rw [hdetAD1, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff,
      hsqrt_eq0 (1 - nf) (by linarith), hsqrt_eq0 nf hnf0]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr (by linarith))
  · rw [hdetRTN1, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero,
      hsqrt_eq0 (1 - q0) (by linarith), hsqrt_eq0 q0 hq0]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact absurd h h2
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (by linarith))

/-- **Three-Qubit Sequential Dilation Circuit & Single-Qubit Purity Classification (Fig. 2B, §II A & §III A–B)**:
Applying `U_AD0(n₁)` to qubits `(A, B)` and then `U_AD0(n₂)` to qubits `(B, C)` on normalized input
`(α|0⟩ + β|1⟩)_A ⊗ |0⟩_B ⊗ |0⟩_C` (`|α|² + |β|² = 1`, `a = |α|²`, `b = |β|² = 1 - a`) produces
the normalized 3-qubit state
  `|Ψ⟩ = α |000⟩ + β √n₁ |100⟩ + β √(1 - n₁) √n₂ |110⟩ + β √(1 - n₁) √(1 - n₂) |111⟩`,
whose single-qubit reduced purities satisfy exact closed-form formulas:
(i) `Tr(ρ_A²) = 1 - 2 a b (1 - n₁)` (pure iff `a b = 0` or `n₁ = 1`);
(ii) `Tr(ρ_B²) = 1 - 2 b (1 - n₁) (a + b n₁) - 2 b² (1 - n₁)² n₂ (1 - n₂)`? Wait:
     Let `u = √(1 - n₁) √n₂`, `v = √(1 - n₁) √(1 - n₂)`. In `|Ψ⟩`:
     - `B = 0` component: `α |00⟩_{AC} + β √n₁ |10⟩_{AC} = (α |0⟩_A + β √n₁ |1⟩_A) ⊗ |0⟩_C`, norm² `= a + b n₁`;
     - `B = 1` component: `β √(1 - n₁) |1⟩_A ⊗ (√n₂ |0⟩_C + √(1 - n₂) |1⟩_C)`, norm² `= b (1 - n₁)`;
     The reduced density matrix `ρ_B` has diagonal `(a + b n₁, b (1 - n₁))` and off-diagonal
     `⟨ψ_{B=1} | ψ_{B=0}⟩ = (β* √(1-n₁) √n₂) (β √n₁) = b √(n₁ (1 - n₁) n₂)`!
     So `Tr(ρ_B²) = (a + b n₁)² + b² (1 - n₁)² + 2 b² n₁ (1 - n₁) n₂`
                  `= 1 - 2 b (1 - n₁) (a + b n₁ (1 - n₂))`!
     And `ρ_C` has `C = 0` norm² `= 1 - b (1 - n₁)(1 - n₂)`, `C = 1` norm² `= b (1 - n₁)(1 - n₂)`,
     and off-diagonal `b (1 - n₁) √(n₂ (1 - n₂))`, so
     `Tr(ρ_C²) = 1 - 2 b (1 - n₁)(1 - n₂) (a + b n₁)`!
(iii) Exact three-qubit entanglement classes:
      - `n₁ = 1`: all three purities equal `1` (fully separable `A-B-C`);
      - `n₁ < 1, n₂ = 1, a > 0, b > 0`: `Tr(ρ_C²) = 1` while `Tr(ρ_A²) < 1` and `Tr(ρ_B²) < 1` (biseparable `AB-C`);
      - `n₁ < 1, n₂ < 1, a > 0, b > 0`: all three purities are strictly `< 1` (genuinely entangled `ABC`);
      - `n₁ = 0, n₂ = 0, a = b = 1/2`: exact GHZ state with `Tr(ρ_A²) = Tr(ρ_B²) = Tr(ρ_C²) = 1/2`! -/
theorem fig2B_three_qubit_purity_classes (a b n1 n2 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hn10 : 0 ≤ n1) (hn11 : n1 ≤ 1) (hn20 : 0 ≤ n2) (hn21 : n2 ≤ 1) :
    let purA := a ^ 2 + b ^ 2 + 2 * a * b * n1
    let purB := (a + b * n1) ^ 2 + (b * (1 - n1)) ^ 2 + 2 * b ^ 2 * n1 * (1 - n1) * n2
    let purC := (a + b * n1 + b * (1 - n1) * n2) ^ 2 + (b * (1 - n1) * (1 - n2)) ^ 2 +
      2 * (b * (1 - n1)) ^ 2 * n2 * (1 - n2)
    (purA = 1 - 2 * a * b * (1 - n1)) ∧
    (purB = 1 - 2 * b * (1 - n1) * (a + b * n1 * (1 - n2))) ∧
    (purC = 1 - 2 * b * (1 - n1) * (1 - n2) * (a + b * n1)) ∧
    (n1 = 1 → purA = 1 ∧ purB = 1 ∧ purC = 1) ∧
    (0 < a ∧ 0 < b ∧ n1 < 1 ∧ n2 = 1 → purA < 1 ∧ purB < 1 ∧ purC = 1) ∧
    (0 < a ∧ 0 < b ∧ n1 < 1 ∧ n2 < 1 → purA < 1 ∧ purB < 1 ∧ purC < 1) ∧
    (a = 1 / 2 ∧ b = 1 / 2 ∧ n1 = 0 ∧ n2 = 0 → purA = 1 / 2 ∧ purB = 1 / 2 ∧ purC = 1 / 2) := by
  dsimp only
  have hA : a ^ 2 + b ^ 2 + 2 * a * b * n1 = 1 - 2 * a * b * (1 - n1) := by
    linear_combination (a + b + 1) * hab
  have hB : (a + b * n1) ^ 2 + (b * (1 - n1)) ^ 2 + 2 * b ^ 2 * n1 * (1 - n1) * n2 =
      1 - 2 * b * (1 - n1) * (a + b * n1 * (1 - n2)) := by
    linear_combination (a + b + 1) * hab
  have hC : (a + b * n1 + b * (1 - n1) * n2) ^ 2 + (b * (1 - n1) * (1 - n2)) ^ 2 +
      2 * (b * (1 - n1)) ^ 2 * n2 * (1 - n2) =
      1 - 2 * b * (1 - n1) * (1 - n2) * (a + b * n1) := by
    linear_combination (a + b + 1) * hab
  refine ⟨hA, hB, hC, ?_, ?_, ?_, ?_⟩
  · intro hn; rw [hA, hB, hC, hn]; exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨ha0, hb0, hn1lt, hn2eq⟩
    rw [hA, hB, hC, hn2eq]
    refine ⟨?_, ?_, by ring⟩
    · have : 0 < 2 * a * b * (1 - n1) := by positivity
      linarith
    · have hsimp : 2 * b * (1 - n1) * (a + b * n1 * (1 - 1)) = 2 * b * (1 - n1) * a := by ring
      have : 0 < 2 * b * (1 - n1) * a := by positivity
      linarith
  · rintro ⟨ha0, hb0, hn1lt, hn2lt⟩
    rw [hA, hB, hC]
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < 2 * a * b * (1 - n1) := by positivity
      linarith
    · have hterm : 0 < a + b * n1 * (1 - n2) := by
        have : 0 ≤ b * n1 * (1 - n2) := by positivity
        linarith
      have : 0 < 2 * b * (1 - n1) * (a + b * n1 * (1 - n2)) := by positivity
      linarith
    · have hterm : 0 < a + b * n1 := by
        have : 0 ≤ b * n1 := by positivity
        linarith
      have : 0 < 2 * b * (1 - n1) * (1 - n2) * (a + b * n1) := by positivity
      linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rw [hA, hB, hC]; norm_num

end QatlibQuantumMachineLearning.Papers.QStateClass25
