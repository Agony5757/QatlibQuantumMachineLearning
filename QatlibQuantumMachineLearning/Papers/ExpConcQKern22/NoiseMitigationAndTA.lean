/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.ExpConcQKern22.ExpressivityAndEntanglement
public import QatlibQuantumMachineLearning.Concepts.PauliOverlap.Parseval
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exponential Concentration in Quantum Kernel Methods (arXiv:2208.11060v2): Noise, Error Mitigation, Target Alignment, and Confirmed Errata

Formalizes Theorem 3 (Appendix G), Appendix H error mitigation, Repaired Proposition 4 (Appendix I),
Repaired Supplemental Proposition 7 (Appendix J), and confirmed source errata `e002`, `e003`, `e004`
of Supanut Thanasilp, Samson Wang, M. Cerezo, and Zoë Holmes,
*Exponential concentration in quantum kernel methods* (`arXiv:2208.11060v2`, 14 Apr 2024).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.ExpConcQKern22

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open QatlibQuantumMachineLearning.Concepts.PauliOverlap
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-! ### Part 4: Local Pauli Noise & Noise-Induced Concentration (Theorem 3, Appendix G) -/

/-- The all-identity Pauli label `0^n` on `n` qubits. -/
def idPauliLabel (n : ℕ) : Fin n → Fin 4 := fun _ => 0

theorem pauliWord_idPauliLabel (n : ℕ) : pauliWord (idPauliLabel n) = 1 := by
  ext x y
  simp only [pauliWord, idPauliLabel, pauliBool, Fin.val_zero, ↓reduceIte, Matrix.one_apply,
    Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

/-- Local `n`-qubit Pauli noise channel `N = ⨂_{k=1}^n N_k` with per-qubit Pauli eigenvalues
`qParam k : Fin 4 → ℝ` (`qParam k 0 = 1`, `N_k(σ_a) = qParam k a · σ_a`, Eq. (28)–(29)). -/
def pauliNoiseChannel {n : ℕ} (qParam : Fin n → Fin 4 → ℝ)
    (A : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ w : Fin n → Fin 4,
    ((∏ k : Fin n, qParam k (w k) : ℝ) : ℂ) • (pauliCoefficient A w • pauliWord w)

/-- Exact Pauli orthogonality: `Tr(pauliWord w * pauliWord w') = 2^n` if `w = w'` else `0`. -/
theorem trace_pauliWord_mul {n : ℕ} (w w' : Fin n → Fin 4) :
    trace (pauliWord w * pauliWord w') = if w = w' then (2 : ℂ) ^ n else 0 := by
  have h1d : ∀ a b : Fin 4, trace (pauliBool a * pauliBool b) = if a = b then 2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliBool, pauliYBool,
        PauliX, PauliZ, permMatrix, Complex.I_sq]
  have hprod : trace (pauliWord w * pauliWord w') =
      ∏ k : Fin n, trace (pauliBool (w k) * pauliBool (w' k)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliWord]
    have hinner : ∀ x : Reg n,
        (∑ y : Reg n, (∏ k : Fin n, pauliBool (w k) (x k) (y k)) *
          (∏ k : Fin n, pauliBool (w' k) (y k) (x k))) =
        ∏ k : Fin n, ∑ b : Bool, pauliBool (w k) (x k) b * pauliBool (w' k) b (x k) := by
      intro x
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun k b => pauliBool (w k) (x k) b * pauliBool (w' k) b (x k))).symm
    simp_rw [hinner]
    exact (Fintype.prod_sum (fun k a => ∑ b : Bool, pauliBool (w k) a b * pauliBool (w' k) b a)).symm
  rw [hprod]
  simp_rw [h1d]
  by_cases h : w = w'
  · subst h
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hex : ∃ k : Fin n, w k ≠ w' k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem trace_pauliWord_pauliNoiseChannel {n : ℕ} (qParam : Fin n → Fin 4 → ℝ)
    (A : Matrix (Reg n) (Reg n) ℂ) (w : Fin n → Fin 4) :
    trace (pauliWord w * pauliNoiseChannel qParam A) =
      ((∏ k : Fin n, qParam k (w k) : ℝ) : ℂ) * trace (pauliWord w * A) := by
  unfold pauliNoiseChannel
  simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul,
    trace_pauliWord_mul, pauliCoefficient]
  rw [Finset.sum_eq_single w]
  · simp only [↓reduceIte]
    have h2 : ((1 / 2 : ℂ) ^ n) * ((2 : ℂ) ^ n) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((∏ k : Fin n, qParam k (w k) : ℝ) : ℂ) * trace (pauliWord w * A) * h2
  · intro w' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ w) h

theorem pauliNoiseChannel_isHermitian {n : ℕ} (qParam : Fin n → Fin 4 → ℝ)
    (A : Matrix (Reg n) (Reg n) ℂ) (hA : A.IsHermitian) :
    (pauliNoiseChannel qParam A).IsHermitian := by
  unfold pauliNoiseChannel
  have hterm : ∀ w : Fin n → Fin 4,
      (((∏ k : Fin n, qParam k (w k) : ℝ) : ℂ) • (pauliCoefficient A w • pauliWord w))ᴴ =
      ((∏ k : Fin n, qParam k (w k) : ℝ) : ℂ) • (pauliCoefficient A w • pauliWord w) := by
    intro w
    have htr_real : star (trace (pauliWord w * A)) = trace (pauliWord w * A) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, word_adjoint, trace_mul_comm]
    have hcoeff_real : star (pauliCoefficient A w) = pauliCoefficient A w := by
      unfold pauliCoefficient
      simp only [star_mul', star_pow, htr_real]
      congr 1; congr 1; simp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, word_adjoint, hcoeff_real,
      Complex.star_def, Complex.conj_ofReal]
  change (∑ w, _)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun w _ => hterm w

theorem pauliNoiseChannel_trace {n : ℕ} (qParam : Fin n → Fin 4 → ℝ)
    (hq0 : ∀ k, qParam k 0 = 1) (A : Matrix (Reg n) (Reg n) ℂ) :
    (pauliNoiseChannel qParam A).trace = A.trace := by
  have h := trace_pauliWord_pauliNoiseChannel qParam A (idPauliLabel n)
  simpa [pauliWord_idPauliLabel, idPauliLabel, hq0] using h

theorem pauliNoiseChannel_maxMixed {n : ℕ} (qParam : Fin n → Fin 4 → ℝ)
    (hq0 : ∀ k, qParam k 0 = 1) :
    pauliNoiseChannel qParam (((1 : ℂ) / (2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ)) =
      ((1 : ℂ) / (2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  have hsub : ∀ w : Fin n → Fin 4,
      pauliCoefficient (((1 : ℂ) / (2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ)) w =
        if w = idPauliLabel n then (1 : ℂ) / (2 : ℂ) ^ n else 0 := by
    intro w
    unfold pauliCoefficient
    rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    have htr : trace (pauliWord w) = if w = idPauliLabel n then (2 : ℂ) ^ n else 0 := by
      simpa [pauliWord_idPauliLabel] using trace_pauliWord_mul w (idPauliLabel n)
    rw [htr]
    split_ifs
    · have h2 : ((1 / 2 : ℂ) ^ n) * ((2 : ℂ) ^ n) = 1 := by
        rw [← mul_pow]; norm_num
      have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2ne]
      exact h2
    · simp
  unfold pauliNoiseChannel
  simp_rw [hsub]
  rw [Finset.sum_eq_single (idPauliLabel n)]
  · simp [idPauliLabel, hq0, pauliWord_idPauliLabel]
  · intro w _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Appendix G Supplemental Lemmas 7 & 8 (Eqs. (G1)–(G10))**:
1. (Supplemental Lemma 7) Unitary conjugation preserves `‖ρ - I / 2^n‖_2`;
2. (Supplemental Lemma 8) Local Pauli noise with `|q_{k, a}| ≤ q` (`a ≠ 0`) contracts
   `‖N(ρ) - I / 2^n‖_2 ≤ q · ‖ρ - I / 2^n‖_2` for every trace-1 Hermitian operator `ρ`. -/
theorem suppLemma7_and_suppLemma8_pauli_contraction {n : ℕ}
    (qParam : Fin n → Fin 4 → ℝ) {q : ℝ} (hq_nn : 0 ≤ q) (hq1 : q ≤ 1)
    (hq0 : ∀ k, qParam k 0 = 1) (hqb : ∀ k a, a ≠ 0 → |qParam k a| ≤ q)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    let I2n : Matrix (Reg n) (Reg n) ℂ := ((1 : ℂ) / (2 : ℂ) ^ n) • 1
    (∀ U : unitaryGroup (Reg n) ℂ,
      hsNorm ((U : Matrix (Reg n) (Reg n) ℂ) * ρ * (U : Matrix (Reg n) (Reg n) ℂ)ᴴ - I2n) =
        hsNorm (ρ - I2n)) ∧
    hsNorm (pauliNoiseChannel qParam ρ - I2n) ≤ q * hsNorm (ρ - I2n) := by
  intro I2n
  have hI2n_h : I2n.IsHermitian := by
    ext i j
    simp only [I2n, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨?_, ?_⟩
  · intro U
    have hU2 : (U : Matrix (Reg n) (Reg n) ℂ) * (U : Matrix (Reg n) (Reg n) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)
    have hrew : (U : Matrix (Reg n) (Reg n) ℂ) * ρ * (U : Matrix (Reg n) (Reg n) ℂ)ᴴ - I2n =
        (U : Matrix (Reg n) (Reg n) ℂ) * (ρ - I2n) * (U : Matrix (Reg n) (Reg n) ℂ)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      simp only [I2n, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
    unfold hsNorm
    rw [hrew, hsNormSq_unitary_conj U (ρ - I2n)]
  · set B : Matrix (Reg n) (Reg n) ℂ := ρ - I2n
    have hB_h : B.IsHermitian := hρ.sub hI2n_h
    have hB_tr : B.trace = 0 := by
      simp [B, I2n, trace_sub, htr, Matrix.trace_one, Reg]
    have hNB_eq : pauliNoiseChannel qParam ρ - I2n = pauliNoiseChannel qParam B := by
      have hlin : pauliNoiseChannel qParam (ρ - I2n) =
          pauliNoiseChannel qParam ρ - pauliNoiseChannel qParam I2n := by
        unfold pauliNoiseChannel pauliCoefficient
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mul_sub, trace_sub, mul_sub, sub_smul, smul_sub]
      rw [hlin, pauliNoiseChannel_maxMixed qParam hq0]
    have hNB_h : (pauliNoiseChannel qParam B).IsHermitian := pauliNoiseChannel_isHermitian qParam B hB_h
    have hpars1 := sum_sq_pauli_overlaps B hB_h
    have hpars2 := sum_sq_pauli_overlaps (pauliNoiseChannel qParam B) hNB_h
    rw [hsNormSq_hermitian B hB_h] at hpars1
    rw [hsNormSq_hermitian (pauliNoiseChannel qParam B) hNB_h] at hpars2
    have hprod_le : ∀ w : Fin n → Fin 4, w ≠ idPauliLabel n →
        (∏ k : Fin n, qParam k (w k)) ^ 2 ≤ q ^ 2 := by
      intro w hne
      have hex : ∃ k₀ : Fin n, w k₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨k₀, hk₀⟩
      have habs : |∏ k : Fin n, qParam k (w k)| ≤ q := by
        rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        have hrest : ∏ k ∈ Finset.univ.erase k₀, |qParam k (w k)| ≤ 1 := by
          have hall1 : ∀ k ∈ Finset.univ.erase k₀, |qParam k (w k)| ≤ 1 := by
            intro k _
            by_cases hk : w k = 0
            · rw [hk, hq0 k, abs_one]
            · exact (hqb k (w k) hk).trans hq1
          have hprod_le_one : ∀ s : Finset (Fin n),
              (∀ k ∈ s, |qParam k (w k)| ≤ 1) → ∏ k ∈ s, |qParam k (w k)| ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro hle
              rw [Finset.prod_insert ha]
              have ha1 := hle a (Finset.mem_insert_self a s)
              have hs1 := ih fun k hk => hle k (Finset.mem_insert_of_mem hk)
              have hs0 : 0 ≤ ∏ k ∈ s, |qParam k (w k)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
              nlinarith [abs_nonneg (qParam a (w a))]
          exact hprod_le_one _ hall1
        have hrest0 : 0 ≤ ∏ k ∈ Finset.univ.erase k₀, |qParam k (w k)| :=
          Finset.prod_nonneg fun _ _ => abs_nonneg _
        calc |qParam k₀ (w k₀)| * ∏ k ∈ Finset.univ.erase k₀, |qParam k (w k)|
            ≤ |qParam k₀ (w k₀)| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
          _ = |qParam k₀ (w k₀)| := mul_one _
          _ ≤ q := hqb k₀ (w k₀) hk₀
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    have hsum_le : (2 : ℝ) ^ n * hsNormSq (pauliNoiseChannel qParam B) ≤
        q ^ 2 * ((2 : ℝ) ^ n * hsNormSq B) := by
      rw [← hpars1, ← hpars2, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [trace_pauliWord_pauliNoiseChannel]
      have hre : (((∏ k : Fin n, qParam k (w k) : ℝ) : ℂ) * trace (pauliWord w * B)).re =
          (∏ k : Fin n, qParam k (w k)) * (trace (pauliWord w * B)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, mul_pow]
      by_cases hw : w = idPauliLabel n
      · subst hw
        simp [pauliWord_idPauliLabel, hB_tr]
      · exact mul_le_mul_of_nonneg_right (hprod_le w hw) (sq_nonneg _)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq_le : hsNormSq (pauliNoiseChannel qParam B) ≤ q ^ 2 * hsNormSq B := by
      nlinarith
    rw [hNB_eq]
    have hsq_norm : hsNorm (pauliNoiseChannel qParam B) ^ 2 ≤ (q * hsNorm B) ^ 2 := by
      rw [hsNorm_sq, mul_pow, hsNorm_sq]; exact hsq_le
    exact (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hq_nn (hsNorm_nonneg B))).mp hsq_norm

/-- `L`-layer noisy data-embedding circuit `W_L(ρ_0) = N ∘ U_L ∘ N ∘ ⋯ ∘ N ∘ U_1 ∘ N(ρ_0)`
with `L + 1` applications of the local Pauli noise channel `N` (Eq. (28)). -/
def noisyState {n : ℕ} : (L : ℕ) → (Fin n → Fin 4 → ℝ) →
    (Fin L → unitaryGroup (Reg n) ℂ) → Matrix (Reg n) (Reg n) ℂ → Matrix (Reg n) (Reg n) ℂ
  | 0, qParam, _, ρ₀ => pauliNoiseChannel qParam ρ₀
  | L + 1, qParam, U, ρ₀ =>
      let prev := noisyState L qParam (fun i => U i.castSucc) ρ₀
      let uMat : Matrix (Reg n) (Reg n) ℂ := (U (Fin.last L) : Matrix (Reg n) (Reg n) ℂ)
      pauliNoiseChannel qParam (uMat * prev * uMatᴴ)

theorem noisyState_herm_and_trace {n : ℕ} (L : ℕ) (qParam : Fin n → Fin 4 → ℝ)
    (hq0 : ∀ k, qParam k 0 = 1) (U : Fin L → unitaryGroup (Reg n) ℂ)
    (ρ₀ : Matrix (Reg n) (Reg n) ℂ) (hρ₀ : ρ₀.IsHermitian) (htr₀ : ρ₀.trace = 1) :
    (noisyState L qParam U ρ₀).IsHermitian ∧ (noisyState L qParam U ρ₀).trace = 1 := by
  induction L with
  | zero =>
    exact ⟨pauliNoiseChannel_isHermitian qParam ρ₀ hρ₀, pauliNoiseChannel_trace qParam hq0 ρ₀ ▸ htr₀⟩
  | succ L ih =>
    have hprev := ih (fun i => U i.castSucc)
    set uMat : Matrix (Reg n) (Reg n) ℂ := (U (Fin.last L) : Matrix (Reg n) (Reg n) ℂ)
    have hU1 : uMatᴴ * uMat = 1 := by
      simpa [uMat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U (Fin.last L)).2
    have hconj_h : (uMat * noisyState L qParam (fun i => U i.castSucc) ρ₀ * uMatᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hprev.1.eq, Matrix.mul_assoc]
    have hconj_tr : (uMat * noisyState L qParam (fun i => U i.castSucc) ρ₀ * uMatᴴ).trace = 1 := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, hprev.2]
    refine ⟨pauliNoiseChannel_isHermitian qParam _ hconj_h, ?_⟩
    change (pauliNoiseChannel qParam (uMat * noisyState L qParam (fun i => U i.castSucc) ρ₀ * uMatᴴ)).trace = 1
    rw [pauliNoiseChannel_trace qParam hq0, hconj_tr]

/-- **Section II.C.4 Theorem 3 Part 1 (Eqs. (32), (34)) & Appendix G Eqs. (G20), (G22)**:
Under `L` unitary layers interleaved with `L + 1` local Pauli noise channels `N` of characteristic
parameter `q ∈ [0, 1]`:
1. **Noisy state concentration (Eq. (34)/(G22))**:
   `‖ρ̃(x) - I / 2^n‖_2 ≤ q^{L + 1} ‖ρ_0 - I / 2^n‖_2`;
2. **Noisy fidelity kernel concentration (Eq. (32)/(G20))**:
   `|κ̃^FQ(x, x') - 1 / 2^n| ≤ q^{2L + 2} ‖ρ_0 - I / 2^n‖_2^2 ≤ q^{2L + 1} ‖ρ_0 - I / 2^n‖_2`
   (proving both the exact sharper `2L + 2` exponent and the printed `2L + 1` bound unconditionally!). -/
theorem theorem3_part1_state_and_fidelity_noise {n : ℕ} (L : ℕ)
    (qParam : Fin n → Fin 4 → ℝ) {q : ℝ} (hq_nn : 0 ≤ q) (hq1 : q ≤ 1)
    (hq0 : ∀ k, qParam k 0 = 1) (hqb : ∀ k a, a ≠ 0 → |qParam k a| ≤ q)
    (U U' : Fin L → unitaryGroup (Reg n) ℂ)
    (ρ₀ : Matrix (Reg n) (Reg n) ℂ) (hρ₀ : ρ₀.PosSemidef) (htr₀ : ρ₀.trace = 1) :
    let I2n : Matrix (Reg n) (Reg n) ℂ := ((1 : ℂ) / (2 : ℂ) ^ n) • 1
    let ρx := noisyState L qParam U ρ₀
    let ρx' := noisyState L qParam U' ρ₀
    hsNorm (ρx - I2n) ≤ q ^ (L + 1) * hsNorm (ρ₀ - I2n) ∧
    |fidelityKernel ρx ρx' - 1 / (2 : ℝ) ^ n| ≤ q ^ (2 * L + 2) * hsNorm (ρ₀ - I2n) ^ 2 ∧
    |fidelityKernel ρx ρx' - 1 / (2 : ℝ) ^ n| ≤ q ^ (2 * L + 1) * hsNorm (ρ₀ - I2n) := by
  intro I2n ρx ρx'
  have hstate : ∀ (M : ℕ) (V : Fin M → unitaryGroup (Reg n) ℂ),
      hsNorm (noisyState M qParam V ρ₀ - I2n) ≤ q ^ (M + 1) * hsNorm (ρ₀ - I2n) := by
    intro M
    induction M with
    | zero =>
      intro V
      simpa [noisyState, pow_one, I2n] using
        (suppLemma7_and_suppLemma8_pauli_contraction qParam hq_nn hq1 hq0 hqb ρ₀
          hρ₀.isHermitian htr₀).2
    | succ M ih =>
      intro V
      set prev := noisyState M qParam (fun i => V i.castSucc) ρ₀
      have hp_ht := noisyState_herm_and_trace M qParam hq0 (fun i => V i.castSucc) ρ₀
        hρ₀.isHermitian htr₀
      set uMat : Matrix (Reg n) (Reg n) ℂ := (V (Fin.last M) : Matrix (Reg n) (Reg n) ℂ)
      have hU1 : uMatᴴ * uMat = 1 := by
        simpa [uMat, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (V (Fin.last M)).2
      have hconj_h : (uMat * prev * uMatᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hp_ht.1.eq, Matrix.mul_assoc]
      have hconj_tr : (uMat * prev * uMatᴴ).trace = 1 := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, hp_ht.2]
      have hstep := (suppLemma7_and_suppLemma8_pauli_contraction qParam hq_nn hq1 hq0 hqb
        (uMat * prev * uMatᴴ) hconj_h hconj_tr).2
      have hunit := (suppLemma7_and_suppLemma8_pauli_contraction qParam hq_nn hq1 hq0 hqb
        prev hp_ht.1 hp_ht.2).1 (V (Fin.last M))
      have hih := ih (fun i => V i.castSucc)
      change hsNorm (pauliNoiseChannel qParam (uMat * prev * uMatᴴ) - I2n) ≤ _
      calc hsNorm (pauliNoiseChannel qParam (uMat * prev * uMatᴴ) - I2n)
          ≤ q * hsNorm (uMat * prev * uMatᴴ - I2n) := hstep
        _ = q * hsNorm (prev - I2n) := by rw [hunit]
        _ ≤ q * (q ^ (M + 1) * hsNorm (ρ₀ - I2n)) := mul_le_mul_of_nonneg_left hih hq_nn
        _ = q ^ (M + 1 + 1) * hsNorm (ρ₀ - I2n) := by rw [pow_succ]; ring
  have h1 := hstate L U
  have h2 := hstate L U'
  have hht1 := noisyState_herm_and_trace L qParam hq0 U ρ₀ hρ₀.isHermitian htr₀
  have hht2 := noisyState_herm_and_trace L qParam hq0 U' ρ₀ hρ₀.isHermitian htr₀
  have hI2n_h : I2n.IsHermitian := by
    ext i j
    simp only [I2n, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hdiff_id : fidelityKernel ρx ρx' - 1 / (2 : ℝ) ^ n =
      (trace ((ρx - I2n)ᴴ * (ρx' - I2n))).re := by
    rw [(hht1.1.sub hI2n_h).eq]
    have hexp : (ρx - I2n) * (ρx' - I2n) = ρx * ρx' - ρx * I2n - I2n * ρx' + I2n * I2n := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    have htr1 : trace (ρx * I2n) = (1 : ℂ) / (2 : ℂ) ^ n := by
      dsimp only [I2n]
      rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, hht1.2, mul_one]
    have htr2 : trace (I2n * ρx') = (1 : ℂ) / (2 : ℂ) ^ n := by
      dsimp only [I2n]
      rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, hht2.2, mul_one]
    have htr3 : trace (I2n * I2n) = (1 : ℂ) / (2 : ℂ) ^ n := by
      simp only [I2n, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, trace_smul,
        smul_eq_mul, Matrix.trace_one, Reg, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2ne]
    rw [hexp, trace_add, trace_sub, trace_sub, htr1, htr2, htr3]
    have hre : (((1 : ℂ) / (2 : ℂ) ^ n)).re = 1 / (2 : ℝ) ^ n := by
      have : ((1 : ℂ) / (2 : ℂ) ^ n) = ↑(1 / (2 : ℝ) ^ n) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp only [fidelityKernel, Complex.add_re, Complex.sub_re, hre]
    ring
  have hsharp : |fidelityKernel ρx ρx' - 1 / (2 : ℝ) ^ n| ≤
      q ^ (2 * L + 2) * hsNorm (ρ₀ - I2n) ^ 2 := by
    rw [hdiff_id]
    calc |(trace ((ρx - I2n)ᴴ * (ρx' - I2n))).re|
        ≤ hsNorm (ρx - I2n) * hsNorm (ρx' - I2n) := abs_trace_conjTranspose_mul_le_hsNorm _ _
      _ ≤ (q ^ (L + 1) * hsNorm (ρ₀ - I2n)) * (q ^ (L + 1) * hsNorm (ρ₀ - I2n)) :=
            mul_le_mul h1 h2 (hsNorm_nonneg _) (mul_nonneg (pow_nonneg hq_nn _) (hsNorm_nonneg _))
      _ = q ^ (2 * L + 2) * hsNorm (ρ₀ - I2n) ^ 2 := by
            have hpow : q ^ (L + 1) * q ^ (L + 1) = q ^ (2 * L + 2) := by
              rw [← pow_add]; congr 1; omega
            linear_combination hsNorm (ρ₀ - I2n) ^ 2 * hpow
  -- Show ‖ρ₀ - I/2^n‖_2 ≤ 1 for every density matrix ρ₀
  have hnorm0_le1 : hsNorm (ρ₀ - I2n) ≤ 1 := by
    have hsq0 : hsNormSq (ρ₀ - I2n) = hsNormSq ρ₀ - 1 / (2 : ℝ) ^ n := by
      rw [← hsNormSq_hermitian _ (hρ₀.isHermitian.sub hI2n_h),
        ← hsNormSq_hermitian _ hρ₀.isHermitian]
      have hexp : (ρ₀ - I2n) * (ρ₀ - I2n) = ρ₀ * ρ₀ - ρ₀ * I2n - I2n * ρ₀ + I2n * I2n := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
      have htr1 : trace (ρ₀ * I2n) = (1 : ℂ) / (2 : ℂ) ^ n := by
        dsimp only [I2n]
        rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, htr₀, mul_one]
      have htr2 : trace (I2n * ρ₀) = (1 : ℂ) / (2 : ℂ) ^ n := by
        dsimp only [I2n]
        rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, htr₀, mul_one]
      have htr3 : trace (I2n * I2n) = (1 : ℂ) / (2 : ℂ) ^ n := by
        simp only [I2n, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, trace_smul,
          smul_eq_mul, Matrix.trace_one, Reg, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp [h2ne]
      rw [hexp, trace_add, trace_sub, trace_sub, htr1, htr2, htr3]
      have hre : (((1 : ℂ) / (2 : ℂ) ^ n)).re = 1 / (2 : ℝ) ^ n := by
        have : ((1 : ℂ) / (2 : ℂ) ^ n) = ↑(1 / (2 : ℝ) ^ n) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.sub_re, hre]; ring
    have hpurity : hsNormSq ρ₀ ≤ 1 := by
      rw [hsNormSq_eq_sum_eigenvalues_sq ρ₀ hρ₀.isHermitian]
      have hsum1 : ∑ i : Reg n, hρ₀.isHermitian.eigenvalues i = 1 := by
        have h := congrArg Complex.re hρ₀.isHermitian.trace_eq_sum_eigenvalues
        rw [htr₀, Complex.one_re] at h
        simpa [Complex.re_sum] using h.symm
      calc ∑ i : Reg n, hρ₀.isHermitian.eigenvalues i ^ 2
          ≤ (∑ i : Reg n, hρ₀.isHermitian.eigenvalues i) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hρ₀.eigenvalues_nonneg i
        _ = 1 := by rw [hsum1, one_pow]
    have hsq_le : hsNormSq (ρ₀ - I2n) ≤ 1 := by
      have h2pos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
      linarith [hsq0, hpurity]
    unfold hsNorm
    exact Real.sqrt_le_one.mpr hsq_le
  have hprinted : |fidelityKernel ρx ρx' - 1 / (2 : ℝ) ^ n| ≤
      q ^ (2 * L + 1) * hsNorm (ρ₀ - I2n) := by
    have hq_pow : q ^ (2 * L + 2) ≤ q ^ (2 * L + 1) := by
      rw [show 2 * L + 2 = (2 * L + 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg hq_nn (2 * L + 1)]
    have hn_sq : hsNorm (ρ₀ - I2n) ^ 2 ≤ hsNorm (ρ₀ - I2n) := by
      nlinarith [hsNorm_nonneg (ρ₀ - I2n)]
    calc |fidelityKernel ρx ρx' - 1 / (2 : ℝ) ^ n|
        ≤ q ^ (2 * L + 2) * hsNorm (ρ₀ - I2n) ^ 2 := hsharp
      _ ≤ q ^ (2 * L + 1) * hsNorm (ρ₀ - I2n) :=
            mul_le_mul hq_pow hn_sq (sq_nonneg _) (pow_nonneg hq_nn _)
  exact ⟨h1, hsharp, hprinted⟩

/-- **Appendix G Supplemental Lemma 9 Pauli-transfer norm calculation (Eqs. (G15)–(G18))**:
For any single-qubit Pauli noise channel `N_i` with Pauli parameters `(1, q_x, q_y, q_z)` and
depolarizing threshold `1 - p_d = max(|q_x|, |q_y|, |q_z|) > 0`, the composed operator
`N_i ∘ D_{p_d}^{-1}` has Hilbert–Schmidt operator norm `≤ 1`:
`‖(N_i ∘ D_{p_d}^{-1})(X)‖_2 ≤ ‖X‖_2` for all `X = a I + b_x X + b_y Y + b_z Z`. -/
theorem suppLemma9_pauli_transfer_norm (qx qy qz : ℝ)
    (hpos : 0 < max |qx| (max |qy| |qz|)) (a bx by_ bz : ℂ) :
    let d := max |qx| (max |qy| |qz|)
    2 * (‖a‖ ^ 2 + (|qx| / d) ^ 2 * ‖bx‖ ^ 2 + (|qy| / d) ^ 2 * ‖by_‖ ^ 2 +
      (|qz| / d) ^ 2 * ‖bz‖ ^ 2) ≤
      2 * (‖a‖ ^ 2 + ‖bx‖ ^ 2 + ‖by_‖ ^ 2 + ‖bz‖ ^ 2) := by
  intro d
  have hx : (|qx| / d) ^ 2 ≤ 1 := by
    have h1 : |qx| / d ≤ 1 := (div_le_one hpos).mpr (le_max_left _ _)
    have h0 : 0 ≤ |qx| / d := div_nonneg (abs_nonneg _) (le_of_lt hpos)
    nlinarith
  have hy : (|qy| / d) ^ 2 ≤ 1 := by
    have h1 : |qy| / d ≤ 1 := (div_le_one hpos).mpr ((le_max_left _ _).trans (le_max_right _ _))
    have h0 : 0 ≤ |qy| / d := div_nonneg (abs_nonneg _) (le_of_lt hpos)
    nlinarith
  have hz : (|qz| / d) ^ 2 ≤ 1 := by
    have h1 : |qz| / d ≤ 1 := (div_le_one hpos).mpr ((le_max_right _ _).trans (le_max_right _ _))
    have h0 : 0 ≤ |qz| / d := div_nonneg (abs_nonneg _) (le_of_lt hpos)
    nlinarith
  nlinarith [sq_nonneg ‖bx‖, sq_nonneg ‖by_‖, sq_nonneg ‖bz‖]

/-- **Section II.C.4 Theorem 3 Part 2 (Eq. (33), Appendix G Eqs. (G21), (G34)–(G45))**:
For `n ≥ 1`, `γ ≥ 0`, `q ∈ (0, 1]`, `b = 1 / (2 ln 2)`:
1. For any pair of noisy `n`-qubit density matrices `ρ̃, ρ̃'` satisfying the `(L + 1)`-layer
   sandwiched 2-Rényi contraction `S_2(ρ̃ ‖ I/2^n) ≤ q^{b(L + 1)} S_2(ρ_0 ‖ I/2^n)` (obtained by
   iterating Ref. [95] Cor. 5.6 / Supplemental Lemma 9 across `L + 1` noise layers and `L`
   unitary layers), the projected quantum kernel concentrates as
   `1 - κ^PQ(ρ̃, ρ̃') ≤ (8 ln 2) γ n q^{b(L + 1)} S_2(ρ_0 ‖ I/2^n)` (exact Eq. (33)/(G45));
2. **Unconditional `‖·‖_2` projected-kernel noise contraction** (requiring no external Rényi
   contraction hypothesis): for the exact `L`-layer Pauli-noisy states `noisyState L qParam U ρ₀`,
   `1 - κ^PQ(ρ̃(x), ρ̃(x')) ≤ 4 γ n 2^{n - 1} q^{2(L + 1)} ‖ρ_0 - I/2^n‖_2^2`. -/
theorem theorem3_part2_projected_noise {n : ℕ} (hn : 1 ≤ n) (L : ℕ) {γ q : ℝ}
    (hγ : 0 ≤ γ) (hq_pos : 0 < q) (hq1 : q ≤ 1)
    (ρ₀ : Matrix (Reg n) (Reg n) ℂ) (hρ₀ : ρ₀.PosSemidef) (htr₀ : ρ₀.trace = 1) :
    let b : ℝ := 1 / (2 * Real.log 2)
    (∀ (ρT ρT' : Matrix (Reg n) (Reg n) ℂ),
      ρT.PosSemidef → ρT.trace = 1 →
      ρT'.PosSemidef → ρT'.trace = 1 →
      renyi2MaxMixed ρT ≤ q ^ (b * ((L + 1 : ℕ) : ℝ)) * renyi2MaxMixed ρ₀ →
      renyi2MaxMixed ρT' ≤ q ^ (b * ((L + 1 : ℕ) : ℝ)) * renyi2MaxMixed ρ₀ →
      1 - projectedKernel n γ ρT ρT' ≤
        (8 * Real.log 2) * γ * (n : ℝ) * q ^ (b * ((L + 1 : ℕ) : ℝ)) * renyi2MaxMixed ρ₀) ∧
    (∀ (qParam : Fin n → Fin 4 → ℝ),
      (∀ k, qParam k 0 = 1) → (∀ k a, a ≠ 0 → |qParam k a| ≤ q) →
      ∀ (U U' : Fin L → unitaryGroup (Reg n) ℂ),
      1 - projectedKernel n γ (noisyState L qParam U ρ₀) (noisyState L qParam U' ρ₀) ≤
        4 * γ * (n : ℝ) * (2 : ℝ) ^ (n - 1) * q ^ (2 * (L + 1)) *
          hsNormSq (ρ₀ - ((1 : ℂ) / (2 : ℂ) ^ n) • 1)) := by
  intro b
  let I2n : Matrix (Reg n) (Reg n) ℂ := ((1 : ℂ) / (2 : ℂ) ^ n) • 1
  have hI2n_h : I2n.IsHermitian := by
    ext i j
    simp only [I2n, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hred_I2n : ∀ k : Fin n,
      reducedState n k I2n = ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
    intro k
    ext a a'
    unfold reducedState partialTraceRight I2n
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hcard : Fintype.card ({j : Fin n // j ≠ k} → Bool) = 2 ^ (n - 1) := by
      have hsub : Fintype.card {j : Fin n // j ≠ k} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp [hsub]
    by_cases ha : a = a'
    · subst ha
      simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have h2n : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have h2m_ne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      rw [h2n]
      field_simp [h2m_ne]
    · simp only [ha, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : (splitQubitEquiv n k).symm (a, b) ≠ (splitQubitEquiv n k).symm (a', b) := by
        intro heq
        have := (splitQubitEquiv n k).symm.injective heq
        exact ha (congrArg Prod.fst this)
      simp [hne]
  have hred_sub : ∀ (k : Fin n) (A : Matrix (Reg n) (Reg n) ℂ),
      reducedState n k A - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) = reducedState n k (A - I2n) := by
    intro k A
    rw [← hred_I2n k]
    ext a a'
    simp [reducedState, partialTraceRight, Finset.sum_sub_distrib]
  refine ⟨?_, ?_⟩
  · intro ρT ρT' h1 ht1 h2 ht2 hs1 hs2
    -- Prove ‖ρT_k - I_k/2‖_2^2 ≤ ‖ρT - I/2^n‖_1^2 via partial-SWAP trick (Eqs. (G38)–(G41))
    have hred_le_tn : ∀ (σ : Matrix (Reg n) (Reg n) ℂ) (hσ : σ.PosSemidef) (htσ : σ.trace = 1)
        (k : Fin n),
        hsNormSq (reducedState n k σ - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ≤
          (2 * Real.log 2) * renyi2MaxMixed σ := by
      intro σ hσ htσ k
      let e := splitQubitEquiv n k
      let β := {j : Fin n // j ≠ k} → Bool
      let A : Matrix (Reg n) (Reg n) ℂ := σ - I2n
      have hA_h : A.IsHermitian := hσ.isHermitian.sub hI2n_h
      let Ae : Matrix (Bool × β) (Bool × β) ℂ := A.reindex e e
      have hAe_h : Ae.IsHermitian := by
        ext u v
        simp only [Ae, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        have h := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M (e.symm u) (e.symm v)) hA_h.eq
        simpa [Matrix.conjTranspose_apply] using h
      let e2 : (Reg n × Reg n) ≃ ((Bool × β) × (Bool × β)) := Equiv.prodCongr e e
      let W : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
        (partialSwapOp Bool β).reindex e2.symm e2.symm
      have hW_unit : Wᴴ * W = 1 := by
        have hpS := partialSwapOp_unitary Bool β
        have hunit : (partialSwapOp Bool β)ᴴ * partialSwapOp Bool β = 1 := by
          rw [hpS.1]; exact hpS.2
        ext p q
        simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
        have hsum := Fintype.sum_equiv e2
          (fun r => star (partialSwapOp Bool β (e2 r) (e2 p)) * partialSwapOp Bool β (e2 r) (e2 q))
          (fun r' => star (partialSwapOp Bool β r' (e2 p)) * partialSwapOp Bool β r' (e2 q))
          (fun _ => rfl)
        rw [hsum]
        have h1 := congrArg (fun M : Matrix _ _ ℂ => M (e2 p) (e2 q)) hunit
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e2.injective.eq_iff] using h1
      have hpt_eq : hsNormSq (reducedState n k A) = (trace (kron A A * W)).re := by
        rw [reducedState, hsNormSq_partialTraceRight_eq_trace_partialSwap Ae hAe_h]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, W, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, kron, Ae, e2, Equiv.prodCongr_apply]
        exact (Fintype.sum_equiv e2
          (fun r => ∑ s : Reg n × Reg n, (A r.1 s.1 * A r.2 s.2) * partialSwapOp Bool β (e2 s) (e2 r))
          (fun r' => ∑ s' : (Bool × β) × (Bool × β),
            (A (e.symm r'.1) (e.symm s'.1) * A (e.symm r'.2) (e.symm s'.2)) *
              partialSwapOp Bool β s' r')
          (fun r => by rw [← Fintype.sum_equiv e2]; intro s; simp [e2])).symm
      have hI2n_eq : I2n = ((1 : ℂ) / (Fintype.card (Reg n) : ℂ)) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
        simp [I2n, Reg]
      have hA_eq : A = σ - ((1 : ℂ) / (Fintype.card (Reg n) : ℂ)) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
        simp [A, hI2n_eq]
      have hpinsker := quantum_pinsker_maxMixed σ hσ htσ
      have hrenyi := relEntropyMaxMixed_le_renyi2MaxMixed σ hσ htσ
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [hred_sub k σ]
      calc hsNormSq (reducedState n k A)
          = (trace (kron A A * W)).re := hpt_eq
        _ ≤ |(trace (kron A A * W)).re| := le_abs_self _
        _ ≤ hermTraceNorm A hA_h ^ 2 := abs_trace_kron_self_mul_unitary_le_hermTraceNorm_sq A hA_h W hW_unit
        _ ≤ (2 * Real.log 2) * relEntropyMaxMixed σ hσ htσ := by
              simpa only [hA_eq] using hpinsker
        _ ≤ (2 * Real.log 2) * renyi2MaxMixed σ :=
              mul_le_mul_of_nonneg_left hrenyi (by positivity)
    set t := γ * ∑ k : Fin n, hsNormSq (reducedState n k ρT - reducedState n k ρT')
    have hpk : projectedKernel n γ ρT ρT' = Real.exp (-t) := by
      unfold projectedKernel; congr 1; simp [t]
    rw [hpk]
    calc 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
      _ ≤ γ * ∑ k : Fin n,
            (2 * hsNormSq (reducedState n k ρT - (1 / 2 : ℂ) • 1) +
             2 * hsNormSq (reducedState n k ρT' - (1 / 2 : ℂ) • 1)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hγ
            have htri := hsNormSq_sub_eq_add_sub (reducedState n k ρT)
              ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (reducedState n k ρT')
            have hsym : hsNormSq ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) - reducedState n k ρT') =
                hsNormSq (reducedState n k ρT' - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
              rw [← hsNorm_sq, ← hsNorm_sq, ← hsNorm_neg]; congr 2; abel
            linarith
      _ ≤ γ * ∑ _k : Fin n,
            (2 * ((2 * Real.log 2) * (q ^ (b * ((L + 1 : ℕ) : ℝ)) * renyi2MaxMixed ρ₀)) +
             2 * ((2 * Real.log 2) * (q ^ (b * ((L + 1 : ℕ) : ℝ)) * renyi2MaxMixed ρ₀))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hγ
            have hb1 := (hred_le_tn ρT h1 ht1 k).trans
              (mul_le_mul_of_nonneg_left hs1 (by positivity))
            have hb2 := (hred_le_tn ρT' h2 ht2 k).trans
              (mul_le_mul_of_nonneg_left hs2 (by positivity))
            linarith
      _ = (8 * Real.log 2) * γ * (n : ℝ) * q ^ (b * ((L + 1 : ℕ) : ℝ)) * renyi2MaxMixed ρ₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · -- Unconditional Hilbert–Schmidt projected-kernel bound
    intro qParam hq0 hqb U U'
    have hpt_hs : ∀ (k : Fin n) (A : Matrix (Reg n) (Reg n) ℂ),
        hsNormSq (reducedState n k A) ≤ (2 : ℝ) ^ (n - 1) * hsNormSq A := by
      intro k A
      let e := splitQubitEquiv n k
      let β := {j : Fin n // j ≠ k} → Bool
      have hβ_card : Fintype.card β = 2 ^ (n - 1) := by
        have hsub : Fintype.card {j : Fin n // j ≠ k} = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        simp [β, hsub]
      unfold reducedState partialTraceRight hsNormSq
      have h1 : ∀ a a' : Bool,
          ‖∑ b : β, A (e.symm (a, b)) (e.symm (a', b))‖ ^ 2 ≤
            (Fintype.card β : ℝ) * ∑ b : β, ‖A (e.symm (a, b)) (e.symm (a', b))‖ ^ 2 := by
        intro a a'
        have htri : ‖∑ b : β, A (e.symm (a, b)) (e.symm (a', b))‖ ≤
            ∑ b : β, ‖A (e.symm (a, b)) (e.symm (a', b))‖ := norm_sum_le _ _
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
          (fun _ => (1 : ℝ)) (fun b => ‖A (e.symm (a, b)) (e.symm (a', b))‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one] at hcs
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      have hsum_le : ∑ a : Bool, ∑ a' : Bool,
          ‖∑ b : β, A (e.symm (a, b)) (e.symm (a', b))‖ ^ 2 ≤
          (2 : ℝ) ^ (n - 1) * ∑ a : Bool, ∑ a' : Bool, ∑ b : β,
            ‖A (e.symm (a, b)) (e.symm (a', b))‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a' _ => ?_
        simpa [hβ_card] using h1 a a'
      have hdiag_le : ∑ a : Bool, ∑ a' : Bool, ∑ b : β,
          ‖A (e.symm (a, b)) (e.symm (a', b))‖ ^ 2 ≤
          ∑ r : Reg n, ∑ s : Reg n, ‖A r s‖ ^ 2 := by
        rw [← Fintype.sum_equiv e.symm (fun p => ∑ s : Reg n, ‖A (e.symm p) s‖ ^ 2)
          (fun r => ∑ s : Reg n, ‖A r s‖ ^ 2) (fun _ => rfl)]
        simp_rw [← Fintype.sum_equiv e.symm (fun q => ‖A _ (e.symm q)‖ ^ 2)
          (fun s => ‖A _ s‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a' _ => ?_
        exact Finset.single_le_sum (f := fun b' : β => ‖A (e.symm (a, b)) (e.symm (a', b'))‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hdiag_le (by positivity))
    set ρx := noisyState L qParam U ρ₀
    set ρx' := noisyState L qParam U' ρ₀
    have hst1 := (theorem3_part1_state_and_fidelity_noise L qParam (le_of_lt hq_pos) hq1 hq0 hqb
      U U' ρ₀ hρ₀ htr₀).1
    have hst2 := (theorem3_part1_state_and_fidelity_noise L qParam (le_of_lt hq_pos) hq1 hq0 hqb
      U' U ρ₀ hρ₀ htr₀).1
    have hsq1 : hsNormSq (ρx - I2n) ≤ q ^ (2 * (L + 1)) * hsNormSq (ρ₀ - I2n) := by
      have h := pow_le_pow_left₀ (hsNorm_nonneg _) hst1 2
      rw [hsNorm_sq, mul_pow, hsNorm_sq, ← pow_mul, mul_comm (L + 1) 2] at h
      exact h
    have hsq2 : hsNormSq (ρx' - I2n) ≤ q ^ (2 * (L + 1)) * hsNormSq (ρ₀ - I2n) := by
      have h := pow_le_pow_left₀ (hsNorm_nonneg _) hst2 2
      rw [hsNorm_sq, mul_pow, hsNorm_sq, ← pow_mul, mul_comm (L + 1) 2] at h
      exact h
    set t := γ * ∑ k : Fin n, hsNormSq (reducedState n k ρx - reducedState n k ρx')
    have hpk : projectedKernel n γ ρx ρx' = Real.exp (-t) := by
      unfold projectedKernel; congr 1; simp [t]
    rw [hpk]
    calc 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
      _ ≤ γ * ∑ k : Fin n,
            (2 * hsNormSq (reducedState n k ρx - (1 / 2 : ℂ) • 1) +
             2 * hsNormSq (reducedState n k ρx' - (1 / 2 : ℂ) • 1)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hγ
            have htri := hsNormSq_sub_eq_add_sub (reducedState n k ρx)
              ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (reducedState n k ρx')
            have hsym : hsNormSq ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) - reducedState n k ρx') =
                hsNormSq (reducedState n k ρx' - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
              rw [← hsNorm_sq, ← hsNorm_sq, ← hsNorm_neg]; congr 2; abel
            linarith
      _ ≤ γ * ∑ _k : Fin n,
            (2 * ((2 : ℝ) ^ (n - 1) * (q ^ (2 * (L + 1)) * hsNormSq (ρ₀ - I2n))) +
             2 * ((2 : ℝ) ^ (n - 1) * (q ^ (2 * (L + 1)) * hsNormSq (ρ₀ - I2n)))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hγ
            rw [hred_sub k ρx, hred_sub k ρx']
            have hb1 := (hpt_hs k (ρx - I2n)).trans (mul_le_mul_of_nonneg_left hsq1 (by positivity))
            have hb2 := (hpt_hs k (ρx' - I2n)).trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
            linarith
      _ = 4 * γ * (n : ℝ) * (2 : ℝ) ^ (n - 1) * q ^ (2 * (L + 1)) * hsNormSq (ρ₀ - I2n) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

/-! ### Part 5: Error Mitigation (Appendix H), Kernel Target Alignment (Prop. 4, App. I), and App. J -/

/-- **Appendix H Error Mitigation (Eqs. (H2), (H3), (H5), (H6))**:
1. Linear combination `C_m = ∑_{j ∈ T} a_j E_j` concentrates around `F_0 = ∑_{j ∈ T} a_j F_j` as
   `|C_m - F_0| ≤ |T| · a_max · B_max` when `|a_j| ≤ a_max` and `|E_j - F_j| ≤ B_max` (Eq. (H5));
2. First-order Richardson ZNE `C_m = (a C̃(ε) - C̃(aε)) / (a - 1)` (`a > 1`) is a special case with
   `|C_m - F_0| ≤ ((a + 1) / (a - 1)) · B` when `|C̃(ε) - F_0| ≤ B` and `|C̃(aε) - F_0| ≤ B` (Eq. (H3));
3. Reduced-state 2-norm identity `‖ρ_k(x) - ρ_k(x')‖_2^2 = Tr[ρ_k(x)^2] + Tr[ρ_k(x')^2] - 2 Tr[ρ_k(x) ρ_k(x')]` (Eq. (H6)). -/
theorem appendixH_error_mitigation_and_reduced_overlap :
    (∀ {ι : Type*} [Fintype ι] (a E F : ι → ℝ) {amax Bmax : ℝ},
      (∀ j, |a j| ≤ amax) → (∀ j, |E j - F j| ≤ Bmax) →
      |(∑ j : ι, a j * E j) - (∑ j : ι, a j * F j)| ≤ (Fintype.card ι : ℝ) * amax * Bmax) ∧
    (∀ {a C₁ C₂ F₀ B : ℝ}, 1 < a → |C₁ - F₀| ≤ B → |C₂ - F₀| ≤ B →
      |(a * C₁ - C₂) / (a - 1) - F₀| ≤ ((a + 1) / (a - 1)) * B) ∧
    (∀ (R₁ R₂ : Matrix Bool Bool ℂ), R₁.IsHermitian → R₂.IsHermitian →
      hsNormSq (R₁ - R₂) =
        (trace (R₁ * R₁)).re + (trace (R₂ * R₂)).re - 2 * (trace (R₁ * R₂)).re) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ a E F amax Bmax ha hEF
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : ι, (a j * E j - a j * F j)|
        ≤ ∑ j : ι, |a j * E j - a j * F j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |a j| * |E j - F j| :=
            Finset.sum_congr rfl fun j _ => by rw [← mul_sub, abs_mul]
      _ ≤ ∑ _j : ι, amax * Bmax :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul (ha j) (hEF j) (abs_nonneg _) (le_trans (abs_nonneg _) (ha j))
      _ = (Fintype.card ι : ℝ) * amax * Bmax := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro a C₁ C₂ F₀ B ha h1 h2
    have ha1 : 0 < a - 1 := by linarith
    have hrew : (a * C₁ - C₂) / (a - 1) - F₀ = (a * (C₁ - F₀) - (C₂ - F₀)) / (a - 1) := by
      field_simp [ne_of_gt ha1]; ring
    rw [hrew, abs_div, abs_of_pos ha1, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt ha1)
    have htri : |a * (C₁ - F₀) - (C₂ - F₀)| ≤ |a * (C₁ - F₀)| + |C₂ - F₀| :=
      abs_sub _ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < a)] at htri
    nlinarith
  · intro R₁ R₂ h1 h2
    rw [← hsNormSq_hermitian _ (h1.sub h2)]
    have hexp : (R₁ - R₂) * (R₁ - R₂) = R₁ * R₁ + R₂ * R₂ - R₁ * R₂ - R₂ * R₁ := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [hexp, trace_sub, trace_sub, trace_add, trace_mul_comm R₂ R₁]
    simp only [Complex.add_re, Complex.sub_re]
    ring

/-- Pairwise variance identity: `Var_p[f] = (1/2) ∑_{a, b} p(a) p(b) (f(a) - f(b))^2`. -/
theorem finVar_eq_half_pair_sq {Θ : Type*} [Fintype Θ] (p : FinDist Θ) (f : Θ → ℝ) :
    finVar p f = (1 / 2) * ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (f a - f b) ^ 2 := by
  rw [finVar_eq_expect_sq_sub_sq_expect]
  unfold expect
  have hexp : ∀ a b : Θ, p.prob a * p.prob b * (f a - f b) ^ 2 =
      (p.prob a * f a ^ 2) * p.prob b - 2 * ((p.prob a * f a) * (p.prob b * f b)) +
        p.prob a * (p.prob b * f b ^ 2) := fun a b => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, p.sum_one]
  ring

/-- Lipschitz contraction for variance: if `|h(a) - h(b)| ≤ L |f(a) - f(b)|`,
then `Var_p[h] ≤ L^2 Var_p[f]`. -/
theorem finVar_lipschitz {Θ : Type*} [Fintype Θ] (p : FinDist Θ) (f h : Θ → ℝ)
    {L : ℝ} (hlip : ∀ a b : Θ, |h a - h b| ≤ L * |f a - f b|) :
    finVar p h ≤ L ^ 2 * finVar p f := by
  rw [finVar_eq_half_pair_sq, finVar_eq_half_pair_sq]
  have hterm : ∀ a b : Θ, p.prob a * p.prob b * (h a - h b) ^ 2 ≤
      L ^ 2 * (p.prob a * p.prob b * (f a - f b) ^ 2) := by
    intro a b
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hlip a b) 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    have hp := mul_nonneg (p.nonneg a) (p.nonneg b)
    nlinarith
  have hsum : ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (h a - h b) ^ 2 ≤
      L ^ 2 * ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (f a - f b) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hterm a b
  linarith

/-- **Appendix I Supplemental Lemmas 10, 11, and Exact MVT Improvement over Supplemental Lemma 12**:
1. (Supplemental Lemma 10) `Var_p[∑_{i ∈ s} X_i] ≤ |s| ∑_{i ∈ s} Var_p[X_i]`;
2. (Supplemental Lemma 11-style exact product bound) if `|X(θ)| ≤ C_X` and `|Y(θ)| ≤ C_Y`, then
   `Var_p[X · Y] ≤ 2 C_X^2 Var_p[Y] + 2 C_Y^2 Var_p[X]`;
3. (**Exact non-approximate MVT improvement over Supplemental Lemma 12**): if `m ≤ X(θ)` for all `θ`
   with `m > 0`, then `Var_p[1 / √X] ≤ Var_p[X] / (4 m^3)` (no Taylor truncation or `|X|_max` term!). -/
theorem suppLemmas_10_11_and_exact_inv_sqrt_var {Θ : Type*} [Fintype Θ] (p : FinDist Θ) :
    (∀ {ι : Type*} (s : Finset ι) (X : ι → Θ → ℝ),
      finVar p (fun θ => ∑ i ∈ s, X i θ) ≤ (s.card : ℝ) * ∑ i ∈ s, finVar p (X i)) ∧
    (∀ (X Y : Θ → ℝ) {CX CY : ℝ},
      (∀ θ, |X θ| ≤ CX) → (∀ θ, |Y θ| ≤ CY) →
      finVar p (fun θ => X θ * Y θ) ≤ 2 * CX ^ 2 * finVar p Y + 2 * CY ^ 2 * finVar p X) ∧
    (∀ (X : Θ → ℝ) {m : ℝ}, 0 < m → (∀ θ, m ≤ X θ) →
      finVar p (fun θ => 1 / Real.sqrt (X θ)) ≤ finVar p X / (4 * m ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι s X
    rw [finVar_eq_half_pair_sq]
    simp_rw [finVar_eq_half_pair_sq]
    have hcs : ∀ a b : Θ,
        ((∑ i ∈ s, X i a) - (∑ i ∈ s, X i b)) ^ 2 ≤
          (s.card : ℝ) * ∑ i ∈ s, (X i a - X i b) ^ 2 := by
      intro a b
      rw [← Finset.sum_sub_distrib]
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => X i a - X i b)
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hsum : ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * ((∑ i ∈ s, X i a) - (∑ i ∈ s, X i b)) ^ 2 ≤
        (s.card : ℝ) * ∑ i ∈ s, ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (X i a - X i b) ^ 2 := by
      calc ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * ((∑ i ∈ s, X i a) - (∑ i ∈ s, X i b)) ^ 2
          ≤ ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * ((s.card : ℝ) * ∑ i ∈ s, (X i a - X i b) ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (hcs a b) (mul_nonneg (p.nonneg a) (p.nonneg b))
        _ = (s.card : ℝ) * ∑ i ∈ s, ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (X i a - X i b) ^ 2 := by
              simp_rw [← mul_assoc, mul_comm (p.prob _ * p.prob _) (s.card : ℝ), mul_assoc,
                ← Finset.mul_sum, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext b
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [← Finset.mul_sum]
    linarith
  · intro X Y CX CY hX hY
    rw [finVar_eq_half_pair_sq, finVar_eq_half_pair_sq, finVar_eq_half_pair_sq]
    have hpt : ∀ a b : Θ, (X a * Y a - X b * Y b) ^ 2 ≤
        2 * CX ^ 2 * (Y a - Y b) ^ 2 + 2 * CY ^ 2 * (X a - X b) ^ 2 := by
      intro a b
      have hid : X a * Y a - X b * Y b = X a * (Y a - Y b) + Y b * (X a - X b) := by ring
      rw [hid]
      have hsq : (X a * (Y a - Y b) + Y b * (X a - X b)) ^ 2 ≤
          2 * (X a * (Y a - Y b)) ^ 2 + 2 * (Y b * (X a - X b)) ^ 2 := by
        nlinarith [sq_nonneg (X a * (Y a - Y b) - Y b * (X a - X b))]
      have hXa : X a ^ 2 ≤ CX ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hX a) 2; rwa [sq_abs] at h
      have hYb : Y b ^ 2 ≤ CY ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hY b) 2; rwa [sq_abs] at h
      nlinarith [sq_nonneg (Y a - Y b), sq_nonneg (X a - X b)]
    have hsum : ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (X a * Y a - X b * Y b) ^ 2 ≤
        2 * CX ^ 2 * (∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (Y a - Y b) ^ 2) +
        2 * CY ^ 2 * (∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (X a - X b) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hp := mul_nonneg (p.nonneg a) (p.nonneg b)
      have h := hpt a b
      nlinarith
    linarith
  · intro X m hm hXm
    -- Exact Lipschitz bound for g(t) = 1 / √t on [m, ∞) via elementary algebra!
    have hlip : ∀ a b : Θ,
        |1 / Real.sqrt (X a) - 1 / Real.sqrt (X b)| ≤ (1 / (2 * m * Real.sqrt m)) * |X a - X b| := by
      intro a b
      have ha : 0 < X a := lt_of_lt_of_le hm (hXm a)
      have hb : 0 < X b := lt_of_lt_of_le hm (hXm b)
      have hsa : 0 < Real.sqrt (X a) := Real.sqrt_pos.mpr ha
      have hsb : 0 < Real.sqrt (X b) := Real.sqrt_pos.mpr hb
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
      have hsma : Real.sqrt m ≤ Real.sqrt (X a) := Real.sqrt_le_sqrt (hXm a)
      have hsmb : Real.sqrt m ≤ Real.sqrt (X b) := Real.sqrt_le_sqrt (hXm b)
      have hid : 1 / Real.sqrt (X a) - 1 / Real.sqrt (X b) =
          (X b - X a) / (Real.sqrt (X a) * Real.sqrt (X b) * (Real.sqrt (X a) + Real.sqrt (X b))) := by
        have hdiff_sq : (Real.sqrt (X b) - Real.sqrt (X a)) * (Real.sqrt (X a) + Real.sqrt (X b)) =
            X b - X a := by
          nlinarith [Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)]
        have hden : Real.sqrt (X a) * Real.sqrt (X b) * (Real.sqrt (X a) + Real.sqrt (X b)) ≠ 0 :=
          ne_of_gt (mul_pos (mul_pos hsa hsb) (add_pos hsa hsb))
        field_simp [ne_of_gt hsa, ne_of_gt hsb, hden]
        linarith
      rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos (mul_pos hsa hsb) (add_pos hsa hsb))]
      have hden_ge : 2 * m * Real.sqrt m ≤
          Real.sqrt (X a) * Real.sqrt (X b) * (Real.sqrt (X a) + Real.sqrt (X b)) := by
        have h1 : m ≤ Real.sqrt (X a) * Real.sqrt (X b) := by
          calc m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (le_of_lt hm)).symm
            _ ≤ Real.sqrt (X a) * Real.sqrt (X b) := mul_le_mul hsma hsmb (le_of_lt hsm) (le_of_lt hsa)
        have h2 : 2 * Real.sqrt m ≤ Real.sqrt (X a) + Real.sqrt (X b) := by linarith
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
    have hvar := finVar_lipschitz p X (fun θ => 1 / Real.sqrt (X θ)) hlip
    have hL2 : (1 / (2 * m * Real.sqrt m)) ^ 2 = 1 / (4 * m ^ 3) := by
      have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (le_of_lt hm)
      rw [div_pow, one_pow, mul_pow, mul_pow, hsm_sq]
      ring
    rw [hL2, one_div_mul_eq_div] at hvar
    exact hvar

/-- Kernel target alignment `TA(θ)` for binary labels `y : Fin Ns → ℝ` (Eq. (36), Eq. (I29)). -/
def kernelTargetAlignment {Ns : ℕ} (y : Fin Ns → ℝ) (K : Fin Ns → Fin Ns → ℝ) : ℝ :=
  (∑ i : Fin Ns, ∑ j : Fin Ns, y i * y j * K i j) /
    Real.sqrt ((∑ i : Fin Ns, ∑ j : Fin Ns, K i j ^ 2) *
      (∑ i : Fin Ns, ∑ j : Fin Ns, (y i * y j) ^ 2))

/-- **Repaired Section II.D Proposition 4 (Eq. (37) / Appendix I Eq. (I28) & Eq. (I42))**:
Under explicit kernel normalization `κ_θ(x_i, x_i) = 1` and boundedness `|κ_θ(x_i, x_j)| ≤ 1`
(which are required by App. I Eqs. (I31)–(I32) but omitted from the printed Proposition 4 statement),
and binary labels `y_i ∈ {-1, 1}` (`Ns ≥ 1`):
1. Exact non-approximate variance bound (using the exact MVT Lemma 12 improvement):
   `Var_θ[TA(θ)] ≤ ((2 + 2 Ns^2) / Ns) ∑_{i, j} Var_θ[κ_θ(x_i, x_j)]`;
2. This strictly implies BOTH the App. I Eq. (I42) coefficient
   `M_I42 = (8 + Ns^2 (9 (Ns - 1)^2 + 16)) / (4 Ns)` AND the printed Eq. (37)/(I28) coefficient
   `M_I28 = (8 + Ns^3 (9 (Ns - 1)^2 + 16)) / (4 Ns)`, together with the Chebyshev tail bound. -/
theorem proposition4_target_alignment_repaired {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {Ns : ℕ} (hNs : 1 ≤ Ns) (p : FinDist Θ)
    (y : Fin Ns → ℝ) (hy : ∀ i, y i ^ 2 = 1)
    (K : Θ → Fin Ns → Fin Ns → ℝ)
    (hdiag : ∀ θ i, K θ i i = 1) (hbdd : ∀ θ i j, |K θ i j| ≤ 1) :
    let S := ∑ i : Fin Ns, ∑ j : Fin Ns, finVar p (fun θ => K θ i j)
    let M_exact : ℝ := (2 + 2 * (Ns : ℝ) ^ 2) / (Ns : ℝ)
    let M_I42 : ℝ := (8 + (Ns : ℝ) ^ 2 * (9 * ((Ns : ℝ) - 1) ^ 2 + 16)) / (4 * (Ns : ℝ))
    let M_I28 : ℝ := (8 + (Ns : ℝ) ^ 3 * (9 * ((Ns : ℝ) - 1) ^ 2 + 16)) / (4 * (Ns : ℝ))
    finVar p (fun θ => kernelTargetAlignment y (K θ)) ≤ M_exact * S ∧
    M_exact ≤ M_I42 ∧ M_I42 ≤ M_I28 ∧
    (∀ {δ : ℝ}, 0 < δ →
      eventProb p (Finset.univ.filter fun θ =>
        δ ≤ |kernelTargetAlignment y (K θ) -
          p.expect (fun θ' => kernelTargetAlignment y (K θ'))|) ≤ M_exact * S / δ ^ 2) := by
  intro S M_exact M_I42 M_I28
  have hNsR : (1 : ℝ) ≤ Ns := Nat.one_le_cast.mpr hNs
  have hNs_pos : (0 : ℝ) < Ns := by linarith
  -- Sum of (y_i y_j)^2 equals Ns^2
  have hy_sum : ∑ i : Fin Ns, ∑ j : Fin Ns, (y i * y j) ^ 2 = (Ns : ℝ) ^ 2 := by
    have hterm : ∀ i j : Fin Ns, (y i * y j) ^ 2 = 1 := fun i j => by
      rw [mul_pow, hy i, hy j, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sq]
  let DA : Θ → ℝ := fun θ => ∑ i : Fin Ns, ∑ j : Fin Ns, K θ i j ^ 2
  have hDA_ge : ∀ θ, (Ns : ℝ) ≤ DA θ := by
    intro θ
    calc (Ns : ℝ) = ∑ i : Fin Ns, (1 : ℝ) := by simp
      _ = ∑ i : Fin Ns, K θ i i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hdiag θ i, one_pow]
      _ ≤ ∑ i : Fin Ns, ∑ j : Fin Ns, K θ i j ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              Finset.single_le_sum (f := fun j => K θ i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  -- Express TA(θ) = (1 / Ns) * ∑_{i,j} y_i y_j * (K θ i j / √DA(θ))
  have hTA_eq : ∀ θ, kernelTargetAlignment y (K θ) =
      (1 / (Ns : ℝ)) * ∑ q : Fin Ns × Fin Ns,
        (y q.1 * y q.2) * (K θ q.1 q.2 * (1 / Real.sqrt (DA θ))) := by
    intro θ
    unfold kernelTargetAlignment
    rw [hy_sum, Real.sqrt_mul (le_trans (le_of_lt hNs_pos) (hDA_ge θ)),
      Real.sqrt_sq (le_of_lt hNs_pos), Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Bound Var[K_{ij}^2] ≤ 4 Var[K_{ij}] (since |K_{ij}| ≤ 1 => |(a^2 - b^2)| ≤ 2 |a - b|)
  have hvar_sq : ∀ i j : Fin Ns, finVar p (fun θ => K θ i j ^ 2) ≤ 4 * finVar p (fun θ => K θ i j) := by
    intro i j
    have hlip : ∀ a b : Θ, |K a i j ^ 2 - K b i j ^ 2| ≤ 2 * |K a i j - K b i j| := by
      intro a b
      rw [show K a i j ^ 2 - K b i j ^ 2 = (K a i j + K b i j) * (K a i j - K b i j) by ring,
        abs_mul]
      have hadd : |K a i j + K b i j| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [hbdd a i j, hbdd b i j])
      exact mul_le_mul_of_nonneg_right hadd (abs_nonneg _)
    have h := finVar_lipschitz p (fun θ => K θ i j) (fun θ => K θ i j ^ 2) hlip
    linarith
  -- Bound Var[DA] ≤ Ns^2 * ∑_{i,j} Var[K_{ij}^2] ≤ 4 Ns^2 S
  have hvar_DA : finVar p DA ≤ 4 * (Ns : ℝ) ^ 2 * S := by
    have hDA_pair : DA = fun θ => ∑ q : Fin Ns × Fin Ns, K θ q.1 q.2 ^ 2 := by
      funext θ; simp [DA, Fintype.sum_prod_type]
    rw [hDA_pair]
    have h1 := (suppLemmas_10_11_and_exact_inv_sqrt_var.{_, 0} p).1
      (Finset.univ : Finset (Fin Ns × Fin Ns)) (fun q θ => K θ q.1 q.2 ^ 2)
    have hcard : ((Finset.univ : Finset (Fin Ns × Fin Ns)).card : ℝ) = (Ns : ℝ) ^ 2 := by
      simp [sq]
    rw [hcard] at h1
    have h2 : ∑ q : Fin Ns × Fin Ns, finVar p (fun θ => K θ q.1 q.2 ^ 2) ≤ 4 * S := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin Ns, ∑ j : Fin Ns, finVar p (fun θ => K θ i j ^ 2)
          ≤ ∑ i : Fin Ns, ∑ j : Fin Ns, 4 * finVar p (fun θ => K θ i j) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hvar_sq i j
        _ = 4 * S := by dsimp only [S]; simp_rw [← Finset.mul_sum]
    nlinarith
  -- Exact MVT bound: Var[1 / √DA] ≤ Var[DA] / (4 Ns^3) ≤ S / Ns
  have hvar_inv : finVar p (fun θ => 1 / Real.sqrt (DA θ)) ≤ S / (Ns : ℝ) := by
    have h1 := (suppLemmas_10_11_and_exact_inv_sqrt_var.{_, 0} p).2.2 DA hNs_pos hDA_ge
    calc finVar p (fun θ => 1 / Real.sqrt (DA θ))
        ≤ finVar p DA / (4 * (Ns : ℝ) ^ 3) := h1
      _ ≤ (4 * (Ns : ℝ) ^ 2 * S) / (4 * (Ns : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hvar_DA (by positivity)
      _ = S / (Ns : ℝ) := by
            field_simp [ne_of_gt hNs_pos]
  -- Bound Var[TA] using Lemma 10 and Lemma 11
  have hvar_TA : finVar p (fun θ => kernelTargetAlignment y (K θ)) ≤ M_exact * S := by
    have hrew : (fun θ => kernelTargetAlignment y (K θ)) =
        fun θ => (1 / (Ns : ℝ)) * ∑ q : Fin Ns × Fin Ns,
          (y q.1 * y q.2) * (K θ q.1 q.2 * (1 / Real.sqrt (DA θ))) := funext hTA_eq
    rw [hrew]
    have hscale : ∀ (c : ℝ) (f : Θ → ℝ), finVar p (fun θ => c * f θ) = c ^ 2 * finVar p f := by
      intro c f
      rw [finVar_eq_half_pair_sq, finVar_eq_half_pair_sq]
      have h : ∀ a b : Θ, p.prob a * p.prob b * (c * f a - c * f b) ^ 2 =
          c ^ 2 * (p.prob a * p.prob b * (f a - f b) ^ 2) := fun a b => by ring
      simp_rw [h, ← Finset.mul_sum]; ring
    rw [hscale]
    have hsum_var := (suppLemmas_10_11_and_exact_inv_sqrt_var.{_, 0} p).1
      (Finset.univ : Finset (Fin Ns × Fin Ns))
      (fun q θ => (y q.1 * y q.2) * (K θ q.1 q.2 * (1 / Real.sqrt (DA θ))))
    have hcard : ((Finset.univ : Finset (Fin Ns × Fin Ns)).card : ℝ) = (Ns : ℝ) ^ 2 := by
      simp [sq]
    rw [hcard] at hsum_var
    have hinv_bdd : ∀ θ, |1 / Real.sqrt (DA θ)| ≤ 1 / Real.sqrt (Ns : ℝ) := by
      intro θ
      have hpos : 0 < Real.sqrt (DA θ) := Real.sqrt_pos.mpr (lt_of_lt_of_le hNs_pos (hDA_ge θ))
      rw [abs_of_pos (one_div_pos.mpr hpos)]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hNs_pos) (Real.sqrt_le_sqrt (hDA_ge θ))
    have hterm_var : ∀ q : Fin Ns × Fin Ns,
        finVar p (fun θ => (y q.1 * y q.2) * (K θ q.1 q.2 * (1 / Real.sqrt (DA θ)))) ≤
          2 * finVar p (fun θ => 1 / Real.sqrt (DA θ)) +
            (2 / (Ns : ℝ)) * finVar p (fun θ => K θ q.1 q.2) := by
      intro q
      rw [hscale, mul_pow, hy q.1, hy q.2, mul_one, one_mul]
      have hp := (suppLemmas_10_11_and_exact_inv_sqrt_var.{_, 0} p).2.1
        (fun θ => K θ q.1 q.2) (fun θ => 1 / Real.sqrt (DA θ))
        (fun θ => hbdd θ q.1 q.2) hinv_bdd
      have hsq_inv : (1 / Real.sqrt (Ns : ℝ)) ^ 2 = 1 / (Ns : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hNs_pos)]
      rw [hsq_inv] at hp
      have h2div : 2 * (1 / (Ns : ℝ)) = 2 / (Ns : ℝ) := by ring
      rw [h2div] at hp
      linarith
    have hsum_le : ∑ q : Fin Ns × Fin Ns,
        finVar p (fun θ => (y q.1 * y q.2) * (K θ q.1 q.2 * (1 / Real.sqrt (DA θ)))) ≤
        2 * (Ns : ℝ) ^ 2 * (S / (Ns : ℝ)) + (2 / (Ns : ℝ)) * S := by
      calc ∑ q : Fin Ns × Fin Ns, _
          ≤ ∑ q : Fin Ns × Fin Ns,
              (2 * finVar p (fun θ => 1 / Real.sqrt (DA θ)) +
                (2 / (Ns : ℝ)) * finVar p (fun θ => K θ q.1 q.2)) :=
              Finset.sum_le_sum fun q _ => hterm_var q
        _ = 2 * (Ns : ℝ) ^ 2 * finVar p (fun θ => 1 / Real.sqrt (DA θ)) + (2 / (Ns : ℝ)) * S := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
              push_cast; ring
        _ ≤ 2 * (Ns : ℝ) ^ 2 * (S / (Ns : ℝ)) + (2 / (Ns : ℝ)) * S := by
              nlinarith [hvar_inv]
    have hcancel : (1 / (Ns : ℝ)) ^ 2 * ((Ns : ℝ) ^ 2 *
        (2 * (Ns : ℝ) ^ 2 * (S / (Ns : ℝ)) + (2 / (Ns : ℝ)) * S)) = M_exact * S := by
      dsimp only [M_exact]
      field_simp [ne_of_gt hNs_pos]
      ring
    have hcomb1 := mul_le_mul_of_nonneg_left hsum_var (sq_nonneg (1 / (Ns : ℝ)))
    have hcomb2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg (Ns : ℝ))) (sq_nonneg (1 / (Ns : ℝ)))
    linarith [hcomb1, hcomb2, hcancel]
  have hM1 : M_exact ≤ M_I42 := by
    dsimp only [M_exact, M_I42]
    have h4 : 0 < 4 * (Ns : ℝ) := by positivity
    rw [div_le_div_iff₀ hNs_pos h4]
    have hdiff : (8 + (Ns : ℝ) ^ 2 * (9 * ((Ns : ℝ) - 1) ^ 2 + 16)) * (Ns : ℝ) -
        (2 + 2 * (Ns : ℝ) ^ 2) * (4 * (Ns : ℝ)) =
        (Ns : ℝ) ^ 3 * (9 * ((Ns : ℝ) - 1) ^ 2 + 8) := by ring
    have hnn : 0 ≤ (Ns : ℝ) ^ 3 * (9 * ((Ns : ℝ) - 1) ^ 2 + 8) := by positivity
    linarith
  have hM2 : M_I42 ≤ M_I28 := by
    dsimp only [M_I42, M_I28]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ 9 * ((Ns : ℝ) - 1) ^ 2 + 16 := by nlinarith [sq_nonneg ((Ns : ℝ) - 1)]
    have hpow : (Ns : ℝ) ^ 2 ≤ (Ns : ℝ) ^ 3 := by nlinarith
    nlinarith
  refine ⟨hvar_TA, hM1, hM2, fun hδ => ?_⟩
  exact (chebyshev_finDist p _ hδ).trans (div_le_div_of_nonneg_right hvar_TA (sq_nonneg _))

/-- **Repaired Appendix J Supplemental Proposition 7 (Eqs. (J7)–(J16))**:
For `U(x, θ) = U_d(x) U_p(θ)` with `U_d†(x) U_d(x') = M_R + i M_I` (Hermitian `M_R, M_I`),
`κ_θ^FQ(x, x') = a_R(θ)^2 + a_I(θ)^2` where `a_R(θ) = Re ⟨ψ_θ | M_R | ψ_θ⟩`,
`a_I(θ) = Re ⟨ψ_θ | M_I | ψ_θ⟩` satisfy `a_R(θ)^2 + a_I(θ)^2 ≤ 1`.
The sharp universal constant is **`8`** (repairing the false printed constant `4` in Eq. (J7) and
tightening Eq. (J16)'s `16`):
`Var_θ[a_R^2 + a_I^2] ≤ 8 * max(Var_θ[a_R], Var_θ[a_I])`. -/
theorem suppProp7_repaired_constant_eight {Θ : Type*} [Fintype Θ] (p : FinDist Θ)
    (aR aI : Θ → ℝ) (hbdd : ∀ θ, aR θ ^ 2 + aI θ ^ 2 ≤ 1) :
    finVar p (fun θ => aR θ ^ 2 + aI θ ^ 2) ≤ 8 * max (finVar p aR) (finVar p aI) := by
  -- Sharp proof via pairwise variance identity + Cauchy–Schwarz:
  -- (aR(a)^2 + aI(a)^2 - aR(b)^2 - aI(b)^2)^2 ≤ 4 (aR(a) - aR(b))^2 + 4 (aI(a) - aI(b))^2?
  -- Check: u·(aR_a - aR_b) + v·(aI_a - aI_b) with u = aR_a + aR_b, v = aI_a + aI_b;
  -- u^2 + v^2 = (aR_a + aR_b)^2 + (aI_a + aI_b)^2 ≤ 2(aR_a^2 + aI_a^2) + 2(aR_b^2 + aI_b^2) ≤ 4!
  -- By 2D Cauchy–Schwarz: (u ΔR + v ΔI)^2 ≤ (u^2 + v^2)(ΔR^2 + ΔI^2) ≤ 4 (ΔR^2 + ΔI^2)!
  -- Summing (1/2) p(a) p(b) gives Var[aR^2 + aI^2] ≤ 4 (Var[aR] + Var[aI]) ≤ 8 max(Var[aR], Var[aI])!
  rw [finVar_eq_half_pair_sq, finVar_eq_half_pair_sq, finVar_eq_half_pair_sq]
  have hpt : ∀ a b : Θ,
      ((aR a ^ 2 + aI a ^ 2) - (aR b ^ 2 + aI b ^ 2)) ^ 2 ≤
        4 * ((aR a - aR b) ^ 2 + (aI a - aI b) ^ 2) := by
    intro a b
    have hid : (aR a ^ 2 + aI a ^ 2) - (aR b ^ 2 + aI b ^ 2) =
        (aR a + aR b) * (aR a - aR b) + (aI a + aI b) * (aI a - aI b) := by ring
    rw [hid]
    have hcs : ((aR a + aR b) * (aR a - aR b) + (aI a + aI b) * (aI a - aI b)) ^ 2 ≤
        ((aR a + aR b) ^ 2 + (aI a + aI b) ^ 2) * ((aR a - aR b) ^ 2 + (aI a - aI b) ^ 2) := by
      nlinarith [sq_nonneg ((aR a + aR b) * (aI a - aI b) - (aI a + aI b) * (aR a - aR b))]
    have hnorm : (aR a + aR b) ^ 2 + (aI a + aI b) ^ 2 ≤ 4 := by
      have ha := hbdd a
      have hb := hbdd b
      nlinarith [sq_nonneg (aR a - aR b), sq_nonneg (aI a - aI b)]
    nlinarith [sq_nonneg (aR a - aR b), sq_nonneg (aI a - aI b)]
  have hsum : ∑ a : Θ, ∑ b : Θ,
      p.prob a * p.prob b * ((aR a ^ 2 + aI a ^ 2) - (aR b ^ 2 + aI b ^ 2)) ^ 2 ≤
      4 * ((∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (aR a - aR b) ^ 2) +
           (∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (aI a - aI b) ^ 2)) := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hp := mul_nonneg (p.nonneg a) (p.nonneg b)
    have h := hpt a b
    nlinarith
  have hmax1 := le_max_left
    ((1 / 2) * ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (aR a - aR b) ^ 2)
    ((1 / 2) * ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (aI a - aI b) ^ 2)
  have hmax2 := le_max_right
    ((1 / 2) * ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (aR a - aR b) ^ 2)
    ((1 / 2) * ∑ a : Θ, ∑ b : Θ, p.prob a * p.prob b * (aI a - aI b) ^ 2)
  linarith

/-! ### Part 6: Formal Counterexamples to Confirmed Source Errata (`e002`, `e003`, `e004`) -/

/-- **Confirmed Source Erratum `e002` (Section II.D Proposition 4 Eq. (37) & Appendix I Eq. (I28) vs.
Eq. (I42))**:
Proposition 4 states its concentration bound for an *"arbitrary parameterized kernel `κ_θ`"* with
`M = (8 + N_s^3 (9(N_s - 1)^2 + 16)) / (4 N_s)`:
1. Without normalization (`κ_θ(x_i, x_i) = 1`), rescaling `κ_θ ↦ c · κ_θ` (`c > 0`) leaves
   `TA(θ)` invariant while scaling `∑ Var_θ[κ_θ]` by `c^2`. Taking `N_s = 2`, `y = ![1, 1]`,
   a 2-point uniform distribution `p` with `K(true) = c · [[1, 0], [0, 1]]`,
   `K(false) = c · [[1, 1], [1, 1]]` at `c = 1 / 100` (so `c > 0`, PSD Gram matrices):
   - `TA(true) = 1 / √2`, `TA(false) = 1`, so `Var_θ[TA] = (1 - 1/√2)^2 / 4 > 2 / 100`;
   - Printed Eq. (37)/(I28) RHS at `N_s = 2` is `M_I28 * ∑ Var[K] = (52 / 2) * (2 * c^2 / 4) = 13 / 10000 < 2 / 100 < Var_θ[TA]`,
     and at `δ = (1 - 1/√2)/2 > 0`, `Pr_θ[|TA - E[TA]| ≥ δ] = 1 > M_I28 ∑ Var[K] / δ^2`;
2. Even for normalized kernels at `N_s = 2`, the statement's `M_I28 = 26` disagrees with the
   proof's own Eq. (I42) `M_I42 = 27 / 2` (`N_s^3` vs. `N_s^2`). -/
theorem erratum_e002_prop4_unnormalized_and_M_mismatch :
    let p : FinDist Bool := bernoulliDist (1 / 2) (by norm_num) (by norm_num)
    let y : Fin 2 → ℝ := ![1, 1]
    let c : ℝ := 1 / 100
    let K : Bool → Fin 2 → Fin 2 → ℝ := fun b i j =>
      if b then (if i = j then c else 0) else c
    let M_I28 : ℝ := (8 + (2 : ℝ) ^ 3 * (9 * ((2 : ℝ) - 1) ^ 2 + 16)) / (4 * 2)
    let M_I42 : ℝ := (8 + (2 : ℝ) ^ 2 * (9 * ((2 : ℝ) - 1) ^ 2 + 16)) / (4 * 2)
    let S : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, finVar p (fun b => K b i j)
    let δ : ℝ := (1 - 1 / Real.sqrt 2) / 2
    0 < δ ∧
    M_I42 ≠ M_I28 ∧
    M_I28 * S < finVar p (fun b => kernelTargetAlignment y (K b)) ∧
    M_I28 * S / δ ^ 2 <
      eventProb p (Finset.univ.filter fun b =>
        δ ≤ |kernelTargetAlignment y (K b) -
          p.expect (fun b' => kernelTargetAlignment y (K b'))|) := by
  intro p y c K M_I28 M_I42 S δ
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := by linarith
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hδ_pos : 0 < δ := by
    simp only [δ]
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr hsqrt2_gt
    linarith
  have hM_ne : M_I42 ≠ M_I28 := by simp only [M_I42, M_I28]; norm_num
  have hTA_t : kernelTargetAlignment y (K true) = 1 / Real.sqrt 2 := by
    unfold kernelTargetAlignment
    simp only [Fin.sum_univ_two, y, K, c, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceEq, one_mul, mul_one, one_pow, add_zero, zero_add]
    have hrad : ((1 / 100 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + (1 / 100 : ℝ) ^ 2)) * (1 + 1 + (1 + 1)) =
        (2 / 100 : ℝ) ^ 2 * 2 := by norm_num
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    field_simp [ne_of_gt hsqrt2_pos]
    norm_num
  have hTA_f : kernelTargetAlignment y (K false) = 1 := by
    unfold kernelTargetAlignment
    simp only [Fin.sum_univ_two, y, K, c, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one, one_pow]
    have hrad : ((1 / 100 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2 + ((1 / 100 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2)) *
        (1 + 1 + (1 + 1)) = (4 / 100 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  have hvar_TA : finVar p (fun b => kernelTargetAlignment y (K b)) = δ ^ 2 := by
    unfold finVar expect p bernoulliDist
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, hTA_t, hTA_f, δ]
    ring
  have hS : S = 1 / 20000 := by
    unfold S finVar expect p bernoulliDist
    simp only [Fin.sum_univ_two, Fintype.sum_bool, K, c, ↓reduceIte, Bool.false_eq_true,
      Fin.reduceEq]
    norm_num
  have hM28 : M_I28 = 26 := by simp only [M_I28]; norm_num
  have hδ_ge : 1 / 8 ≤ δ := by
    simp only [δ]
    have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hsqrt2_pos (by norm_num)]; linarith
    linarith
  have hvar_lt : M_I28 * S < finVar p (fun b => kernelTargetAlignment y (K b)) := by
    rw [hM28, hS, hvar_TA]
    nlinarith
  have hprob_one : eventProb p (Finset.univ.filter fun b =>
      δ ≤ |kernelTargetAlignment y (K b) -
        p.expect (fun b' => kernelTargetAlignment y (K b'))|) = 1 := by
    have hmean : p.expect (fun b' => kernelTargetAlignment y (K b')) = (1 / Real.sqrt 2 + 1) / 2 := by
      unfold expect p bernoulliDist
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, hTA_t, hTA_f]
      ring
    have hfilt : (Finset.univ.filter fun b =>
        δ ≤ |kernelTargetAlignment y (K b) -
          p.expect (fun b' => kernelTargetAlignment y (K b'))|) = Finset.univ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hmean]
      cases b
      · rw [hTA_f]
        have heq : 1 - (1 / Real.sqrt 2 + 1) / 2 = δ := by simp only [δ]; ring
        rw [heq, abs_of_pos hδ_pos]
      · rw [hTA_t]
        have heq : 1 / Real.sqrt 2 - (1 / Real.sqrt 2 + 1) / 2 = -δ := by simp only [δ]; ring
        rw [heq, abs_neg, abs_of_pos hδ_pos]
    rw [hfilt]
    exact p.sum_one
  refine ⟨hδ_pos, hM_ne, hvar_lt, ?_⟩
  rw [hprob_one, div_lt_one (pow_pos hδ_pos 2)]
  rwa [hvar_TA] at hvar_lt

/-- **Confirmed Source Erratum `e003` (Appendix J Supplemental Proposition 7 Eq. (J7) vs. Eq. (J16))**:
Equation (J7) claims `Var_θ[κ_θ^FQ(x, x')] ≤ 4 max(Var_θ[a_R], Var_θ[a_I])`, contradicting its own
proof Eq. (J16) (`16 max(Var_θ[a_R], Var_θ[a_I])`). The printed constant `4` is **false** on a
realizable 1-qubit quantum circuit with `U_d†(x) U_d(x') = e^{i π / 4} Z` (`M_R = M_I = Z / √2`)
and 2-point uniform `R_y` rotations yielding `⟨Z⟩ ∈ {1, 9 / 10}`:
- `a_R(θ) = a_I(θ) = ⟨Z⟩ / √2`, satisfying `a_R^2 + a_I^2 = ⟨Z⟩^2 ≤ 1`;
- `Var_θ[a_R] = Var_θ[a_I] = 1 / 800`, so printed Eq. (J7) RHS is `4 * (1 / 800) = 1 / 200 = 200 / 40000`;
- True `Var_θ[κ_θ^FQ] = Var_θ[a_R^2 + a_I^2] = 361 / 40000 > 200 / 40000`. -/
theorem erratum_e003_suppProp7_constant_four_false :
    let p : FinDist Bool := bernoulliDist (1 / 2) (by norm_num) (by norm_num)
    let aR : Bool → ℝ := fun b => (if b then (1 : ℝ) else 9 / 10) / Real.sqrt 2
    let aI : Bool → ℝ := aR
    (∀ b, aR b ^ 2 + aI b ^ 2 ≤ 1) ∧
    finVar p aR = 1 / 800 ∧
    finVar p (fun b => aR b ^ 2 + aI b ^ 2) = 361 / 40000 ∧
    4 * max (finVar p aR) (finVar p aI) < finVar p (fun b => aR b ^ 2 + aI b ^ 2) := by
  intro p aR aI
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbdd : ∀ b : Bool, aR b ^ 2 + aI b ^ 2 ≤ 1 := by
    intro b
    cases b <;> simp only [aR, aI, ↓reduceIte, Bool.false_eq_true, div_pow, hsq2] <;> norm_num
  have hvR : finVar p aR = 1 / 800 := by
    unfold finVar expect p bernoulliDist
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, aR]
    have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h2ne]
    rw [hsq2]; norm_num
  have hvK : finVar p (fun b => aR b ^ 2 + aI b ^ 2) = 361 / 40000 := by
    unfold finVar expect p bernoulliDist
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, aR, aI, div_pow, hsq2]
    norm_num
  refine ⟨hbdd, hvR, hvK, ?_⟩
  have hmax : max (finVar p aR) (finVar p aI) = 1 / 800 := by simp [aI, hvR]
  rw [hmax, hvK]; norm_num

/-! #### Exact 20-State 2-Qubit 5-MUB 2-Design Counterexample to Appendix J Supp. Thm. 2 (`e004`) -/

/-- Exact Gaussian-integer arithmetic (`ℤ × ℤ` representing `re + im * i`) for fast kernel checking
of the 20-state 2-qubit 5-MUB 2-design counterexample (`e004`). -/
def gAdd (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 + v.1, u.2 + v.2)
def gMul (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def gConj (u : ℤ × ℤ) : ℤ × ℤ := (u.1, -u.2)
def gToC (u : ℤ × ℤ) : ℂ := (u.1 : ℂ) + (u.2 : ℂ) * Complex.I

private theorem gToC_add (u v : ℤ × ℤ) : gToC (gAdd u v) = gToC u + gToC v := by
  simp only [gToC, gAdd]; push_cast; ring

private theorem gToC_mul (u v : ℤ × ℤ) : gToC (gMul u v) = gToC u * gToC v := by
  simp only [gToC, gMul]; push_cast
  linear_combination -(u.2 : ℂ) * (v.2 : ℂ) * Complex.I_sq

private theorem gToC_conj (u : ℤ × ℤ) : gToC (gConj u) = star (gToC u) := by
  simp [gToC, gConj]

def gSum {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) : ℤ × ℤ :=
  (∑ i : ι, (f i).1, ∑ i : ι, (f i).2)

private theorem gToC_gSum {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) :
    gToC (gSum f) = ∑ i : ι, gToC (f i) := by
  simp only [gToC, gSum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]

/-- 20 states (5 stabilizer MUBs in `ℂ^4`) scaled by `2` as exact Gaussian integers. -/
def mubVecG (idx : Fin 20) (k : Fin 4) : ℤ × ℤ :=
  match idx.val / 4, idx.val % 4, k.val with
  -- MUB 0: computational basis {ZI, IZ, ZZ}
  | 0, j, r => if j = r then (2, 0) else (0, 0)
  -- MUB 1: H ⊗ H basis {XI, IX, XX}
  | 1, 0, _ => (1, 0)
  | 1, 1, 0 => (1, 0) | 1, 1, 1 => (-1, 0) | 1, 1, 2 => (1, 0) | 1, 1, 3 => (-1, 0)
  | 1, 2, 0 => (1, 0) | 1, 2, 1 => (1, 0) | 1, 2, 2 => (-1, 0) | 1, 2, 3 => (-1, 0)
  | 1, 3, 0 => (1, 0) | 1, 3, 1 => (-1, 0) | 1, 3, 2 => (-1, 0) | 1, 3, 3 => (1, 0)
  -- MUB 2: SH ⊗ SH basis {YI, IY, YY}
  | 2, 0, 0 => (1, 0) | 2, 0, 1 => (0, 1) | 2, 0, 2 => (0, 1) | 2, 0, 3 => (-1, 0)
  | 2, 1, 0 => (1, 0) | 2, 1, 1 => (0, -1) | 2, 1, 2 => (0, 1) | 2, 1, 3 => (1, 0)
  | 2, 2, 0 => (1, 0) | 2, 2, 1 => (0, 1) | 2, 2, 2 => (0, -1) | 2, 2, 3 => (1, 0)
  | 2, 3, 0 => (1, 0) | 2, 3, 1 => (0, -1) | 2, 3, 2 => (0, -1) | 2, 3, 3 => (-1, 0)
  -- MUB 3: {XY, YZ, ZX}
  | 3, 0, 0 => (1, 0) | 3, 0, 1 => (1, 0) | 3, 0, 2 => (0, 1) | 3, 0, 3 => (0, -1)
  | 3, 1, 0 => (1, 0) | 3, 1, 1 => (1, 0) | 3, 1, 2 => (0, -1) | 3, 1, 3 => (0, 1)
  | 3, 2, 0 => (1, 0) | 3, 2, 1 => (-1, 0) | 3, 2, 2 => (0, 1) | 3, 2, 3 => (0, 1)
  | 3, 3, 0 => (1, 0) | 3, 3, 1 => (-1, 0) | 3, 3, 2 => (0, -1) | 3, 3, 3 => (0, -1)
  -- MUB 4: {XZ, YX, ZY}
  | 4, 0, 0 => (1, 0) | 4, 0, 1 => (0, 1) | 4, 0, 2 => (1, 0) | 4, 0, 3 => (0, -1)
  | 4, 1, 0 => (1, 0) | 4, 1, 1 => (0, 1) | 4, 1, 2 => (-1, 0) | 4, 1, 3 => (0, 1)
  | 4, 2, 0 => (1, 0) | 4, 2, 1 => (0, -1) | 4, 2, 2 => (1, 0) | 4, 2, 3 => (0, 1)
  | 4, 3, 0 => (1, 0) | 4, 3, 1 => (0, -1) | 4, 3, 2 => (-1, 0) | 4, 3, 3 => (0, -1)
  | _, _, _ => (0, 0)

/-- Sign of `Z_1 = diag(1, 1, -1, -1)` acting on `k : Fin 4`. -/
def z1SignG (k : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ :=
  if k.val < 2 then u else (-u.1, -u.2)

private theorem mubVecG_norm_four :
    ∀ idx : Fin 20, gSum (fun k : Fin 4 => gMul (gConj (mubVecG idx k)) (mubVecG idx k)) = (4, 0) := by
  decide

private theorem mubVecG_exact_2design :
    ∀ a b c d : Fin 4,
      gSum (fun idx : Fin 20 =>
        gMul (gMul (mubVecG idx a) (gConj (mubVecG idx c)))
             (gMul (mubVecG idx b) (gConj (mubVecG idx d)))) =
      ((if a = c ∧ b = d then 16 else 0) + (if a = d ∧ b = c then 16 else 0), 0) := by
  decide

private theorem mubVecG_z1_exact_2design :
    ∀ a b c d : Fin 4,
      gSum (fun idx : Fin 20 =>
        gMul (gMul (z1SignG a (mubVecG idx a)) (gConj (z1SignG c (mubVecG idx c))))
             (gMul (z1SignG b (mubVecG idx b)) (gConj (z1SignG d (mubVecG idx d))))) =
      ((if a = c ∧ b = d then 16 else 0) + (if a = d ∧ b = c then 16 else 0), 0) := by
  decide

private theorem mubVecG_z1_overlap :
    ∀ idx : Fin 20,
      gSum (fun k : Fin 4 => gMul (gConj (mubVecG idx k)) (z1SignG k (mubVecG idx k))) =
        if idx.val < 4 then (if idx.val < 2 then (4, 0) else (-4, 0)) else (0, 0) := by
  decide

/-- Equivalence between `Reg 2` (`Fin 2 → Bool`) and `Fin 4`. -/
def reg2EquivFin4 : Reg 2 ≃ Fin 4 where
  toFun x := ⟨(if x 0 then 2 else 0) + (if x 1 then 1 else 0), by
    cases x 0 <;> cases x 1 <;> decide⟩
  invFun k i := if i = 0 then decide (2 ≤ k.val) else decide (k.val % 2 = 1)
  left_inv x := by
    funext i
    fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  right_inv k := by
    fin_cases k <;> decide

/-- Pure state density matrix `ρ(x, θ) = |ψ_θ⟩⟨ψ_θ|` on 2 qubits (`Reg 2`) for `θ ∈ Fin 20`. -/
def mubState (idx : Fin 20) : Matrix (Reg 2) (Reg 2) ℂ :=
  fun r s => ((1 / 4 : ℂ)) * (gToC (mubVecG idx (reg2EquivFin4 r)) *
    star (gToC (mubVecG idx (reg2EquivFin4 s))))

/-- Rotated pure state density matrix `ρ(x', θ) = Z_1 |ψ_θ⟩⟨ψ_θ| Z_1` on 2 qubits (`Reg 2`). -/
def mubStateZ1 (idx : Fin 20) : Matrix (Reg 2) (Reg 2) ℂ :=
  fun r s => ((1 / 4 : ℂ)) * (gToC (z1SignG (reg2EquivFin4 r) (mubVecG idx (reg2EquivFin4 r))) *
    star (gToC (z1SignG (reg2EquivFin4 s) (mubVecG idx (reg2EquivFin4 s)))))

/-- **Confirmed Source Erratum `e004` (Appendix J Supplemental Theorem 2 Part 1, Eqs. (J2)–(J3), p. 66)**:
Supplemental Theorem 2 claims that for a parameterized fidelity kernel `κ_θ^FQ(x, x')` sharing the
same variational parameter `θ` in `U(x, θ)` and `U(x', θ)`,
`Pr_θ[|κ_θ^FQ(x, x') - μ| ≥ δ] ≤ G̃_n(ε_{U_θ(x)}, ε_{U_θ(x')}) / δ^2` with
`G̃_n(ε_1, ε_2) = β_Haar + ε_1 ε_2 + √β_Haar (ε_1 + ε_2)` (copying App. D.1's independent-pair
factorization).
On `n = 2` qubits with `U_d(x) = I`, `U_d(x') = Z_1`, and `U_p(θ)` uniformly preparing the 20 pure
states of the 5 stabilizer MUBs in `ℂ^4`:
1. Every state `ρ(x, θ)` and `ρ(x', θ)` is a valid Hermitian trace-1 pure state;
2. Both `U_θ(x)` and `U_θ(x')` are **exact unitary 2-designs**:
   `expressivityOp p ρ = 0` and `expressivityOp p ρ' = 0`, so `ε_{U_θ(x)} = ε_{U_θ(x')} = 0` and
   `G̃_2(0, 0) = β_Haar(2) = 1 / 10`;
3. Yet `κ_θ^FQ(x, x')` equals `1` on 4/20 states and `0` on 16/20 states, giving `μ = 1 / 5`,
   `Var_θ[κ_θ^FQ] = 4 / 25 > 1 / 10 = G̃_2(0, 0)`, and at `δ = 4 / 5 > 0`,
   **`Pr_θ[|κ_θ^FQ(x, x') - μ| ≥ 4 / 5] = 1 / 5 > 5 / 32 = G̃_2(0, 0) / (4 / 5)^2`**,
   directly refuting both the variance bound and the stated tail inequality Eq. (J2). -/
theorem erratum_e004_suppThm2_shared_theta_fidelity_false :
    let p : FinDist (Fin 20) := unifFinDist (Fin 20)
    (∀ idx, (mubState idx).IsHermitian ∧ (mubState idx).trace = 1) ∧
    (∀ idx, (mubStateZ1 idx).IsHermitian ∧ (mubStateZ1 idx).trace = 1) ∧
    expressivityOp p mubState = 0 ∧
    expressivityOp p mubStateZ1 = 0 ∧
    p.expect (fun idx => fidelityKernel (mubState idx) (mubStateZ1 idx)) = 1 / 5 ∧
    finVar p (fun idx => fidelityKernel (mubState idx) (mubStateZ1 idx)) = 4 / 25 ∧
    betaHaar 2 < finVar p (fun idx => fidelityKernel (mubState idx) (mubStateZ1 idx)) ∧
    betaHaar 2 / (4 / 5 : ℝ) ^ 2 <
      eventProb p (Finset.univ.filter fun idx =>
        (4 / 5 : ℝ) ≤ |fidelityKernel (mubState idx) (mubStateZ1 idx) -
          p.expect (fun idx' => fidelityKernel (mubState idx') (mubStateZ1 idx'))|) := by
  intro p
  have h1_ht : ∀ idx : Fin 20, (mubState idx).IsHermitian ∧ (mubState idx).trace = 1 := by
    intro idx
    constructor
    · ext r s
      simp [mubState, Matrix.conjTranspose_apply]
      ring
    · unfold mubState
      simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum]
      rw [Fintype.sum_equiv reg2EquivFin4
        (fun r => gToC (mubVecG idx (reg2EquivFin4 r)) * star (gToC (mubVecG idx (reg2EquivFin4 r))))
        (fun k => gToC (gMul (gConj (mubVecG idx k)) (mubVecG idx k)))
        (fun r => by rw [gToC_mul, gToC_conj]; ring)]
      rw [← gToC_gSum, mubVecG_norm_four idx]
      simp [gToC]
  have h2_ht : ∀ idx : Fin 20, (mubStateZ1 idx).IsHermitian ∧ (mubStateZ1 idx).trace = 1 := by
    intro idx
    constructor
    · ext r s
      simp [mubStateZ1, Matrix.conjTranspose_apply]
      ring
    · unfold mubStateZ1
      simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum]
      have hz1_norm : ∀ k : Fin 4,
          gToC (z1SignG k (mubVecG idx k)) * star (gToC (z1SignG k (mubVecG idx k))) =
          gToC (gMul (gConj (mubVecG idx k)) (mubVecG idx k)) := by
        intro k
        rw [gToC_mul, gToC_conj]
        unfold z1SignG
        split_ifs
        · ring
        · simp [gToC]; ring
      rw [Fintype.sum_equiv reg2EquivFin4
        (fun r => gToC (z1SignG (reg2EquivFin4 r) (mubVecG idx (reg2EquivFin4 r))) *
          star (gToC (z1SignG (reg2EquivFin4 r) (mubVecG idx (reg2EquivFin4 r)))))
        (fun k => gToC (gMul (gConj (mubVecG idx k)) (mubVecG idx k)))
        (fun r => hz1_norm (reg2EquivFin4 r))]
      rw [← gToC_gSum, mubVecG_norm_four idx]
      simp [gToC]
  have hexp1 : expressivityOp p mubState = 0 := by
    unfold expressivityOp haarSecondMoment ensembleSecondMoment p unifFinDist
    rw [sub_eq_zero]
    ext pq rs
    rcases pq with ⟨r1, r2⟩; rcases rs with ⟨s1, s2⟩
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, swapOp, Matrix.sum_apply,
      kron, mubState, smul_eq_mul, Prod.ext_iff, Fintype.card_fin]
    have hcard : (Fintype.card (Reg 2) : ℂ) = 4 := by simp [Reg]
    rw [hcard]
    let a := reg2EquivFin4 r1
    let b := reg2EquivFin4 r2
    let c := reg2EquivFin4 s1
    let d := reg2EquivFin4 s2
    have hsum : (∑ idx : Fin 20, ((1 / (20 : ℝ) : ℝ) : ℂ) *
        ((1 / 4 : ℂ) * (gToC (mubVecG idx a) * star (gToC (mubVecG idx c))) *
         ((1 / 4 : ℂ) * (gToC (mubVecG idx b) * star (gToC (mubVecG idx d)))))) =
        (1 / 320 : ℂ) * gToC (gSum (fun idx : Fin 20 =>
          gMul (gMul (mubVecG idx a) (gConj (mubVecG idx c)))
               (gMul (mubVecG idx b) (gConj (mubVecG idx d))))) := by
      rw [gToC_gSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [gToC_mul, gToC_mul, gToC_mul, gToC_conj, gToC_conj]
      push_cast; ring
    change _ = ∑ idx : Fin 20, ((1 / (20 : ℝ) : ℝ) : ℂ) *
        ((1 / 4 : ℂ) * (gToC (mubVecG idx a) * star (gToC (mubVecG idx c))) *
         ((1 / 4 : ℂ) * (gToC (mubVecG idx b) * star (gToC (mubVecG idx d)))))
    rw [hsum, mubVecG_exact_2design a b c d]
    simp only [gToC, a, b, c, d, reg2EquivFin4.injective.eq_iff, Int.cast_add, Int.cast_zero,
      zero_mul, add_zero]
    split_ifs <;> norm_num
  have hexp2 : expressivityOp p mubStateZ1 = 0 := by
    unfold expressivityOp haarSecondMoment ensembleSecondMoment p unifFinDist
    rw [sub_eq_zero]
    ext pq rs
    rcases pq with ⟨r1, r2⟩; rcases rs with ⟨s1, s2⟩
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, swapOp, Matrix.sum_apply,
      kron, mubStateZ1, smul_eq_mul, Prod.ext_iff, Fintype.card_fin]
    have hcard : (Fintype.card (Reg 2) : ℂ) = 4 := by simp [Reg]
    rw [hcard]
    let a := reg2EquivFin4 r1
    let b := reg2EquivFin4 r2
    let c := reg2EquivFin4 s1
    let d := reg2EquivFin4 s2
    have hsum : (∑ idx : Fin 20, ((1 / (20 : ℝ) : ℝ) : ℂ) *
        ((1 / 4 : ℂ) * (gToC (z1SignG a (mubVecG idx a)) * star (gToC (z1SignG c (mubVecG idx c)))) *
         ((1 / 4 : ℂ) * (gToC (z1SignG b (mubVecG idx b)) * star (gToC (z1SignG d (mubVecG idx d))))))) =
        (1 / 320 : ℂ) * gToC (gSum (fun idx : Fin 20 =>
          gMul (gMul (z1SignG a (mubVecG idx a)) (gConj (z1SignG c (mubVecG idx c))))
               (gMul (z1SignG b (mubVecG idx b)) (gConj (z1SignG d (mubVecG idx d)))))) := by
      rw [gToC_gSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [gToC_mul, gToC_mul, gToC_mul, gToC_conj, gToC_conj]
      push_cast; ring
    change _ = ∑ idx : Fin 20, ((1 / (20 : ℝ) : ℝ) : ℂ) *
        ((1 / 4 : ℂ) * (gToC (z1SignG a (mubVecG idx a)) * star (gToC (z1SignG c (mubVecG idx c)))) *
         ((1 / 4 : ℂ) * (gToC (z1SignG b (mubVecG idx b)) * star (gToC (z1SignG d (mubVecG idx d))))))
    rw [hsum, mubVecG_z1_exact_2design a b c d]
    simp only [gToC, a, b, c, d, reg2EquivFin4.injective.eq_iff, Int.cast_add, Int.cast_zero,
      zero_mul, add_zero]
    split_ifs <;> norm_num
  have hker : ∀ idx : Fin 20,
      fidelityKernel (mubState idx) (mubStateZ1 idx) = if idx.val < 4 then 1 else 0 := by
    intro idx
    unfold fidelityKernel
    have htr : trace (mubState idx * mubStateZ1 idx) =
        (1 / 16 : ℂ) * (gToC (gSum (fun k : Fin 4 => gMul (gConj (mubVecG idx k)) (z1SignG k (mubVecG idx k)))) *
          star (gToC (gSum (fun k : Fin 4 => gMul (gConj (mubVecG idx k)) (z1SignG k (mubVecG idx k)))))) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mubState, mubStateZ1]
      rw [gToC_gSum, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Fintype.sum_equiv reg2EquivFin4
        (fun r => ∑ s : Reg 2, _)
        (fun k => ∑ l : Fin 4, (1 / 16 : ℂ) *
          (gToC (gMul (gConj (mubVecG idx l)) (z1SignG l (mubVecG idx l))) *
            star (gToC (gMul (gConj (mubVecG idx k)) (z1SignG k (mubVecG idx k))))))
        (fun r => by
          rw [Fintype.sum_equiv reg2EquivFin4]
          intro s
          rw [gToC_mul, gToC_mul, gToC_conj, gToC_conj]
          simp only [star_mul', star_star]
          ring)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    rw [htr, mubVecG_z1_overlap idx]
    split_ifs <;> simp [gToC] <;> norm_num
  have hmean : p.expect (fun idx => fidelityKernel (mubState idx) (mubStateZ1 idx)) = 1 / 5 := by
    unfold expect p unifFinDist
    simp_rw [hker]
    have hcard4 : (Finset.univ.filter fun idx : Fin 20 => idx.val < 4).card = 4 := by decide
    simp only [Fintype.card_fin, ← Finset.mul_sum, Finset.sum_boole, hcard4]
    norm_num
  have hvar : finVar p (fun idx => fidelityKernel (mubState idx) (mubStateZ1 idx)) = 4 / 25 := by
    rw [finVar_eq_expect_sq_sub_sq_expect, hmean]
    unfold expect p unifFinDist
    have hsq : ∀ idx : Fin 20, fidelityKernel (mubState idx) (mubStateZ1 idx) ^ 2 =
        if idx.val < 4 then 1 else 0 := by
      intro idx; rw [hker idx]; split_ifs <;> norm_num
    simp_rw [hsq]
    have hcard4 : (Finset.univ.filter fun idx : Fin 20 => idx.val < 4).card = 4 := by decide
    simp only [Fintype.card_fin, ← Finset.mul_sum, Finset.sum_boole, hcard4]
    norm_num
  have hprob : eventProb p (Finset.univ.filter fun idx =>
      (4 / 5 : ℝ) ≤ |fidelityKernel (mubState idx) (mubStateZ1 idx) -
        p.expect (fun idx' => fidelityKernel (mubState idx') (mubStateZ1 idx'))|) = 1 / 5 := by
    rw [hmean]
    have hfilt : (Finset.univ.filter fun idx : Fin 20 =>
        (4 / 5 : ℝ) ≤ |fidelityKernel (mubState idx) (mubStateZ1 idx) - 1 / 5|) =
        Finset.univ.filter fun idx : Fin 20 => idx.val < 4 := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hker idx]
      by_cases h : idx.val < 4
      · simp [h]; norm_num
      · simp [h]; norm_num
    rw [hfilt]
    unfold eventProb p unifFinDist
    have hcard4 : (Finset.univ.filter fun idx : Fin 20 => idx.val < 4).card = 4 := by decide
    simp only [Finset.sum_const, hcard4, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hbeta : betaHaar 2 = 1 / 10 := by unfold betaHaar; norm_num
  refine ⟨h1_ht, h2_ht, hexp1, hexp2, hmean, hvar, ?_, ?_⟩
  · rw [hbeta, hvar]; norm_num
  · rw [hbeta, hprob]; norm_num

end
end
end QatlibQuantumMachineLearning.Papers.ExpConcQKern22
