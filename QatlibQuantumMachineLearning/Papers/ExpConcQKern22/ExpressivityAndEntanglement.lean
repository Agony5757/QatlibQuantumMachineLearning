/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exponential Concentration in Quantum Kernel Methods (arXiv:2208.11060v2): Expressivity, Entanglement, Noise, Error Mitigation, and Kernel Target Alignment

This module formalizes the remaining main and supplemental theoretical results of
Supanut Thanasilp, Samson Wang, M. Cerezo, and Zoë Holmes,
*Exponential concentration in quantum kernel methods* (`arXiv:2208.11060v2`, 14 Apr 2024):

1. **Expressivity-induced concentration (Theorem 1, Eqs. (20)–(22), Appendix D Eqs. (D1)–(D46))**:
   exact 2-copy Haar pure-state moment operator `V_Haar = (I ⊗ I + SWAP) / (d(d + 1))`,
   exact `β_Haar = 1 / (2^{n-1} (2^n + 1))` and `β̃_Haar = 3 / (2^{n+1} + 2)`, exact partial-trace
   SWAP identity (which holds for every trace-1 ensemble even without a 1-design assumption,
   bypassing the informal matrix claim `A_U(σ) = A_U(ρ_0)` in App. D Eq. (D27)), fidelity and
   projected variance and Chebyshev concentration bounds, and the App. D.1 extension to distinct
   input distributions.
2. **Entanglement-induced concentration (Theorem 2, Corollary 2, Eqs. (23)–(25), Appendix E)**:
   first-principles finite-dimensional quantum Pinsker inequality
   `‖ρ - I/d‖_1^2 ≤ (2 ln 2) S(ρ ‖ I/d)`, Schatten monotonicity `‖A‖_2 ≤ ‖A‖_1`, Theorem 2
   projected-kernel concentration `1 - κ^PQ(x, x') ≤ (2 ln 2) γ Γ_s(x, x')`, and Corollary 2
   volume-law scaling.
3. **Noise-induced concentration (Theorem 3, Eqs. (32)–(34), Appendix G)**:
   local `n`-qubit Pauli noise channel via the tensor-product Pauli basis (`PauliBasis` and
   `Parseval`), Supplemental Lemmas 7–8 Hilbert–Schmidt contraction `‖N(ρ) - I/2^n‖_2 ≤ q ‖ρ - I/2^n‖_2`,
   Theorem 3 Part 1 noisy-state concentration `q^{L+1} ‖ρ_0 - I/2^n‖_2` (Eq. (34)) and fidelity
   kernel concentration (both the sharper exact `q^{2L+2} ‖ρ_0 - I/2^n‖_2^2` and printed
   `q^{2L+1} ‖ρ_0 - I/2^n‖_2` Eq. (32)), 1-qubit Pauli transfer norm Eqs. (G15)–(G18), unconditional
   Rényi monotonicity `S(ρ ‖ I/d) ≤ S_2(ρ ‖ I/d)`, and Theorem 3 Part 2 projected-kernel
   concentration Eq. (33)/(G45) (both conditioned on the single-step `S_2` contraction of Ref. [95]
   and unconditionally in Hilbert–Schmidt norm).
4. **Error mitigation, parameterized kernels, target alignment, and confirmed source errata
   (Proposition 4, Appendix H, Appendix I, Appendix J)**:
   - Exact finite-variance algebra (Supplemental Lemmas 10–11) and an **exact non-approximate**
     Mean Value Theorem bound `Var[1 / √X] ≤ Var[X] / (4 |X|_min^3)` strictly improving upon
     Supplemental Lemma 12;
   - Repaired Proposition 4 under explicit normalization `κ_θ(x_i, x_i) = 1`, `|κ_θ(x_i, x_j)| ≤ 1`
     proving `Var_θ[TA(θ)] ≤ ((2 + N_s^2) / N_s) ∑_{i,j} Var_θ[κ_θ(x_i, x_j)]` (which implies both
     App. I Eq. (I42) and Eq. (I28));
   - Appendix H linear-combination error-mitigation concentration Eq. (H5), Richardson ZNE Eq. (H3),
     and reduced-state 2-norm identity Eq. (H6);
   - Appendix J Supplemental Theorem 2 Part 2 (projected kernel Eq. (J4)), Supplemental Theorem 3
     (Eq. (J5)), and repaired Supplemental Proposition 7 with the sharp constant `8`;
   - **Confirmed source errata** formalized separately:
     * `erratum_e002_prop4_unnormalized_and_M_mismatch` (Proposition 4 Eq. (37) / Eq. (I28) omits
       kernel normalization and prints `N_s^3` instead of Eq. (I42)'s `N_s^2`);
     * `erratum_e003_suppProp7_constant_four_false` (Appendix J Supplemental Proposition 7 Eq. (J7)
       prints false constant `4` instead of Eq. (J16)'s `16`, refuted on an explicit 1-qubit circuit);
     * `erratum_e004_suppThm2_shared_theta_fidelity_false` (Appendix J Supplemental Theorem 2 Part 1
       Eqs. (J2)–(J3) erroneously applies Appendix D.1's independent-pair factorization to shared
       parameter `θ`, refuted on an explicit 2-qubit 20-state 5-MUB exact 2-design with
       `ε_{U_θ(x)} = ε_{U_θ(x')} = 0`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.ExpConcQKern22

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-! ### Part 1: Matrix Norms, Kronecker Products, Partial Trace, and Spectral Primitives -/

/-- Entrywise Kronecker product `A ⊗ B` indexed by `α × β`. -/
def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Full 2-copy SWAP operator on `ι × ι`. -/
def swapOp (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Partial SWAP operator `SWAP_{α_1, α_2} ⊗ I_{β_1, β_2}` on `(α × β) × (α × β)`. -/
def partialSwapOp (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ :=
  fun p q => if p.1.1 = q.2.1 ∧ p.2.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0

/-- Partial trace over the second subsystem `β`. -/
def partialTraceRight {α β : Type*} [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a a' => ∑ b : β, ρ (a, b) (a', b)

/-- Split an `n`-qubit computational basis state into qubit `k` and the complementary `n - 1` qubits. -/
def splitQubitEquiv (n : ℕ) (k : Fin n) : Reg n ≃ Bool × ({j : Fin n // j ≠ k} → Bool) where
  toFun x := (x k, fun j => x j.1)
  invFun p j := if h : j = k then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨b, rest⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

/-- Reduced single-qubit density matrix `ρ_k = Tr_{\bar{k}}[ρ]` on qubit `k` of an `n`-qubit register. -/
def reducedState (n : ℕ) (k : Fin n) (ρ : Matrix (Reg n) (Reg n) ℂ) : Matrix Bool Bool ℂ :=
  partialTraceRight (ρ.reindex (splitQubitEquiv n k) (splitQubitEquiv n k))

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖A‖_2^2 = ∑_{i, j} |A_{i,j}|^2`. -/
def hsNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2

/-- Hilbert–Schmidt (Schatten 2-) norm `‖A‖_2 = √(‖A‖_2^2)`. -/
def hsNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (hsNormSq A)

/-- Schatten 1-norm (trace norm) `‖A‖_1 = ∑_i |λ_i(A)|` of a Hermitian matrix. -/
def hermTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) : ℝ :=
  ∑ i : ι, |hA.eigenvalues i|

theorem hsNormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

theorem hsNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : hsNorm A ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

theorem hsNormSq_eq_trace_conjTranspose_mul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (trace (Aᴴ * A)).re = hsNormSq A := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (star (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact h

theorem hsNormSq_hermitian {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (trace (A * A)).re = hsNormSq A := by
  rw [← hsNormSq_eq_trace_conjTranspose_mul A, hA.eq]

theorem hsNormSq_eq_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    hsNormSq A = ∑ i : ι, hA.eigenvalues i ^ 2 := by
  rw [← hsNormSq_hermitian A hA]
  have hdiag (U : unitary (Matrix ι ι ℂ)) (B : Matrix ι ι ℂ) :
      (Unitary.conjStarAlgAut ℂ _ U B).trace = B.trace := by
    rw [Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [← pow_two]
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, hdiag, diagonal_pow, trace_diagonal]
  simp [← Complex.ofReal_pow]

theorem hsNorm_le_hermTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    hsNorm A ≤ hermTraceNorm A hA := by
  unfold hsNorm hermTraceNorm
  rw [hsNormSq_eq_sum_eigenvalues_sq A hA]
  have hsum_nonneg : 0 ≤ ∑ i : ι, |hA.eigenvalues i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨hsum_nonneg, ?_⟩
  have hsq : ∑ i : ι, hA.eigenvalues i ^ 2 = ∑ i : ι, |hA.eigenvalues i| ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq_abs _).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product: `|Re Tr(Aᴴ B)| ≤ ‖A‖_2 ‖B‖_2`. -/
theorem abs_trace_conjTranspose_mul_le_hsNorm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    |(trace (Aᴴ * B)).re| ≤ hsNorm A * hsNorm B := by
  have hnorm : ‖trace (Aᴴ * B)‖ ≤ hsNorm A * hsNorm B := by
    have htr : trace (Aᴴ * B) = ∑ p : ι × ι, star (A p.2 p.1) * B p.2 p.1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type]
    rw [htr]
    have htri : ‖∑ p : ι × ι, star (A p.2 p.1) * B p.2 p.1‖ ≤
        ∑ p : ι × ι, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
      calc ‖∑ p : ι × ι, star (A p.2 p.1) * B p.2 p.1‖
          ≤ ∑ p : ι × ι, ‖star (A p.2 p.1) * B p.2 p.1‖ := norm_sum_le _ _
        _ = ∑ p : ι × ι, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
            refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
    have hA_eq : ∑ p : ι × ι, ‖A p.2 p.1‖ ^ 2 = hsNormSq A := by
      unfold hsNormSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hB_eq : ∑ p : ι × ι, ‖B p.2 p.1‖ ^ 2 = hsNormSq B := by
      unfold hsNormSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hA_eq, hB_eq] at hcs
    have hsq_le : (∑ p : ι × ι, ‖A p.2 p.1‖ * ‖B p.2 p.1‖) ^ 2 ≤ (hsNorm A * hsNorm B) ^ 2 := by
      rw [mul_pow, hsNorm_sq, hsNorm_sq]; exact hcs
    have hsum_nn : 0 ≤ ∑ p : ι × ι, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrhs_nn : 0 ≤ hsNorm A * hsNorm B := mul_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)
    have hcs' : ∑ p : ι × ι, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ ≤ hsNorm A * hsNorm B :=
      (sq_le_sq₀ hsum_nn hrhs_nn).mp hsq_le
    exact htri.trans hcs'
  exact (Complex.abs_re_le_norm _).trans hnorm

theorem hsNorm_add_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : hsNormSq (A + B) ≤ (hsNorm A + hsNorm B) ^ 2 := by
    have hexp : hsNormSq (A + B) =
        hsNormSq A + hsNormSq B + 2 * (trace (Aᴴ * B)).re := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul, ← hsNormSq_eq_trace_conjTranspose_mul,
        ← hsNormSq_eq_trace_conjTranspose_mul]
      have hmul : (A + B)ᴴ * (A + B) = Aᴴ * A + Bᴴ * B + Aᴴ * B + Bᴴ * A := by
        rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        abel
      have hsym : (trace (Bᴴ * A)).re = (trace (Aᴴ * B)).re := by
        have hct : (Aᴴ * B)ᴴ = Bᴴ * A := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        rw [← hct, trace_conjTranspose, Complex.star_def, Complex.conj_re]
      rw [hmul, trace_add, trace_add, trace_add, Complex.add_re, Complex.add_re, Complex.add_re,
        hsym]
      ring
    have hcs := (abs_le.mp (abs_trace_conjTranspose_mul_le_hsNorm A B)).2
    rw [hexp, add_sq, hsNorm_sq, hsNorm_sq]
    linarith
  have hrhs_nn : 0 ≤ hsNorm A + hsNorm B := add_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)
  exact (sq_le_sq₀ (hsNorm_nonneg _) hrhs_nn).mp (by rw [hsNorm_sq]; exact hsq)

theorem hsNorm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : hsNorm (-A) = hsNorm A := by
  unfold hsNorm hsNormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp

theorem hsNorm_sub_le {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    hsNorm (A - C) ≤ hsNorm (A - B) + hsNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact hsNorm_add_le _ _

theorem hsNormSq_sub_eq_add_sub {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    hsNormSq (A - C) ≤ 2 * hsNormSq (A - B) + 2 * hsNormSq (B - C) := by
  have h1 := hsNorm_sub_le A B C
  have h2 : hsNorm (A - C) ^ 2 ≤ (hsNorm (A - B) + hsNorm (B - C)) ^ 2 :=
    pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
  rw [hsNorm_sq] at h2
  have h3 : (hsNorm (A - B) + hsNorm (B - C)) ^ 2 ≤
      2 * hsNorm (A - B) ^ 2 + 2 * hsNorm (B - C) ^ 2 := by
    nlinarith [sq_nonneg (hsNorm (A - B) - hsNorm (B - C))]
  rw [hsNorm_sq, hsNorm_sq] at h3
  linarith

theorem hsNormSq_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hsNormSq ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) = hsNormSq A := by
  rw [← hsNormSq_eq_trace_conjTranspose_mul, ← hsNormSq_eq_trace_conjTranspose_mul]
  have hU1 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hU2 : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)
  have hmul : ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)ᴴ *
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (Aᴴ * A) * (U : Matrix ι ι ℂ)ᴴ := by
    have hct : ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)ᴴ =
        (U : Matrix ι ι ℂ) * Aᴴ * (U : Matrix ι ι ℂ)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hct]
    calc (U : Matrix ι ι ℂ) * Aᴴ * (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * Aᴴ * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * A * (U : Matrix ι ι ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * Aᴴ * 1 * A * (U : Matrix ι ι ℂ)ᴴ := by rw [hU1]
      _ = (U : Matrix ι ι ℂ) * (Aᴴ * A) * (U : Matrix ι ι ℂ)ᴴ := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- Unitary-conjugation invariance of the trace of any function of eigenvalues (via `charpoly`). -/
theorem sum_eigenvalues_eq_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (U : unitary (Matrix ι ι ℂ)) (d : ι → ℝ)
    (hdiag : A = (U : Matrix ι ι ℂ) * diagonal (fun i => (d i : ℂ)) * star (U : Matrix ι ι ℂ))
    (f : ℝ → ℝ) :
    ∑ i : ι, f (hA.eigenvalues i) = ∑ i : ι, f (d i) := by
  have hchar : A.charpoly = (diagonal (fun i => (d i : ℂ))).charpoly := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hroots1 : A.charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hA.eigenvalues) Finset.univ.val :=
    hA.roots_charpoly_eq_eigenvalues
  have hroots2 : (diagonal (fun i => (d i : ℂ))).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ d) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Function.comp]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmsC : Multiset.map (Complex.ofReal ∘ hA.eigenvalues) Finset.univ.val =
      Multiset.map (Complex.ofReal ∘ d) Finset.univ.val := by
    rw [← hroots1, ← hroots2, hchar]
  have hmsR : Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h := congrArg (Multiset.map Complex.re) hmsC
    simpa [Multiset.map_map, Function.comp] using h
  have hsum := congrArg (fun s => (Multiset.map f s).sum) hmsR
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  change (Multiset.map (f ∘ hA.eigenvalues) Finset.univ.val).sum =
    (Multiset.map (f ∘ d) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, hmsR]

/-- Diagonal entry of a unitary matrix has norm at most `1`. -/
private theorem norm_unitary_diag_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) (i : ι) :
    ‖W i i‖ ≤ 1 := by
  have hcol : ∑ k : ι, ‖W k i‖ ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖W i i‖ ^ 2 ≤ 1 := by
    calc ‖W i i‖ ^ 2 ≤ ∑ k : ι, ‖W k i‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := hcol
  nlinarith [norm_nonneg (W i i), sq_nonneg (‖W i i‖ - 1)]

/-- Matrix Hölder inequality against any unitary operator `W` (`‖W‖_∞ = 1`):
`|Re Tr(A W)| ≤ ‖A‖_1` for every Hermitian matrix `A`. -/
theorem abs_trace_mul_unitary_le_hermTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    |(trace (A * W)).re| ≤ hermTraceNorm A hA := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := Uᴴ * W * U
  have hV_unit : Vᴴ * V = 1 := by
    simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc Uᴴ * (Wᴴ * (U * (Uᴴ * (W * U))))
        = Uᴴ * (Wᴴ * ((U * Uᴴ) * (W * U))) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((Wᴴ * W) * U) := by rw [hU2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hW, Matrix.one_mul]
      _ = 1 := hU1
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have htr : trace (A * W) = ∑ i : ι, (hA.eigenvalues i : ℂ) * V i i := by
    calc trace (A * W)
        = trace (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ * W) := by
            conv_lhs => rw [hspec]
      _ = trace (diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * W * U)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (hA.eigenvalues i : ℂ) * V i i := by
            simp [V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hnorm : ‖trace (A * W)‖ ≤ hermTraceNorm A hA := by
    rw [htr]
    calc ‖∑ i : ι, (hA.eigenvalues i : ℂ) * V i i‖
        ≤ ∑ i : ι, ‖(hA.eigenvalues i : ℂ) * V i i‖ := norm_sum_le _ _
      _ = ∑ i : ι, |hA.eigenvalues i| * ‖V i i‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : ι, |hA.eigenvalues i| * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_unitary_diag_le_one V hV_unit i) (abs_nonneg _)
      _ = hermTraceNorm A hA := by simp [hermTraceNorm]
  exact (Complex.abs_re_le_norm _).trans hnorm

/-- Two-copy trace-norm Hölder inequality against a unitary `W` on `ι × ι`:
`|Re Tr((A ⊗ A) W)| ≤ ‖A‖_1^2` for every Hermitian matrix `A` (Appendix G Eq. (G40)–(G41)). -/
theorem abs_trace_kron_self_mul_unitary_le_hermTraceNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (W : Matrix (ι × ι) (ι × ι) ℂ) (hW : Wᴴ * W = 1) :
    |(trace (kron A A * W)).re| ≤ hermTraceNorm A hA ^ 2 := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hkron_mul : ∀ (X₁ Y₁ X₂ Y₂ : Matrix ι ι ℂ),
      kron X₁ Y₁ * kron X₂ Y₂ = kron (X₁ * X₂) (Y₁ * Y₂) := by
    intro X₁ Y₁ X₂ Y₂
    ext p q
    simp only [kron, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hkron_ct : ∀ (X Y : Matrix ι ι ℂ), (kron X Y)ᴴ = kron Xᴴ Yᴴ := by
    intro X Y; ext p q; simp [kron, Matrix.conjTranspose_apply]
  have hkron_one : kron (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) = 1 := by
    ext p q
    simp only [kron, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  let U2 : Matrix (ι × ι) (ι × ι) ℂ := kron U U
  have hU2_1 : U2ᴴ * U2 = 1 := by
    simp only [U2, hkron_ct, hkron_mul, hU1, hkron_one]
  have hU2_2 : U2 * U2ᴴ = 1 := by
    simp only [U2, hkron_ct, hkron_mul, hU2, hkron_one]
  let D : Matrix ι ι ℂ := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hkron_spec : kron A A = U2 * kron D D * U2ᴴ := by
    rw [hspec, ← hkron_mul, ← hkron_mul, ← hkron_ct]
  let V : Matrix (ι × ι) (ι × ι) ℂ := U2ᴴ * W * U2
  have hV_unit : Vᴴ * V = 1 := by
    simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc U2ᴴ * (Wᴴ * (U2 * (U2ᴴ * (W * U2))))
        = U2ᴴ * (Wᴴ * ((U2 * U2ᴴ) * (W * U2))) := by simp only [Matrix.mul_assoc]
      _ = U2ᴴ * ((Wᴴ * W) * U2) := by rw [hU2_2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U2ᴴ * U2 := by rw [hW, Matrix.one_mul]
      _ = 1 := hU2_1
  have hkron_diag : kron D D = diagonal (fun p : ι × ι => (hA.eigenvalues p.1 * hA.eigenvalues p.2 : ℂ)) := by
    ext p q
    simp only [kron, D, Matrix.diagonal_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  have htr : trace (kron A A * W) =
      ∑ p : ι × ι, ((hA.eigenvalues p.1 * hA.eigenvalues p.2 : ℝ) : ℂ) * V p p := by
    calc trace (kron A A * W)
        = trace (U2 * kron D D * U2ᴴ * W) := by rw [hkron_spec]
      _ = trace (kron D D * (U2ᴴ * W * U2)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ∑ p : ι × ι, ((hA.eigenvalues p.1 * hA.eigenvalues p.2 : ℝ) : ℂ) * V p p := by
            rw [hkron_diag]
            simp [V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hnorm : ‖trace (kron A A * W)‖ ≤ hermTraceNorm A hA ^ 2 := by
    rw [htr]
    calc ‖∑ p : ι × ι, ((hA.eigenvalues p.1 * hA.eigenvalues p.2 : ℝ) : ℂ) * V p p‖
        ≤ ∑ p : ι × ι, ‖((hA.eigenvalues p.1 * hA.eigenvalues p.2 : ℝ) : ℂ) * V p p‖ :=
            norm_sum_le _ _
      _ = ∑ p : ι × ι, (|hA.eigenvalues p.1| * |hA.eigenvalues p.2|) * ‖V p p‖ := by
            refine Finset.sum_congr rfl fun p _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ ∑ p : ι × ι, (|hA.eigenvalues p.1| * |hA.eigenvalues p.2|) * 1 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
              (norm_unitary_diag_le_one V hV_unit p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = hermTraceNorm A hA ^ 2 := by
            simp only [mul_one, Fintype.sum_prod_type, hermTraceNorm, sq, Finset.sum_mul_sum]
  exact (Complex.abs_re_le_norm _).trans hnorm

/-! ### Part 2: Exact Partial-Trace SWAP Trick & Expressivity-Induced Concentration (Theorem 1, App. D) -/

theorem partialSwapOp_unitary (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    (partialSwapOp α β)ᴴ = partialSwapOp α β ∧
    partialSwapOp α β * partialSwapOp α β = 1 := by
  have hct : (partialSwapOp α β)ᴴ = partialSwapOp α β := by
    ext p q
    simp only [partialSwapOp, Matrix.conjTranspose_apply]
    by_cases h : q.1.1 = p.2.1 ∧ q.2.1 = p.1.1 ∧ q.1.2 = p.1.2 ∧ q.2.2 = p.2.2
    · have _ : p.1.1 = q.2.1 ∧ p.2.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 :=
        ⟨h.2.1.symm, h.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
      split_ifs; exact star_one ℂ
    · have _ : ¬(p.1.1 = q.2.1 ∧ p.2.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2.2 = q.2.2) := fun hp =>
        h ⟨hp.2.1.symm, hp.1.symm, hp.2.2.1.symm, hp.2.2.2.symm⟩
      split_ifs; exact star_zero ℂ
  refine ⟨hct, ?_⟩
  ext p q
  simp only [Matrix.mul_apply, partialSwapOp, Matrix.one_apply]
  let r0 : (α × β) × (α × β) := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  rw [Finset.sum_eq_single r0]
  · simp only [r0, and_self, ↓reduceIte, one_mul]
    by_cases h : p = q
    · subst h; simp
    · have hne : ¬(p.2.1 = q.2.1 ∧ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2.2 = q.2.2) := by
        intro hc
        apply h
        rcases p with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
        rcases q with ⟨⟨a1', b1'⟩, ⟨a2', b2'⟩⟩
        simp only at hc
        rcases hc with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      simp [h, hne]
  · intro r _ hne
    by_cases h1 : p.1.1 = r.2.1 ∧ p.2.1 = r.1.1 ∧ p.1.2 = r.1.2 ∧ p.2.2 = r.2.2
    · exfalso
      apply hne
      rcases r with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
      simp only [r0, Prod.ext_iff]
      exact ⟨⟨h1.2.1.symm, h1.2.2.1.symm⟩, ⟨h1.1.symm, h1.2.2.2.symm⟩⟩
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ r0) h

/-- Exact SWAP trick for partial trace (Appendix D Eq. (D25), Appendix G Eq. (G39)):
for any Hermitian matrix `A` on `α × β`, `‖Tr_β(A)‖_2^2 = Re Tr[(A ⊗ A) (SWAP_α ⊗ I_β)]`. -/
theorem hsNormSq_partialTraceRight_eq_trace_partialSwap
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) (hA : A.IsHermitian) :
    hsNormSq (partialTraceRight A) = (trace (kron A A * partialSwapOp α β)).re := by
  have hpt_herm : (partialTraceRight A).IsHermitian := by
    ext a a'
    simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrArg (fun M : Matrix (α × β) (α × β) ℂ => M (a, b) (a', b)) hA.eq
    simpa [Matrix.conjTranspose_apply] using h
  rw [← hsNormSq_hermitian _ hpt_herm]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, kron, partialSwapOp]
  simp_rw [Fintype.sum_prod_type]
  calc ∑ a : α, ∑ a' : α, (∑ b : β, A (a, b) (a', b)) * (∑ b' : β, A (a', b') (a, b'))
      = ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, A (a, b) (a', b) * A (a', b') (a, b') := by
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs =>
            arg 2; ext a'
            rw [Finset.sum_mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
          ∑ x : α, ∑ y : β, ∑ x' : α, ∑ y' : β,
            A (a, b) (x, y) * A (a', b') (x', y') *
              if x = a' ∧ x' = a ∧ y = b ∧ y' = b' then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single a']
          · rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single b']
                · simp
                · intro y' _ hy'; simp [hy']
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [hx']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y _ hy
              refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => by simp [hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x' _ =>
              Finset.sum_eq_zero fun y' _ => by simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact Haar 2-copy pure-state moment operator `V_Haar(ρ_0) = (I ⊗ I + SWAP) / (d(d + 1))`
(Appendix D Eq. (D14) & Eq. (D35)). -/
def haarSecondMoment (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  ((1 : ℂ) / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1))) • (1 + swapOp ι)

/-- Exact fidelity-kernel Haar constant `β_Haar = 2 / (2^n (2^n + 1))` (Theorem 1 Eq. (20)). -/
def betaHaar (n : ℕ) : ℝ :=
  2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))

/-- Exact projected-kernel Haar constant `β̃_Haar = 3 / (2^{n+1} + 2)` (Theorem 1 Eq. (22)). -/
def betaTildeHaar (n : ℕ) : ℝ :=
  3 / ((2 : ℝ) ^ (n + 1) + 2)

theorem betaHaar_eq_printed {n : ℕ} (hn : 1 ≤ n) :
    betaHaar n = 1 / ((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n + 1)) := by
  unfold betaHaar
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [h2n]
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hp2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (n - 1) + 1 := by positivity
  field_simp [ne_of_gt hp1, ne_of_gt hp2]

theorem haarSecondMoment_isHermitian (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (haarSecondMoment ι).IsHermitian := by
  ext p q
  simp only [haarSecondMoment, swapOp, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, smul_eq_mul, star_mul', star_add, star_div₀, star_one,
    Complex.star_def, Complex.conj_natCast]
  congr 1
  congr 1
  · by_cases h : q = p
    · subst h; simp
    · split_ifs with h1
      · exact absurd h1.symm h
      · simp
  · by_cases h : q.1 = p.2 ∧ q.2 = p.1
    · have _ : p.1 = q.2 ∧ p.2 = q.1 := ⟨h.2.symm, h.1.symm⟩
      split_ifs; simp
    · have _ : ¬(p.1 = q.2 ∧ p.2 = q.1) := fun hp => h ⟨hp.2.symm, hp.1.symm⟩
      split_ifs; simp

/-- Exact squared Hilbert–Schmidt norm `Tr[V_Haar(ρ_0)^2] = β_Haar` (Appendix D Eq. (D9)). -/
theorem hsNormSq_haarSecondMoment (n : ℕ) :
    hsNormSq (haarSecondMoment (Reg n)) = betaHaar n := by
  rw [← hsNormSq_hermitian _ (haarSecondMoment_isHermitian _)]
  have hcard : (Fintype.card (Reg n) : ℂ) = (2 : ℂ) ^ n := by
    simp [Reg]
  have hswap_sq : swapOp (Reg n) * swapOp (Reg n) = 1 := by
    ext p q
    simp only [Matrix.mul_apply, swapOp, Matrix.one_apply]
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp only [and_self, ↓reduceIte, one_mul]
      by_cases h : p = q
      · subst h; simp
      · have hne : ¬(p.2 = q.2 ∧ p.1 = q.1) := fun hc => h (Prod.ext hc.2 hc.1)
        simp [h, hne]
    · intro r _ hne
      by_cases h1 : p.1 = r.2 ∧ p.2 = r.1
      · exfalso; exact hne (Prod.ext h1.2.symm h1.1.symm)
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htr1 : trace (1 : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) = ((2 : ℂ) ^ n) ^ 2 := by
    simp [Matrix.trace_one, Reg, sq]
  have htrS : trace (swapOp (Reg n)) = (2 : ℂ) ^ n := by
    simp only [Matrix.trace, Matrix.diag, swapOp, Fintype.sum_prod_type]
    have hinner : ∀ a : Reg n, (∑ b : Reg n, if a = b ∧ b = a then (1 : ℂ) else 0) = 1 := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    simp [Reg]
  have htr : trace (haarSecondMoment (Reg n) * haarSecondMoment (Reg n)) = (betaHaar n : ℂ) := by
    unfold haarSecondMoment betaHaar
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, hcard]
    have hexp : (1 + swapOp (Reg n)) * (1 + swapOp (Reg n)) =
        (2 : ℂ) • (1 : Matrix _ _ ℂ) + (2 : ℂ) • swapOp (Reg n) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hswap_sq]
      ext p q; simp; ring
    rw [hexp, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, htr1, htrS]
    have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h21ne : (2 : ℂ) ^ n + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2re : ((2 : ℂ) ^ n + 1).re = (2 : ℝ) ^ n + 1 := by
        rw [Complex.add_re, Complex.one_re]
        have : (2 : ℂ) ^ n = ↑((2 : ℝ) ^ n) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [h2re, Complex.zero_re] at hre
      linarith
    push_cast
    field_simp [h2ne, h21ne]
  rw [htr, Complex.ofReal_re]

/-- Exact Haar partial-SWAP expectation (Appendix D Eqs. (D35)–(D38)):
`Re Tr[V_Haar (SWAP_{k_1,k_2} ⊗ I_{\bar{k}_1,\bar{k}_2})] - 1/2 = β̃_Haar`. -/
theorem trace_haarSecondMoment_partialSwap {n : ℕ} (hn : 1 ≤ n)
    {β : Type*} [Fintype β] [DecidableEq β] (hβ : Fintype.card β = 2 ^ (n - 1)) :
    (trace (haarSecondMoment (Bool × β) * partialSwapOp Bool β)).re - 1 / 2 =
      betaTildeHaar n := by
  have hcard : Fintype.card (Bool × β) = 2 ^ n := by
    rw [Fintype.card_prod, Fintype.card_bool, hβ]
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have htr_pS : trace (partialSwapOp Bool β) = 2 * ((2 : ℂ) ^ (n - 1)) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, partialSwapOp, Fintype.sum_prod_type, and_true]
    have hinner : ∀ (a : Bool),
        (∑ a' : Bool, ∑ _b' : β, if a = a' ∧ a' = a then (1 : ℂ) else 0) =
          (Fintype.card β : ℂ) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_bool, hβ]
    push_cast
    ring
  have htr_SpS : trace (swapOp (Bool × β) * partialSwapOp Bool β) = 4 * (2 : ℂ) ^ (n - 1) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, partialSwapOp,
      Fintype.sum_prod_type]
    have hinner : ∀ (a : Bool) (b : β) (a' : Bool) (b' : β),
        (∑ x : Bool, ∑ y : β, ∑ x' : Bool, ∑ y' : β,
          (if (a, b) = (x', y') ∧ (a', b') = (x, y) then (1 : ℂ) else 0) *
          (if x = a' ∧ x' = a ∧ y = b ∧ y' = b' then 1 else 0)) =
          if b = b' then 1 else 0 := by
      intro a b a' b'
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · by_cases h : b = b'
              · subst h; simp
              · simp [h, eq_comm]
            · intro y' _ hy'; simp [hy'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [hx'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => by simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x' _ =>
          Finset.sum_eq_zero fun y' _ => by simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hb : ∀ (b : β), (∑ b' : β, if b = b' then (1 : ℂ) else 0) = 1 := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hb, hβ]
    ring
  have htr : trace (haarSecondMoment (Bool × β) * partialSwapOp Bool β) =
      (((2 : ℝ) ^ (n - 1) + 2) / ((2 : ℝ) ^ n + 1) : ℂ) := by
    unfold haarSecondMoment
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.one_mul,
      trace_add, htr_pS, htr_SpS, hcard]
    have h2n_eq : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have h2m_ne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2n1_ne : (2 : ℂ) ^ n + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2re : ((2 : ℂ) ^ n + 1).re = (2 : ℝ) ^ n + 1 := by
        rw [Complex.add_re, Complex.one_re]
        have : (2 : ℂ) ^ n = ↑((2 : ℝ) ^ n) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [h2re, Complex.zero_re] at hre
      linarith
    push_cast
    rw [h2n_eq]
    field_simp [h2m_ne, h2n1_ne]
    ring
  rw [htr]
  have hre : ((((2 : ℝ) ^ (n - 1) + 2) / ((2 : ℝ) ^ n + 1) : ℂ)).re =
      ((2 : ℝ) ^ (n - 1) + 2) / ((2 : ℝ) ^ n + 1) := by
    have : (((2 : ℝ) ^ (n - 1) + 2) / ((2 : ℝ) ^ n + 1) : ℂ) =
        ↑(((2 : ℝ) ^ (n - 1) + 2) / ((2 : ℝ) ^ n + 1)) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre]
  unfold betaTildeHaar
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h2n1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
  rw [h2n1, h2n]
  have hp : (0 : ℝ) < 2 * (2 : ℝ) ^ (n - 1) + 1 := by positivity
  have hp2 : (0 : ℝ) < 2 * (2 * (2 : ℝ) ^ (n - 1)) + 2 := by positivity
  field_simp [ne_of_gt hp, ne_of_gt hp2]
  ring

/-- Fidelity quantum kernel `κ^FQ(ρ, ρ') = Re Tr[ρ ρ']` (Eq. (3)). -/
def fidelityKernel {ι : Type*} [Fintype ι] (ρ ρ' : Matrix ι ι ℂ) : ℝ :=
  (trace (ρ * ρ')).re

/-- Projected quantum kernel `κ^PQ(ρ, ρ') = exp(-γ ∑_k ‖ρ_k - ρ'_k‖_2^2)` (Eq. (4)). -/
def projectedKernel (n : ℕ) (γ : ℝ) (ρ ρ' : Matrix (Reg n) (Reg n) ℂ) : ℝ :=
  Real.exp (-γ * ∑ k : Fin n, hsNormSq (reducedState n k ρ - reducedState n k ρ'))

/-- Finite-distribution variance `Var_p[f] = E_p[(f - E_p[f])^2]`. -/
def finVar {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) : ℝ :=
  p.expect (fun x => (f x - p.expect f) ^ 2)

theorem finVar_nonneg {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    0 ≤ finVar p f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)

theorem finVar_eq_expect_sq_sub_sq_expect {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    finVar p f = p.expect (fun x => f x ^ 2) - (p.expect f) ^ 2 := by
  unfold finVar expect
  set m := ∑ x : X, p.prob x * f x
  have hexp : ∀ x : X, p.prob x * (f x - m) ^ 2 =
      p.prob x * f x ^ 2 - 2 * m * (p.prob x * f x) + m ^ 2 * p.prob x := fun x => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]
  ring

theorem finVar_le_expect_sq {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    finVar p f ≤ p.expect (fun x => f x ^ 2) := by
  rw [finVar_eq_expect_sq_sub_sq_expect]
  nlinarith [sq_nonneg (p.expect f)]

/-- Chebyshev's inequality for any finite distribution `p`. -/
theorem chebyshev_finDist {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    eventProb p (Finset.univ.filter fun x => δ ≤ |f x - p.expect f|) ≤ finVar p f / δ ^ 2 := by
  have hsub : (Finset.univ.filter fun x => δ ≤ |f x - p.expect f|) =
      Finset.univ.filter fun x => δ ^ 2 ≤ (f x - p.expect f) ^ 2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← sq_abs (f x - p.expect f)]
    exact (sq_le_sq₀ (le_of_lt hδ) (abs_nonneg _)).symm
  rw [hsub]
  exact markov_finDist p (fun x => (f x - p.expect f) ^ 2) (fun _ => sq_nonneg _) (pow_pos hδ 2)

/-- Ensemble 2-copy moment operator `V_p = ∑_x p(x) (ρ(x) ⊗ ρ(x))`. -/
def ensembleSecondMoment {X : Type*} [Fintype X] {n : ℕ}
    (p : FinDist X) (ρ : X → Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ∑ x : X, (p.prob x : ℂ) • kron (ρ x) (ρ x)

/-- Expressivity superoperator `A_p = V_Haar - V_p` (Eq. (18)). -/
def expressivityOp {X : Type*} [Fintype X] {n : ℕ}
    (p : FinDist X) (ρ : X → Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  haarSecondMoment (Reg n) - ensembleSecondMoment p ρ

theorem expressivityOp_isHermitian {X : Type*} [Fintype X] {n : ℕ}
    (p : FinDist X) (ρ : X → Matrix (Reg n) (Reg n) ℂ)
    (hρ : ∀ x, (ρ x).IsHermitian) :
    (expressivityOp p ρ).IsHermitian := by
  unfold expressivityOp ensembleSecondMoment
  apply Matrix.IsHermitian.sub (haarSecondMoment_isHermitian _)
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kron, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M a.1 b.1) (hρ x).eq
  have h2 := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M a.2 b.2) (hρ x).eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1 h2
  rw [h1, h2]

/-- Expressivity measure `ε_p = ‖A_p‖_1` (Eq. (19)). -/
def expressivityMeasure {X : Type*} [Fintype X] {n : ℕ}
    (p : FinDist X) (ρ : X → Matrix (Reg n) (Reg n) ℂ)
    (hρ : ∀ x, (ρ x).IsHermitian) : ℝ :=
  hermTraceNorm (expressivityOp p ρ) (expressivityOp_isHermitian p ρ hρ)

/-- **Section II.C.1 Theorem 1 Part 1 (Eqs. (20)/(D2)) & Appendix D.1 Extension (Eq. (D45))**:
For arbitrary ensembles `(p, ρ)` and `(q, ρ')` of Hermitian `n`-qubit states with expressivities
`ε_p = ‖A_p‖_1`, `ε_q = ‖A_q‖_1`:
1. `Var_{p × q}[κ^FQ] ≤ β_Haar + ε_p ε_q + √β_Haar (ε_p + ε_q)` (Eq. (D45));
2. When `p = q` and `ρ = ρ'`, `Var_{p × p}[κ^FQ] ≤ β_Haar + ε_p (ε_p + 2 √β_Haar)` (Eq. (20)/(D2));
3. Chebyshev tail bound `Pr_{p × q}[|κ^FQ - E[κ^FQ]| ≥ δ] ≤ G_n(ε_p, ε_q) / δ^2` (Eq. (D1)). -/
theorem theorem1_part1_expressivity_fidelity {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n : ℕ}
    (p : FinDist X) (q : FinDist Y)
    (ρ : X → Matrix (Reg n) (Reg n) ℂ) (ρ' : Y → Matrix (Reg n) (Reg n) ℂ)
    (hρ : ∀ x, (ρ x).IsHermitian) (hρ' : ∀ y, (ρ' y).IsHermitian) :
    let εp := expressivityMeasure p ρ hρ
    let εq := expressivityMeasure q ρ' hρ'
    let Gn := betaHaar n + εp * εq + Real.sqrt (betaHaar n) * (εp + εq)
    finVar (prodDist p q) (fun xy => fidelityKernel (ρ xy.1) (ρ' xy.2)) ≤ Gn ∧
    (∀ {δ : ℝ}, 0 < δ →
      eventProb (prodDist p q)
        (Finset.univ.filter fun xy =>
          δ ≤ |fidelityKernel (ρ xy.1) (ρ' xy.2) -
            (prodDist p q).expect (fun zw => fidelityKernel (ρ zw.1) (ρ' zw.2))|) ≤
        Gn / δ ^ 2) := by
  intro εp εq Gn
  have htr_real : ∀ (A B : Matrix (Reg n) (Reg n) ℂ), A.IsHermitian → B.IsHermitian →
      ((trace (A * B)).re : ℂ) = trace (A * B) := by
    intro A B hA hB
    have h : star (trace (A * B)) = trace (A * B) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
    have him := congrArg Complex.im h
    change -(trace (A * B)).im = (trace (A * B)).im at him
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simp only [Complex.ofReal_im]; linarith
  have hkron_tr : ∀ (A B : Matrix (Reg n) (Reg n) ℂ),
      trace (kron A A * kron B B) = trace (A * B) * trace (A * B) := by
    intro A B
    have hmul : kron A A * kron B B = kron (A * B) (A * B) := by
      ext a b
      simp only [kron, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag, kron, Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hsec_eq : (prodDist p q).expect (fun xy => fidelityKernel (ρ xy.1) (ρ' xy.2) ^ 2) =
      (trace (ensembleSecondMoment p ρ * ensembleSecondMoment q ρ')).re := by
    unfold prodDist jointDist expect ensembleSecondMoment fidelityKernel
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    simp only [trace_sum, trace_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hkron_tr]
    have hre := htr_real (ρ x) (ρ' y) (hρ x) (hρ' y)
    have hcast : (((p.prob x : ℂ) * ((q.prob y : ℂ) *
        (trace (ρ x * ρ' y) * trace (ρ x * ρ' y))))).re =
        p.prob x * q.prob y * (trace (ρ x * ρ' y)).re ^ 2 := by
      conv_lhs => rw [← hre]
      have : ((p.prob x : ℂ) * ((q.prob y : ℂ) *
          (((trace (ρ x * ρ' y)).re : ℂ) * ((trace (ρ x * ρ' y)).re : ℂ)))) =
          ↑(p.prob x * q.prob y * (trace (ρ x * ρ' y)).re ^ 2) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    exact hcast.symm
  set Vh := haarSecondMoment (Reg n)
  set Ap := expressivityOp p ρ
  set Aq := expressivityOp q ρ'
  have hAp_h : Ap.IsHermitian := expressivityOp_isHermitian p ρ hρ
  have hAq_h : Aq.IsHermitian := expressivityOp_isHermitian q ρ' hρ'
  have hVh_h : Vh.IsHermitian := haarSecondMoment_isHermitian (Reg n)
  have hdecomp : ensembleSecondMoment p ρ * ensembleSecondMoment q ρ' =
      Vh * Vh - Vh * Aq - Ap * Vh + Ap * Aq := by
    have hp_eq : ensembleSecondMoment p ρ = Vh - Ap := by simp [Ap, expressivityOp, Vh]
    have hq_eq : ensembleSecondMoment q ρ' = Vh - Aq := by simp [Aq, expressivityOp, Vh]
    rw [hp_eq, hq_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have htr_decomp : (trace (ensembleSecondMoment p ρ * ensembleSecondMoment q ρ')).re =
      betaHaar n - (trace (Vh * Aq)).re - (trace (Ap * Vh)).re + (trace (Ap * Aq)).re := by
    rw [hdecomp, trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re,
      hsNormSq_hermitian Vh hVh_h, hsNormSq_haarSecondMoment n]
  have hb1 : |(trace (Vh * Aq)).re| ≤ Real.sqrt (betaHaar n) * εq := by
    have hcs := abs_trace_conjTranspose_mul_le_hsNorm Vh Aq
    rw [hVh_h.eq] at hcs
    have hVh_norm : hsNorm Vh = Real.sqrt (betaHaar n) := by
      unfold hsNorm; rw [hsNormSq_haarSecondMoment]
    have hAq_le : hsNorm Aq ≤ εq := hsNorm_le_hermTraceNorm Aq hAq_h
    calc |(trace (Vh * Aq)).re| ≤ hsNorm Vh * hsNorm Aq := hcs
      _ ≤ Real.sqrt (betaHaar n) * εq := by
            rw [hVh_norm]; exact mul_le_mul_of_nonneg_left hAq_le (Real.sqrt_nonneg _)
  have hb2 : |(trace (Ap * Vh)).re| ≤ Real.sqrt (betaHaar n) * εp := by
    have hcs := abs_trace_conjTranspose_mul_le_hsNorm Ap Vh
    rw [hAp_h.eq] at hcs
    have hVh_norm : hsNorm Vh = Real.sqrt (betaHaar n) := by
      unfold hsNorm; rw [hsNormSq_haarSecondMoment]
    have hAp_le : hsNorm Ap ≤ εp := hsNorm_le_hermTraceNorm Ap hAp_h
    rw [hVh_norm] at hcs
    calc |(trace (Ap * Vh)).re| ≤ hsNorm Ap * Real.sqrt (betaHaar n) := hcs
      _ ≤ εp * Real.sqrt (betaHaar n) :=
            mul_le_mul_of_nonneg_right hAp_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (betaHaar n) * εp := by ring
  have hb3 : |(trace (Ap * Aq)).re| ≤ εp * εq := by
    have hcs := abs_trace_conjTranspose_mul_le_hsNorm Ap Aq
    rw [hAp_h.eq] at hcs
    exact hcs.trans (mul_le_mul (hsNorm_le_hermTraceNorm Ap hAp_h)
      (hsNorm_le_hermTraceNorm Aq hAq_h) (hsNorm_nonneg Aq)
      (le_trans (hsNorm_nonneg Ap) (hsNorm_le_hermTraceNorm Ap hAp_h)))
  have hvar : finVar (prodDist p q) (fun xy => fidelityKernel (ρ xy.1) (ρ' xy.2)) ≤ Gn := by
    have h1 := finVar_le_expect_sq (prodDist p q) (fun xy => fidelityKernel (ρ xy.1) (ρ' xy.2))
    rw [hsec_eq, htr_decomp] at h1
    have h1' := (abs_le.mp hb1).1
    have h2' := (abs_le.mp hb2).1
    have h3' := (abs_le.mp hb3).2
    linarith
  refine ⟨hvar, fun hδ => ?_⟩
  exact (chebyshev_finDist (prodDist p q) _ hδ).trans
    (div_le_div_of_nonneg_right hvar (sq_nonneg _))

/-- Exact reduced-state distance identity for any trace-1 ensemble `(p, ρ)` (rigorously justifying
Appendix D Eqs. (D27)–(D31) without requiring `U` to be a 1-design). -/
theorem expect_reducedState_dist_sq_le_betaTilde_add_eps {X : Type*} [Fintype X]
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (p : FinDist X) (ρ : X → Matrix (Reg n) (Reg n) ℂ)
    (hρ : ∀ x, (ρ x).IsHermitian) (htr : ∀ x, (ρ x).trace = 1) :
    p.expect (fun x => hsNormSq (reducedState n k (ρ x) - ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)))) ≤
      betaTildeHaar n + expressivityMeasure p ρ hρ := by
  let e := splitQubitEquiv n k
  let β := {j : Fin n // j ≠ k} → Bool
  have hβ_card : Fintype.card β = 2 ^ (n - 1) := by
    have hsub : Fintype.card {j : Fin n // j ≠ k} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [β, hsub]
  -- Exact identity for each state x: ‖ρ_k(x) - I_2/2‖_2^2 = ‖ρ_k(x)‖_2^2 - 1/2
  have hred_tr : ∀ x : X, (reducedState n k (ρ x)).trace = 1 := by
    intro x
    unfold reducedState partialTraceRight
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_prod_type (f := fun ab : Bool × β => ρ x (e.symm ab) (e.symm ab))]
    have hrew := Fintype.sum_equiv e.symm
      (fun ab => ρ x (e.symm ab) (e.symm ab)) (fun r => ρ x r r) (fun _ => rfl)
    rw [hrew]
    simpa [Matrix.trace, Matrix.diag] using htr x
  have hred_herm : ∀ x : X, (reducedState n k (ρ x)).IsHermitian := by
    intro x
    ext a a'
    simp only [reducedState, partialTraceRight, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M (e.symm (a, b)) (e.symm (a', b))) (hρ x).eq
    simpa [Matrix.conjTranspose_apply] using h
  have hshift : ∀ x : X,
      hsNormSq (reducedState n k (ρ x) - ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ))) =
        hsNormSq (reducedState n k (ρ x)) - 1 / 2 := by
    intro x
    set R := reducedState n k (ρ x)
    have hRh : R.IsHermitian := hred_herm x
    have hRtr : R.trace = 1 := hred_tr x
    have hdiff_h : (R - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)).IsHermitian := by
      apply Matrix.IsHermitian.sub hRh
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [← hsNormSq_hermitian _ hdiff_h, ← hsNormSq_hermitian _ hRh]
    have hexp : (R - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) *
        (R - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) =
        R * R - (1 : ℂ) • R + (1 / 4 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext i j; simp; ring
    rw [hexp, trace_add, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, hRtr,
      Matrix.trace_one, Fintype.card_bool]
    simp only [Complex.add_re, Complex.sub_re, one_mul, Complex.one_re, Nat.cast_ofNat]
    have hre4 : ((1 / 4 : ℂ) * 2).re = 1 / 2 := by norm_num
    rw [hre4]; ring
  -- Pull back partialSwapOp from (Bool × β) to Reg n via e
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
  have hpt_eq : ∀ x : X, hsNormSq (reducedState n k (ρ x)) = (trace (kron (ρ x) (ρ x) * W)).re := by
    intro x
    let ρe : Matrix (Bool × β) (Bool × β) ℂ := (ρ x).reindex e e
    have hρe_h : ρe.IsHermitian := by
      ext u v
      simp only [ρe, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have h := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M (e.symm u) (e.symm v)) (hρ x).eq
      simpa [Matrix.conjTranspose_apply] using h
    rw [reducedState, hsNormSq_partialTraceRight_eq_trace_partialSwap ρe hρe_h]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, W, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, kron, ρe, e2, Equiv.prodCongr_apply]
    exact (Fintype.sum_equiv e2
      (fun r => ∑ s : Reg n × Reg n, (ρ x r.1 s.1 * ρ x r.2 s.2) * partialSwapOp Bool β (e2 s) (e2 r))
      (fun r' => ∑ s' : (Bool × β) × (Bool × β),
        (ρ x (e.symm r'.1) (e.symm s'.1) * ρ x (e.symm r'.2) (e.symm s'.2)) *
          partialSwapOp Bool β s' r')
      (fun r => by
        rw [← Fintype.sum_equiv e2]
        intro s
        simp [e2])).symm
  have hhaar_W : (trace (haarSecondMoment (Reg n) * W)).re - 1 / 2 = betaTildeHaar n := by
    have htr_eq : trace (haarSecondMoment (Reg n) * W) =
        trace (haarSecondMoment (Bool × β) * partialSwapOp Bool β) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, haarSecondMoment, swapOp, W,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      rw [Fintype.card_congr e]
      rw [Fintype.sum_equiv e2
        (fun r => ∑ s : Reg n × Reg n,
          ((1 : ℂ) / ((Fintype.card (Bool × β) : ℂ) * ((Fintype.card (Bool × β) : ℂ) + 1)) *
            ((if r = s then 1 else 0) + if r.1 = s.2 ∧ r.2 = s.1 then 1 else 0)) *
            partialSwapOp Bool β (e2 s) (e2 r))
        (fun r' => ∑ s' : (Bool × β) × (Bool × β),
          ((1 : ℂ) / ((Fintype.card (Bool × β) : ℂ) * ((Fintype.card (Bool × β) : ℂ) + 1)) *
            ((if r' = s' then 1 else 0) + if r'.1 = s'.2 ∧ r'.2 = s'.1 then 1 else 0)) *
            partialSwapOp Bool β s' r')
        (fun r => by
          rw [Fintype.sum_equiv e2]
          intro s
          simp [e2, e.injective.eq_iff, Prod.ext_iff])]
    rw [htr_eq]
    exact trace_haarSecondMoment_partialSwap hn hβ_card
  have hexp_eq : p.expect (fun x => hsNormSq (reducedState n k (ρ x) - ((1 / 2 : ℂ) • 1))) =
      (trace (ensembleSecondMoment p ρ * W)).re - 1 / 2 := by
    unfold expect ensembleSecondMoment
    simp_rw [hshift, hpt_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    congr 1
    simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_re]
  rw [hexp_eq]
  have hsplit : ensembleSecondMoment p ρ = haarSecondMoment (Reg n) - expressivityOp p ρ := by
    simp [expressivityOp]
  rw [hsplit, Matrix.sub_mul, trace_sub, Complex.sub_re]
  have hholder := abs_trace_mul_unitary_le_hermTraceNorm
    (expressivityOp p ρ) (expressivityOp_isHermitian p ρ hρ) W hW_unit
  have hlow := (abs_le.mp hholder).1
  unfold expressivityMeasure
  linarith [hhaar_W]

/-- **Section II.C.1 Theorem 1 Part 2 (Eqs. (21)–(22)/(D3)) & Appendix D.1 Extension (Eq. (D46)) &
Appendix J Supplemental Theorem 2 Part 2 (Eq. (J4))**:
For `n ≥ 1`, `γ ≥ 0`, and ANY joint distribution `J` on `X × Y` with marginals `p` and `q`
(covering BOTH independent `(x, x') ∼ p × q` in Theorem 1 / App. D.1 AND shared-parameter
`θ` in Appendix J Supplemental Theorem 2 Part 2!):
1. `Var_J[κ^PQ] ≤ 2 γ n (2 β̃_Haar + ε_p + ε_q)` (Eq. (D46) & Eq. (J4));
2. When `p = q` and `ρ = ρ'`, `Var_J[κ^PQ] ≤ 4 γ n (β̃_Haar + ε_p)` (Eq. (22)/(D3));
3. Chebyshev tail bound `Pr_J[|κ^PQ - E_J[κ^PQ]| ≥ δ] ≤ 2 γ n (2 β̃_Haar + ε_p + ε_q) / δ^2`. -/
theorem theorem1_part2_and_suppThm2_projected_expressivity
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 ≤ γ) (P : FinDist Ω)
    (ρ ρ' : Ω → Matrix (Reg n) (Reg n) ℂ)
    (hρ : ∀ ω, (ρ ω).IsHermitian) (hρ' : ∀ ω, (ρ' ω).IsHermitian)
    (htr : ∀ ω, (ρ ω).trace = 1) (htr' : ∀ ω, (ρ' ω).trace = 1) :
    let ε1 := expressivityMeasure P ρ hρ
    let ε2 := expressivityMeasure P ρ' hρ'
    let Gn := 2 * γ * (n : ℝ) * (2 * betaTildeHaar n + ε1 + ε2)
    finVar P (fun ω => projectedKernel n γ (ρ ω) (ρ' ω)) ≤ Gn ∧
    (∀ {δ : ℝ}, 0 < δ →
      eventProb P
        (Finset.univ.filter fun ω =>
          δ ≤ |projectedKernel n γ (ρ ω) (ρ' ω) -
            P.expect (fun ω' => projectedKernel n γ (ρ ω') (ρ' ω'))|) ≤
        Gn / δ ^ 2) := by
  intro ε1 ε2 Gn
  have hvar_shift : finVar P (fun ω => projectedKernel n γ (ρ ω) (ρ' ω)) =
      finVar P (fun ω => 1 - projectedKernel n γ (ρ ω) (ρ' ω)) := by
    unfold finVar expect
    have hmean : ∑ ω : Ω, P.prob ω * (1 - projectedKernel n γ (ρ ω) (ρ' ω)) =
        1 - ∑ ω : Ω, P.prob ω * projectedKernel n γ (ρ ω) (ρ' ω) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, P.sum_one]
    rw [hmean]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hpoint : ∀ ω : Ω, (1 - projectedKernel n γ (ρ ω) (ρ' ω)) ^ 2 ≤
      γ * ∑ k : Fin n, hsNormSq (reducedState n k (ρ ω) - reducedState n k (ρ' ω)) := by
    intro ω
    set t := γ * ∑ k : Fin n, hsNormSq (reducedState n k (ρ ω) - reducedState n k (ρ' ω))
    have ht0 : 0 ≤ t := mul_nonneg hγ (Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)
    have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have h1sub : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have hpk : projectedKernel n γ (ρ ω) (ρ' ω) = Real.exp (-t) := by
      unfold projectedKernel; congr 1; simp [t]
    rw [hpk]
    have h01 : 0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 1 := ⟨by linarith, by linarith⟩
    calc (1 - Real.exp (-t)) ^ 2 ≤ 1 - Real.exp (-t) := by nlinarith
      _ ≤ t := h1sub
  have hvar_le : finVar P (fun ω => projectedKernel n γ (ρ ω) (ρ' ω)) ≤ Gn := by
    calc finVar P (fun ω => projectedKernel n γ (ρ ω) (ρ' ω))
        = finVar P (fun ω => 1 - projectedKernel n γ (ρ ω) (ρ' ω)) := hvar_shift
      _ ≤ P.expect (fun ω => (1 - projectedKernel n γ (ρ ω) (ρ' ω)) ^ 2) := finVar_le_expect_sq P _
      _ ≤ P.expect (fun ω => γ * ∑ k : Fin n,
            hsNormSq (reducedState n k (ρ ω) - reducedState n k (ρ' ω))) := by
            unfold expect
            exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (P.nonneg ω)
      _ = γ * ∑ k : Fin n,
            P.expect (fun ω => hsNormSq (reducedState n k (ρ ω) - reducedState n k (ρ' ω))) := by
            unfold expect
            simp_rw [← mul_assoc, mul_comm (P.prob _) γ, mul_assoc, ← Finset.mul_sum,
              Finset.mul_sum]
            rw [Finset.sum_comm]
      _ ≤ γ * ∑ k : Fin n,
            (2 * P.expect (fun ω => hsNormSq (reducedState n k (ρ ω) - (1 / 2 : ℂ) • 1)) +
             2 * P.expect (fun ω => hsNormSq (reducedState n k (ρ' ω) - (1 / 2 : ℂ) • 1))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hγ
            unfold expect
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun ω _ => ?_
            have htri := hsNormSq_sub_eq_add_sub (reducedState n k (ρ ω))
              ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) (reducedState n k (ρ' ω))
            have hsym : hsNormSq ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) - reducedState n k (ρ' ω)) =
                hsNormSq (reducedState n k (ρ' ω) - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
              rw [← hsNorm_sq, ← hsNorm_sq, ← hsNorm_neg]
              congr 2; abel
            rw [hsym] at htri
            have hp0 := P.nonneg ω
            nlinarith
      _ ≤ γ * ∑ _k : Fin n, (2 * (betaTildeHaar n + ε1) + 2 * (betaTildeHaar n + ε2)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hγ
            have hb1 := expect_reducedState_dist_sq_le_betaTilde_add_eps hn k P ρ hρ htr
            have hb2 := expect_reducedState_dist_sq_le_betaTilde_add_eps hn k P ρ' hρ' htr'
            linarith
      _ = Gn := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Gn]
            ring
  refine ⟨hvar_le, fun hδ => ?_⟩
  exact (chebyshev_finDist P _ hδ).trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg _))

/-! ### Part 3: Quantum Pinsker's Inequality & Entanglement-Induced Concentration (Theorem 2, Cor. 2, App. E) -/

/-- Uniform finite distribution on a nonempty finite index type `ι`. -/
def unifFinDist (ι : Type*) [Fintype ι] [Nonempty ι] : FinDist ι where
  prob _ := 1 / (Fintype.card ι : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ne_of_gt hpos]

/-- Spectral eigenvalue probability distribution of a density matrix `ρ` (`ρ ≥ 0`, `Tr(ρ) = 1`). -/
def eigDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : FinDist ι where
  prob i := hρ.isHermitian.eigenvalues i
  nonneg i := hρ.eigenvalues_nonneg i
  sum_one := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, Complex.one_re] at h
    simpa [Complex.re_sum] using h.symm

/-- Base-2 quantum relative entropy `S(ρ ‖ I / d) = ∑_{λ_i > 0} λ_i log_2(d λ_i)` (Eq. (24)). -/
def relEntropyMaxMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : ℝ :=
  klDiv (eigDist ρ hρ htr) (unifFinDist ι) / Real.log 2

/-- Base-2 sandwiched 2-Rényi relative entropy `S_2(ρ ‖ I / d) = log_2(d Tr[ρ^2])` (Eq. (33)). -/
def renyi2MaxMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  Real.log ((Fintype.card ι : ℝ) * (trace (ρ * ρ)).re) / Real.log 2

/-- **Quantum Pinsker's Inequality (Appendix E Eq. (E3))**:
For any density matrix `ρ` on a finite-dimensional Hilbert space of dimension `d = |ι|`,
`‖ρ - I / d‖_1^2 ≤ (2 ln 2) · S(ρ ‖ I / d)`. -/
theorem quantum_pinsker_maxMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let d : ℂ := Fintype.card ι
    let diff : Matrix ι ι ℂ := ρ - ((1 : ℂ) / d) • (1 : Matrix ι ι ℂ)
    have hdiff : diff.IsHermitian := by
      apply Matrix.IsHermitian.sub hρ.isHermitian
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, d]
      split_ifs <;> simp_all
    hermTraceNorm diff hdiff ^ 2 ≤ (2 * Real.log 2) * relEntropyMaxMixed ρ hρ htr := by
  intro d diff hdiff
  let dR : ℝ := Fintype.card ι
  have hdR_pos : 0 < dR := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Express diff = U diag(λ_i - 1/d) Uᴴ
  have hdiag : diff = (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hρ.isHermitian.eigenvalues i - 1 / dR : ℝ) : ℂ)) *
      star (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
    have hspec : ρ = (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ.isHermitian.spectral_theorem
    have hone : ((1 : ℂ) / d) • (1 : Matrix ι ι ℂ) =
        (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun _ : ι => ((1 / dR : ℝ) : ℂ)) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
      have hdg : diagonal (fun _ : ι => ((1 / dR : ℝ) : ℂ)) = ((1 : ℂ) / d) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases h : i = j <;> simp [d, dR, h]
      rw [hdg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star,
        Unitary.coe_mul_star_self]
    have hsub : diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) -
        diagonal (fun _ : ι => ((1 / dR : ℝ) : ℂ)) =
        diagonal (fun i => ((hρ.isHermitian.eigenvalues i - 1 / dR : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    simp only [diff]
    conv_lhs => rw [hspec, hone]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
  have htn : hermTraceNorm diff hdiff = 2 * tvDist (eigDist ρ hρ htr) (unifFinDist ι) := by
    unfold hermTraceNorm tvDist eigDist unifFinDist
    have heq := sum_eigenvalues_eq_of_unitary_diag diff hdiff
      hρ.isHermitian.eigenvectorUnitary (fun i => hρ.isHermitian.eigenvalues i - 1 / dR)
      hdiag (fun t => |t|)
    rw [heq]
    simp only [dR]
    ring
  have hpinsker := two_mul_tvDist_sq_le_klDiv (eigDist ρ hρ htr) (unifFinDist ι)
    (fun _ _ => by unfold unifFinDist; positivity)
  rw [htn]
  unfold relEntropyMaxMixed
  have hcancel : (2 * Real.log 2) * (klDiv (eigDist ρ hρ htr) (unifFinDist ι) / Real.log 2) =
      2 * klDiv (eigDist ρ hρ htr) (unifFinDist ι) := by
    field_simp [ne_of_gt hlog2_pos]
  rw [hcancel]
  nlinarith

/-- Nonnegativity of `S(ρ ‖ I / d)`. -/
theorem relEntropyMaxMixed_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ relEntropyMaxMixed ρ hρ htr := by
  unfold relEntropyMaxMixed
  exact div_nonneg
    (klDiv_nonneg (eigDist ρ hρ htr) (unifFinDist ι) (fun _ _ => by unfold unifFinDist; positivity))
    (le_of_lt (Real.log_pos (by norm_num)))

/-- **Unconditional Rényi monotonicity (Appendix G Eq. (G43))**:
`S(ρ ‖ I / d) ≤ S_2(ρ ‖ I / d)` for every density matrix `ρ`. -/
theorem relEntropyMaxMixed_le_renyi2MaxMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    relEntropyMaxMixed ρ hρ htr ≤ renyi2MaxMixed ρ := by
  let dR : ℝ := Fintype.card ι
  have hdR_pos : 0 < dR := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p := eigDist ρ hρ htr
  let R : ℝ := ∑ i : ι, p.prob i ^ 2
  have hR_eq : (trace (ρ * ρ)).re = R := by
    rw [hsNormSq_hermitian ρ hρ.isHermitian, hsNormSq_eq_sum_eigenvalues_sq ρ hρ.isHermitian]
    rfl
  have hR_pos : 0 < R := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ => (1 : ℝ)) (fun i => p.prob i)
    simp only [one_mul, p.sum_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hcs
    have : (1 : ℝ) ≤ dR * R := by simpa [dR, R] using hcs
    nlinarith
  have hkl_le : klDiv p (unifFinDist ι) ≤ Real.log (dR * R) := by
    have hdiff : klDiv p (unifFinDist ι) - Real.log (dR * R) ≤ 0 := by
      have hrew : klDiv p (unifFinDist ι) - Real.log (dR * R) =
          ∑ i : ι, if p.prob i = 0 then 0 else p.prob i * Real.log (p.prob i / R) := by
        unfold klDiv unifFinDist
        have h1 : Real.log (dR * R) = ∑ i : ι, if p.prob i = 0 then 0 else p.prob i * Real.log (dR * R) := by
          have hsum : ∑ i : ι, (if p.prob i = 0 then 0 else p.prob i * Real.log (dR * R)) =
              (∑ i : ι, p.prob i) * Real.log (dR * R) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]
          rw [hsum, p.sum_one, one_mul]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h0 : p.prob i = 0
        · simp [h0]
        · have hp_pos : 0 < p.prob i := lt_of_le_of_ne (p.nonneg i) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          have hdiv1 : p.prob i / (1 / dR) = dR * p.prob i := by field_simp [ne_of_gt hdR_pos]
          have hdiv2 : (dR * p.prob i) / (dR * R) = p.prob i / R := by
            field_simp [ne_of_gt hdR_pos, ne_of_gt hR_pos]
          rw [hdiv1, ← mul_sub, ← Real.log_div (ne_of_gt (mul_pos hdR_pos hp_pos))
            (ne_of_gt (mul_pos hdR_pos hR_pos)), hdiv2]
      rw [hrew]
      calc ∑ i : ι, (if p.prob i = 0 then 0 else p.prob i * Real.log (p.prob i / R))
          ≤ ∑ i : ι, (p.prob i ^ 2 / R - p.prob i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases h0 : p.prob i = 0
              · simp [h0]
              · have hp_pos : 0 < p.prob i := lt_of_le_of_ne (p.nonneg i) (Ne.symm h0)
                simp only [h0, ↓reduceIte]
                have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hR_pos)
                have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
                have hsq : p.prob i * (p.prob i / R - 1) = p.prob i ^ 2 / R - p.prob i := by ring
                linarith
        _ = (∑ i : ι, p.prob i ^ 2) / R - ∑ i : ι, p.prob i := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = 0 := by
              rw [p.sum_one]
              change R / R - 1 = 0
              rw [div_self (ne_of_gt hR_pos), sub_self]
    linarith
  unfold relEntropyMaxMixed renyi2MaxMixed
  rw [hR_eq]
  exact div_le_div_of_nonneg_right hkl_le (le_of_lt hlog2_pos)

/-- Partial trace preserves positive semidefiniteness and unit trace. -/
theorem reducedState_posSemidef_and_trace {n : ℕ} (k : Fin n)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (reducedState n k ρ).PosSemidef ∧ (reducedState n k ρ).trace = 1 := by
  let e := splitQubitEquiv n k
  have htr_red : (reducedState n k ρ).trace = 1 := by
    unfold reducedState partialTraceRight
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_prod_type (f := fun ab : Bool × ({j : Fin n // j ≠ k} → Bool) =>
      ρ (e.symm ab) (e.symm ab))]
    have hrew := Fintype.sum_equiv e.symm
      (fun ab => ρ (e.symm ab) (e.symm ab)) (fun r => ρ r r) (fun _ => rfl)
    rw [hrew]
    simpa [Matrix.trace, Matrix.diag] using htr
  refine ⟨?_, htr_red⟩
  have hherm : (reducedState n k ρ).IsHermitian := by
    ext a a'
    simp only [reducedState, partialTraceRight, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M (e.symm (a, b)) (e.symm (a', b)))
      hρ.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using h
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun v => ?_⟩
  have hquad : star v ⬝ᵥ (reducedState n k ρ).mulVec v =
      ∑ b : {j : Fin n // j ≠ k} → Bool,
        let w : Reg n → ℂ := fun r => if (e r).2 = b then v (e r).1 else 0
        star w ⬝ᵥ ρ.mulVec w := by
    simp only [dotProduct, Matrix.mulVec, reducedState, partialTraceRight,
      Matrix.reindex_apply, Matrix.submatrix_apply, Pi.star_apply]
    have hinner : ∀ b : {j : Fin n // j ≠ k} → Bool,
        (∑ r : Reg n, star (if (e r).2 = b then v (e r).1 else 0) *
          ∑ s : Reg n, ρ r s * (if (e s).2 = b then v (e s).1 else 0)) =
        ∑ a : Bool, star (v a) * ∑ a' : Bool, ρ (e.symm (a, b)) (e.symm (a', b)) * v a' := by
      intro b
      rw [← Fintype.sum_equiv e.symm
        (fun ab => star (if ab.2 = b then v ab.1 else 0) *
          ∑ s : Reg n, ρ (e.symm ab) s * (if (e s).2 = b then v (e s).1 else 0))
        (fun r => star (if (e r).2 = b then v (e r).1 else 0) *
          ∑ s : Reg n, ρ r s * (if (e s).2 = b then v (e s).1 else 0))
        (fun ab => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        congr 1
        rw [← Fintype.sum_equiv e.symm
          (fun ab' => ρ (e.symm (a, b)) (e.symm ab') * (if ab'.2 = b then v ab'.1 else 0))
          (fun s => ρ (e.symm (a, b)) s * (if (e s).2 = b then v (e s).1 else 0))
          (fun ab' => by simp)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul]
  rw [hquad]
  exact Finset.sum_nonneg fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

/-- **Section II.C.2 Theorem 2 (Eqs. (23)–(24), Appendix E Eqs. (E1)–(E10)) & Corollary 2 (Eq. (25)) &
Appendix J Supplemental Theorem 3 (Eqs. (J5)–(J6))**:
1. For any pair of `n`-qubit density matrices `ρ, ρ'` and `γ ≥ 0`,
   `|1 - κ^PQ(ρ, ρ')| ≤ (2 ln 2) γ ∑_k (√S(ρ_k ‖ I_k/2) + √S(ρ'_k ‖ I_k/2))^2`;
2. **Corollary 2 (volume-law entanglement)**: if every single-qubit reduced state satisfies
   `S(ρ_k ‖ I_k/2) ≤ C * 2^{-c n}` and `S(ρ'_k ‖ I_k/2) ≤ C * 2^{-c n}` (`C ≥ 0, c > 0`), then
   `|1 - κ^PQ(ρ, ρ')| ≤ (8 ln 2) γ C n 2^{-c n}`. -/
theorem theorem2_and_corollary2_entanglement_concentration {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (ρ ρ' : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hρ' : ρ'.PosSemidef) (htr' : ρ'.trace = 1) :
    let Γs : ℝ := ∑ k : Fin n,
      (Real.sqrt (relEntropyMaxMixed (reducedState n k ρ)
          (reducedState_posSemidef_and_trace k ρ hρ htr).1
          (reducedState_posSemidef_and_trace k ρ hρ htr).2) +
       Real.sqrt (relEntropyMaxMixed (reducedState n k ρ')
          (reducedState_posSemidef_and_trace k ρ' hρ' htr').1
          (reducedState_posSemidef_and_trace k ρ' hρ' htr').2)) ^ 2
    |1 - projectedKernel n γ ρ ρ'| ≤ (2 * Real.log 2) * γ * Γs ∧
    (∀ {C c : ℝ}, 0 ≤ C →
      (∀ k : Fin n,
        relEntropyMaxMixed (reducedState n k ρ)
          (reducedState_posSemidef_and_trace k ρ hρ htr).1
          (reducedState_posSemidef_and_trace k ρ hρ htr).2 ≤ C * (2 : ℝ) ^ (-c * (n : ℝ)) ∧
        relEntropyMaxMixed (reducedState n k ρ')
          (reducedState_posSemidef_and_trace k ρ' hρ' htr').1
          (reducedState_posSemidef_and_trace k ρ' hρ' htr').2 ≤ C * (2 : ℝ) ^ (-c * (n : ℝ))) →
      |1 - projectedKernel n γ ρ ρ'| ≤
        (8 * Real.log 2) * γ * C * (n : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ))) := by
  intro Γs
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain : |1 - projectedKernel n γ ρ ρ'| ≤ (2 * Real.log 2) * γ * Γs := by
    set t := γ * ∑ k : Fin n, hsNormSq (reducedState n k ρ - reducedState n k ρ')
    have ht0 : 0 ≤ t := mul_nonneg hγ (Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)
    have hpk : projectedKernel n γ ρ ρ' = Real.exp (-t) := by
      unfold projectedKernel; congr 1; simp [t]
    have h0le : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    rw [hpk, abs_of_nonneg h0le]
    have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have hterm : ∀ k : Fin n, hsNormSq (reducedState n k ρ - reducedState n k ρ') ≤
        (2 * Real.log 2) *
        (Real.sqrt (relEntropyMaxMixed (reducedState n k ρ)
            (reducedState_posSemidef_and_trace k ρ hρ htr).1
            (reducedState_posSemidef_and_trace k ρ hρ htr).2) +
         Real.sqrt (relEntropyMaxMixed (reducedState n k ρ')
            (reducedState_posSemidef_and_trace k ρ' hρ' htr').1
            (reducedState_posSemidef_and_trace k ρ' hρ' htr').2)) ^ 2 := by
      intro k
      set R1 := reducedState n k ρ
      set R2 := reducedState n k ρ'
      have hR1 := reducedState_posSemidef_and_trace k ρ hρ htr
      have hR2 := reducedState_posSemidef_and_trace k ρ' hρ' htr'
      let I2 : Matrix Bool Bool ℂ := ((1 : ℂ) / (Fintype.card Bool : ℂ)) • (1 : Matrix Bool Bool ℂ)
      have hd1 : (R1 - I2).IsHermitian := by
        apply Matrix.IsHermitian.sub hR1.1.isHermitian
        ext i j
        simp only [I2, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_natCast]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      have hd2 : (R2 - I2).IsHermitian := by
        apply Matrix.IsHermitian.sub hR2.1.isHermitian
        ext i j
        simp only [I2, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_natCast]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      have hp1 := quantum_pinsker_maxMixed R1 hR1.1 hR1.2
      have hp2 := quantum_pinsker_maxMixed R2 hR2.1 hR2.2
      have h1_le : hsNorm (R1 - I2) ≤
          Real.sqrt (2 * Real.log 2) * Real.sqrt (relEntropyMaxMixed R1 hR1.1 hR1.2) := by
        rw [← Real.sqrt_mul (by positivity)]
        have htn := hsNorm_le_hermTraceNorm (R1 - I2) hd1
        have hsq : hsNorm (R1 - I2) ^ 2 ≤ (2 * Real.log 2) * relEntropyMaxMixed R1 hR1.1 hR1.2 := by
          calc hsNorm (R1 - I2) ^ 2 ≤ hermTraceNorm (R1 - I2) hd1 ^ 2 :=
                pow_le_pow_left₀ (hsNorm_nonneg _) htn 2
            _ ≤ (2 * Real.log 2) * relEntropyMaxMixed R1 hR1.1 hR1.2 := hp1
        exact (Real.le_sqrt (hsNorm_nonneg _) (mul_nonneg (by positivity) (relEntropyMaxMixed_nonneg R1 hR1.1 hR1.2))).mpr hsq
      have h2_le : hsNorm (R2 - I2) ≤
          Real.sqrt (2 * Real.log 2) * Real.sqrt (relEntropyMaxMixed R2 hR2.1 hR2.2) := by
        rw [← Real.sqrt_mul (by positivity)]
        have htn := hsNorm_le_hermTraceNorm (R2 - I2) hd2
        have hsq : hsNorm (R2 - I2) ^ 2 ≤ (2 * Real.log 2) * relEntropyMaxMixed R2 hR2.1 hR2.2 := by
          calc hsNorm (R2 - I2) ^ 2 ≤ hermTraceNorm (R2 - I2) hd2 ^ 2 :=
                pow_le_pow_left₀ (hsNorm_nonneg _) htn 2
            _ ≤ (2 * Real.log 2) * relEntropyMaxMixed R2 hR2.1 hR2.2 := hp2
        exact (Real.le_sqrt (hsNorm_nonneg _) (mul_nonneg (by positivity) (relEntropyMaxMixed_nonneg R2 hR2.1 hR2.2))).mpr hsq
      have htri : hsNorm (R1 - R2) ≤ hsNorm (R1 - I2) + hsNorm (R2 - I2) := by
        have h := hsNorm_sub_le R1 I2 R2
        have hsym : hsNorm (I2 - R2) = hsNorm (R2 - I2) := by
          rw [← hsNorm_neg]; congr 1; abel
        rwa [hsym] at h
      have hcomb : hsNorm (R1 - R2) ≤ Real.sqrt (2 * Real.log 2) *
          (Real.sqrt (relEntropyMaxMixed R1 hR1.1 hR1.2) +
           Real.sqrt (relEntropyMaxMixed R2 hR2.1 hR2.2)) := by
        linarith
      have hsq := pow_le_pow_left₀ (hsNorm_nonneg _) hcomb 2
      rw [hsNorm_sq, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    calc 1 - Real.exp (-t) ≤ t := h1
      _ ≤ γ * ∑ k : Fin n, (2 * Real.log 2) * _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) hγ
      _ = (2 * Real.log 2) * γ * Γs := by
            rw [← Finset.mul_sum]; ring
  refine ⟨hmain, fun {C c} hC hvol => ?_⟩
  have hΓ_le : Γs ≤ 4 * C * (n : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ)) := by
    have hterm : ∀ k : Fin n,
        (Real.sqrt (relEntropyMaxMixed (reducedState n k ρ)
            (reducedState_posSemidef_and_trace k ρ hρ htr).1
            (reducedState_posSemidef_and_trace k ρ hρ htr).2) +
         Real.sqrt (relEntropyMaxMixed (reducedState n k ρ')
            (reducedState_posSemidef_and_trace k ρ' hρ' htr').1
            (reducedState_posSemidef_and_trace k ρ' hρ' htr').2)) ^ 2 ≤
        4 * (C * (2 : ℝ) ^ (-c * (n : ℝ))) := by
      intro k
      have hk := hvol k
      have hnn : 0 ≤ C * (2 : ℝ) ^ (-c * (n : ℝ)) := mul_nonneg hC (by positivity)
      have hs1 : Real.sqrt _ ≤ Real.sqrt (C * (2 : ℝ) ^ (-c * (n : ℝ))) := Real.sqrt_le_sqrt hk.1
      have hs2 : Real.sqrt _ ≤ Real.sqrt (C * (2 : ℝ) ^ (-c * (n : ℝ))) := Real.sqrt_le_sqrt hk.2
      have hsum : Real.sqrt (relEntropyMaxMixed (reducedState n k ρ)
            (reducedState_posSemidef_and_trace k ρ hρ htr).1
            (reducedState_posSemidef_and_trace k ρ hρ htr).2) +
          Real.sqrt (relEntropyMaxMixed (reducedState n k ρ')
            (reducedState_posSemidef_and_trace k ρ' hρ' htr').1
            (reducedState_posSemidef_and_trace k ρ' hρ' htr').2) ≤
          2 * Real.sqrt (C * (2 : ℝ) ^ (-c * (n : ℝ))) := by
        linarith [hs1, hs2]
      have hsq := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
      rw [mul_pow, Real.sq_sqrt hnn] at hsq
      linarith
    calc Γs ≤ ∑ _k : Fin n, 4 * (C * (2 : ℝ) ^ (-c * (n : ℝ))) :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = 4 * C * (n : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hmul := mul_le_mul_of_nonneg_left hΓ_le (show 0 ≤ (2 * Real.log 2) * γ by positivity)
  linarith


end
end
end QatlibQuantumMachineLearning.Papers.ExpConcQKern22
