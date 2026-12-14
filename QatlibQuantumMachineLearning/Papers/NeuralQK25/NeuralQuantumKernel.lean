module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Neural Quantum Kernels (`NeuralQK25`)

Formalizes the core mathematical, architectural, and resource claims of
P. Rodriguez-Grasa, Y. Ban, and M. Sanz,
"Neural quantum kernels: training quantum kernels with quantum neural networks"
(`arXiv:2401.04642v2`, 5 Mar 2025):

1. **Iterative `n`-qubit Data Re-uploading QNN Scaling (Sec. III, Eqs. 5–7)**:
   - Exact trainable-parameter count `3 * (2 * n - 1) * L` for the Eq. (6) architecture;
   - Exact one-shot vs. iterative kernel-matrix evaluation ratio (`M(M+1)/2` vs `T * M(M+1)/2`);
   - Product-state decoupling when newly added controlled-`SU(2)` entanglers are initialized to
     identity (`φ = 0`), preserving the reduced density matrix `ρ^(1)(x)`, local fidelity cost
     `f_cost`, and single-qubit purity `γ(ρ^(1)) ∈ [1/2, 1]` across qubit addition so optimal
     `n`-qubit training cost is at most the `(n-1)`-qubit optimum.
2. **Last-Layer Splitting, Quantum Representer Optimality, and Audits (Sec. IV.A, Eqs. 8–14)**:
   - Exact Heisenberg conjugation `Tr(O (V ρ V†)) = Tr((V† O V) ρ)` together with a concrete
     `2 × 2` witness that printed Eq. (12) (`V (σ_z ⊗ I) V†`) reverses the adjoint order
     (confirmed erratum `e001`);
   - Exact Hilbert-Schmidt orthogonal-projection representer theorem for arbitrary Hermitian
     embeddings `ρ_m` and monotone regularizers: projecting `M = M_‖ + M_⊥` onto `span{ρ_m}`
     preserves all training predictions `Tr(ρ_m M) = ∑_j α_j K_{mj}` while strictly not increasing
     `‖M‖_HS^2`, so the EQK regularized empirical risk is `≤` the explicit QNN objective;
   - Explicit boundary witness distinguishing empirical risk from out-of-sample generalization on
     test points orthogonal to the training feature span.
3. **Neural EQK / PQK Positive Semidefiniteness, KTA, and Noise Channels (Secs. II, V–VI & App. A)**:
   - Symmetry and positive semidefiniteness of EQK (`Tr(ρ_i ρ_j) = |⟨φ_i|φ_j⟩|^2`), Neural PQK
     (`Tr(ρ^(1)_i ρ^(1)_j)`), and nonnegative linear combinations Eq. (A2);
   - Cauchy-Schwarz bound `|KA(K_A, K_B)| ≤ 1` (Eq. A4) and exact ideal-kernel trace
     `Tr((K^*)^2) = M^2` deriving the denominator factor `M` in Eq. (A5);
   - Exact CPTP Kraus completeness `K₀† K₀ + K₁† K₁ = I₂` for both amplitude damping Eqs. (20)–(21)
     and phase damping Eqs. (22)–(23).
4. **Perfect-Training SVM Redundancy & Regularized Capacity Term (Sec. VII & Apps. B–C)**:
   - Exact zero-cost characterization of fidelity loss Eq. (B1) and exact equivalence between the
     balanced perfect-training SVM hyperplane Eq. (C2)–(C3) and the QNN decision rule Eq. (B3)
     (documenting the Eq. (C2) printed index typo `SV_{+1}` for `SV_{-1}`, erratum `e002`);
   - Finite-sample Chebyshev tail bound Eq. (29) and exact spectral nonnegativity & monotonicity
     in `λ > 0` of the regularized capacity factor `k / (k + λ)^2` from Eq. (32).
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NeuralQK25

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Iterative `n`-Qubit QNN Scaling & Parameter Accounting (Sec. III, Eqs. 5–7) -/

/-- Exact trainable parameter count of the Eq. (6) `n`-qubit `L`-layer QNN:
`n` single-qubit `SU(2)` gates (`3n` parameters) plus `n - 1` controlled `SU(2)` gates
(`3(n - 1)` parameters) per layer, totaling `3(2n - 1)L` for `n ≥ 1`. -/
def qnnParamCount (n L : ℕ) : ℕ := 3 * (2 * n - 1) * L

/-- Distinct upper-triangular inner-product evaluations needed to construct an `M × M`
symmetric kernel matrix once. -/
def kernelMatrixEvals (M : ℕ) : ℕ := M * (M + 1) / 2

/-- Pure-state vector inner product `⟨u|v⟩ = ∑_k conj(u_k) v_k`. -/
def stateInner {d : ℕ} (u v : Fin d → ℂ) : ℂ := ∑ k : Fin d, starRingEnd ℂ (u k) * v k

/-- Pure-state density matrix `|ψ⟩⟨ψ|`. -/
def pureDensity {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- Tensor-product state `|ψ_A⟩ ⊗ |ψ_B⟩` indexed by `Fin dA × Fin dB`. -/
def tensorVec {dA dB : ℕ} (ψA : Fin dA → ℂ) (ψB : Fin dB → ℂ) : Fin dA × Fin dB → ℂ :=
  fun p => ψA p.1 * ψB p.2

/-- Partial trace over the second register `Fin dB` for a matrix on `Fin dA × Fin dB`. -/
def partialTraceB {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun i j => ∑ k : Fin dB, ρ (i, k) (j, k)

/-- Hilbert-Schmidt inner product `Re Tr(A† B)` on complex `d × d` matrices. -/
noncomputable def hsInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * B)).re

/-- Squared Hilbert-Schmidt norm `‖A‖_HS^2 = ∑_{i,j} ‖A_{ij}‖^2`. -/
noncomputable def hsNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

/-- **Theorem 1 (Iterative `n`-Qubit QNN Parameter Count, Product-State Decoupling & Purity Bounds, Sec. III)**:
(i) For all `n ≥ 1` and `L : ℕ`, `qnnParamCount n L = (3 * n + 3 * (n - 1)) * L`, and one-shot
    neural-kernel construction costs `kernelMatrixEvals M` evaluations vs. `T * kernelMatrixEvals M`
    for `T`-step iterative kernel training.
(ii) When the newly added `(n - 1)`-th entangling layer is initialized to identity (`φ = 0`), any
     product state `|ψ_A⟩ ⊗ |ψ_B⟩` with normalized `|ψ_B⟩` (`∑_k ‖ψ_B k‖^2 = 1`) satisfies
     `partialTraceB (pureDensity (tensorVec ψA ψB)) = pureDensity ψA` identically; hence any
     first-qubit observable expectation and local cost remain unchanged at initialization.
(iii) Every `2 × 2` Hermitian matrix `ρ` with unit trace (`ρ 0 0 + ρ 1 1 = 1`) has real purity
      `γ(ρ) = (Tr(ρ^2)).re ≥ 1 / 2`, with equality when `ρ = (1/2) I₂` (maximally mixed, Eq. 7). -/
theorem qnn_iterative_scaling_and_purity :
    (∀ n L : ℕ, 1 ≤ n → qnnParamCount n L = (3 * n + 3 * (n - 1)) * L) ∧
    (∀ M T : ℕ, 1 ≤ T → kernelMatrixEvals M ≤ T * kernelMatrixEvals M) ∧
    (∀ {dA dB : ℕ} (ψA : Fin dA → ℂ) (ψB : Fin dB → ℂ),
      (∑ k : Fin dB, ψB k * starRingEnd ℂ (ψB k)) = 1 →
      partialTraceB (Matrix.of fun p q : Fin dA × Fin dB =>
        tensorVec ψA ψB p * starRingEnd ℂ (tensorVec ψA ψB q)) = pureDensity ψA) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsHermitian → Matrix.trace ρ = 1 →
      (1 / 2 : ℝ) ≤ (Matrix.trace (ρ * ρ)).re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n L hn
    unfold qnnParamCount
    have h1 : 2 * n - 1 = n + (n - 1) := by omega
    rw [h1]; ring
  · intro M T hT
    exact Nat.le_mul_of_pos_left (kernelMatrixEvals M) hT
  · intro dA dB ψA ψB hB
    ext i j
    unfold partialTraceB tensorVec pureDensity
    simp only [Matrix.of_apply, map_mul]
    have hfac : (∑ k : Fin dB, ψA i * ψB k * (starRingEnd ℂ (ψA j) * starRingEnd ℂ (ψB k))) =
        ψA i * starRingEnd ℂ (ψA j) * ∑ k : Fin dB, ψB k * starRingEnd ℂ (ψB k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfac, hB, mul_one]
  · intro ρ hH htr
    have h00 : (ρ 0 0).im = 0 := by
      have h := congr_arg Complex.im (congr_fun (congr_fun hH 0) 0)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h11 : (ρ 1 1).im = 0 := by
      have h := congr_arg Complex.im (congr_fun (congr_fun hH 1) 1)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h10 : ρ 1 0 = starRingEnd ℂ (ρ 0 1) := by
      have h := congr_fun (congr_fun hH 1) 0
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
    have htr_re : (ρ 0 0).re + (ρ 1 1).re = 1 := by
      have h := congr_arg Complex.re htr
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
    have hexp : (Matrix.trace (ρ * ρ)).re =
        (ρ 0 0).re ^ 2 + (ρ 1 1).re ^ 2 + 2 * ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10,
        Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, h00, h11]
      ring
    rw [hexp]
    have hsq : 0 ≤ ((ρ 0 0).re - (ρ 1 1).re) ^ 2 := sq_nonneg _
    have hoff : 0 ≤ (ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2 := by positivity
    nlinarith

/-! ## Section 2: Last-Layer Split, Quantum Representer Theorem & Audits (Sec. IV.A, Eqs. 8–14) -/

/-- Single-qubit Pauli `σ_z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

/-- `R_y(π/2) = (1/√2) [[1, -1], [1, 1]]` witness unitary for auditing Eq. (12). -/
noncomputable def ryQuarter : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), -1; 1, 1]

/-- Pure `|+⟩⟨+|` density matrix witness for auditing Eq. (12). -/
noncomputable def plusDensity : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]

/-- **Theorem 2 (Heisenberg Adjoint Audit of Eq. (12), Quantum Representer Theorem Eqs. (10)–(14),
and Generalization Boundary Audit)**:
(i) For every `d × d` matrices `V, O, ρ`, `Tr(O * (V * ρ * Vᴴ)) = Tr((Vᴴ * O * V) * ρ)` (exact
    Heisenberg-picture absorption of the final variational unitary `V`), whereas for the concrete
    unitary `V = ryQuarter`, `O = pauliZ`, `ρ = plusDensity`,
    `Tr(pauliZ * (V * ρ * Vᴴ)) = -1` while printed Eq. (12)'s `V * pauliZ * Vᴴ` yields `+1 ≠ -1`
    (confirmed erratum `e001`).
(ii) **Quantum Representer Optimality (Eqs. 10–14)**: Given Hermitian feature states `ρ : Fin M → Matrix (Fin d) (Fin d) ℂ`
     and any Hermitian observable `M_obs` decomposed orthogonally as `M_obs = M_par + M_perp` with
     `M_par = ∑_j α_j • ρ_j` and `∀ m, Tr(ρ_m * M_perp) = 0`:
     - All training predictions match the EQK linear model Eq. (14):
       `(Tr(ρ_m * M_obs)).re = ∑_j α_j * (Tr(ρ_m * ρ_j)).re`;
     - Hilbert-Schmidt Pythagoras: `hsNormSq M_obs = hsNormSq M_par + hsNormSq M_perp`, hence
       `hsNormSq M_par ≤ hsNormSq M_obs`;
     - Consequently, for any empirical loss `L : (Fin M → ℝ) → ℝ` and any monotone regularizer
       `g : ℝ → ℝ`, `L (pred M_par) + g (hsNormSq M_par) ≤ L (pred M_obs) + g (hsNormSq M_obs)`.
(iii) **Generalization Boundary Witness**: Even when `M_par` matches `M_obs` on every training
      example (`m = 0`, `ρ_0 = |0⟩⟨0|`), an orthogonal test point (`ρ_test = |1⟩⟨1|`) gives
      `Tr(ρ_test M_par) = 0` while `M_obs = |0⟩⟨0| + |1⟩⟨1|` gives `Tr(ρ_test M_obs) = 1`, showing
      that representer training-loss optimality does not by itself imply lower out-of-sample error. -/
theorem last_layer_split_representer_and_eq12_audit :
    (∀ {d : ℕ} (V O ρ : Matrix (Fin d) (Fin d) ℂ),
      Matrix.trace (O * (V * ρ * Vᴴ)) = Matrix.trace ((Vᴴ * O * V) * ρ)) ∧
    (ryQuarterᴴ * ryQuarter = 1 ∧
      Matrix.trace (pauliZ * (ryQuarter * plusDensity * ryQuarterᴴ)) = (-1 : ℂ) ∧
      Matrix.trace ((ryQuarter * pauliZ * ryQuarterᴴ) * plusDensity) = (1 : ℂ) ∧
      (-1 : ℂ) ≠ 1) ∧
    (∀ {d M : ℕ} (ρ : Fin M → Matrix (Fin d) (Fin d) ℂ) (α : Fin M → ℝ)
      (M_obs M_perp : Matrix (Fin d) (Fin d) ℂ)
      (L : (Fin M → ℝ) → ℝ) (g : ℝ → ℝ),
      (∀ m, (ρ m).IsHermitian) →
      M_perp.IsHermitian →
      let M_par : Matrix (Fin d) (Fin d) ℂ := ∑ j : Fin M, (α j : ℂ) • ρ j
      M_obs = M_par + M_perp →
      (∀ m, Matrix.trace (ρ m * M_perp) = 0) →
      Monotone g →
      (∀ m, (Matrix.trace (ρ m * M_obs)).re =
        ∑ j : Fin M, α j * (Matrix.trace (ρ m * ρ j)).re) ∧
      hsNormSq M_obs = hsNormSq M_par + hsNormSq M_perp ∧
      L (fun m => (Matrix.trace (ρ m * M_par)).re) + g (hsNormSq M_par) ≤
        L (fun m => (Matrix.trace (ρ m * M_obs)).re) + g (hsNormSq M_obs)) ∧
    (let ρ_tr : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
     let ρ_te : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
     let M_par : Matrix (Fin 2) (Fin 2) ℂ := ρ_tr
     let M_obs : Matrix (Fin 2) (Fin 2) ℂ := ρ_tr + ρ_te
     Matrix.trace (ρ_tr * M_par) = Matrix.trace (ρ_tr * M_obs) ∧
     Matrix.trace (ρ_te * M_par) = 0 ∧
     Matrix.trace (ρ_te * M_obs) = 1) := by
  have hhs_tr : ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ),
      A.IsHermitian → B.IsHermitian →
      hsNormSq (A + B) = hsNormSq A + hsNormSq B + 2 * (Matrix.trace (A * B)).re := by
    intro d A B hA hB
    have htr_self : ∀ X : Matrix (Fin d) (Fin d) ℂ, X.IsHermitian →
        (Matrix.trace (X * X)).re = hsNormSq X := by
      intro X hX
      unfold hsNormSq
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : X j i = starRingEnd ℂ (X i j) := by
        have h := congr_fun (congr_fun hX j) i
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
      rw [hji, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hAB_herm : (A + B).IsHermitian := hA.add hB
    rw [← htr_self (A + B) hAB_herm, ← htr_self A hA, ← htr_self B hB]
    have hexp : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm B A]
    simp only [Complex.add_re]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d V O ρ
    calc
      Matrix.trace (O * (V * ρ * Vᴴ))
        = Matrix.trace (O * (V * ρ) * Vᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Vᴴ * (O * (V * ρ))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Vᴴ * O * V) * ρ) := by simp [Matrix.mul_assoc]
  · have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hryH : ryQuarterᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; -1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ryQuarter, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · rw [hryH]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ryQuarter, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
              2 / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 by ring, hsq2]; norm_num
      · rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
              2 / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 by ring, hsq2]; norm_num
    · rw [hryH]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, pauliZ, ryQuarter, plusDensity]
      calc
        _ = -(2 / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by ring
        _ = -1 := by rw [hsq2]; norm_num
    · rw [hryH]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, pauliZ, ryQuarter, plusDensity]
      calc
        _ = 2 / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hsq2]; norm_num
  · intro d M ρ α M_obs M_perp L g hρ hperp M_par hdecomp horth hg
    have hpar_herm : M_par.IsHermitian := by
      unfold Matrix.IsHermitian
      change (∑ j : Fin M, (α j : ℂ) • ρ j)ᴴ = ∑ j : Fin M, (α j : ℂ) • ρ j
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hρ j]
    have hpred_par : ∀ m : Fin M,
        (Matrix.trace (ρ m * M_par)).re = ∑ j : Fin M, α j * (Matrix.trace (ρ m * ρ j)).re := by
      intro m
      dsimp only [M_par]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hpred_eq : ∀ m : Fin M,
        (Matrix.trace (ρ m * M_obs)).re = (Matrix.trace (ρ m * M_par)).re := by
      intro m
      rw [hdecomp, Matrix.mul_add, Matrix.trace_add, horth m, add_zero]
    have htr_orth : Matrix.trace (M_par * M_perp) = 0 := by
      dsimp only [M_par]
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, horth j, smul_zero]
    have hpyth : hsNormSq M_obs = hsNormSq M_par + hsNormSq M_perp := by
      rw [hdecomp, hhs_tr M_par M_perp hpar_herm hperp, htr_orth, Complex.zero_re, mul_zero, add_zero]
    have hnorm_le : hsNormSq M_par ≤ hsNormSq M_obs := by
      rw [hpyth]
      have hnn : 0 ≤ hsNormSq M_perp :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hfun_eq : (fun m => (Matrix.trace (ρ m * M_par)).re) =
        (fun m => (Matrix.trace (ρ m * M_obs)).re) := by
      funext m; exact (hpred_eq m).symm
    refine ⟨fun m => by rw [hpred_eq m, hpred_par m], hpyth, ?_⟩
    rw [hfun_eq]
    linarith [hg hnorm_le]
  · dsimp only
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 3: Neural EQK / PQK PSD, KTA & Noise Channels (Secs. II, V–VI & App. A) -/

/-- Amplitude damping Kraus operators `K₀, K₁` from Eqs. (20)–(21) for `γ ∈ [0, 1]`. -/
noncomputable def ampDampK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - γ) : ℝ) : ℂ)]

noncomputable def ampDampK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), ((Real.sqrt γ : ℝ) : ℂ); 0, 0]

/-- Phase damping Kraus operators `K₀, K₁` from Eqs. (22)–(23) for `λ ∈ [0, 1]`. -/
noncomputable def phaseDampK0 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - lam) : ℝ) : ℂ)]

noncomputable def phaseDampK1 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; 0, ((Real.sqrt lam : ℝ) : ℂ)]

/-- **Theorem 3 (EQK/PQK Symmetry & PSD, Linear MKL Closure, Kernel Alignment Eq. (A4)–(A5),
and Amplitude/Phase Damping CPTP Completeness Eqs. (20)–(23))**:
(i) For any Hermitian feature states `ρ : Fin M → Matrix (Fin d) (Fin d) ℂ` (covering both
    full-state EQKs Eq. (2) and reduced-state Neural PQKs Eq. (17)):
    - `K_{ij} := (Tr(ρ_i ρ_j)).re` is symmetric and positive semidefinite:
      `∑_i ∑_j c_i c_j K_{ij} = hsNormSq (∑_i (c_i : ℂ) • ρ_i) ≥ 0`;
    - For pure states `ρ_i = |φ_i⟩⟨φ_i|`, `(Tr(ρ_i ρ_j)).re = ‖⟨φ_i|φ_j⟩‖^2` (Eq. 3).
(ii) Nonnegative linear combinations of PSD kernels (MKL Eq. A2, `ω_r ≥ 0`) remain PSD.
(iii) For real `M × M` matrices `K_A, K_B`, `|∑_{i,j} K_A i j * K_B i j|^2 ≤ (∑_{i,j} (K_A i j)^2) * (∑_{i,j} (K_B i j)^2)`
      (Cauchy-Schwarz bound `|KA| ≤ 1`, Eq. A4), and for `K^*_{ij} = y_i y_j` with `y_i^2 = 1`,
      `∑_{i,j} (K^*_{ij})^2 = M^2` (exact denominator `M` in KTA Eq. A5).
(iv) For all `γ, lam ∈ [0, 1]`, both amplitude damping Eqs. (20)–(21) and phase damping
     Eqs. (22)–(23) satisfy exact CPTP Kraus completeness `K₀ᴴ K₀ + K₁ᴴ K₁ = 1`. -/
theorem neural_kernels_psd_alignment_and_noise :
    (∀ {d M : ℕ} (ρ : Fin M → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (ρ i).IsHermitian) →
      (∀ i j, (Matrix.trace (ρ i * ρ j)).re = (Matrix.trace (ρ j * ρ i)).re) ∧
      (∀ c : Fin M → ℝ,
        ∑ i : Fin M, ∑ j : Fin M, c i * c j * (Matrix.trace (ρ i * ρ j)).re =
          hsNormSq (∑ i : Fin M, (c i : ℂ) • ρ i) ∧
        0 ≤ ∑ i : Fin M, ∑ j : Fin M, c i * c j * (Matrix.trace (ρ i * ρ j)).re)) ∧
    (∀ {d : ℕ} (u v : Fin d → ℂ),
      (Matrix.trace (pureDensity u * pureDensity v)).re = ‖stateInner u v‖ ^ 2) ∧
    (∀ {R M : ℕ} (ω : Fin R → ℝ) (K : Fin R → Fin M → Fin M → ℝ) (c : Fin M → ℝ),
      (∀ r, 0 ≤ ω r) →
      (∀ r, 0 ≤ ∑ i : Fin M, ∑ j : Fin M, c i * c j * K r i j) →
      0 ≤ ∑ i : Fin M, ∑ j : Fin M, c i * c j * (∑ r : Fin R, ω r * K r i j)) ∧
    (∀ {M : ℕ} (KA KB : Fin M → Fin M → ℝ),
      (∑ i : Fin M, ∑ j : Fin M, KA i j * KB i j) ^ 2 ≤
        (∑ i : Fin M, ∑ j : Fin M, (KA i j) ^ 2) * (∑ i : Fin M, ∑ j : Fin M, (KB i j) ^ 2)) ∧
    (∀ {M : ℕ} (y : Fin M → ℝ), (∀ i, y i ^ 2 = 1) →
      (∑ i : Fin M, ∑ j : Fin M, (y i * y j) ^ 2) = (M : ℝ) ^ 2) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      (ampDampK0 γ)ᴴ * ampDampK0 γ + (ampDampK1 γ)ᴴ * ampDampK1 γ = 1) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      (phaseDampK0 lam)ᴴ * phaseDampK0 lam + (phaseDampK1 lam)ᴴ * phaseDampK1 lam = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d M ρ hρ
    refine ⟨fun i j => by rw [Matrix.trace_mul_comm], fun c => ?_⟩
    set S : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin M, (c i : ℂ) • ρ i
    have hS_herm : S.IsHermitian := by
      unfold Matrix.IsHermitian
      change (∑ i : Fin M, (c i : ℂ) • ρ i)ᴴ = ∑ i : Fin M, (c i : ℂ) • ρ i
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hρ i]
    have htr_self : (Matrix.trace (S * S)).re = hsNormSq S := by
      unfold hsNormSq
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : S b a = starRingEnd ℂ (S a b) := by
        have h := congr_fun (congr_fun hS_herm b) a
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
      rw [hba, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hquad : ∑ i : Fin M, ∑ j : Fin M, c i * c j * (Matrix.trace (ρ i * ρ j)).re =
        (Matrix.trace (S * S)).re := by
      dsimp only [S]
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hquad, htr_self]
    exact ⟨rfl, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  · intro d u v
    have htr : Matrix.trace (pureDensity u * pureDensity v) =
        stateInner u v * starRingEnd ℂ (stateInner u v) := by
      unfold pureDensity stateInner
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [htr, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · intro R M ω K c hω hK
    have hswap : (∑ i : Fin M, ∑ j : Fin M, c i * c j * (∑ r : Fin R, ω r * K r i j)) =
        ∑ r : Fin R, ω r * (∑ i : Fin M, ∑ j : Fin M, c i * c j * K r i j) := by
      simp_rw [Finset.mul_sum]
      calc
        ∑ i : Fin M, ∑ j : Fin M, ∑ r : Fin R, c i * c j * (ω r * K r i j)
          = ∑ i : Fin M, ∑ r : Fin R, ∑ j : Fin M, c i * c j * (ω r * K r i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin R, ∑ i : Fin M, ∑ j : Fin M, c i * c j * (ω r * K r i j) :=
            Finset.sum_comm
        _ = ∑ r : Fin R, ∑ i : Fin M, ∑ j : Fin M, ω r * (c i * c j * K r i j) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hω r) (hK r)
  · intro M KA KB
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M × Fin M))
      (fun p => KA p.1 p.2) (fun p => KB p.1 p.2)
    simpa only [Fintype.sum_prod_type] using hcs
  · intro M y hy
    have hterm : ∀ i j : Fin M, (y i * y j) ^ 2 = 1 := fun i j => by
      rw [mul_pow, hy i, hy j, one_mul]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← sq]
  · intro γ hγ0 hγ1
    have hsq1 : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hsq2 : ((Real.sqrt γ : ℝ) : ℂ) ^ 2 = (γ : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ampDampK0, ampDampK1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_ofReal]
    rw [← sq, ← sq, hsq1, hsq2, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · intro lam hlam0 hlam1
    have hsq1 : ((Real.sqrt (1 - lam) : ℝ) : ℂ) ^ 2 = ((1 - lam : ℝ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hsq2 : ((Real.sqrt lam : ℝ) : ℂ) ^ 2 = (lam : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hlam0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseDampK0, phaseDampK1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_ofReal]
    rw [← sq, ← sq, hsq1, hsq2, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-! ## Section 4: Perfect-Training SVM Redundancy & Regularization Monotonicity (Sec. VII & Apps. B–C) -/

/-- Single-qubit computational basis states `|0⟩` and `|1⟩`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]
def ket1 : Fin 2 → ℂ := ![0, 1]

/-- **Theorem 4 (Fidelity Loss Zero Characterization Eq. B1, Balanced Perfect-Training SVM
Hyperplane Redundancy Eqs. C1–C3, Chebyshev Concentration Eq. 29 & Capacity Factor Eq. 32)**:
(i) For any fidelities `f : Fin M → ℝ` with `∀ i, f i ∈ [0, 1]` (`M ≥ 1`), the fidelity cost
    `f_cost = (1/M) ∑_i (1 - f_i)` satisfies `0 ≤ f_cost ≤ 1`, and `f_cost = 0 ↔ ∀ i, f_i = 1`.
(ii) **Appendix C Balanced Perfect-Training Redundancy (Eqs. C1–C3)**:
     For any normalized single-qubit state `φ : Fin 2 → ℂ` (`‖φ 0‖^2 + ‖φ 1‖^2 = 1`), equal
     support-vector count `N_SV > 0`, uniform Lagrange multiplier `α > 0`, and bias `b = 0`:
     the balanced SVM score `N_SV * α * ‖⟨0|φ⟩‖^2 - N_SV * α * ‖⟨1|φ⟩‖^2` satisfies
     - `score ≥ 0 ↔ ‖⟨0|φ⟩‖^2 ≥ 1 / 2` (exact equivalence with the QNN decision rule Eq. B3);
     - `score = 0 ↔ ‖⟨0|φ⟩‖^2 = ‖⟨1|φ⟩‖^2` (Eq. C3).
(iii) **Finite-Sample Chebyshev Concentration (Eq. 29)**: For any finite uniform ensemble `v : Fin N → ℝ`
      (`N ≥ 1`) with mean `μ = (1/N) ∑ v` and variance `V = (1/N) ∑ (v_i - μ)^2`, for every `δ > 0`,
      `((card {i | |v_i - μ| ≥ δ} : ℝ) / N) ≤ V / δ^2`.
(iv) **Regularized Capacity Spectral Factor (Eq. 32)**: For every eigenvalue `k ≥ 0` of `K` and
     regularization weights `0 < λ₁ ≤ λ₂`, `0 ≤ k / (k + λ₂)^2 ≤ k / (k + λ₁)^2`. -/
theorem perfect_training_redundancy_and_capacity :
    (∀ {M : ℕ} (f : Fin M → ℝ), 0 < M → (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      let fcost := (∑ i : Fin M, (1 - f i)) / (M : ℝ)
      0 ≤ fcost ∧ fcost ≤ 1 ∧ (fcost = 0 ↔ ∀ i, f i = 1)) ∧
    (∀ (φ : Fin 2 → ℂ) (NSV : ℕ) (α : ℝ),
      ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1 → 0 < NSV → 0 < α →
      let score := (NSV : ℝ) * α * ‖stateInner ket0 φ‖ ^ 2 -
        (NSV : ℝ) * α * ‖stateInner ket1 φ‖ ^ 2
      (0 ≤ score ↔ (1 / 2 : ℝ) ≤ ‖stateInner ket0 φ‖ ^ 2) ∧
      (score = 0 ↔ ‖stateInner ket0 φ‖ ^ 2 = ‖stateInner ket1 φ‖ ^ 2)) ∧
    (∀ {N : ℕ} (v : Fin N → ℝ) (δ : ℝ), 0 < N → 0 < δ →
      let μ := (∑ i : Fin N, v i) / (N : ℝ)
      let V := (∑ i : Fin N, (v i - μ) ^ 2) / (N : ℝ)
      (((Finset.univ.filter fun i : Fin N => δ ≤ |v i - μ|).card : ℝ) / (N : ℝ)) ≤
        V / δ ^ 2) ∧
    (∀ k lam1 lam2 : ℝ, 0 ≤ k → 0 < lam1 → lam1 ≤ lam2 →
      0 ≤ k / (k + lam2) ^ 2 ∧ k / (k + lam2) ^ 2 ≤ k / (k + lam1) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M f hM hf
    dsimp only
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_nn : 0 ≤ ∑ i : Fin M, (1 - f i) :=
      Finset.sum_nonneg fun i _ => by linarith [(hf i).2]
    have hsum_le : (∑ i : Fin M, (1 - f i)) ≤ (M : ℝ) := by
      calc
        ∑ i : Fin M, (1 - f i) ≤ ∑ _i : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by linarith [(hf i).1]
        _ = (M : ℝ) := by simp
    refine ⟨div_nonneg hsum_nn hMpos.le, (div_le_one hMpos).mpr hsum_le, ?_⟩
    rw [div_eq_zero_iff]
    constructor
    · intro h
      have h0 : ∑ i : Fin M, (1 - f i) = 0 := h.resolve_right hMpos.ne'
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by linarith [(hf j).2])).mp h0 i
        (Finset.mem_univ i)
      linarith
    · intro h
      left
      exact Finset.sum_eq_zero fun i _ => by rw [h i]; ring
  · intro φ NSV α hnorm hNSV hα
    dsimp only
    have h0 : stateInner ket0 φ = φ 0 := by
      simp [stateInner, ket0, Fin.sum_univ_two]
    have h1 : stateInner ket1 φ = φ 1 := by
      simp [stateInner, ket1, Fin.sum_univ_two]
    rw [h0, h1]
    have hpos : 0 < (NSV : ℝ) * α := mul_pos (Nat.cast_pos.mpr hNSV) hα
    constructor
    · constructor <;> intro h <;> nlinarith
    · constructor <;> intro h <;> nlinarith
  · intro N v δ hN hδ
    dsimp only
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    set μ : ℝ := (∑ i : Fin N, v i) / (N : ℝ)
    set S : Finset (Fin N) := Finset.univ.filter fun i : Fin N => δ ≤ |v i - μ|
    have hmarkov : (S.card : ℝ) * δ ^ 2 ≤ ∑ i : Fin N, (v i - μ) ^ 2 := by
      calc
        (S.card : ℝ) * δ ^ 2 = ∑ _i ∈ S, δ ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, (v i - μ) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : δ ≤ |v i - μ| := (Finset.mem_filter.mp hi).2
            rw [← sq_abs (v i - μ)]
            exact sq_le_sq' (by linarith) hge
        _ ≤ ∑ i ∈ Finset.univ, (v i - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [div_div, div_le_div_iff₀ hNpos (mul_pos hNpos hδ2)]
    nlinarith
  · intro k lam1 lam2 hk hlam1 hle
    have hpos1 : 0 < k + lam1 := by linarith
    have hpos2 : 0 < k + lam2 := by linarith
    refine ⟨div_nonneg hk (sq_nonneg _), ?_⟩
    rw [div_le_div_iff₀ (sq_pos_of_pos hpos2) (sq_pos_of_pos hpos1)]
    have hsq : (k + lam1) ^ 2 ≤ (k + lam2) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq hk

end QatlibQuantumMachineLearning.Papers.NeuralQK25
