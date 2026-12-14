module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Circuit-centric quantum classifiers (`CircCentric18`):
# Parametric Gate Unitarity, Analytical CLCU Gradients (Eqs. 12–14), Controlled-Gate Decomposition
# (Observation 2), Hadamard-Test Interference (Observation 3), Code-Block Resource Bounds,
# 4-Qubit Maximally Mixed Marginal Witness, and Unitary Noise Non-Amplification

Formalization of the mathematical, circuit-structural, and resource results of:
* Maria Schuld, Alex Bocharov, Krysta Svore, and Nathan Wiebe,
  "Circuit-centric quantum classifiers", arXiv:1804.00633v1 (2018).

Covers:
* **Section II.B–C, Eqs. (6)–(8) (pp. 5–6)**:
  - Parametric single-qubit unitary `G(α, β, γ, φ)` (Eq. 6): exact unitarity `G† G = I` for all real
    angles, and invariance of Born probabilities under global phase `e^{iφ}`.
  - Exact relation between first-qubit `σ_z` expectation and measurement probabilities: under standard
    `σ_z = diag(+1, -1)`, `p(q_0 = 0) = (1 + ⟨σ_z⟩)/2` and `p(q_0 = 1) = (1 - ⟨σ_z⟩)/2` (noting the
    sign convention against printed Eq. 8, which writes `(E(σ_z) + 1)/2` for `p(q_0 = 1)`).
* **Section III.A–B, Eqs. (9)–(10), Observation 2, & Section IV.E.1 (pp. 6–7 & 11)**:
  - Exact controlled-gate diagonalization identity `C_a(Q D Q†) = (I ⊗ Q) C_a(P(φ)) (I ⊗ Q†) (P(λ) ⊗ I)`
    and diagonal `R_Z` commutation with controlled-phase `C_a(P_b(φ))` underpinning Observation 2,
    together with the `5 n` per-block parameter count and `K n + ∑_k n / gcd(n, r_k)` multi-block gate
    formula (including exact Fig. 4 verification: `n = 8, r = (1, 3)` → `17` 1Q + `16` 2Q gates,
    `3 * 33 + 1 = 100` parameters for `2^8 = 256`-dimensional inputs).
  - Exact 4-qubit strongly entangling example (`n = 4, r = 1`, p. 7): the state
    `|ψ⟩ = (1/2)(|0000⟩ + |0111⟩ + |1001⟩ + |1110⟩)` has reduced density matrix `ρ_{01} = (1/4) I_4`
    (maximally mixed across bipartition `{0,1} | {2,3}`).
* **Section IV.C, Eqs. (12)–(14) & Observation 3 (pp. 9–10)**:
  - Rigorous `HasDerivAt` proofs of the exact classical linear-combination-of-unitaries (CLCU)
    parameter-derivative formulas:
    - `∂_α G(α, β, γ) = G(α + π/2, β, γ)` (Eq. 12);
    - `∂_β G(α, β, γ) = (1/2) G(α, β + π/2, 0) + (1/2) G(α, β + π/2, π)` (Eq. 13);
    - `∂_γ G(α, β, γ) = (1/2) G(α, 0, γ + π/2) + (1/2) G(α, π, γ + π/2)` (Eq. 14);
    - `∂_μ C(G) = (1/2) (C(∂_μ G) - C(-∂_μ G))` for controlled single-qubit gates.
  - Observation 3 (Hadamard test): for any two normalized states `|A⟩, |B⟩`, measuring the ancilla
    after `(H ⊗ I)(|0⟩|A⟩ + |1⟩|B⟩)/√2` yields `p(a = 0) = 1/2 + (1/2) Re⟨A|B⟩`, hence
    `Re⟨A|B⟩ = 2 p(a = 0) - 1`.
* **Section IV.E.3 (pp. 11–12)**:
  - Unitary non-amplification of input and gate noise: for any `L`-gate unitary circuit `U_L ⋯ U_1`,
    input perturbation norm is preserved identically (`‖U ϕ - U ϕ'‖ = ‖ϕ - ϕ'‖`), and layerwise gate
    perturbations accumulate at most additively (`‖U ϕ - U' ϕ'‖ ≤ ‖ϕ - ϕ'‖ + ∑_l ε_l`, giving the
    `4 L δ` bound when each gate has per-gate error `≤ 4 δ`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CircCentric18

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Parametric Single-Qubit Gate `G(α, β, γ)` & CLCU Derivatives (Eqs. 6, 12–14) -/

/-- Parametric single-qubit gate `G(α, β, γ)` from Eq. (6) (discounting global phase `e^{iφ}`). -/
noncomputable def gateG (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * β) * Complex.cos α, Complex.exp (Complex.I * γ) * Complex.sin α;
     -Complex.exp (-Complex.I * γ) * Complex.sin α, Complex.exp (-Complex.I * β) * Complex.cos α]

/-- Controlled single-qubit gate `C(M) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ M` on `Fin 2 × Fin 2` (Eq. 5). -/
def ctrlGate (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 0 then (if p.2 = q.2 then 1 else 0) else M p.2 q.2
    else 0

/-- Single-qubit phase gate `P(θ) = diag(1, e^{iθ})`. -/
noncomputable def phaseGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * θ)]

/-- Axial Z-rotation `R_Z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * (θ / 2)), 0; 0, Complex.exp (Complex.I * (θ / 2))]

/-- Two-qubit Kronecker product `A ⊗ B` indexed by `Fin 2 × Fin 2`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

private lemma conj_exp_I_real (t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
  rw [← Complex.exp_conj]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma conj_exp_neg_I_real (t : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * (t : ℂ)))) = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [← Complex.exp_conj]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma exp_I_mul_neg (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
  rw [← Complex.exp_add]
  simp

private lemma exp_neg_I_mul (t : ℝ) :
    Complex.exp (-(Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  simp

private lemma conj_cos_real (t : ℝ) :
    starRingEnd ℂ (Complex.cos (t : ℂ)) = Complex.cos (t : ℂ) := by
  rw [← Complex.ofReal_cos, Complex.conj_ofReal]

private lemma conj_sin_real (t : ℝ) :
    starRingEnd ℂ (Complex.sin (t : ℂ)) = Complex.sin (t : ℂ) := by
  rw [← Complex.ofReal_sin, Complex.conj_ofReal]

/-- **Theorem 1 (Unitarity of Eq. (6) & Exact CLCU Parameter Derivatives, Eqs. 12–14)**:
For all real angles `α, β, γ, φ`:
(i) `e^{iφ} G(α, β, γ)` is strictly unitary (`(e^{iφ} G)† (e^{iφ} G) = I`);
(ii) Entrywise exact `HasDerivAt` identities for Eqs. (12)–(14):
     - `∂_α G(α, β, γ) = G(α + π / 2, β, γ)`;
     - `∂_β G(α, β, γ) = (1 / 2) • G(α, β + π / 2, 0) + (1 / 2) • G(α, β + π / 2, π)`;
     - `∂_γ G(α, β, γ) = (1 / 2) • G(α, 0, γ + π / 2) + (1 / 2) • G(α, π, γ + π / 2)`;
(iii) Controlled-gate derivative decomposition: for every `2 × 2` matrix `D`,
      `(1 / 2) • (ctrlGate D - ctrlGate (-D))` equals `|1⟩⟨1| ⊗ D`, which is the exact
      derivative `∂_μ C(G)` when `D = ∂_μ G`. -/
theorem gateG_unitary_and_clcu_derivatives (α β γ φ : ℝ) :
    let Gφ := Complex.exp (Complex.I * (φ : ℂ)) • gateG α β γ
    Gφᴴ * Gφ = 1 ∧
    (∀ i j : Fin 2, HasDerivAt (fun a : ℝ => gateG a β γ i j)
      (gateG (α + Real.pi / 2) β γ i j) α) ∧
    (∀ i j : Fin 2, HasDerivAt (fun b : ℝ => gateG α b γ i j)
      (((1 / 2 : ℂ) • gateG α (β + Real.pi / 2) 0 +
        (1 / 2 : ℂ) • gateG α (β + Real.pi / 2) Real.pi) i j) β) ∧
    (∀ i j : Fin 2, HasDerivAt (fun c : ℝ => gateG α β c i j)
      (((1 / 2 : ℂ) • gateG α 0 (γ + Real.pi / 2) +
        (1 / 2 : ℂ) • gateG α Real.pi (γ + Real.pi / 2)) i j) γ) ∧
    (∀ D : Matrix (Fin 2) (Fin 2) ℂ,
      (1 / 2 : ℂ) • (ctrlGate D - ctrlGate (-D)) =
        kron2 !![0, 0; 0, 1] D) := by
  dsimp only
  have hunit : (Complex.exp (Complex.I * (φ : ℂ)) • gateG α β γ)ᴴ *
      (Complex.exp (Complex.I * (φ : ℂ)) • gateG α β γ) = 1 := by
    have hbase : (gateG α β γ)ᴴ * gateG α β γ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gateG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          conj_exp_I_real, conj_exp_neg_I_real, conj_cos_real, conj_sin_real]
      · calc
          Complex.exp (-(Complex.I * ↑β)) * Complex.cos ↑α *
              (Complex.exp (Complex.I * ↑β) * Complex.cos ↑α) +
            Complex.exp (Complex.I * ↑γ) * Complex.sin ↑α *
              (Complex.exp (-(Complex.I * ↑γ)) * Complex.sin ↑α)
            = (Complex.exp (-(Complex.I * ↑β)) * Complex.exp (Complex.I * ↑β)) *
                Complex.cos ↑α ^ 2 +
              (Complex.exp (Complex.I * ↑γ) * Complex.exp (-(Complex.I * ↑γ))) *
                Complex.sin ↑α ^ 2 := by ring
          _ = Complex.cos ↑α ^ 2 + Complex.sin ↑α ^ 2 := by
                rw [exp_neg_I_mul, exp_I_mul_neg]; ring
          _ = 1 := Complex.cos_sq_add_sin_sq _
      · ring
      · ring
      · calc
          Complex.exp (-(Complex.I * ↑γ)) * Complex.sin ↑α *
              (Complex.exp (Complex.I * ↑γ) * Complex.sin ↑α) +
            Complex.exp (Complex.I * ↑β) * Complex.cos ↑α *
              (Complex.exp (-(Complex.I * ↑β)) * Complex.cos ↑α)
            = (Complex.exp (-(Complex.I * ↑γ)) * Complex.exp (Complex.I * ↑γ)) *
                Complex.sin ↑α ^ 2 +
              (Complex.exp (Complex.I * ↑β) * Complex.exp (-(Complex.I * ↑β))) *
                Complex.cos ↑α ^ 2 := by ring
          _ = Complex.sin ↑α ^ 2 + Complex.cos ↑α ^ 2 := by
                rw [exp_neg_I_mul, exp_I_mul_neg]; ring
          _ = 1 := Complex.sin_sq_add_cos_sq _
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hbase]
    change (starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [conj_exp_I_real, exp_neg_I_mul, one_smul]
  have hcos_deriv : ∀ a : ℝ, HasDerivAt (fun x : ℝ => Complex.cos (x : ℂ)) (-Complex.sin (a : ℂ)) a := by
    intro a
    have h1 := (Complex.hasDerivAt_cos (a : ℂ)).comp_ofReal
    simpa using h1
  have hsin_deriv : ∀ a : ℝ, HasDerivAt (fun x : ℝ => Complex.sin (x : ℂ)) (Complex.cos (a : ℂ)) a := by
    intro a
    have h1 := (Complex.hasDerivAt_sin (a : ℂ)).comp_ofReal
    simpa using h1
  have hexp_pos_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t
    have hlin : HasDerivAt (fun z : ℂ => Complex.I * z) (Complex.I * 1) (t : ℂ) :=
      (hasDerivAt_id (t : ℂ)).const_mul Complex.I
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (Complex.I * z))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) (t : ℂ) :=
      ((Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp (t : ℂ) hlin).congr_deriv (by ring)
    exact h1.comp_ofReal
  have hexp_neg_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)))
        (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
    intro t
    have hlin : HasDerivAt (fun z : ℂ => -Complex.I * z) (-Complex.I * 1) (t : ℂ) :=
      (hasDerivAt_id (t : ℂ)).const_mul (-Complex.I)
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-Complex.I * z))
        (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) (t : ℂ) :=
      ((Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp (t : ℂ) hlin).congr_deriv (by ring)
    exact h1.comp_ofReal
  have hexp_I_pi_div_two : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    push_cast
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hexp_neg_I_pi_div_two :
      Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    push_cast
    have : -Complex.I * ((Real.pi : ℂ) / 2) = -(((Real.pi : ℂ) / 2) * Complex.I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp [Complex.inv_I]
  have hexp_I_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hexp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    have : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hda : ∀ i j : Fin 2, HasDerivAt (fun a : ℝ => gateG a β γ i j)
      (gateG (α + Real.pi / 2) β γ i j) α := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [gateG]
    · have h := (hcos_deriv α).const_mul (Complex.exp (Complex.I * (β : ℂ)))
      refine h.congr_deriv ?_
      push_cast
      rw [Complex.cos_add_pi_div_two]
    · have h := (hsin_deriv α).const_mul (Complex.exp (Complex.I * (γ : ℂ)))
      refine h.congr_deriv ?_
      push_cast
      rw [Complex.sin_add_pi_div_two]
    · have h := (hsin_deriv α).const_mul (-Complex.exp (-Complex.I * (γ : ℂ)))
      refine h.congr_deriv ?_
      push_cast
      rw [Complex.sin_add_pi_div_two]
    · have h := (hcos_deriv α).const_mul (Complex.exp (-Complex.I * (β : ℂ)))
      refine h.congr_deriv ?_
      push_cast
      rw [Complex.cos_add_pi_div_two]
  have hdb : ∀ i j : Fin 2, HasDerivAt (fun b : ℝ => gateG α b γ i j)
      (((1 / 2 : ℂ) • gateG α (β + Real.pi / 2) 0 +
        (1 / 2 : ℂ) • gateG α (β + Real.pi / 2) Real.pi) i j) β := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [gateG]
    · have h := (hexp_pos_deriv β).mul_const (Complex.cos (α : ℂ))
      refine h.congr_deriv ?_
      have he : Complex.exp (Complex.I * ((β + Real.pi / 2 : ℝ) : ℂ)) =
          Complex.I * Complex.exp (Complex.I * (β : ℂ)) := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_I_pi_div_two]; ring
      rw [he]; ring
    · have h := hasDerivAt_const β (Complex.exp (Complex.I * (γ : ℂ)) * Complex.sin (α : ℂ))
      refine h.congr_deriv ?_
      rw [mul_zero, Complex.exp_zero, hexp_I_pi]
      ring
    · have h := hasDerivAt_const β (-Complex.exp (-Complex.I * (γ : ℂ)) * Complex.sin (α : ℂ))
      refine h.congr_deriv ?_
      rw [mul_zero, Complex.exp_zero, hexp_neg_I_pi]
      ring
    · have h := (hexp_neg_deriv β).mul_const (Complex.cos (α : ℂ))
      refine h.congr_deriv ?_
      have he : Complex.exp (-Complex.I * ((β + Real.pi / 2 : ℝ) : ℂ)) =
          -Complex.I * Complex.exp (-Complex.I * (β : ℂ)) := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_neg_I_pi_div_two]; ring
      rw [he]; ring
  have hdc : ∀ i j : Fin 2, HasDerivAt (fun c : ℝ => gateG α β c i j)
      (((1 / 2 : ℂ) • gateG α 0 (γ + Real.pi / 2) +
        (1 / 2 : ℂ) • gateG α Real.pi (γ + Real.pi / 2)) i j) γ := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [gateG]
    · have h := hasDerivAt_const γ (Complex.exp (Complex.I * (β : ℂ)) * Complex.cos (α : ℂ))
      refine h.congr_deriv ?_
      rw [mul_zero, Complex.exp_zero, hexp_I_pi]
      ring
    · have h := (hexp_pos_deriv γ).mul_const (Complex.sin (α : ℂ))
      refine h.congr_deriv ?_
      have he : Complex.exp (Complex.I * ((γ + Real.pi / 2 : ℝ) : ℂ)) =
          Complex.I * Complex.exp (Complex.I * (γ : ℂ)) := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_I_pi_div_two]; ring
      rw [he]; ring
    · have h := ((hexp_neg_deriv γ).neg).mul_const (Complex.sin (α : ℂ))
      refine h.congr_deriv ?_
      have he : Complex.exp (-Complex.I * ((γ + Real.pi / 2 : ℝ) : ℂ)) =
          -Complex.I * Complex.exp (-Complex.I * (γ : ℂ)) := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_neg_I_pi_div_two]; ring
      rw [he]; ring
    · have h := hasDerivAt_const γ (Complex.exp (-Complex.I * (β : ℂ)) * Complex.cos (α : ℂ))
      refine h.congr_deriv ?_
      rw [mul_zero, Complex.exp_zero, hexp_neg_I_pi]
      ring
  have hctrl : ∀ D : Matrix (Fin 2) (Fin 2) ℂ,
      (1 / 2 : ℂ) • (ctrlGate D - ctrlGate (-D)) = kron2 !![0, 0; 0, 1] D := by
    intro D
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;>
      simp [ctrlGate, kron2]
    all_goals ring
  exact ⟨hunit, hda, hdb, hdc, hctrl⟩

/-! ## Section 2: Observation 2 Gate Identities, Code-Block Resources & 4-Qubit Marginal -/

/-- Exact gate count for `K` code blocks of ranges `r : Fin K → ℕ` on `n` qubits (§IV.E.1, p. 11). -/
def codeBlockGateCount (n : ℕ) {K : ℕ} (r : Fin K → ℕ) : ℕ :=
  K * n + ∑ k : Fin K, n / Nat.gcd n (r k)

/-- **Theorem 2 (Observation 2 Circuit Identities, Code-Block Resources, & 4-Qubit Strongly
Entangled State, §§III.A–B & IV.E.1)**:
(i) Controlled-gate diagonalization (Observation 2, p. 7): for any `2 × 2` unitary `Q`
    (`Q * Qᴴ = 1`) and real phases `λ, φ`, setting
    `D = diag(e^{iλ}, e^{i(λ + φ)})`, we have the exact `4 × 4` identity
    `C(Q D Qᴴ) = (I ⊗ Q) * C(P(φ)) * (I ⊗ Qᴴ) * (P(λ) ⊗ I)`;
(ii) Diagonal `R_Z` commutation (Observation 2): `R_Z(θ) ⊗ I` and `I ⊗ R_Z(θ)` both commute with
     the controlled phase gate `C(P(φ))`, enabling single-qubit merging down to `5 n` parameters
     per code block (`3 n` single-qubit + `n` controlled-phase + `n` X-rotations);
(iii) Code-block resource count (p. 6 & §IV.E.1 p. 11):
      - `codeBlockGateCount n r ≤ 2 * K * n` (polynomial/linear in `n`, polylogarithmic in `2^n`);
      - Exact Fig. 4 count (`n = 8, K = 2, r = (1, 3)`): `codeBlockGateCount 8 ![1, 3] = 32`,
        plus final readout gate `+ 1 = 33` gates (`17` 1Q + `16` 2Q) and `3 * 33 + 1 = 100`
        parameters for `2 ^ 8 = 256`-dimensional inputs;
(iv) Exact 4-qubit example (§III.A, p. 7): the state
     `|ψ⟩ = (1 / 2) (|0000⟩ + |0111⟩ + |1001⟩ + |1110⟩)` is normalized and its reduced density
     matrix on qubits `{0, 1}` is maximally mixed: `ρ_{01} = (1 / 4) I_4`. -/
theorem observation2_resources_and_entangling_example :
    (∀ (Q : Matrix (Fin 2) (Fin 2) ℂ) (_hQ : Q * Qᴴ = 1) (lam φ : ℝ),
      let D : Matrix (Fin 2) (Fin 2) ℂ :=
        !![Complex.exp (Complex.I * lam), 0; 0, Complex.exp (Complex.I * (lam + φ))]
      ctrlGate (Q * D * Qᴴ) =
        kron2 1 Q * ctrlGate (phaseGate φ) * kron2 1 Qᴴ * kron2 (phaseGate lam) 1) ∧
    (∀ (θ φ : ℝ),
      kron2 (rotZ θ) 1 * ctrlGate (phaseGate φ) = ctrlGate (phaseGate φ) * kron2 (rotZ θ) 1 ∧
      kron2 1 (rotZ θ) * ctrlGate (phaseGate φ) = ctrlGate (phaseGate φ) * kron2 1 (rotZ θ)) ∧
    (∀ (n K : ℕ) (r : Fin K → ℕ), codeBlockGateCount n r ≤ 2 * K * n) ∧
    (codeBlockGateCount 8 ![1, 3] = 32 ∧ 3 * (codeBlockGateCount 8 ![1, 3] + 1) + 1 = 100 ∧
      2 ^ 8 = 256) ∧
    (let ψ : Fin 4 × Fin 4 → ℂ := fun p =>
      if (p = (0, 0) ∨ p = (1, 3) ∨ p = (2, 1) ∨ p = (3, 2)) then (1 / 2 : ℂ) else 0
     (∑ p : Fin 4 × Fin 4, starRingEnd ℂ (ψ p) * ψ p) = 1 ∧
     Matrix.of (fun a b : Fin 4 => ∑ c : Fin 4, ψ (a, c) * starRingEnd ℂ (ψ (b, c))) =
       ((1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ lam φ
    dsimp only
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    have hQQ : ∀ x y : Fin 2, ∑ k : Fin 2, Q x k * starRingEnd ℂ (Q y k) = if x = y then 1 else 0 := by
      intro x y
      have h := congrFun (congrFun hQ x) y
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hexp_sum :
        Complex.exp (Complex.I * ((lam : ℂ) + (φ : ℂ))) =
          Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (lam : ℂ)) := by
      rw [mul_add, Complex.exp_add]; ring
    fin_cases a₁ <;> fin_cases b₁
    · fin_cases b₂
      · simp [ctrlGate, kron2, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        simpa [Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using (hQQ a₂ 0).symm
      · simp [ctrlGate, kron2, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        simpa [Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using (hQQ a₂ 1).symm
    · simp [ctrlGate, kron2, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type]
    · simp [ctrlGate, kron2, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type]
    · fin_cases b₂
      · simp [ctrlGate, kron2, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [hexp_sum]; ring
      · simp [ctrlGate, kron2, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [hexp_sum]; ring
  · intro θ φ
    constructor <;>
    · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        simp [kron2, rotZ, ctrlGate, phaseGate, Matrix.mul_apply, Fintype.sum_prod_type]
      all_goals ring
  · intro n K r
    unfold codeBlockGateCount
    have hsum : ∑ k : Fin K, n / Nat.gcd n (r k) ≤ ∑ _k : Fin K, n :=
      Finset.sum_le_sum fun k _ => Nat.div_le_self n _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have h2 : 2 * K * n = K * n + K * n := by ring
    omega
  · refine ⟨?_, ?_, by norm_num⟩
    · unfold codeBlockGateCount
      decide
    · unfold codeBlockGateCount
      decide
  · dsimp only
    constructor
    · simp [Fintype.sum_prod_type, Fin.sum_univ_four, map_ofNat]
      norm_num
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_four, map_ofNat] <;> norm_num

/-! ## Section 3: Measurement Readout (Eq. 8), Hadamard Test (Obs. 3), & Unitary Noise Bound -/

/-- **Theorem 3 (Readout `σ_z` Identity, Observation 3 Hadamard-Test Formula, & Unitary Noise
Non-Amplification, §§II.C, IV.C, IV.E.3)**:
(i) For any normalized `n`-qubit state `ψ : Fin 2 × ι → ℂ` (first index = readout qubit `q_0`,
    `∑_p ‖ψ p‖^2 = 1`), with standard `σ_z = diag(+1, -1)` on qubit `0`,
    `E(σ_z) = p(q_0 = 0) - p(q_0 = 1)`, hence
    `p(q_0 = 0) = (1 + E(σ_z)) / 2` and `p(q_0 = 1) = (1 - E(σ_z)) / 2`.
(ii) **Observation 3 (Hadamard test, p. 10)**: for any two normalized states `A, B : ι → ℂ`,
     the ancilla-`0` output state `(|A⟩ + |B⟩) / 2` after `(H ⊗ I)(|0⟩|A⟩ + |1⟩|B⟩)/√2` has
     measurement probability `p(a = 0) = 1 / 2 + (1 / 2) Re⟨A|B⟩`, so `Re⟨A|B⟩ = 2 p(a = 0) - 1`.
(iii) **Section IV.E.3 Unitary Noise Non-Amplification (pp. 11–12)**:
      For any sequence of `L` isometries (`U l`, `U' l`) on a normed space with per-gate error
      `∀ l v, ‖U l v - U' l v‖ ≤ ε l * ‖v‖` and input perturbation `‖ϕ - ϕ'‖ ≤ δ₀`, the composed
      output drift satisfies
      `‖U_comp ϕ - U'_comp ϕ'‖ ≤ δ₀ + (∑ l : Fin L, ε l) * ‖ϕ'‖`
      (in particular, `‖U_comp ϕ - U_comp ϕ'‖ = ‖ϕ - ϕ'‖` for pure input noise, and `≤ 4 L δ`
      for unit-norm `ϕ' = ϕ` when each of `L` gates satisfies `ε l ≤ 4 δ`). -/
theorem readout_hadamard_test_and_unitary_noise :
    (∀ {ι : Type*} [Fintype ι] (ψ : Fin 2 × ι → ℂ),
      (∑ p : Fin 2 × ι, ‖ψ p‖ ^ 2) = 1 →
      let p0 := ∑ k : ι, ‖ψ (0, k)‖ ^ 2
      let p1 := ∑ k : ι, ‖ψ (1, k)‖ ^ 2
      let ez := p0 - p1
      p0 = (1 + ez) / 2 ∧ p1 = (1 - ez) / 2) ∧
    (∀ {ι : Type*} [Fintype ι] (A B : ι → ℂ),
      (∑ k : ι, ‖A k‖ ^ 2) = 1 → (∑ k : ι, ‖B k‖ ^ 2) = 1 →
      let pZero := ∑ k : ι, ‖((1 / 2 : ℂ) * (A k + B k))‖ ^ 2
      let reInner := ∑ k : ι, (starRingEnd ℂ (A k) * B k).re
      pZero = 1 / 2 + (1 / 2) * reInner ∧ reInner = 2 * pZero - 1) ∧
    (∀ {E : Type*} [SeminormedAddCommGroup E] (L : ℕ)
      (U U' : Fin L → E → E)
      (_hU_iso : ∀ l x y, ‖U l x - U l y‖ = ‖x - y‖)
      (_hU'_norm : ∀ l x, ‖U' l x‖ = ‖x‖)
      (ε : Fin L → ℝ) (_hgate : ∀ l x, ‖U l x - U' l x‖ ≤ ε l * ‖x‖)
      (ϕ ϕ' : E)
      (applySeq : (n : ℕ) → (Fin n → E → E) → E → E),
      (∀ F x, applySeq 0 F x = x) →
      (∀ n F x, applySeq (n + 1) F x =
        F ⟨n, Nat.lt_succ_self n⟩ (applySeq n (fun i => F i.castSucc) x)) →
      ‖applySeq L U ϕ - applySeq L U ϕ'‖ = ‖ϕ - ϕ'‖ ∧
      ‖applySeq L U ϕ - applySeq L U' ϕ'‖ ≤ ‖ϕ - ϕ'‖ + (∑ l : Fin L, ε l) * ‖ϕ'‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ ψ hnorm
    dsimp only
    have hsplit : (∑ k : ι, ‖ψ (0, k)‖ ^ 2) + (∑ k : ι, ‖ψ (1, k)‖ ^ 2) = 1 := by
      rw [← hnorm, Fintype.sum_prod_type, Fin.sum_univ_two]
    constructor <;> linarith
  · intro ι _ A B hA hB
    dsimp only
    have hterm : ∀ k : ι,
        ‖(1 / 2 : ℂ) * (A k + B k)‖ ^ 2 =
          (1 / 4 : ℝ) * (‖A k‖ ^ 2 + ‖B k‖ ^ 2 + 2 * (starRingEnd ℂ (A k) * B k).re) := by
      intro k
      rw [norm_mul, mul_pow]
      have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
      rw [hhalf]
      congr 1
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq, hsq, hsq]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re]
      ring
    have hp : (∑ k : ι, ‖(1 / 2 : ℂ) * (A k + B k)‖ ^ 2) =
        1 / 2 + (1 / 2) * ∑ k : ι, (starRingEnd ℂ (A k) * B k).re := by
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB]
      ring
    exact ⟨hp, by linarith⟩
  · intro E _ L U U' hU_iso hU'_norm ε hgate ϕ ϕ' applySeq h0 hs
    have hboth : ∀ (n : ℕ) (U U' : Fin n → E → E)
        (_hU_iso : ∀ l x y, ‖U l x - U l y‖ = ‖x - y‖)
        (_hU'_norm : ∀ l x, ‖U' l x‖ = ‖x‖)
        (ε : Fin n → ℝ) (_hgate : ∀ l x, ‖U l x - U' l x‖ ≤ ε l * ‖x‖)
        (ϕ ϕ' : E),
        ‖applySeq n U ϕ - applySeq n U ϕ'‖ = ‖ϕ - ϕ'‖ ∧
        ‖applySeq n U' ϕ'‖ = ‖ϕ'‖ ∧
        ‖applySeq n U ϕ - applySeq n U' ϕ'‖ ≤ ‖ϕ - ϕ'‖ + (∑ l : Fin n, ε l) * ‖ϕ'‖ := by
      intro n
      induction n with
      | zero =>
        intro U U' _ _ ε _ ϕ ϕ'
        rw [h0, h0, h0]
        simp
      | succ n ih =>
        intro U U' hUi hU'n ε hg ϕ ϕ'
        have hsub := ih (fun i => U i.castSucc) (fun i => U' i.castSucc)
          (fun l => hUi l.castSucc) (fun l => hU'n l.castSucc)
          (fun l => ε l.castSucc) (fun l => hg l.castSucc) ϕ ϕ'
        rcases hsub with ⟨hiso_prev, hnorm_prev, hdrift_prev⟩
        rw [hs, hs, hs]
        refine ⟨?_, ?_, ?_⟩
        · rw [hUi ⟨n, Nat.lt_succ_self n⟩, hiso_prev]
        · rw [hU'n ⟨n, Nat.lt_succ_self n⟩, hnorm_prev]
        · let a := applySeq n (fun i => U i.castSucc) ϕ
          let b := applySeq n (fun i => U' i.castSucc) ϕ'
          have htri : ‖U ⟨n, Nat.lt_succ_self n⟩ a - U' ⟨n, Nat.lt_succ_self n⟩ b‖ ≤
              ‖U ⟨n, Nat.lt_succ_self n⟩ a - U ⟨n, Nat.lt_succ_self n⟩ b‖ +
              ‖U ⟨n, Nat.lt_succ_self n⟩ b - U' ⟨n, Nat.lt_succ_self n⟩ b‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have h1 : ‖U ⟨n, Nat.lt_succ_self n⟩ a - U ⟨n, Nat.lt_succ_self n⟩ b‖ = ‖a - b‖ :=
            hUi ⟨n, Nat.lt_succ_self n⟩ a b
          have h2 : ‖U ⟨n, Nat.lt_succ_self n⟩ b - U' ⟨n, Nat.lt_succ_self n⟩ b‖ ≤
              ε ⟨n, Nat.lt_succ_self n⟩ * ‖b‖ := hg ⟨n, Nat.lt_succ_self n⟩ b
          rw [hnorm_prev] at h2
          rw [Fin.sum_univ_castSucc]
          have : (∑ l : Fin n, ε l.castSucc + ε (Fin.last n)) * ‖ϕ'‖ =
              (∑ l : Fin n, ε l.castSucc) * ‖ϕ'‖ + ε ⟨n, Nat.lt_succ_self n⟩ * ‖ϕ'‖ := by
            rw [add_mul]; rfl
          linarith
    have hres := hboth L U U' hU_iso hU'_norm ε hgate ϕ ϕ'
    exact ⟨hres.1, hres.2.2⟩

end QatlibQuantumMachineLearning.Papers.CircCentric18
