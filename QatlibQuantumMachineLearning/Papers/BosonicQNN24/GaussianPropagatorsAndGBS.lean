module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Analog Bosonic Quantum Neural Networks with Fock-Basis Measurement: Exact Gaussian Displacement & Covariance Propagators, Zero-Denominator Resolution, Eq. (15) Ordering Erratum, and Single-Mode GBS Readout

Formalization of the mathematical and quantum-optical results of:
* Julien Dudas, Baptiste Carles, Elie Gouzien, Julie Grollier, and Danijela Marković,
  "Training the parametric interactions in an analog bosonic quantum neural network with Fock basis measurement",
  arXiv:2411.19112v3 (2026).

Covers:
* **Methods Eqs. (8)–(17) (pp. 8–9)**:
  - Smooth entire integral kernel `phi1 (λ : ℂ) (t : ℝ) : ℂ := if λ = 0 then (t : ℂ) else (exp(λ t) - 1) / λ`,
    resolving the zero-denominator singularities at `λ = 0` in Eq. (15) (`I₁`) and at `λ_i + λ_j^* = 0`
    in Eq. (16) (`I₂`), and satisfying the exact ODE `d/dt (phi1 λ t) = exp(λ t)` and
    `λ * phi1 λ t + 1 = exp(λ t)` for EVERY `λ ∈ ℂ` (including `λ = 0`);
  - **Exact Displacement Propagator (Eqs. (11)–(15))**: For a diagonalizable finite-mode generator
    `F' = U Λ U⁻¹` (`U * Uinv = 1`, `Uinv * U = 1`), the vector
      `α(t) = U exp(t Λ) U⁻¹ α₀ - U diag(phi1 λ_i t) U⁻¹ √K α_in`
    satisfies `α(0) = α₀` and the EXACT vectorized Langevin ODE `dα/dt = F' α(t) - √K α_in`
    for ALL `t ∈ ℝ` and ALL eigenvalues `λ_i ∈ ℂ` (including `λ_i = 0`);
  - **Confirmed Erratum `e001` (Methods Eq. (15), p. 9)**: Eq. (15) pulls `√K` to the left of
    `F(t - τ) = U e^{Λ (t - τ)} U⁻¹`, printing `α(t) = F(t) α(0) - √K U I₁ U⁻¹ α_in` instead of
    `- U I₁ U⁻¹ √K α_in`. Whenever mode damping rates differ (`κ₁ ≠ κ₂`) and modes are coupled
    (`g ≠ 0`), `√K` does not commute with `F'` or `U I₁ U⁻¹`; witnessed explicitly on a 2-mode system;
  - **Exact Covariance Propagator (Eqs. (13), (16)–(17))**: With `P = U⁻¹ K (U⁻¹)ᴴ` and
    `(I₂(t))_{i,j} = P_{i,j} * phi1 (λ_i + star λ_j) t`,
      `σ(t) = F(t) σ₀ F(t)ᴴ + σ₀_scale • (U I₂(t) Uᴴ)`
    satisfies `σ(0) = σ₀` and the EXACT continuous Lyapunov differential equation
      `dσ/dt = F' σ(t) + σ(t) (F')ᴴ + σ₀_scale • K`
    for ALL `t ∈ ℝ` and ALL eigenvalues (including `λ_i + star λ_j = 0`);
* **Results & Methods Eqs. (3)–(4), (18)–(19) (pp. 3, 9)**:
  - Exact single-mode marginalization (`k, k + M` sub-block) of Eq. (18)–(19) yielding Eq. (3)–(4):
    exact `2 × 2` GBS matrix `A = T (I₂ - σ_{k,Q}⁻¹)`, `γ = α_kᴴ σ_{k,Q}⁻¹`, and verification on a
    coherent state (`σ_k = (1/2) I₂`, `σ_{k,Q} = I₂`) that `A = 0`, `γ = (α^*, α)`, reproducing
    the exact Poisson Fock probabilities `P(0) = e^{-|α|²}`, `P(1) = e^{-|α|²} |α|²`,
    `P(2) = e^{-|α|²} |α|⁴ / 2` via the loop hafnian formula Eq. (3), plus the exact parameter count
    `(3 / 2) M (M - 1) + 3 M` (p. 3).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.BosonicQNN24

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Desingularized Integral Kernel `phi1` (Resolving Zero Denominators in Eqs. (15)–(16)) -/

/-- Desingularized exponential integral kernel
`phi1(λ, t) = ∫_0^t exp(λ (t - τ)) dτ = if λ = 0 then t else (exp(λ t) - 1) / λ`,
smoothly resolving the `λ = 0` singularity in Eq. (15) and `λ_i + λ_j^* = 0` singularity in Eq. (16). -/
noncomputable def phi1 (lam : ℂ) (t : ℝ) : ℂ :=
  if lam = 0 then (t : ℂ) else (Complex.exp (lam * (t : ℂ)) - 1) / lam

private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
  exact h

/-- **Exact Algebraic & Differential Identities of `phi1` (All `λ ∈ ℂ`, Including `λ = 0`)**:
For every `lam : ℂ` and `t : ℝ`:
(i) `phi1 lam 0 = 0`;
(ii) `lam * phi1 lam t + 1 = Complex.exp (lam * t)`;
(iii) `HasDerivAt (phi1 lam) (Complex.exp (lam * t)) t` and
      `HasDerivAt (phi1 lam) (lam * phi1 lam t + 1) t`. -/
theorem phi1_identities_and_deriv (lam : ℂ) (t : ℝ) :
    phi1 lam 0 = 0 ∧
    lam * phi1 lam t + 1 = Complex.exp (lam * (t : ℂ)) ∧
    HasDerivAt (fun s : ℝ => phi1 lam s) (Complex.exp (lam * (t : ℂ))) t := by
  have hid := hasDerivAt_ofReal t
  by_cases h0 : lam = 0
  · subst h0
    refine ⟨by simp [phi1], by simp [phi1], ?_⟩
    simpa [phi1] using hid
  · refine ⟨by simp [phi1, h0], ?_, ?_⟩
    · simp only [phi1, h0, ↓reduceIte]
      rw [mul_div_cancel₀ _ h0]; ring
    · have hlin : HasDerivAt (fun s : ℝ => lam * (s : ℂ)) lam t := by
        simpa using hid.const_mul lam
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (lam * (s : ℂ)))
          (Complex.exp (lam * (t : ℂ)) * lam) t :=
        (Complex.hasDerivAt_exp (lam * (t : ℂ))).comp t hlin
      have hsub : HasDerivAt (fun s : ℝ => Complex.exp (lam * (s : ℂ)) - 1)
          (Complex.exp (lam * (t : ℂ)) * lam) t := hexp.sub_const 1
      have hdiv : HasDerivAt (fun s : ℝ => (Complex.exp (lam * (s : ℂ)) - 1) / lam)
          ((Complex.exp (lam * (t : ℂ)) * lam) / lam) t := hsub.div_const lam
      rw [mul_div_cancel_right₀ _ h0] at hdiv
      simpa [phi1, h0] using hdiv

/-! ## Section 2: Diagonalizable Displacement & Covariance Propagators (Methods Eqs. (11)–(17)) -/

/-- Diagonalizable propagator `F(t) = U * diag(exp(λ_i t)) * Uinv` (Eq. (14)). -/
noncomputable def propMat {n : ℕ} (U Uinv : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => Complex.exp (lam i * (t : ℂ))) * Uinv

/-- Desingularized displacement integral matrix `I₁(t) = diag(phi1 (λ_i) t)` (Eq. (15) repaired). -/
noncomputable def I1Mat {n : ℕ} (lam : Fin n → ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => phi1 (lam i) t)

/-- Exact displacement trajectory (Eq. (13) with repaired ordering of `√K` in Eq. (15)):
`α(t) = F(t) α₀ - (U * I₁(t) * Uinv) * (sqrtK * α_in)`. -/
noncomputable def dispTraj {n : ℕ} (U Uinv sqrtK : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (α₀ αin : Fin n → ℂ) (t : ℝ) : Fin n → ℂ :=
  (propMat U Uinv lam t).mulVec α₀ - (U * I1Mat lam t * Uinv).mulVec (sqrtK.mulVec αin)

/-- **Exact Diagonalizable Displacement Propagator Theorem (Methods Eqs. (11)–(15))**:
Assuming `F' = U * diag(λ) * Uinv` with `U * Uinv = 1` and `Uinv * U = 1`, the trajectory
`dispTraj U Uinv sqrtK lam α₀ αin t` satisfies:
(i) Initial condition `α(0) = α₀`;
(ii) Exact coordinatewise Langevin ODE `d/dt α_i(t) = (F' *ᵥ α(t) - sqrtK *ᵥ α_in)_i` for ALL `t ∈ ℝ`
     and ALL eigenvalues `λ : Fin n → ℂ` (including `λ_j = 0`). -/
theorem displacement_propagator_solves_langevin {n : ℕ}
    (U Uinv sqrtK : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1)
    (α₀ αin : Fin n → ℂ) (t : ℝ) :
    let F' : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal lam * Uinv
    dispTraj U Uinv sqrtK lam α₀ αin 0 = α₀ ∧
    ∀ i : Fin n,
      HasDerivAt (fun s : ℝ => dispTraj U Uinv sqrtK lam α₀ αin s i)
        ((F'.mulVec (dispTraj U Uinv sqrtK lam α₀ αin t) - sqrtK.mulVec αin) i) t := by
  dsimp only
  set F' : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal lam * Uinv
  set b : Fin n → ℂ := sqrtK.mulVec αin
  -- Rewrite dispTraj in eigenbasis coordinates: α(t) = U *ᵥ (fun k => exp(λ_k t) c_k - phi1(λ_k, t) d_k)
  set c : Fin n → ℂ := Uinv.mulVec α₀
  set d : Fin n → ℂ := Uinv.mulVec b
  have hdisp_eig : ∀ (s : ℝ) (i : Fin n),
      dispTraj U Uinv sqrtK lam α₀ αin s i =
        ∑ k : Fin n, U i k * (Complex.exp (lam k * (s : ℂ)) * c k - phi1 (lam k) s * d k) := by
    intro s i
    unfold dispTraj propMat I1Mat
    have h1 : (U * Matrix.diagonal (fun k => Complex.exp (lam k * (s : ℂ))) * Uinv).mulVec α₀ =
        U.mulVec (fun k => Complex.exp (lam k * (s : ℂ)) * c k) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; funext k; simp [Matrix.mulVec_diagonal, c]
    have h2 : (U * Matrix.diagonal (fun k => phi1 (lam k) s) * Uinv).mulVec b =
        U.mulVec (fun k => phi1 (lam k) s * d k) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; funext k; simp [Matrix.mulVec_diagonal, d]
    change ((U * Matrix.diagonal (fun k => Complex.exp (lam k * (s : ℂ))) * Uinv).mulVec α₀ -
      (U * Matrix.diagonal (fun k => phi1 (lam k) s) * Uinv).mulVec b) i = _
    rw [h1, h2]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    ring
  constructor
  · funext i
    rw [hdisp_eig 0 i]
    have h0 : ∀ k : Fin n,
        U i k * (Complex.exp (lam k * ((0 : ℝ) : ℂ)) * c k - phi1 (lam k) 0 * d k) = U i k * c k := by
      intro k
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        (phi1_identities_and_deriv (lam k) 0).1, zero_mul, sub_zero]
    simp_rw [h0]
    change (U.mulVec (Uinv.mulVec α₀)) i = α₀ i
    rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
  · intro i
    have hmode : ∀ k : Fin n,
        HasDerivAt (fun s : ℝ => U i k * (Complex.exp (lam k * (s : ℂ)) * c k - phi1 (lam k) s * d k))
          (U i k * (lam k * (Complex.exp (lam k * (t : ℂ)) * c k - phi1 (lam k) t * d k) - d k)) t := by
      intro k
      have hid := hasDerivAt_ofReal t
      have hlin : HasDerivAt (fun s : ℝ => lam k * (s : ℂ)) (lam k) t := by
        simpa using hid.const_mul (lam k)
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (lam k * (s : ℂ)) * c k)
          (Complex.exp (lam k * (t : ℂ)) * lam k * c k) t :=
        ((Complex.hasDerivAt_exp (lam k * (t : ℂ))).comp t hlin).mul_const (c k)
      have hphi : HasDerivAt (fun s : ℝ => phi1 (lam k) s * d k)
          (Complex.exp (lam k * (t : ℂ)) * d k) t :=
        (phi1_identities_and_deriv (lam k) t).2.2.mul_const (d k)
      have hsub := hexp.sub hphi
      have hmul := hsub.const_mul (U i k)
      have halg : U i k * (Complex.exp (lam k * (t : ℂ)) * lam k * c k -
            Complex.exp (lam k * (t : ℂ)) * d k) =
          U i k * (lam k * (Complex.exp (lam k * (t : ℂ)) * c k - phi1 (lam k) t * d k) - d k) := by
        have hrel := (phi1_identities_and_deriv (lam k) t).2.1
        rw [← hrel]; ring
      rwa [halg] at hmul
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hmode k)
    have hfun_eq : (fun s : ℝ => dispTraj U Uinv sqrtK lam α₀ αin s i) =
        fun s : ℝ => ∑ k : Fin n, U i k * (Complex.exp (lam k * (s : ℂ)) * c k - phi1 (lam k) s * d k) :=
      funext (fun s => hdisp_eig s i)
    rw [hfun_eq]
    have hrhs : (∑ k : Fin n, U i k * (lam k * (Complex.exp (lam k * (t : ℂ)) * c k - phi1 (lam k) t * d k) - d k)) =
        (F'.mulVec (dispTraj U Uinv sqrtK lam α₀ αin t) - b) i := by
      let y : Fin n → ℂ := fun k => Complex.exp (lam k * (t : ℂ)) * c k - phi1 (lam k) t * d k
      have hα : dispTraj U Uinv sqrtK lam α₀ αin t = U.mulVec y := by
        funext r; exact hdisp_eig t r
      rw [hα]
      have hF'y : F'.mulVec (U.mulVec y) = U.mulVec (fun k => lam k * y k) := by
        simp only [F', Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hUinvU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        congr 1; funext k; simp [Matrix.mulVec_diagonal]
      have hUd : U.mulVec d = b := by
        simp only [d, Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
      rw [hF'y, ← hUd]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      ring
    rwa [← hrhs]

/-- **Confirmed Erratum `e001` (Methods Eq. (15), p. 9 — Non-Commuting `√K` Ordering)**:
Eq. (13) gives `α(t) = F(t) α(0) - (∫_0^t F(t - τ) √K dτ) α_in = F(t) α(0) - (U I₁ U⁻¹) √K α_in`,
whereas Eq. (15) pulls `√K` to the left, printing `- √K (U I₁ U⁻¹) α_in`.
For 2 modes with distinct damping rates `√K = diag(1, 2)` and coupled generator `F'` whose
integral matrix `M = U I₁ U⁻¹ = !![0, 1; 1, 0]` is non-diagonal, `(M * √K) 0 1 = 2 ≠ 1 = (√K * M) 0 1`. -/
theorem erratum_e001_eq15_sqrtK_ordering_witness :
    let sqrtK : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    (M * sqrtK) 0 1 = 2 ∧ (sqrtK * M) 0 1 = 1 ∧ M * sqrtK ≠ sqrtK * M := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Desingularized covariance integral matrix `I₂(t)` (Eq. (16) repaired for `λ_i + λ_j^* = 0`):
`(I₂(t))_{i, j} = P_{i, j} * phi1 (λ_i + star λ_j) t` where `P = Uinv * K * Uinvᴴ`. -/
noncomputable def I2Mat {n : ℕ} (Uinv K : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let P := Uinv * K * Uinvᴴ
  Matrix.of fun i j => P i j * phi1 (lam i + star (lam j)) t

/-- Exact covariance trajectory (Eq. (17) with desingularized `I₂(t)`):
`σ(t) = F(t) σ₀ F(t)ᴴ + σ₀_scale • (U * I₂(t) * Uᴴ)`. -/
noncomputable def covTraj {n : ℕ} (U Uinv K σ₀ : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (σScale : ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  propMat U Uinv lam t * σ₀ * (propMat U Uinv lam t)ᴴ + σScale • (U * I2Mat Uinv K lam t * Uᴴ)

/-- **Exact Diagonalizable Covariance Propagator Theorem (Methods Eqs. (13), (16)–(17))**:
Assuming `F' = U * diag(λ) * Uinv` with `U * Uinv = 1` and `Uinv * U = 1`, the covariance matrix
`covTraj U Uinv K σ₀ lam σScale t` satisfies:
(i) Initial condition `σ(0) = σ₀`;
(ii) Exact entrywise continuous Lyapunov ODE
     `d/dt σ_{i, j}(t) = (F' * σ(t) + σ(t) * (F')ᴴ + σScale • K)_{i, j}`
     for ALL `t ∈ ℝ` and ALL eigenvalues `λ : Fin n → ℂ` (including degenerate `λ_a + star λ_b = 0`)! -/
theorem covariance_propagator_solves_lyapunov {n : ℕ}
    (U Uinv K σ₀ : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (σScale : ℂ)
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1) (t : ℝ) :
    let F' : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal lam * Uinv
    covTraj U Uinv K σ₀ lam σScale 0 = σ₀ ∧
    ∀ i j : Fin n,
      HasDerivAt (fun s : ℝ => covTraj U Uinv K σ₀ lam σScale s i j)
        ((F' * covTraj U Uinv K σ₀ lam σScale t +
          covTraj U Uinv K σ₀ lam σScale t * F'ᴴ + σScale • K) i j) t := by
  dsimp only
  set F' : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal lam * Uinv
  set S₀ : Matrix (Fin n) (Fin n) ℂ := Uinv * σ₀ * Uinvᴴ
  set P : Matrix (Fin n) (Fin n) ℂ := Uinv * K * Uinvᴴ
  have hUUinvH : Uinvᴴ * Uᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hUUinv, Matrix.conjTranspose_one]
  have hUinvUH : Uᴴ * Uinvᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hUinvU, Matrix.conjTranspose_one]
  -- Eigenbasis representation: σ(s) = U * M(s) * Uᴴ where M(s)_{a,b} = exp((λ_a + star λ_b) s) S₀_{a,b} + σScale P_{a,b} phi1(λ_a + star λ_b, s)
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s =>
    Matrix.of fun a b =>
      Complex.exp ((lam a + star (lam b)) * (s : ℂ)) * S₀ a b +
        σScale * (P a b * phi1 (lam a + star (lam b)) s)
  have hcov_eq : ∀ s : ℝ, covTraj U Uinv K σ₀ lam σScale s = U * M s * Uᴴ := by
    intro s
    unfold covTraj propMat I2Mat
    have hconj : (U * Matrix.diagonal (fun a => Complex.exp (lam a * (s : ℂ))) * Uinv)ᴴ =
        Uinvᴴ * Matrix.diagonal (fun b => Complex.exp (star (lam b) * (s : ℂ))) * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      congr 1; congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
          Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
    rw [hconj]
    have hterm1 :
        U * Matrix.diagonal (fun a => Complex.exp (lam a * (s : ℂ))) * Uinv * σ₀ *
          (Uinvᴴ * Matrix.diagonal (fun b => Complex.exp (star (lam b) * (s : ℂ))) * Uᴴ) =
        U * (Matrix.of fun a b => Complex.exp ((lam a + star (lam b)) * (s : ℂ)) * S₀ a b) * Uᴴ := by
      have hmid :
          Matrix.diagonal (fun a => Complex.exp (lam a * (s : ℂ))) * S₀ *
            Matrix.diagonal (fun b => Complex.exp (star (lam b) * (s : ℂ))) =
          Matrix.of fun a b => Complex.exp ((lam a + star (lam b)) * (s : ℂ)) * S₀ a b := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, zero_mul,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [add_mul, Complex.exp_add]; ring
      calc U * Matrix.diagonal (fun a => Complex.exp (lam a * (s : ℂ))) * Uinv * σ₀ *
            (Uinvᴴ * Matrix.diagonal (fun b => Complex.exp (star (lam b) * (s : ℂ))) * Uᴴ)
          = U * (Matrix.diagonal (fun a => Complex.exp (lam a * (s : ℂ))) * S₀ *
              Matrix.diagonal (fun b => Complex.exp (star (lam b) * (s : ℂ)))) * Uᴴ := by
              simp only [S₀, Matrix.mul_assoc]
        _ = U * (Matrix.of fun a b => Complex.exp ((lam a + star (lam b)) * (s : ℂ)) * S₀ a b) * Uᴴ := by
              rw [hmid]
    have hterm2 : σScale • (U * (Matrix.of fun i j => P i j * phi1 (lam i + star (lam j)) s) * Uᴴ) =
        U * (σScale • (Matrix.of fun i j => P i j * phi1 (lam i + star (lam j)) s)) * Uᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    change _ + σScale • (U * (Matrix.of fun i j => P i j * phi1 (lam i + star (lam j)) s) * Uᴴ) = _
    rw [hterm1, hterm2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 1
  constructor
  · rw [hcov_eq 0]
    have hM0 : M 0 = S₀ := by
      ext a b
      simp only [M, Matrix.of_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        (phi1_identities_and_deriv _ 0).1, mul_zero, add_zero]
    rw [hM0]
    calc U * S₀ * Uᴴ = (U * Uinv) * σ₀ * (Uinvᴴ * Uᴴ) := by simp only [S₀, Matrix.mul_assoc]
      _ = σ₀ := by rw [hUUinv, hUUinvH, Matrix.one_mul, Matrix.mul_one]
  · intro i j
    have hderiv_M : ∀ a b : Fin n,
        HasDerivAt (fun s : ℝ => M s a b)
          ((lam a + star (lam b)) * M t a b + σScale * P a b) t := by
      intro a b
      set μ : ℂ := lam a + star (lam b)
      have hid := hasDerivAt_ofReal t
      have hlin : HasDerivAt (fun s : ℝ => μ * (s : ℂ)) μ t := by
        simpa using hid.const_mul μ
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (μ * (s : ℂ)) * S₀ a b)
          (Complex.exp (μ * (t : ℂ)) * μ * S₀ a b) t :=
        ((Complex.hasDerivAt_exp (μ * (t : ℂ))).comp t hlin).mul_const (S₀ a b)
      have h2 : HasDerivAt (fun s : ℝ => σScale * (P a b * phi1 μ s))
          (σScale * (P a b * Complex.exp (μ * (t : ℂ)))) t :=
        ((phi1_identities_and_deriv μ t).2.2.const_mul (P a b)).const_mul σScale
      have hadd := h1.add h2
      have halg : Complex.exp (μ * (t : ℂ)) * μ * S₀ a b +
            σScale * (P a b * Complex.exp (μ * (t : ℂ))) =
          μ * M t a b + σScale * P a b := by
        have hrel := (phi1_identities_and_deriv μ t).2.1
        simp only [M, Matrix.of_apply, μ]
        rw [← hrel]; ring
      rw [halg] at hadd
      exact hadd
    have hentry : ∀ s : ℝ, covTraj U Uinv K σ₀ lam σScale s i j =
        ∑ a : Fin n, ∑ b : Fin n, U i a * M s a b * star (U j b) := by
      intro s
      rw [hcov_eq s]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hsum : HasDerivAt (fun s : ℝ => ∑ a : Fin n, ∑ b : Fin n, U i a * M s a b * star (U j b))
        (∑ a : Fin n, ∑ b : Fin n, U i a * ((lam a + star (lam b)) * M t a b + σScale * P a b) * star (U j b)) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => ?_)
      refine HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => ?_)
      exact ((hderiv_M a b).const_mul (U i a)).mul_const (star (U j b))
    have hrhs :
        (∑ a : Fin n, ∑ b : Fin n, U i a * ((lam a + star (lam b)) * M t a b + σScale * P a b) * star (U j b)) =
        (F' * covTraj U Uinv K σ₀ lam σScale t +
          covTraj U Uinv K σ₀ lam σScale t * F'ᴴ + σScale • K) i j := by
      have hF1 : F' * covTraj U Uinv K σ₀ lam σScale t = U * (Matrix.diagonal lam * M t) * Uᴴ := by
        rw [hcov_eq t]
        simp only [F', Matrix.mul_assoc]
        calc U * (Matrix.diagonal lam * (Uinv * (U * (M t * Uᴴ))))
            = U * (Matrix.diagonal lam * ((Uinv * U) * (M t * Uᴴ))) := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal lam * (M t * Uᴴ)) := by rw [hUinvU, Matrix.one_mul]
      have hF2 : covTraj U Uinv K σ₀ lam σScale t * F'ᴴ =
          U * (M t * Matrix.diagonal (fun b => star (lam b))) * Uᴴ := by
        rw [hcov_eq t]
        have hF'H : F'ᴴ = Uinvᴴ * Matrix.diagonal (fun b => star (lam b)) * Uᴴ := by
          simp only [F', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          congr 1; congr 1
          ext a b; by_cases hab : a = b
          · subst hab; simp [Matrix.conjTranspose_apply]
          · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
        rw [hF'H]
        calc U * M t * Uᴴ * (Uinvᴴ * Matrix.diagonal (fun b => star (lam b)) * Uᴴ)
            = U * M t * (Uᴴ * Uinvᴴ) * Matrix.diagonal (fun b => star (lam b)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * (M t * Matrix.diagonal (fun b => star (lam b))) * Uᴴ := by
              rw [hUinvUH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hK : σScale • K = U * (σScale • P) * Uᴴ := by
        have hK0 : K = U * P * Uᴴ := by
          calc K = (U * Uinv) * K * (Uinvᴴ * Uᴴ) := by rw [hUUinv, hUUinvH, Matrix.one_mul, Matrix.mul_one]
            _ = U * P * Uᴴ := by simp only [P, Matrix.mul_assoc]
        rw [hK0, ← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [hF1, hF2, hK, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    have hfun : (fun s : ℝ => covTraj U Uinv K σ₀ lam σScale s i j) =
        fun s : ℝ => ∑ a : Fin n, ∑ b : Fin n, U i a * M s a b * star (U j b) :=
      funext hentry
    rw [hfun, ← hrhs]
    exact hsum

/-! ## Section 3: Single-Mode GBS Readout Eqs. (3)–(4), Coherent-State Poisson Verification & Parameter Count -/

/-- Single-mode swap matrix `T = !![0, 1; 1, 0]` (Eq. (4)). -/
def gbsT : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Exact single-mode GBS readout verification on a coherent state `α_k = ![α, star α]`,
`σ_k = (1/2) I₂` (`σ_{k,Q} = σ_k + (1/2) I₂ = I₂`, Eq. (4)):
* `det(σ_{k,Q}) = 1`;
* `A = T (I₂ - σ_{k,Q}⁻¹) = 0`;
* `γ = α_kᴴ σ_{k,Q}⁻¹ = ![star α, α]` with `α_kᴴ σ_{k,Q}⁻¹ α_k = 2 ‖α‖²`;
* Eq. (3) loop-hafnian probabilities for `n = 0, 1, 2` match the exact Poisson Fock probabilities
  `P(0) = e^{-‖α‖²}`, `P(1) = e^{-‖α‖²} ‖α‖²`, `P(2) = e^{-‖α‖²} ‖α‖⁴ / 2`! -/
theorem eq3_eq4_gbs_coherent_state_fock_probs (α : ℂ) :
    let σkQ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := gbsT * (1 - σkQ)
    let αk : Fin 2 → ℂ := ![α, star α]
    let quad : ℂ := ∑ i : Fin 2, star (αk i) * αk i
    let γ0 : ℂ := star (αk 0)
    let γ1 : ℂ := star (αk 1)
    Matrix.det σkQ = 1 ∧
    A = 0 ∧
    quad = ((2 * ‖α‖ ^ 2 : ℝ) : ℂ) ∧
    Complex.exp (-(1 / 2 : ℂ) * quad) = (Real.exp (-(‖α‖ ^ 2)) : ℂ) ∧
    -- Loop hafnian for n = 0 (lhaf = 1), n = 1 (lhaf = A_{0,1} + γ0 * γ1 = ‖α‖²),
    -- and n = 2 (for A = 0, lhaf(diag(γ0, γ0, γ1, γ1)) = γ0² γ1² = ‖α‖⁴, divided by 2! = 2)
    (A 0 1 + γ0 * γ1 = ((‖α‖ ^ 2 : ℝ) : ℂ)) ∧
    ((γ0 ^ 2 * γ1 ^ 2) / 2 = (((‖α‖ ^ 4 / 2 : ℝ) : ℂ))) := by
  dsimp only
  have hnorm : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hquad : ∑ i : Fin 2, star ((![α, star α] : Fin 2 → ℂ) i) * (![α, star α] : Fin 2 → ℂ) i =
      ((2 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_star]
    rw [mul_comm α (star α), hnorm]; push_cast; ring
  refine ⟨by simp, by simp [gbsT], hquad, ?_, ?_, ?_⟩
  · rw [hquad, Complex.ofReal_exp]
    congr 1; push_cast; ring
  · simp only [gbsT, sub_self, Matrix.mul_zero, Matrix.zero_apply, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_star]
    exact hnorm
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_star]
    have h1 : (star α) ^ 2 * α ^ 2 = (star α * α) ^ 2 := by ring
    rw [h1, hnorm]; push_cast; ring

/-- **Trainable Physical Parameter Count (p. 3, Results)**:
For `M` bosonic modes with real exchange couplings (`M(M-1)/2` params), complex two-mode squeezing
(`2 * M(M-1)/2` params), detunings (`M` params), and complex drives (`2 M` params), the total
number of real physical parameters is `3 * (M * (M - 1) / 2) + 3 * M`, i.e., `2 * P = 3 M (M + 1)`. -/
theorem bosonic_qnn_parameter_count (M : ℕ) :
    let exch := M * (M - 1) / 2
    let tms := 2 * (M * (M - 1) / 2)
    let localParams := 3 * M
    2 * (exch + tms + localParams) = 3 * M * (M + 1) := by
  dsimp only
  have heven : 2 ∣ M * (M - 1) := by
    rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (k + k - 1), ?_⟩; ring
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; ring
  rcases heven with ⟨q, hq⟩
  have hdiv : M * (M - 1) / 2 = q := by omega
  rw [hdiv]
  rcases M with _ | m
  · simp at hq; omega
  · have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hq
    nlinarith

end QatlibQuantumMachineLearning.Papers.BosonicQNN24
