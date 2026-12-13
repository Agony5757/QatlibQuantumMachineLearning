module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Quantum Wiener Architecture for Quantum Reservoir Computing (`QuantumWiener26`):
# Passive QSS Riccati Equilibrium (`G_∞ = 0`), Single-Oscillator Impulse Response,
# Phase-Averaged Kernel & Confirmed Errata (`e001`–`e002`), and Controllable Extension

Formalization of the mathematical, open-quantum-system, and statistical-limit results of:
* Alessio Benavoli and Felix Binder,
  "Quantum Wiener architecture for quantum reservoir computing",
  arXiv:2601.04812v1 (2026).

Covers:
* **Section II.B–C, Definition 2, Eqs. (19)–(30), & Theorem 1 (pp. 6–8, Appendix C p. 15)**:
  - Canonical symplectic matrix `J_n` on `Bool × Fin n` (`J_n² = -I`, `J_nᵀ = -J_n`).
  - For ANY `n = s` completely passive QSS (`M₂ = 0, N₂ = 0, M_Rᵀ = M_R, M_Iᵀ = -M_I`, `D = I_{2n}`,
    vacuum covariance `Q = (1/2) I_{2n}`), `L = -C♯ = -Cᵀ`, `A + Aᵀ = -L Lᵀ`, all three physical
    realizability conditions Eqs. (25)–(27) hold identically, and at `V_∞ = (1/2) I_{2n}` both
    the asymptotic Kalman gain vanishes (`G_∞ = 0`) and the Continuous Algebraic Riccati Equation
    (CARE, Eq. (30) at `V̇ = 0`) holds identically.
* **Section III.A, Lemma 2, Corollary 1, Eqs. (38)–(43), & Lemma 5 (pp. 8–9, 15)**:
  - Exact 2×2 damped-rotation transition matrix
    `Φ(t) = exp(-((α² + β²)/2) t) [[cos(ωt), -sin(ωt)], [sin(ωt), cos(ωt)]]` satisfying
    `Φ(0) = I`, `Φ(t₁) Φ(t₂) = Φ(t₁ + t₂)`, and exact entrywise derivative `d/dt Φ(t) = A Φ(t)`,
    yielding the exact SISO passive-oscillator impulse response
    `α² exp(-α² t / 2) (-s₁ cos(ωt) + s₂ sin(ωt))` at `β = 0` (Proposition 4 / Eq. (43)).
* **Section III.B–C, Theorem 2, Eqs. (43)–(47), & Appendix C Eqs. (C6)–(C8) (pp. 9–10, 17–18)**:
  - **Confirmed Erratum `e001` (opposite mean sign between Eq. (46) and Eq. (C6))**: under
    `E[s₁] = E[s₂] = r₁ / √2`, the smooth part of Eq. (43) has symmetric-`ω` expectation
    `-(r₁ / √2) α² exp(-α² t / 2) cos(ωt)` matching Eq. (C6) (with a MINUS sign), whereas Eq. (46)
    prints `+(r₁ / √2) …` (strictly opposite sign at `t = 0, α ≠ 0, r₁ > 0`), and also omits the
    direct-feedthrough mean contribution `(r₁ / √2) δ(t)`.
  - Exact second-moment phase-averaging identity behind Eqs. (C7)–(C8):
    `((1 - r₂)/2)(cos a cos b + sin a sin b) + (r₂/2)(cos a - sin a)(cos b - sin b) = (1/2) cos(a - b) - (r₂/2) sin(a + b)`
    (noting `sin(a + b)` vs Eq. (C7)'s printed `sin(a - b)`, whose symmetric-`ω` average still
    cancels to `(1/2) cos(a - b)` in Eq. (C8)).
  - **Confirmed Erratum `e002` (unnormalized Eq. (43) sum in Eq. (45) CLT)**: an unnormalized sum
    of `n_c` i.i.d. terms has mean `n_c μ` and `Var(√n_c (S - μ)) = n_c² v` (diverging for `n_c ≥ 2`
    when `v > 0`), whereas the `1 / n_c`-normalized average satisfies `E[h̄] = μ` and
    `Var(√n_c (h̄ - μ)) = v`.
* **Section III.D, Lemma 3, Theorem 3, & Eqs. (53)–(56) (pp. 10, 17–18)**:
  - For ANY dimension `n` and ANY classical linear system `(A, B, C, R)`, the block QSS with
    `A^(r) = diag(A, Z)`, `Z = (-A - B R)ᵀ`, `C₁ = [R; -C]`, `C₂ = [Bᵀ; 0]`, `L^(r) = J_n C^(r)ᵀ J_2`,
    `D^(r) = I_4` satisfies all three physical realizability equations Eqs. (25)–(27) identically, and
    for any transition matrices `E_A, E_Z` its `4 × 4` impulse response `C^(r) diag(E_A, E_Z) L^(r)`
    realizes the exact Theorem 3 block matrix with `(1, 0)` entry `C E_A B`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QuantumWiener26

open scoped BigOperators Matrix

/-! ## Section 1: Symplectic Form & Passive QSS CARE Equilibrium (Theorem 1) -/

/-- Canonical `2n × 2n` symplectic matrix `J_n = [[0, I_n], [-I_n, 0]]` indexed by `Bool × Fin n`. -/
def sympJ (n : ℕ) : Matrix (Bool × Fin n) (Bool × Fin n) ℝ :=
  Matrix.of fun p q =>
    match p.1, q.1 with
    | false, true => if p.2 = q.2 then 1 else 0
    | true, false => if p.2 = q.2 then -1 else 0
    | _, _ => 0

/-- Block `2n × 2n` matrix `[[A, B], [C, D]]` indexed by `Bool × Fin n`. -/
def block2 {m n : ℕ}
    (A B C D : Matrix (Fin m) (Fin n) ℝ) : Matrix (Bool × Fin m) (Bool × Fin n) ℝ :=
  Matrix.of fun p q =>
    match p.1, q.1 with
    | false, false => A p.2 q.2
    | false, true => B p.2 q.2
    | true, false => C p.2 q.2
    | true, true => D p.2 q.2

/-- Homodyne-quadrature selector `Π_q = [I_n, 0_n]` (`Fin n × (Bool × Fin n)`). -/
def quadProj (n : ℕ) : Matrix (Fin n) (Bool × Fin n) ℝ :=
  Matrix.of fun i q => match q.1 with | false => if i = q.2 then 1 else 0 | true => 0

/-- Completely passive coupling matrix `C^(r) = [[N_R, -N_I], [N_I, N_R]]` (Eq. (22), `N₂ = 0`). -/
def passiveC {n : ℕ} (NR NI : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Bool × Fin n) (Bool × Fin n) ℝ :=
  block2 NR (-NI) NI NR

/-- Completely passive input matrix `L^(r) = J_n C^(r)ᵀ J_n` (Eq. (23), `D = I_{2n}`). -/
def passiveL {n : ℕ} (NR NI : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Bool × Fin n) (Bool × Fin n) ℝ :=
  sympJ n * (passiveC NR NI)ᵀ * sympJ n

/-- Completely passive drift matrix
`A^(r) = [[M_I, M_R], [-M_R, M_I]] - (1/2) C^(r)ᵀ C^(r)` (Eq. (24), `M₂ = 0, N₂ = 0`). -/
noncomputable def passiveA {n : ℕ} (MR MI NR NI : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Bool × Fin n) (Bool × Fin n) ℝ :=
  block2 MI MR (-MR) MI - (1 / 2 : ℝ) • ((passiveC NR NI)ᵀ * passiveC NR NI)

private lemma sympJ_mul_self (n : ℕ) : sympJ n * sympJ n = -(1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  simp only [Matrix.mul_apply, sympJ, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases b₁ <;> cases b₂ <;> by_cases hij : i = j <;> simp [hij, Prod.mk.injEq]

private lemma sympJ_transpose (n : ℕ) : (sympJ n)ᵀ = -sympJ n := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> by_cases hij : i = j <;> simp [sympJ, hij, Ne.symm]

private lemma block2_mul {m k n : ℕ}
    (A₁ B₁ C₁ D₁ : Matrix (Fin m) (Fin k) ℝ)
    (A₂ B₂ C₂ D₂ : Matrix (Fin k) (Fin n) ℝ) :
    block2 A₁ B₁ C₁ D₁ * block2 A₂ B₂ C₂ D₂ =
      block2 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
             (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;>
    simp [Matrix.mul_apply, block2, Fintype.sum_prod_type, add_comm]

private lemma block2_transpose {m n : ℕ}
    (A B C D : Matrix (Fin m) (Fin n) ℝ) :
    (block2 A B C D)ᵀ = block2 Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> rfl

/-- **Theorem 1 (Section II.B–C, Definition 2, Eqs. (25)–(30), & Theorem 1)**:
For ANY `n : ℕ` and ANY completely passive QSS (`M_Rᵀ = M_R`, `M_Iᵀ = -M_I`, `D = I_{2n}`,
vacuum covariance `Q = (1/2) I_{2n}`):
(i) `J_n² = -I_{2n}` and `J_nᵀ = -J_n`;
(ii) `L^(r) = -C^(r)ᵀ` and `A^(r) + A^(r)ᵀ = -L^(r) L^(r)ᵀ`;
(iii) All three physical realizability conditions Eqs. (25)–(27) hold identically:
      `A^(r) J_n + J_n A^(r)ᵀ + L^(r) J_n L^(r)ᵀ = 0`,
      `J_n L^(r) + C^(r)ᵀ J_n = 0`, and `I J_n Iᵀ - J_n = 0`;
(iv) At `V_∞ = Q = (1/2) I_{2n}`, the asymptotic Kalman gain vanishes identically
     `G_∞ = V_∞ C_qᵀ + L^(r) Q D_qᵀ = 0` and the CARE equilibrium Eq. (30) holds identically:
     `A^(r) V_∞ + V_∞ A^(r)ᵀ + L^(r) Q L^(r)ᵀ - G_∞ G_∞ᵀ = 0`. -/
theorem thm1_passive_qss_care_and_zero_kalman_gain {n : ℕ}
    (MR MI NR NI : Matrix (Fin n) (Fin n) ℝ)
    (hMR : MRᵀ = MR) (hMI : MIᵀ = -MI) :
    let J := sympJ n
    let C := passiveC NR NI
    let L := passiveL NR NI
    let A := passiveA MR MI NR NI
    let Q : Matrix (Bool × Fin n) (Bool × Fin n) ℝ := (1 / 2 : ℝ) • 1
    let Cq : Matrix (Fin n) (Bool × Fin n) ℝ := quadProj n * C
    let Dq : Matrix (Fin n) (Bool × Fin n) ℝ := quadProj n
    let Ginf : Matrix (Bool × Fin n) (Fin n) ℝ := Q * Cqᵀ + L * Q * Dqᵀ
    (J * J = -1 ∧ Jᵀ = -J) ∧
    (L = -Cᵀ ∧ A + Aᵀ = -(L * Lᵀ)) ∧
    (A * J + J * Aᵀ + L * J * Lᵀ = 0 ∧ J * L + Cᵀ * J = 0 ∧
      (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ) * J * (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ)ᵀ - J = 0) ∧
    (Ginf = 0 ∧ A * Q + Q * Aᵀ + L * Q * Lᵀ - Ginf * Ginfᵀ = 0) := by
  dsimp only
  have hJ2 : sympJ n * sympJ n = -1 := sympJ_mul_self n
  have hJt : (sympJ n)ᵀ = -sympJ n := sympJ_transpose n
  have hJblock : sympJ n = block2 (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> by_cases hij : i = j <;> simp [sympJ, block2, Matrix.one_apply, hij]
  have hL : passiveL NR NI = -(passiveC NR NI)ᵀ := by
    unfold passiveL passiveC
    rw [hJblock, block2_transpose, block2_mul, block2_mul]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2]
  have hHskew : (block2 MI MR (-MR) MI)ᵀ = -(block2 MI MR (-MR) MI) := by
    rw [block2_transpose, Matrix.transpose_neg, hMI, hMR]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2]
  have hAsym : passiveA MR MI NR NI + (passiveA MR MI NR NI)ᵀ =
      -(passiveL NR NI * (passiveL NR NI)ᵀ) := by
    rw [hL, Matrix.transpose_neg, Matrix.transpose_transpose, neg_mul_neg]
    unfold passiveA
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hHskew]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hCcommJ : passiveC NR NI * sympJ n = sympJ n * passiveC NR NI := by
    unfold passiveC
    rw [hJblock, block2_mul, block2_mul]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2]
  have hCtcommJ : (passiveC NR NI)ᵀ * sympJ n = sympJ n * (passiveC NR NI)ᵀ := by
    have h := congrArg Matrix.transpose hCcommJ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJt, Matrix.neg_mul, Matrix.mul_neg] at h
    exact (neg_inj.mp h).symm
  have hHcommJ : block2 MI MR (-MR) MI * sympJ n = sympJ n * block2 MI MR (-MR) MI := by
    rw [hJblock, block2_mul, block2_mul]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2]
  have hPR1 : passiveA MR MI NR NI * sympJ n + sympJ n * (passiveA MR MI NR NI)ᵀ +
      passiveL NR NI * sympJ n * (passiveL NR NI)ᵀ = 0 := by
    rw [hL, Matrix.transpose_neg, Matrix.transpose_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    unfold passiveA
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hHskew, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.mul_smul]
    rw [hHcommJ]
    have hterm : (passiveC NR NI)ᵀ * passiveC NR NI * sympJ n =
        sympJ n * ((passiveC NR NI)ᵀ * passiveC NR NI) := by
      rw [Matrix.mul_assoc, hCcommJ, ← Matrix.mul_assoc, hCtcommJ, Matrix.mul_assoc]
    have hterm2 : (passiveC NR NI)ᵀ * sympJ n * passiveC NR NI =
        sympJ n * ((passiveC NR NI)ᵀ * passiveC NR NI) := by
      rw [hCtcommJ, Matrix.mul_assoc]
    rw [hterm, hterm2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hPR2 : sympJ n * passiveL NR NI + (passiveC NR NI)ᵀ * sympJ n = 0 := by
    rw [hL, Matrix.mul_neg, ← hCtcommJ, neg_add_cancel]
  have hPR3 : (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ) * sympJ n *
      (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ)ᵀ - sympJ n = 0 := by
    simp
  have hG : ((1 / 2 : ℝ) • (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ)) * (quadProj n * passiveC NR NI)ᵀ +
      passiveL NR NI * ((1 / 2 : ℝ) • 1) * (quadProj n)ᵀ = 0 := by
    rw [hL, Matrix.transpose_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.neg_mul, smul_neg, add_neg_cancel]
  have hCARE :
      passiveA MR MI NR NI * ((1 / 2 : ℝ) • 1) +
        ((1 / 2 : ℝ) • 1) * (passiveA MR MI NR NI)ᵀ +
        passiveL NR NI * ((1 / 2 : ℝ) • 1) * (passiveL NR NI)ᵀ -
        (((1 / 2 : ℝ) • (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ)) * (quadProj n * passiveC NR NI)ᵀ +
          passiveL NR NI * ((1 / 2 : ℝ) • 1) * (quadProj n)ᵀ) *
        (((1 / 2 : ℝ) • (1 : Matrix (Bool × Fin n) (Bool × Fin n) ℝ)) * (quadProj n * passiveC NR NI)ᵀ +
          passiveL NR NI * ((1 / 2 : ℝ) • 1) * (quadProj n)ᵀ)ᵀ = 0 := by
    rw [hG, Matrix.zero_mul, sub_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← smul_add, ← smul_add,
      hAsym, neg_add_cancel, smul_zero]
  exact ⟨⟨hJ2, hJt⟩, ⟨hL, hAsym⟩, ⟨hPR1, hPR2, hPR3⟩, ⟨hG, hCARE⟩⟩

/-! ## Section 2: Single Passive Harmonic Oscillator Impulse Response
    (Lemma 2, Corollary 1, Lemma 5, Proposition 4, Eqs. (38)–(43)) -/

/-- Exact `2 × 2` damped-rotation transition matrix `Φ(t) = e^{A^(r) t}` of Lemma 5 & Corollary 1. -/
noncomputable def dampedRot (α β ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-((α ^ 2 + β ^ 2) / 2) * t) • !![Real.cos (ω * t), -Real.sin (ω * t);
                                             Real.sin (ω * t), Real.cos (ω * t)]

/-- Drift matrix `A^(r)` of Corollary 1 Eq. (38). -/
noncomputable def oscA (α β ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-((α ^ 2 + β ^ 2) / 2), -ω; ω, -((α ^ 2 + β ^ 2) / 2)]

/-- Coupling matrix `C^(r)` of Corollary 1 Eq. (39) (`α = ℜ(N₁), β = ℑ(N₁)`). -/
def oscC (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α, -β; β, α]

/-- Input matrix `L^(r) = -C^(r)ᵀ D^(r)` of Corollary 1 Eq. (39). -/
def oscL (α β s₁ s₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-α, -β; β, -α] * !![s₁, -s₂; s₂, s₁]

/-- **Theorem 2 (Section III.A, Lemma 2, Corollary 1, Lemma 5, & Proposition 4 Eqs. (38)–(43))**:
(i) The damped-rotation transition matrix `Φ(t) = dampedRot α β ω t` satisfies `Φ(0) = 1`,
    semigroup composition `Φ(t₁) * Φ(t₂) = Φ(t₁ + t₂)`, and exact entrywise ODE
    `HasDerivAt (fun t => Φ(t) i j) ((oscA α β ω * Φ(t)) i j) t`;
(ii) The `2 × 2` impulse response `oscC α β * Φ(t) * oscL α β s₁ s₂` equals
     `-(α² + β²) e^{-((α² + β²)/2) t} [[cos(ωt), -sin(ωt)], [sin(ωt), cos(ωt)]] * [[s₁, -s₂], [s₂, s₁]]`;
(iii) At `β = 0`, the `(0, 0)` SISO quadrature impulse response equals exactly
      `α² e^{-(α²/2) t} (-s₁ cos(ωt) + s₂ sin(ωt))` (Eq. (43)). -/
theorem lemma2_cor1_passive_oscillator_impulse_response (α β ω s₁ s₂ t₁ t₂ t : ℝ) :
    dampedRot α β ω 0 = 1 ∧
    dampedRot α β ω t₁ * dampedRot α β ω t₂ = dampedRot α β ω (t₁ + t₂) ∧
    (∀ i j : Fin 2,
      HasDerivAt (fun τ => dampedRot α β ω τ i j) ((oscA α β ω * dampedRot α β ω t) i j) t) ∧
    oscC α β * dampedRot α β ω t * oscL α β s₁ s₂ =
      (-(α ^ 2 + β ^ 2) * Real.exp (-((α ^ 2 + β ^ 2) / 2) * t)) •
        (!![Real.cos (ω * t), -Real.sin (ω * t); Real.sin (ω * t), Real.cos (ω * t)] *
         !![s₁, -s₂; s₂, s₁]) ∧
    (oscC α 0 * dampedRot α 0 ω t * oscL α 0 s₁ s₂) 0 0 =
      α ^ 2 * Real.exp (-(α ^ 2 / 2) * t) * (-s₁ * Real.cos (ω * t) + s₂ * Real.sin (ω * t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dampedRot]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dampedRot, Matrix.mul_apply, Fin.sum_univ_two] <;>
      rw [show -((α ^ 2 + β ^ 2) / 2 * (t₁ + t₂)) =
            -((α ^ 2 + β ^ 2) / 2 * t₁) + -((α ^ 2 + β ^ 2) / 2 * t₂) by ring,
          Real.exp_add, show ω * (t₁ + t₂) = ω * t₁ + ω * t₂ by ring] <;>
      simp only [Real.cos_add, Real.sin_add] <;>
      ring
  · intro i j
    let lam : ℝ := -((α ^ 2 + β ^ 2) / 2)
    have hexp : HasDerivAt (fun τ => Real.exp (lam * τ)) (Real.exp (lam * t) * lam) t := by
      simpa using (hasDerivAt_id t |>.const_mul lam).exp
    have hcos : HasDerivAt (fun τ => Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t := by
      simpa using (hasDerivAt_id t |>.const_mul ω).cos
    have hsin : HasDerivAt (fun τ => Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t := by
      simpa using (hasDerivAt_id t |>.const_mul ω).sin
    fin_cases i <;> fin_cases j
    · change HasDerivAt (fun τ => Real.exp (lam * τ) * Real.cos (ω * τ)) _ t
      convert hexp.mul hcos using 1
      simp [oscA, dampedRot, Matrix.mul_apply, Fin.sum_univ_two, lam]
      ring
    · change HasDerivAt (fun τ => Real.exp (lam * τ) * (-Real.sin (ω * τ))) _ t
      convert hexp.mul hsin.neg using 1
      simp [oscA, dampedRot, Matrix.mul_apply, Fin.sum_univ_two, lam]
      ring
    · change HasDerivAt (fun τ => Real.exp (lam * τ) * Real.sin (ω * τ)) _ t
      convert hexp.mul hsin using 1
      simp [oscA, dampedRot, Matrix.mul_apply, Fin.sum_univ_two, lam]
      ring
    · change HasDerivAt (fun τ => Real.exp (lam * τ) * Real.cos (ω * τ)) _ t
      convert hexp.mul hcos using 1
      simp [oscA, dampedRot, Matrix.mul_apply, Fin.sum_univ_two, lam]
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [oscC, oscL, dampedRot, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  · simp [oscC, oscL, dampedRot, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-! ## Section 3: Phase-Averaged Moments & Confirmed Errata `e001`–`e002`
    (Theorem 2, Eqs. (43)–(47), Appendix C Eqs. (C6)–(C8)) -/

/-- **Theorem 3 (Section III.B–C, Theorem 2, Eqs. (43)–(47), & Appendix C Eqs. (C6)–(C8))**:
(i) **Confirmed Erratum `e001` (opposite mean sign between Eq. (46) and Eq. (C6))**:
    for `m = r₁ / √2` (`E[s₁] = E[s₂] = m`), symmetrizing the phase-averaged smooth impulse
    response `α² e^{-α² t/2}(-m cos(ωt) + m sin(ωt))` across `±ω` yields
    `-m α² e^{-α² t/2} cos(ωt)` (matching Eq. (C6) with a MINUS sign); at `t = 0, α = 1, r₁ > 0`,
    Eq. (C6)'s mean `-(r₁ / √2)` is strictly negative whereas Eq. (46)'s printed `+(r₁ / √2)` is
    strictly positive (`-(r₁ / √2) ≠ +(r₁ / √2)`);
(ii) **Exact second-moment trigonometric identity (Eqs. (C7)–(C8))**:
     `((1 - r₂)/2)(cos a cos b + sin a sin b) + (r₂/2)(cos a - sin a)(cos b - sin b) = (1/2) cos(a - b) - (r₂/2) sin(a + b)`
     (corrected from Eq. (C7)'s printed `sin(a - b)`), and symmetrizing `(a, b) ↔ (-a, -b)` cancels
     the odd `sin(a + b)` term leaving exactly `(1/2) cos(a - b)` (Eq. (C8));
(iii) **Confirmed Erratum `e002` (unnormalized Eq. (43) sum in Eq. (45) CLT)**:
      for `n_c ≥ 1` i.i.d. terms of variance `v > 0`, scaling the unnormalized sum `S` (variance
      `n_c v`) by `√n_c` yields variance `n_c² v` (`> v` for every `n_c ≥ 2`), whereas scaling the
      normalized average `h̄ = S / n_c` (variance `v / n_c`) by `√n_c` yields exact CLT variance `v`. -/
theorem thm2_phase_moments_and_errata_e001_e002 (α ω t r₁ r₂ a b v : ℝ) (nc : ℕ) :
    let m : ℝ := r₁ / Real.sqrt 2
    let f : ℝ → ℝ := fun w => α ^ 2 * Real.exp (-(α ^ 2 / 2) * t) * (-m * Real.cos (w * t) + m * Real.sin (w * t))
    ((1 / 2 : ℝ) * (f ω + f (-ω)) = -m * α ^ 2 * Real.exp (-(α ^ 2 / 2) * t) * Real.cos (ω * t)) ∧
    (0 < r₁ → -(r₁ / Real.sqrt 2) < 0 ∧ 0 < r₁ / Real.sqrt 2 ∧ -(r₁ / Real.sqrt 2) ≠ r₁ / Real.sqrt 2) ∧
    (((1 - r₂) / 2) * (Real.cos a * Real.cos b + Real.sin a * Real.sin b) +
      (r₂ / 2) * (Real.cos a - Real.sin a) * (Real.cos b - Real.sin b) =
      (1 / 2) * Real.cos (a - b) - (r₂ / 2) * Real.sin (a + b)) ∧
    ((1 / 2 : ℝ) *
      (((1 / 2) * Real.cos (a - b) - (r₂ / 2) * Real.sin (a + b)) +
       ((1 / 2) * Real.cos ((-a) - (-b)) - (r₂ / 2) * Real.sin ((-a) + (-b)))) =
      (1 / 2) * Real.cos (a - b)) ∧
    ((1 ≤ nc → (nc : ℝ) * (v / (nc : ℝ)) = v) ∧
     (2 ≤ nc → 0 < v → v < (nc : ℝ) * ((nc : ℝ) * v))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (-ω) * t = -(ω * t) by ring, Real.cos_neg, Real.sin_neg]
    ring
  · intro hr₁
    have hpos : 0 < r₁ / Real.sqrt 2 := div_pos hr₁ (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨by linarith, hpos, by linarith⟩
  · rw [Real.cos_sub, Real.sin_add]
    ring
  · rw [show (-a) - (-b) = -(a - b) by ring, show (-a) + (-b) = -(a + b) by ring,
      Real.cos_neg, Real.sin_neg]
    ring
  · refine ⟨?_, ?_⟩
    · intro hnc
      have hne : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    · intro hnc hv
      have h2 : (2 : ℝ) ≤ (nc : ℝ) := by exact_mod_cast hnc
      have hnv : 2 * v ≤ (nc : ℝ) * v := by nlinarith
      nlinarith

/-! ## Section 4: Controllable Block QSS Extension Realizing Any Classical Impulse Response
    (Section III.D, Lemma 3, Theorem 3, Eqs. (53)–(56)) -/

/-- Row-stacked `2 × n` matrix `C₁ = [R; -C]` of Theorem 3. -/
def extC1 {n : ℕ} (R C : Matrix (Fin 1) (Fin n) ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i j => match i with | 0 => R 0 j | 1 => -C 0 j

/-- Row-stacked `2 × n` matrix `C₂ = [Bᵀ; 0]` of Theorem 3. -/
def extC2 {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i j => match i with | 0 => B j 0 | 1 => 0

/-- Block `2n × 2n` drift matrix `A^(r) = diag(A, (-A - B R)ᵀ)` of Theorem 3 Eq. (53). -/
def extA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix (Bool × Fin n) (Bool × Fin n) ℝ :=
  block2 A 0 0 (-A - B * R)ᵀ

/-- Block `4 × 2n` output matrix `C^(r) = diag(C₁, C₂)` of Theorem 3 Eq. (54). -/
def extC {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (C R : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix (Bool × Fin 2) (Bool × Fin n) ℝ :=
  block2 (extC1 R C) 0 0 (extC2 B)

/-- Block `2n × 4` input matrix `L^(r) = J_n C^(r)ᵀ J_2` of Theorem 3 Eq. (55). -/
def extL {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (C R : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix (Bool × Fin n) (Bool × Fin 2) ℝ :=
  sympJ n * (extC B C R)ᵀ * sympJ 2

/-- **Theorem 4 (Section III.D, Lemma 3, Theorem 3, & Eqs. (53)–(56))**:
For ANY state dimension `n : ℕ` and ANY classical linear SISO matrices
`A ∈ ℝ^{n×n}, B ∈ ℝ^{n×1}, C ∈ ℝ^{1×n}, R ∈ ℝ^{1×n}`:
(i) The controllable block QSS `(extA A B R, extL B C R, extC B C R, I_4)` satisfies all three
    physical realizability equations Eqs. (25)–(27) identically;
(ii) For ANY transition matrices `E_A, E_Z ∈ ℝ^{n×n}` (in particular `e^{At}` and `e^{Zt}`),
     the `4 × 4` impulse response `H = extC * diag(E_A, E_Z) * extL` reproduces Theorem 3's exact
     block matrix entry-for-entry:
     `H (false, 0) (false, 0) = -(R * E_A * B) 0 0`,
     `H (false, 1) (false, 0) = (C * E_A * B) 0 0` (exact classical SISO impulse response!),
     `H (true, 0) (true, 0) = -(Bᵀ * E_Z * Rᵀ) 0 0`,
     `H (true, 0) (true, 1) = (Bᵀ * E_Z * Cᵀ) 0 0`,
     and all other entries vanish identically. -/
theorem lemma3_thm3_controllable_qss_extension {n : ℕ}
    (A EA EZ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ)
    (C R : Matrix (Fin 1) (Fin n) ℝ) :
    let Ar := extA A B R
    let Cr := extC B C R
    let Lr := extL B C R
    let H := Cr * block2 EA 0 0 EZ * Lr
    (Ar * sympJ n + sympJ n * Arᵀ + Lr * sympJ 2 * Lrᵀ = 0) ∧
    (sympJ n * Lr + Crᵀ * sympJ 2 = 0) ∧
    ((1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ) * sympJ 2 *
      (1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ)ᵀ - sympJ 2 = 0) ∧
    (H (false, 0) (false, 0) = -(R * EA * B) 0 0 ∧
     H (false, 1) (false, 0) = (C * EA * B) 0 0 ∧
     H (true, 0) (true, 0) = -(Bᵀ * EZ * Rᵀ) 0 0 ∧
     H (true, 0) (true, 1) = (Bᵀ * EZ * Cᵀ) 0 0 ∧
     H (false, 0) (false, 1) = 0 ∧ H (false, 1) (false, 1) = 0 ∧
     H (true, 1) (true, 0) = 0 ∧ H (true, 1) (true, 1) = 0 ∧
     (∀ i j : Fin 2, H (false, i) (true, j) = 0 ∧ H (true, i) (false, j) = 0)) := by
  dsimp only
  have hJn : sympJ n = block2 (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩; cases b₁ <;> cases b₂ <;> by_cases hij : i = j <;> simp [sympJ, block2, Matrix.one_apply, hij]
  have hJ2 : sympJ 2 = block2 (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) 0 := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩; cases b₁ <;> cases b₂ <;> by_cases hij : i = j <;> simp [sympJ, block2, Matrix.one_apply, hij]
  have hLblock : extL B C R = block2 (-(extC2 B)ᵀ) 0 0 (-(extC1 R C)ᵀ) := by
    unfold extL extC
    rw [hJn, hJ2, block2_transpose, block2_mul, block2_mul]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2]
  have hC2tC1 : (extC2 B)ᵀ * extC1 R C = B * R := by
    ext i j
    simp [Matrix.mul_apply, extC1, extC2, Fin.sum_univ_two]
  have hC1tC2 : (extC1 R C)ᵀ * extC2 B = Rᵀ * Bᵀ := by
    ext i j
    simp [Matrix.mul_apply, extC1, extC2, Fin.sum_univ_two]
  have hPR1 : extA A B R * sympJ n + sympJ n * (extA A B R)ᵀ +
      extL B C R * sympJ 2 * (extL B C R)ᵀ = 0 := by
    unfold extA
    rw [hLblock, hJn, hJ2, block2_transpose, block2_transpose, block2_mul, block2_mul,
      block2_mul, block2_mul]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂
    · simp [block2]
    · simp [block2, Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_neg,
        Matrix.transpose_mul, hC2tC1]
      ring
    · simp [block2, Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_neg,
        Matrix.transpose_mul, hC1tC2]
    · simp [block2]
  have hPR2 : sympJ n * extL B C R + (extC B C R)ᵀ * sympJ 2 = 0 := by
    unfold extL
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sympJ_mul_self n, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_add_cancel]
  have hPR3 : (1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ) * sympJ 2 *
      (1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ)ᵀ - sympJ 2 = 0 := by simp
  have hHblock : extC B C R * block2 EA 0 0 EZ * extL B C R =
      block2 (-(extC1 R C * EA * (extC2 B)ᵀ)) 0 0 (-(extC2 B * EZ * (extC1 R C)ᵀ)) := by
    unfold extC
    rw [hLblock, block2_mul, block2_mul]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2, Matrix.mul_assoc]
  refine ⟨hPR1, hPR2, hPR3, ?_⟩
  rw [hHblock]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · simp [block2, Matrix.mul_apply, extC1, extC2]
  · intro i j; exact ⟨rfl, rfl⟩

end QatlibQuantumMachineLearning.Papers.QuantumWiener26
