module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# A Steady State Quantum Classifier:
# Repeated Exchange-Collision Channel, Multi-Reservoir Steady Magnetization,
# Two-Input Linear Separability, and Three-Input Nonconvexity Audit

Formalization of the mathematical and open-quantum-dynamics results of:
* Deniz Türkpençe, Tahir Çetin Akıncı, and Serhat Şeker,
  "A steady state quantum classifier",
  arXiv:1810.02261v2 (2019).

Covers:
* **Equations (1)–(4) (§2, pp. 2–3)**:
  - Exact two-qubit exchange-collision propagator `U_{SR}(τ) = exp(-i H_{SR} τ)` for
    `H_{SR} = (h/2)(σ_z^R + σ_z^S) + J(σ_+^R σ_-^S + σ_-^R σ_+^S)` (Eq. (1)): exact unitarity
    `Uᴴ U = 1`, exact single-collision CPTP channel `ℰ_{γ, hτ}(ρ_S) = Tr_R[U (ρ_S ⊗ ρ_R) Uᴴ]`,
    and exact diagonal magnetization update `z' = cos²(Jτ) z + sin²(Jτ) z_R` for any diagonal
    system state and arbitrary Bloch-sphere reservoir state `|ψ_θ⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩`
    with `z_R = cos θ`;
  - Exact `n`-collision geometric convergence `z_n - z_R = (cos²(Jτ))^n (z_0 - z_R)` (quantum
    homogenization, Eqs. (3)–(4)).
* **Equations (5)–(6) & Steady-State Multi-Reservoir Magnetization (§3.1–3.2, pp. 3–6)**:
  - For `N` reservoirs with convex mixing weights `q_i ≥ 0` (`∑ q_i = 1`), exchange angles
    `γ_i = J_i τ`, and reservoir magnetizations `z_i = cos θ_i`, the convex-combination collision
    map `z ↦ (∑ q_i cos² γ_i) z + ∑ q_i sin² γ_i z_i` is a strict contraction whenever
    `S := ∑ q_i sin² γ_i > 0` with unique fixed point `z_ss = (∑ q_i sin² γ_i z_i) / S` and
    geometric convergence `z_n - z_ss = (1 - S)^n (z_0 - z_ss)`.
* **Stationary Readout Decisions & Linear Separability Characterization (§3.1–3.2, Figs. 3–5, Eq. (10))**:
  - **Case 1 (Coupling-space classifier, Figs. 3(a), 4(a))**: for two orthogonal reservoirs
    `|↑⟩` (`z_1 = +1`) and `|↓⟩` (`z_2 = -1`) with equal weights and `J_1 = J/2 + δJ`,
    `J_2 = J/2 - δJ` (`0 ≤ J_1 τ, J_2 τ ≤ π/2`), `z_ss = (sin²(J_1 τ) - sin²(J_2 τ)) / (sin²(J_1 τ) + sin²(J_2 τ))`,
    yielding `z_ss = 0` at `δJ = 0`, `z_ss = +1` at `δJ = J/2`, `z_ss = -1` at `δJ = -J/2`, and
    exact linear decision boundary `z_ss ≥ 0 ↔ δJ ≥ 0 ↔ J_1 ≥ J_2`;
  - **Case 2 (Two-input angle-space classifier, Figs. 3(b)–(c), 4(b))**: for equal couplings
    `J_1 = J_2 = J` (`sin²(Jτ) > 0`), `z_ss = (cos θ_1 + cos θ_2)/2 = cos((θ_1 + θ_2)/2) cos((θ_1 - θ_2)/2)`;
    on `[0, π]²`, this yields the EXACT linear decision boundary `z_ss ≥ 0 ↔ θ_1 + θ_2 ≤ π ↔ φ = π - (θ_1 + θ_2) ≥ 0`;
  - **Three-input angle-space nonconvexity & exact decision boundary (§3.2, Fig. 5(f))**:
    for `N = 3` equal-coupling reservoirs, `z_ss = (cos θ_1 + cos θ_2 + cos θ_3)/3` IS linearly
    separable in Bloch-`z` features `(cos θ_1, cos θ_2, cos θ_3)`, whereas in angle space
    `(θ_1, θ_2, θ_3) ∈ [0, π]³` the stationary decision regions `{z_ss ≥ 0}` and `{z_ss < 0}` are
    NOT linearly separable: `u = (0, 3π/4, 3π/4)` and `v = (3π/4, 0, 3π/4)` both satisfy
    `z_ss < 0`, yet their midpoint `(3π/8, 3π/8, 3π/4)` satisfies `z_ss > 0`!
  - **Uniform preparation error invariance (Eq. (10), p. 9)**: replacing each reservoir state by
    `ρ_ε = (1 - ε)|ψ_θ⟩⟨ψ_θ| + (ε/2) I` (`0 ≤ ε < 1`) scales `z_ss` uniformly by `(1 - ε) > 0`,
    leaving the stationary sign decision unchanged.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SteadyQClass19

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Exact Two-Qubit Exchange Propagator & Single-Collision Channel (Eqs. (1)–(4)) -/

/-- Exact two-qubit unitary propagator `U_{SR}(γ, φ) = exp(-i H_{SR} τ)` for Eq. (1) with
`γ = J τ` and `φ = h τ`, indexed by `(Fin 2 × Fin 2)` = `(system, reservoir)`. -/
noncomputable def exchangeUnitary (γ φ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (0, 0), (0, 0) => Complex.exp (-Complex.I * (φ : ℂ))
    | (1, 1), (1, 1) => Complex.exp (Complex.I * (φ : ℂ))
    | (0, 1), (0, 1) => ((Real.cos γ : ℝ) : ℂ)
    | (1, 0), (1, 0) => ((Real.cos γ : ℝ) : ℂ)
    | (0, 1), (1, 0) => -Complex.I * ((Real.sin γ : ℝ) : ℂ)
    | (1, 0), (0, 1) => -Complex.I * ((Real.sin γ : ℝ) : ℂ)
    | _, _ => 0

/-- Kronecker product `A ⊗ B` on `(Fin 2 × Fin 2)`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Partial trace over the reservoir (second factor) of an operator on `(Fin 2 × Fin 2)`. -/
def trRes (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun s₁ s₂ => ∑ r : Fin 2, M (s₁, r) (s₂, r)

/-- Single-collision CPTP channel Eq. (2)/(4):
`ℰ_{γ, φ}(ρ_S, ρ_R) = Tr_R[U_{SR}(γ, φ) (ρ_S ⊗ ρ_R) U_{SR}(γ, φ)ᴴ]`. -/
noncomputable def collisionChan (γ φ : ℝ)
    (ρ_S ρ_R : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  trRes (exchangeUnitary γ φ * kron2 ρ_S ρ_R * (exchangeUnitary γ φ)ᴴ)

/-- Pure reservoir qubit state `|ψ_θ⟩⟨ψ_θ|` with `|ψ_θ⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩` (`φ = 0`). -/
noncomputable def resState (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ), ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ);
     ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ), ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)]

/-- Diagonal system qubit density matrix with magnetization `z ∈ [-1, 1]`:
`ρ_diag(z) = diag((1 + z)/2, (1 - z)/2)`. -/
noncomputable def diagState (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + z) / 2 : ℝ) : ℂ), 0; 0, (((1 - z) / 2 : ℝ) : ℂ)]

/-- Single-qubit Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **Exact Exchange Unitarity, Single-Collision Magnetization Law, & Homogenization (Eqs. (1)–(4))**:
For any exchange angle `γ = J τ`, frequency phase `φ = h τ`, diagonal system magnetization `z : ℝ`,
and Bloch reservoir angle `θ : ℝ`:
(i) `exchangeUnitary γ φ` is unitary (`Uᴴ U = 1`);
(ii) The reservoir state `resState θ` has unit trace and exact magnetization `Tr(σ_z ρ_R) = cos θ`;
(iii) Applying one collision `collisionChan γ φ (diagState z) (resState θ)` preserves unit trace and
      yields exact output magnetization
      `Tr(σ_z ℰ_{γ, φ}(ρ_diag(z), ρ_R(θ))) = cos²(γ) * z + sin²(γ) * cos θ`;
(iv) Iterating the magnetization recursion `z_{n+1} = cos²(γ) z_n + sin²(γ) z_R` gives the exact
     `n`-collision homogenization identity `z_n - z_R = (cos² γ)^n * (z_0 - z_R)`. -/
theorem eq1_eq4_exchange_collision_and_homogenization (γ φ z θ : ℝ) :
    ((exchangeUnitary γ φ)ᴴ * exchangeUnitary γ φ = 1) ∧
    (Matrix.trace (resState θ) = 1 ∧ (Matrix.trace (pauliZ * resState θ)).re = Real.cos θ) ∧
    (Matrix.trace (collisionChan γ φ (diagState z) (resState θ)) = 1 ∧
     (Matrix.trace (pauliZ * collisionChan γ φ (diagState z) (resState θ))).re =
       (Real.cos γ) ^ 2 * z + (Real.sin γ) ^ 2 * Real.cos θ) ∧
    (∀ (z_0 z_R : ℝ) (n : ℕ),
      (Nat.iterate (fun w => (Real.cos γ) ^ 2 * w + (Real.sin γ) ^ 2 * z_R) n z_0) - z_R =
        ((Real.cos γ) ^ 2) ^ n * (z_0 - z_R)) := by
  have hcs : ((Real.cos γ : ℝ) : ℂ) ^ 2 + ((Real.sin γ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq γ
  have hexp_neg : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) *
      Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
    simp
  have hexp_pos : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  have hunit : (exchangeUnitary γ φ)ᴴ * exchangeUnitary γ φ = 1 := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    fin_cases s₁ <;> fin_cases r₁ <;> fin_cases s₂ <;> fin_cases r₂ <;>
      simp [exchangeUnitary, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · exact hexp_neg
    · linear_combination hcs - (((Real.sin γ : ℝ) : ℂ) ^ 2) * Complex.I_sq
    · ring
    · ring
    · linear_combination hcs - (((Real.sin γ : ℝ) : ℂ) ^ 2) * Complex.I_sq
    · exact hexp_pos
  have hcs_half : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have hcos_dbl : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h.symm
  have hres_tr : Matrix.trace (resState θ) = 1 := by
    simp [resState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hres_z : (Matrix.trace (pauliZ * resState θ)).re = Real.cos θ := by
    simp only [pauliZ, resState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, zero_mul, add_zero, zero_add, neg_mul, Complex.add_re, Complex.neg_re,
      Complex.ofReal_re]
    linarith [hcos_dbl]
  have hexp_neg' : Complex.exp (-Complex.I * (φ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (-Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
    simp
  have hexp_pos' : Complex.exp (Complex.I * (φ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    rw [mul_comm]; exact hexp_pos
  have hdiag00 : (collisionChan γ φ (diagState z) (resState θ)) 0 0 =
      (((Real.cos γ) ^ 2 * ((1 + z) / 2) + (Real.sin γ) ^ 2 * (Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) := by
    simp only [collisionChan, trRes, exchangeUnitary, kron2, diagState, resState,
      Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Complex.star_def, map_zero, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hcsR : ((Real.cos γ : ℝ) : ℂ) ^ 2 + ((Real.sin γ : ℝ) : ℂ) ^ 2 = 1 := hcs
    have hcsH : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast hcs_half
    linear_combination
      ((1 + (z : ℂ)) / 2 * ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2) * (hexp_neg' - hcsR) +
      ((1 + (z : ℂ)) / 2 * ((Real.cos γ : ℝ) : ℂ) ^ 2) * hcsH -
      ((1 - (z : ℂ)) / 2 * ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 * ((Real.sin γ : ℝ) : ℂ) ^ 2) *
        Complex.I_sq
  have hdiag11 : (collisionChan γ φ (diagState z) (resState θ)) 1 1 =
      (((Real.cos γ) ^ 2 * ((1 - z) / 2) + (Real.sin γ) ^ 2 * (Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by
    simp only [collisionChan, trRes, exchangeUnitary, kron2, diagState, resState,
      Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Complex.star_def, map_zero, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hcsR : ((Real.cos γ : ℝ) : ℂ) ^ 2 + ((Real.sin γ : ℝ) : ℂ) ^ 2 = 1 := hcs
    have hcsH : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast hcs_half
    linear_combination
      ((1 - (z : ℂ)) / 2 * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) * (hexp_pos' - hcsR) +
      ((1 - (z : ℂ)) / 2 * ((Real.cos γ : ℝ) : ℂ) ^ 2) * hcsH -
      ((1 + (z : ℂ)) / 2 * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * ((Real.sin γ : ℝ) : ℂ) ^ 2) *
        Complex.I_sq
  have hcol_tr : Matrix.trace (collisionChan γ φ (diagState z) (resState θ)) = 1 := by
    have hsum01 : Matrix.trace (collisionChan γ φ (diagState z) (resState θ)) =
        collisionChan γ φ (diagState z) (resState θ) 0 0 +
        collisionChan γ φ (diagState z) (resState θ) 1 1 := by
      rw [Matrix.trace, Fin.sum_univ_two]; rfl
    rw [hsum01, hdiag00, hdiag11, ← Complex.ofReal_add]
    have hcsR : Real.cos γ ^ 2 + Real.sin γ ^ 2 = 1 := Real.cos_sq_add_sin_sq γ
    have hsumR : (Real.cos γ ^ 2 * ((1 + z) / 2) + Real.sin γ ^ 2 * Real.cos (θ / 2) ^ 2) +
        (Real.cos γ ^ 2 * ((1 - z) / 2) + Real.sin γ ^ 2 * Real.sin (θ / 2) ^ 2) = 1 := by
      nlinarith [hcsR, hcs_half]
    rw [hsumR]; norm_cast
  have hcol_z : (Matrix.trace (pauliZ * collisionChan γ φ (diagState z) (resState θ))).re =
      (Real.cos γ) ^ 2 * z + (Real.sin γ) ^ 2 * Real.cos θ := by
    have htrZ : Matrix.trace (pauliZ * collisionChan γ φ (diagState z) (resState θ)) =
        collisionChan γ φ (diagState z) (resState θ) 0 0 -
        collisionChan γ φ (diagState z) (resState θ) 1 1 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      simp [pauliZ, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [htrZ, hdiag00, hdiag11, ← Complex.ofReal_sub, Complex.ofReal_re]
    nlinarith [hcos_dbl]
  have hiter : ∀ (z_0 z_R : ℝ) (n : ℕ),
      (Nat.iterate (fun w => (Real.cos γ) ^ 2 * w + (Real.sin γ) ^ 2 * z_R) n z_0) - z_R =
        ((Real.cos γ) ^ 2) ^ n * (z_0 - z_R) := by
    intro z_0 z_R n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hcsR : Real.cos γ ^ 2 + Real.sin γ ^ 2 = 1 := Real.cos_sq_add_sin_sq γ
      have hstep : Real.cos γ ^ 2 *
          ((fun w => Real.cos γ ^ 2 * w + Real.sin γ ^ 2 * z_R)^[k] z_0) +
          Real.sin γ ^ 2 * z_R - z_R =
          Real.cos γ ^ 2 * (((fun w => Real.cos γ ^ 2 * w + Real.sin γ ^ 2 * z_R)^[k] z_0) - z_R) := by
        linear_combination z_R * hcsR
      rw [hstep, ih]; ring
  exact ⟨hunit, ⟨hres_tr, hres_z⟩, ⟨hcol_tr, hcol_z⟩, hiter⟩

/-! ## Section 2: Multi-Reservoir Convex Collision Map & Unique Steady State (Eqs. (5)–(6)) -/

/-- One-step magnetization update under the Eq. (5) convex combination of `N` reservoir collision
channels with weights `q : Fin N → ℝ`, exchange angles `γ : Fin N → ℝ`, and reservoir
magnetizations `z_R : Fin N → ℝ`. -/
noncomputable def mixMagStep {N : ℕ} (q γ z_R : Fin N → ℝ) (z : ℝ) : ℝ :=
  (∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2) * z +
    ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * z_R i

/-- Exact steady-state magnetization `z_ss = (∑ q_i sin² γ_i z_i) / (∑ q_i sin² γ_i)`. -/
noncomputable def steadyMag {N : ℕ} (q γ z_R : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * z_R i) /
    (∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2)

/-- **Multi-Reservoir Steady-State Magnetization & Contraction Convergence (Eqs. (5)–(6))**:
For `N` reservoirs with `q_i ≥ 0`, `∑ q_i = 1`, and positive total exchange rate
`S := ∑ q_i sin² γ_i > 0`:
(i) Contraction factor `α := ∑ q_i cos² γ_i = 1 - S` satisfies `0 ≤ α < 1`;
(ii) `steadyMag q γ z_R` is the UNIQUE fixed point of `mixMagStep q γ z_R`;
(iii) Iterating `mixMagStep` `n` times satisfies exact geometric convergence
      `(mixMagStep q γ z_R)^[n] z_0 - steadyMag q γ z_R = (1 - S)^n * (z_0 - steadyMag q γ z_R)`;
(iv) For equal couplings `γ_i = γ_0` with `sin² γ_0 > 0`, `steadyMag` reduces to the exact
     convex combination `∑ q_i z_R i` (and `(1/N) ∑ z_R i` for uniform weights `q_i = 1/N`). -/
theorem eq5_eq6_multi_reservoir_steady_state {N : ℕ} (q γ z_R : Fin N → ℝ)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin N, q i = 1)
    (hS_pos : 0 < ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2) :
    let S := ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2
    let α := ∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2
    (α = 1 - S ∧ 0 ≤ α ∧ α < 1) ∧
    (∀ z : ℝ, mixMagStep q γ z_R z = z ↔ z = steadyMag q γ z_R) ∧
    (∀ (z_0 : ℝ) (n : ℕ),
      (Nat.iterate (mixMagStep q γ z_R) n z_0) - steadyMag q γ z_R =
        (1 - S) ^ n * (z_0 - steadyMag q γ z_R)) ∧
    (∀ γ_0 : ℝ, (∀ i, γ i = γ_0) → steadyMag q γ z_R = ∑ i : Fin N, q i * z_R i) := by
  dsimp only
  have hα_eq : ∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2 =
      1 - ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 := by
    have hsum : ∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2 +
        ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin N,
          q i * (Real.cos (γ i)) ^ 2 + q i * (Real.sin (γ i)) ^ 2 = q i := by
        intro i
        linear_combination q i * Real.cos_sq_add_sin_sq (γ i)
      simp_rw [hterm, hq_sum]
    linarith
  have hα_nn : 0 ≤ ∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq_nn i) (sq_nonneg _)
  have hα_lt : ∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2 < 1 := by linarith
  have hfix : ∀ z : ℝ, mixMagStep q γ z_R z = z ↔ z = steadyMag q γ z_R := by
    intro z
    unfold mixMagStep steadyMag
    rw [hα_eq]
    have hSne : ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 ≠ 0 := ne_of_gt hS_pos
    constructor
    · intro h
      have hmul : (∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2) * z =
          ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * z_R i := by linarith
      exact (eq_div_iff hSne).mpr (by linarith)
    · intro hz
      rw [hz]
      have hmul : (∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2) *
          ((∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * z_R i) /
           (∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2)) =
          ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * z_R i := mul_div_cancel₀ _ hSne
      linarith
  have hconv : ∀ (z_0 : ℝ) (n : ℕ),
      (Nat.iterate (mixMagStep q γ z_R) n z_0) - steadyMag q γ z_R =
        (1 - ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2) ^ n * (z_0 - steadyMag q γ z_R) := by
    intro z_0 n
    have hfp : mixMagStep q γ z_R (steadyMag q γ z_R) = steadyMag q γ z_R :=
      (hfix _).mpr rfl
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hstep : mixMagStep q γ z_R ((mixMagStep q γ z_R)^[k] z_0) - steadyMag q γ z_R =
          (1 - ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2) *
            ((mixMagStep q γ z_R)^[k] z_0 - steadyMag q γ z_R) := by
        have hsub : mixMagStep q γ z_R ((mixMagStep q γ z_R)^[k] z_0) -
            mixMagStep q γ z_R (steadyMag q γ z_R) =
            (∑ i : Fin N, q i * (Real.cos (γ i)) ^ 2) *
              ((mixMagStep q γ z_R)^[k] z_0 - steadyMag q γ z_R) := by
          unfold mixMagStep; ring
        rw [hfp] at hsub
        rw [hsub, hα_eq]
      rw [hstep, ih]; ring
  have heq_coup : ∀ γ_0 : ℝ, (∀ i, γ i = γ_0) → steadyMag q γ z_R = ∑ i : Fin N, q i * z_R i := by
    intro γ_0 hγ
    unfold steadyMag
    simp_rw [hγ]
    have hnum : ∑ i : Fin N, q i * (Real.sin γ_0) ^ 2 * z_R i =
        (Real.sin γ_0) ^ 2 * ∑ i : Fin N, q i * z_R i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hden : ∑ i : Fin N, q i * (Real.sin γ_0) ^ 2 = (Real.sin γ_0) ^ 2 := by
      rw [← Finset.sum_mul, hq_sum, one_mul]
    have hsin_ne : (Real.sin γ_0) ^ 2 ≠ 0 := by
      have hpos : 0 < ∑ i : Fin N, q i * (Real.sin γ_0) ^ 2 := by simpa [hγ] using hS_pos
      rw [hden] at hpos; exact ne_of_gt hpos
    rw [hnum, hden]
    exact mul_div_cancel_left₀ _ hsin_ne
  exact ⟨⟨hα_eq, hα_nn, hα_lt⟩, hfix, hconv, heq_coup⟩

/-! ## Section 3: Stationary Readout Decisions — Coupling Space, 2-Input vs 3-Input Angles, & Noise -/

/-- **Stationary Readout Decision Boundaries & 3-Input Angle Nonconvexity (§3.1–3.2, Figs. 3–5, Eq. (10))**:
(i) **Case 1 (Coupling-space classifier, Figs. 3(a), 4(a))**: for two orthogonal reservoirs
    (`z_1 = 1, z_2 = -1`), equal weights `1/2`, and `γ_1, γ_2 ∈ [0, π/2]` with
    `sin² γ_1 + sin² γ_2 > 0`, `steadyMag` equals
    `(sin² γ_1 - sin² γ_2) / (sin² γ_1 + sin² γ_2)` and satisfies exact linear separability
    `0 ≤ steadyMag ↔ γ_2 ≤ γ_1`;
(ii) **Case 2 (Two-input angle-space classifier, Figs. 3(b)–(c), 4(b))**: for `θ_1, θ_2 ∈ [0, π]`,
     `(cos θ_1 + cos θ_2) / 2 = cos ((θ_1 + θ_2)/2) * cos ((θ_1 - θ_2)/2)`, giving the EXACT linear
     hyperplane decision rule `0 ≤ (cos θ_1 + cos θ_2) / 2 ↔ θ_1 + θ_2 ≤ π`;
(iii) **Three-input angle-space nonconvexity (§3.2, Fig. 5(f) boundary audit)**:
      for `N = 3` equal-coupling reservoirs with `z_ss(θ_1, θ_2, θ_3) = (cos θ_1 + cos θ_2 + cos θ_3)/3`,
      the stationary decision boundary IS linear in `(cos θ_1, cos θ_2, cos θ_3)` but is NOT
      linearly separable in angle space `(θ_1, θ_2, θ_3) ∈ [0, π]³`: the two Class-2 points
      `u = (0, 3π/4, 3π/4)` and `v = (3π/4, 0, 3π/4)` both satisfy `z_ss < 0`, yet their midpoint
      `m = (3π/8, 3π/8, 3π/4)` strictly satisfies `z_ss > 0`;
(iv) **Uniform preparation-error invariance (Eq. (10), p. 9)**: replacing every reservoir
     magnetization `z_i` by `(1 - ε) z_i` (`0 ≤ ε < 1`) yields `steadyMag q γ (fun i => (1 - ε) * z_i) = (1 - ε) * steadyMag q γ z`,
     preserving the exact stationary classification sign `0 ≤ steadyMag`. -/
theorem stationary_readout_decisions_and_3input_nonconvexity :
    (∀ γ_1 γ_2 : ℝ, 0 ≤ γ_1 → γ_1 ≤ Real.pi / 2 → 0 ≤ γ_2 → γ_2 ≤ Real.pi / 2 →
      0 < (Real.sin γ_1) ^ 2 + (Real.sin γ_2) ^ 2 →
      let z_ss := ((Real.sin γ_1) ^ 2 - (Real.sin γ_2) ^ 2) /
                  ((Real.sin γ_1) ^ 2 + (Real.sin γ_2) ^ 2)
      0 ≤ z_ss ↔ γ_2 ≤ γ_1) ∧
    (∀ θ_1 θ_2 : ℝ, 0 ≤ θ_1 → θ_1 ≤ Real.pi → 0 ≤ θ_2 → θ_2 ≤ Real.pi →
      (Real.cos θ_1 + Real.cos θ_2) / 2 =
        Real.cos ((θ_1 + θ_2) / 2) * Real.cos ((θ_1 - θ_2) / 2) ∧
      (0 ≤ (Real.cos θ_1 + Real.cos θ_2) / 2 ↔ θ_1 + θ_2 ≤ Real.pi)) ∧
    ((Real.cos 0 + Real.cos (3 * Real.pi / 4) + Real.cos (3 * Real.pi / 4)) / 3 < 0 ∧
     (Real.cos (3 * Real.pi / 4) + Real.cos 0 + Real.cos (3 * Real.pi / 4)) / 3 < 0 ∧
     0 < (Real.cos (3 * Real.pi / 8) + Real.cos (3 * Real.pi / 8) + Real.cos (3 * Real.pi / 4)) / 3) ∧
    (∀ {N : ℕ} (q γ z_R : Fin N → ℝ) (ε : ℝ), ε < 1 →
      steadyMag q γ (fun i => (1 - ε) * z_R i) = (1 - ε) * steadyMag q γ z_R ∧
      (0 ≤ steadyMag q γ (fun i => (1 - ε) * z_R i) ↔ 0 ≤ steadyMag q γ z_R)) := by
  have hcase1 : ∀ γ_1 γ_2 : ℝ, 0 ≤ γ_1 → γ_1 ≤ Real.pi / 2 → 0 ≤ γ_2 → γ_2 ≤ Real.pi / 2 →
      0 < (Real.sin γ_1) ^ 2 + (Real.sin γ_2) ^ 2 →
      (0 ≤ ((Real.sin γ_1) ^ 2 - (Real.sin γ_2) ^ 2) /
           ((Real.sin γ_1) ^ 2 + (Real.sin γ_2) ^ 2) ↔ γ_2 ≤ γ_1) := by
    intro γ_1 γ_2 h1l h1u h2l h2u hden
    rw [div_nonneg_iff]
    have hiff1 : (0 ≤ Real.sin γ_1 ^ 2 - Real.sin γ_2 ^ 2 ∧ 0 ≤ Real.sin γ_1 ^ 2 + Real.sin γ_2 ^ 2 ∨
        Real.sin γ_1 ^ 2 - Real.sin γ_2 ^ 2 ≤ 0 ∧ Real.sin γ_1 ^ 2 + Real.sin γ_2 ^ 2 ≤ 0) ↔
        Real.sin γ_2 ^ 2 ≤ Real.sin γ_1 ^ 2 := by
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
      · intro h; left; exact ⟨by linarith, le_of_lt hden⟩
    rw [hiff1]
    have hs1 : 0 ≤ Real.sin γ_1 := Real.sin_nonneg_of_nonneg_of_le_pi h1l (by linarith [Real.pi_pos])
    have hs2 : 0 ≤ Real.sin γ_2 := Real.sin_nonneg_of_nonneg_of_le_pi h2l (by linarith [Real.pi_pos])
    have hsq : Real.sin γ_2 ^ 2 ≤ Real.sin γ_1 ^ 2 ↔ Real.sin γ_2 ≤ Real.sin γ_1 := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hsq]
    have hmono := Real.strictMonoOn_sin
    have hmem1 : γ_1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], h1u⟩
    have hmem2 : γ_2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], h2u⟩
    exact hmono.le_iff_le hmem2 hmem1
  have hcase2 : ∀ θ_1 θ_2 : ℝ, 0 ≤ θ_1 → θ_1 ≤ Real.pi → 0 ≤ θ_2 → θ_2 ≤ Real.pi →
      (Real.cos θ_1 + Real.cos θ_2) / 2 =
        Real.cos ((θ_1 + θ_2) / 2) * Real.cos ((θ_1 - θ_2) / 2) ∧
      (0 ≤ (Real.cos θ_1 + Real.cos θ_2) / 2 ↔ θ_1 + θ_2 ≤ Real.pi) := by
    intro θ_1 θ_2 h1l h1u h2l h2u
    have hid : (Real.cos θ_1 + Real.cos θ_2) / 2 =
        Real.cos ((θ_1 + θ_2) / 2) * Real.cos ((θ_1 - θ_2) / 2) := by
      rw [Real.cos_add_cos]; ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have hdiff_lo : -(Real.pi / 2) ≤ (θ_1 - θ_2) / 2 := by linarith
    have hdiff_hi : (θ_1 - θ_2) / 2 ≤ Real.pi / 2 := by linarith
    have hcd_nn : 0 ≤ Real.cos ((θ_1 - θ_2) / 2) := Real.cos_nonneg_of_mem_Icc ⟨hdiff_lo, hdiff_hi⟩
    constructor
    · intro hnn
      by_contra hgt
      push Not at hgt
      -- Since θ_1 + θ_2 > π and θ_1, θ_2 ≤ π, we have |θ_1 - θ_2| < π, so cos((θ_1 - θ_2)/2) > 0
      -- and π/2 < (θ_1 + θ_2)/2 ≤ π, so cos((θ_1 + θ_2)/2) < 0
      have hdiff_strict_lo : -(Real.pi / 2) < (θ_1 - θ_2) / 2 := by linarith
      have hdiff_strict_hi : (θ_1 - θ_2) / 2 < Real.pi / 2 := by linarith
      have hcd_pos : 0 < Real.cos ((θ_1 - θ_2) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨hdiff_strict_lo, hdiff_strict_hi⟩
      have hsum_neg : Real.cos ((θ_1 + θ_2) / 2) < 0 := by
        have hgt' : Real.pi / 2 < (θ_1 + θ_2) / 2 := by linarith
        have hle' : (θ_1 + θ_2) / 2 ≤ Real.pi := by linarith
        have hanti := Real.strictAntiOn_cos
        have h1 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have h2 : (θ_1 + θ_2) / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, hle'⟩
        have := hanti h1 h2 hgt'
        rwa [Real.cos_pi_div_two] at this
      have hprod_neg : Real.cos ((θ_1 + θ_2) / 2) * Real.cos ((θ_1 - θ_2) / 2) < 0 :=
        mul_neg_of_neg_of_pos hsum_neg hcd_pos
      linarith
    · intro hle
      have hcs_nn : 0 ≤ Real.cos ((θ_1 + θ_2) / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      exact mul_nonneg hcs_nn hcd_nn
  have h3nonconv :
      (Real.cos 0 + Real.cos (3 * Real.pi / 4) + Real.cos (3 * Real.pi / 4)) / 3 < 0 ∧
      (Real.cos (3 * Real.pi / 4) + Real.cos 0 + Real.cos (3 * Real.pi / 4)) / 3 < 0 ∧
      0 < (Real.cos (3 * Real.pi / 8) + Real.cos (3 * Real.pi / 8) + Real.cos (3 * Real.pi / 4)) / 3 := by
    have hcos3pi4 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hu : (Real.cos 0 + Real.cos (3 * Real.pi / 4) + Real.cos (3 * Real.pi / 4)) / 3 < 0 := by
      rw [Real.cos_zero, hcos3pi4]; linarith
    have hv : (Real.cos (3 * Real.pi / 4) + Real.cos 0 + Real.cos (3 * Real.pi / 4)) / 3 < 0 := by
      rw [Real.cos_zero, hcos3pi4]; linarith
    have hmid : 0 < (Real.cos (3 * Real.pi / 8) + Real.cos (3 * Real.pi / 8) +
        Real.cos (3 * Real.pi / 4)) / 3 := by
      have hdbl : Real.cos (3 * Real.pi / 4) = 2 * (Real.cos (3 * Real.pi / 8)) ^ 2 - 1 := by
        have h := Real.cos_two_mul (3 * Real.pi / 8)
        rw [show 2 * (3 * Real.pi / 8) = 3 * Real.pi / 4 by ring] at h
        exact h
      have hcos38_pos : 0 < Real.cos (3 * Real.pi / 8) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsq_gt : (Real.sqrt 2 / 4) ^ 2 < (Real.cos (3 * Real.pi / 8)) ^ 2 := by
        have h1 : (Real.cos (3 * Real.pi / 8)) ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by
          linarith [hdbl, hcos3pi4]
        have h2 : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by nlinarith [hsq2]
        have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
          have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by nlinarith [hsq2]
          nlinarith [Real.sqrt_nonneg 2]
        linarith
      have hcos38_gt : Real.sqrt 2 / 4 < Real.cos (3 * Real.pi / 8) := by
        nlinarith [Real.sqrt_nonneg 2, hcos38_pos]
      rw [hcos3pi4]; linarith
    exact ⟨hu, hv, hmid⟩
  have hnoise : ∀ {N : ℕ} (q γ z_R : Fin N → ℝ) (ε : ℝ), ε < 1 →
      steadyMag q γ (fun i => (1 - ε) * z_R i) = (1 - ε) * steadyMag q γ z_R ∧
      (0 ≤ steadyMag q γ (fun i => (1 - ε) * z_R i) ↔ 0 ≤ steadyMag q γ z_R) := by
    intro N q γ z_R ε hε
    have heq : steadyMag q γ (fun i => (1 - ε) * z_R i) = (1 - ε) * steadyMag q γ z_R := by
      unfold steadyMag
      have hnum : ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * ((1 - ε) * z_R i) =
          (1 - ε) * ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2 * z_R i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hnum, mul_div_assoc]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hpos : 0 < 1 - ε := by linarith
    exact mul_nonneg_iff_of_pos_left hpos
  exact ⟨hcase1, hcase2, h3nonconv, hnoise⟩

end QatlibQuantumMachineLearning.Papers.SteadyQClass19
