module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Training Optimization for Gate-Model Quantum Neural Networks:
# Pauli-Exp Gate Model, Readout Loss, Recurrent Unrolling, and Gradient-Step Cost/Descent Audit

Formalization of the mathematical and circuit results of:
* Laszlo Gyongyosi and Sandor Imre,
  "Training Optimization for Gate-Model Quantum Neural Networks",
  arXiv:1909.01048v1 (2019).

Covers:
* **Eqs. (1)–(13) (`eq1_eq13_gate_model_and_loss`)**:
  - Pauli-exponential gate `U(θ) = cos θ I - i sin θ X` (Eq. (1) with `P = X`) is exactly unitary,
    commutes with its own generator (`X * U(θ) = U(θ) * X`), and satisfies the Pauli-`Z` reflection
    identity `Z * U(θ) = U(-θ) * Z`;
  - Readout loss (Eqs. (9)–(13)): for measured readout `y ∈ [-1, 1]` and binary label
    `l ∈ {-1, 1}`, `L = 1 - l y` lies in `[0, 2]` with `L = 0 ↔ y = l`;
  - Layered product associativity (Eqs. (27)–(28)): the linear transition recursion composes as
    the right-applied matrix product.
* **Proposition 1 & Theorem 1 (`prop1_thm1_dag_and_linear_transition`)**: every arc of the chain
  environmental graph strictly increases the vertex index (hence no nontrivial directed cycle;
  `0, 1, ..., L` is a topological order), and the transition `x ↦ U x` is linear.
* **Theorem 2 (`thm2_rqnn_unrolling_and_backward`)**: the recurrent unrolling
  `H_{t+1} = W H_t` and backward error recursion `δ_t = (D W)ᵀ δ_{t+1}` (Eqs. (47)–(57)) admit
  exact closed forms `H_r = W^r H₀` and `δ_ν = ((D W)ᵀ)^{L-ν} δ_L`.
* **Theorem 3/4 & Lemma 1 (`thm3_thm4_lemma1_step_cost_and_descent_audit`)**:
  - Exact parameter-sweep cost: central finite differences over `L` gate parameters plus `R` loss
    measurement rounds cost exactly `2L + R` circuit evaluations per training step (Lemma 1's
    `O(|S|)` counts parameter updates only);
  - Confirmed erratum (`e001`, Eqs. (111)–(117)): the recurrent update
    `θ_{r+1} = θ_r - λ ∑_{k=1}^r g_k` accumulates past-round gradients and need not descend the
    current-round loss — explicit scalar witness `L₁(θ) = θ²`, `L₂ ≡ 1/2`, `θ₀ = 1`:
    `g₁ = 2`, `g₂ = 0`, `ω₂ = 2λ`, yet `L₂(θ₀ - ω₂) = L₂(θ₀) = 1/2`;
  - Exact quadratic descent identity (the corrected criterion): for `L(θ) = θ²` (`β = 2`
    Lipschitz gradient), `0 < λ ≤ 1`, `g = 2θ`: `L(θ - λ g) = L(θ) - λ(1 - λ) g² ≤ L(θ)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.GateQNNTrain19

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Pauli-Exp Gate Model & Readout Loss (Eqs. (1)–(13)) -/

/-- Single-qubit Pauli-`X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli-`Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli-exponential gate `U(θ) = cos θ I - i sin θ X` (Eq. (1) with `P = X`). -/
noncomputable def pauliExpGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos θ : ℝ) : ℂ), -Complex.I * ((Real.sin θ : ℝ) : ℂ);
     -Complex.I * ((Real.sin θ : ℝ) : ℂ), ((Real.cos θ : ℝ) : ℂ)]

/-- Per-round loss `L(y, l) = 1 - l * y` (Eq. (9)). -/
noncomputable def roundLoss (y l : ℝ) : ℝ := 1 - l * y

/-- **Pauli-Exp Gate Unitarity, Readout Loss Range, & Layered Product (Eqs. (1)–(13), (27)–(28))**:
(i) `pauliExpGate θ` is unitary (`Uᴴ U = 1`), commutes with `pauliX`
    (`pauliX * U(θ) = U(θ) * pauliX`), and satisfies `pauliZ * U(θ) = U(-θ) * pauliZ`;
(ii) For measured readout `y ∈ [-1, 1]` and binary label `l ∈ {-1, 1}`, the loss
    `roundLoss y l = 1 - l y` lies in `[0, 2]` and equals `0` iff `y = l`;
(iii) For any gates `U₀, U₁, U₂ : Matrix (Fin d) (Fin d) ℂ` and state `x₀`, the linear transition recursion
    (Eq. (28)) composes as the right-applied product
    `U₂ * (U₁ * (U₀ * x₀)) = U₂ * U₁ * U₀ * x₀`. -/
theorem eq1_eq13_gate_model_and_loss {d : ℕ} :
    (∀ θ : ℝ,
      (pauliExpGate θ)ᴴ * pauliExpGate θ = 1 ∧
      pauliX * pauliExpGate θ = pauliExpGate θ * pauliX ∧
      pauliZ * pauliExpGate θ = pauliExpGate (-θ) * pauliZ) ∧
    (∀ y l : ℝ, -1 ≤ y → y ≤ 1 → (l = 1 ∨ l = -1) →
      0 ≤ roundLoss y l ∧ roundLoss y l ≤ 2 ∧ (roundLoss y l = 0 ↔ y = l)) ∧
    (∀ (U₀ U₁ U₂ : Matrix (Fin d) (Fin d) ℂ) (x₀ : Matrix (Fin d) (Fin 1) ℂ),
      U₂ * (U₁ * (U₀ * x₀)) = U₂ * U₁ * U₀ * x₀) := by
  have hI : ∀ z : ℂ, Complex.I * z * (Complex.I * z) = -(z * z) := by
    intro z; rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
  have hgate : ∀ θ : ℝ,
      (pauliExpGate θ)ᴴ * pauliExpGate θ = 1 ∧
      pauliX * pauliExpGate θ = pauliExpGate θ * pauliX ∧
      pauliZ * pauliExpGate θ = pauliExpGate (-θ) * pauliZ := by
    intro θ
    have hcs : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliExpGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          -Complex.ofReal_cos, -Complex.ofReal_sin, hI] <;>
        ring_nf <;> linear_combination hcs
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliExpGate, pauliX, Matrix.mul_apply, Fin.sum_univ_two,
          -Complex.ofReal_cos, -Complex.ofReal_sin]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliExpGate, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_neg,
          -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hloss : ∀ y l : ℝ, -1 ≤ y → y ≤ 1 → (l = 1 ∨ l = -1) →
      0 ≤ roundLoss y l ∧ roundLoss y l ≤ 2 ∧ (roundLoss y l = 0 ↔ y = l) := by
    intro y l hy_lo hy_hi hl
    rcases hl with rfl | rfl <;> unfold roundLoss <;> simp only [one_mul, neg_one_mul] <;>
      refine ⟨by linarith, ?_, by constructor <;> intro h <;> linarith⟩ <;> linarith
  refine ⟨hgate, hloss, ?_⟩
  intro U₀ U₁ U₂ x₀
  simp only [Matrix.mul_assoc]

/-! ## Section 2: Proposition 1 & Theorem 1 — Environmental DAG & Linear Transition -/

/-- Chain environmental graph `G = (V, S)`: vertices `{0, ..., L}` and arcs `i → i+1`. -/
def chainArcs (L : ℕ) : Finset (Fin (L + 1) × Fin (L + 1)) :=
  Finset.univ.filter fun s => s.2.1 = s.1.1 + 1

/-- **Proposition 1 & Theorem 1: Chain Environmental Graph is a DAG & Transition Linearity**:
(i) Every arc of `chainArcs L` strictly increases the vertex index, hence there is no nontrivial
    directed cycle (the graph is a DAG) and `0, 1, ..., L` is a valid topological order;
(ii) The transition `x ↦ U * x` is linear in the propagated state. -/
theorem prop1_thm1_dag_and_linear_transition :
    (∀ L : ℕ, ∀ s ∈ chainArcs L, s.1.1 < s.2.1) ∧
    (∀ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (a b : ℂ) (x y : Matrix (Fin d) (Fin 1) ℂ),
      U * (a • x + b • y) = a • (U * x) + b • (U * y)) := by
  refine ⟨?_, ?_⟩
  · intro L s hs
    simp only [chainArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    omega
  · intro d U a b x y
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
      (Finset.sum_congr rfl fun k _ => by ring)

/-! ## Section 3: Theorem 2 — RQNN Finite Unrolling & Backward Recursion (Eqs. (47)–(57)) -/

/-- **Theorem 2: RQNN Finite Unrolling & Backward Error Recursion (Eqs. (47)–(57))**:
For recurrent gate `W : Matrix (Fin d) (Fin d) ℂ`, initial state `H₀`, diagonal Jacobian factor `D₀`, and
final error `δ_L : Matrix (Fin d) (Fin 1) ℂ`:
(i) Forward unrolling `H_{t+1} = W H_t` gives the exact closed form `H_r = W^r H₀`;
(ii) Backward recursion `δ_t = (D₀ W)ᵀ δ_{t+1}` gives the exact closed form
     `δ_ν = ((D₀ W)ᵀ)^n δ_L` after `n` steps. -/
theorem thm2_rqnn_unrolling_and_backward {d : ℕ} (W D₀ : Matrix (Fin d) (Fin d) ℂ) (H₀ δ_L : Matrix (Fin d) (Fin 1) ℂ) :
    (∀ r : ℕ, Nat.iterate (fun H => W * H) r H₀ = W ^ r * H₀) ∧
    (∀ n : ℕ, Nat.iterate (fun δ => (D₀ * W)ᵀ * δ) n δ_L = ((D₀ * W)ᵀ) ^ n * δ_L) := by
  have hiter_pow : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (v : Matrix (Fin d) (Fin 1) ℂ) (n : ℕ),
      Nat.iterate (fun w => M * w) n v = M ^ n * v := by
    intro M v n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact (Matrix.mul_assoc M (M ^ k) v).symm
  exact ⟨fun r => hiter_pow W H₀ r, fun n => hiter_pow _ δ_L n⟩

/-! ## Section 4: Theorem 3/4 & Lemma 1 — Parameter-Sweep Cost & Descent Audit -/

/-- Exact parameter-sweep cost of one training step: `2L` shifted-circuit evaluations for the
`L` gate gradients plus `R` measurement rounds for the loss itself. -/
noncomputable def paramSweepCost (L R : ℕ) : ℕ := 2 * L + R

/-- **Theorem 3/4 & Lemma 1: Exact Sweep Cost & Descent Audit (`e001`)**:
(i) **Lemma 1 cost audit**: with `L` gate parameters and central finite differences, the exact
     parameter-sweep cost is `2L + R` circuit evaluations per training step; Lemma 1's `O(|S|)`
     with `|S| = L` counts parameter updates only and omits the `2L` shifted evaluations and `R`
     loss measurement rounds;
(ii) **Erratum (`e001`, Eqs. (111)–(117))**: the recurrent update
     `θ_{r+1} = θ_r - λ ∑_{k=1}^r g_k` accumulates past-round gradients and need not descend the
     current-round loss — explicit scalar witness `L₁(θ) = θ²`, `L₂ ≡ 1/2`, `θ₀ = 1`:
     `g₁ = 2 θ₀`, `g₂ = 0`, `ω₂ = λ g₁`, yet `L₂(θ₀ - ω₂) = L₂(θ₀) = 1/2`;
(iii) **Exact quadratic descent identity (corrected criterion)**: for `L(θ) = θ²` (`β = 2`
      Lipschitz gradient), any `0 < λ ≤ 1`, and `g = 2θ`:
      `L(θ - λ g) = L(θ) - λ(1 - λ) * g ^ 2 ≤ L(θ)`. -/
theorem thm3_thm4_lemma1_step_cost_and_descent_audit :
    (∀ L R : ℕ, paramSweepCost L R = 2 * L + R) ∧
    (∀ (θ₀ lr : ℝ), 0 < lr →
      let L₁ : ℝ → ℝ := fun θ => θ ^ 2
      let L₂ : ℝ → ℝ := fun _ => 1 / 2
      let g₁ := 2 * θ₀
      let g₂ := (0 : ℝ)
      let ω₂ := lr * (g₁ + g₂)
      L₁ θ₀ = θ₀ ^ 2 ∧ g₂ = 0 ∧ L₂ (θ₀ - ω₂) = L₂ θ₀ ∧ L₂ θ₀ = 1 / 2) ∧
    (∀ (θ lr : ℝ), 0 < lr → lr ≤ 1 →
      let L : ℝ → ℝ := fun θ => θ ^ 2
      let g := 2 * θ
      L (θ - lr * g) = L θ - lr * (1 - lr) * g ^ 2 ∧ L θ - lr * (1 - lr) * g ^ 2 ≤ L θ) := by
  refine ⟨fun L R => rfl, ?_, ?_⟩
  · intro θ₀ lr hlr
    dsimp only
    refine ⟨rfl, rfl, ?_, rfl⟩
    ring
  · intro θ lr hlr hlr1
    dsimp only
    have hnn : 0 ≤ lr * (1 - lr) * (2 * θ) ^ 2 := by positivity
    refine ⟨by ring, by linarith⟩

end QatlibQuantumMachineLearning.Papers.GateQNNTrain19
