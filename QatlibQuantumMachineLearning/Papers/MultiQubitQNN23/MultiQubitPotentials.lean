module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Quantum Neural Networks with Multi-Qubit Potentials (`MultiQubitQNN23`):
# Perceptron Activation, Heisenberg Readout, XOR/Prime/CNOT/Toffoli Representability, and Fredkin Obstruction

Formalization of the mathematical and circuit-level results of:
* Yue Ban, E. Torrontegui, and J. Casanova,
  "Quantum neural networks with multi-qubit potentials",
  Scientific Reports 13, 10817 (2023) / arXiv:2105.02756v2 (2023).

Covers:
* **Eqs. (1)–(4), (10)–(11) (pp. 2, 4): Quantum perceptron activation and Heisenberg readout**:
  - Sigmoidal activation `f(x) = (1/2)(1 + x / √(1 + x²))` satisfies `0 < f(x) < 1`,
    `f(x) > 1/2 ↔ x > 0`, and `1 - f(x) = f(-x)`.
  - For the Ising Hamiltonian `H(x, Ω) = (1/2)(x σ_z + Ω σ_x)` (`Ω > 0`, ground-state convention
    `σ_z = diag(-1, 1)` of p. 4), the state `|Φ(x/Ω)⟩ = √(1 - f(x/Ω))|0⟩ + √(f(x/Ω))|1⟩` (Eq. (4))
    is an exact eigenstate with eigenvalue `+(1/2)√(x² + Ω²)`.
  - For the perceptron unitary `U(x) = [[√(1 - f), -√f], [√f, √(1 - f)]]`, Eq. (11) holds as an
    exact 2×2 matrix identity `U† σ_z U = (1 - 2 f(x)) σ_z + 2 √(f(x)(1 - f(x))) σ_x`, recovering
    excitation probability `P(x) = (1/2)(1 + ⟨0|U† σ_z U|0⟩) = f(x)` (Eq. (10)).
* **Bit-to-Pauli convention translation (p. 4)**:
  - Under `z_i = 2 s_i - 1 ∈ {-1, +1}` (`s_i = (1 + z_i)/2 ∈ {0, 1}`), affine+pairwise-product
    potentials in `{0, 1}` and `{-1, +1}` span the exact same class of Boolean score functions.
* **XOR & CNOT (Eqs. (12), (14)–(17), (22), Fig. 3, pp. 4–6)**:
  - Without the cross term `w_m`, no affine potential separates XOR (`00,11 ≤ τ`, `01,10 > τ`) for
    any threshold `τ`.
  - With `w_m σ₁ᶻ σ₂ᶻ`, an explicit potential realizes XOR (and the 2-qubit CNOT truth table) in
    both `{0, 1}` and `{-1, +1}` conventions.
* **3-bit Prime Search (Eq. (18), Fig. 2(c), p. 5)**:
  - Under the LSB convention `A = a₁ + 2 a₂ + 4 a₃ ∈ {0,…,7}` (primes `{2, 3, 5, 7}`), 3-bit
    primality is not linearly separable without `w_m σ₂ᶻ σ₃ᶻ` (since `1 + 6 = 2 + 5` bitwise), while
    `2 a₂ + a₃ - 2 a₂ a₃ + a₁ > 1` (equivalently shifted to threshold `1/2`, and translated to
    `{-1, +1}` spins) realizes the exact 8-entry truth table of Fig. 2(c).
* **Toffoli (Eq. (23), Fig. 5, pp. 6–7)**:
  - Without multi-qubit terms, `y₃ = s₃ ⊕ (s₁ ∧ s₂)` is not linearly separable; in the `{0, 1}`
    convention of Eqs. (14)–(17) and Fig. 5, `w₁ s₁ + w₂ s₂ + w₃ s₃ + b + w_m s₁ s₂ s₃` realizes the
    exact Toffoli truth table (explicit witness `s₁ + s₂ + 2 s₃ - 1/2 - 4 s₁ s₂ s₃ > 1/2`). By
    contrast, in the `{-1, +1}` spin convention without pairwise terms, `w₁ z₁ + w₂ z₂ + w₃ z₃ + b + w_m z₁ z₂ z₃`
    cannot represent Toffoli (`w₁ + w₂ < 0` vs `w₁ + w₂ > 0`).
* **Confirmed Erratum `e001` — Fredkin Obstruction & Correction (Eqs. (24)–(25), Fig. 6, pp. 7–8)**:
  - For any potential of the form `w₁ u₁ + g(u₂, u₃)` — in particular the printed Fredkin potential
    Eqs. (24)–(25) `w₃₁ σ₁ᶻ + w₃₂ σ₂ᶻ + w₃₃ σ₃ᶻ + b₃ + w_m σ₂ᶻ σ₃ᶻ` in **both** `{0, 1}` and
    `{-1, +1}` conventions — flipping the control bit `u₁` shifts the third output score by a
    constant independent of `(u₂, u₃)`, whereas the Fredkin truth table requires `x(0,0,1) > τ ≥ x(1,0,1)`
    (`w₁ < 0`) and `x(0,1,0) ≤ τ < x(1,1,0)` (`w₁ > 0`), a contradiction. The same obstruction holds
    for the second output `y₂`.
  - Adding `σ₁ᶻ`-coupled cross terms (`s₃ + s₁ s₂ - s₁ s₃` for `y₃` and `s₂ + s₁ s₃ - s₁ s₂` for
    `y₂`, together with their exact `{-1, +1}` Pauli translations) realizes the full 8-row Fredkin
    truth table.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.MultiQubitQNN23

open scoped BigOperators Matrix

/-! ## Section 1: Activation function, Ising Hamiltonian, and Heisenberg gate (Eqs. (1)–(4), (10)–(11)) -/

/-- Nonlinear perceptron activation `f(x) = (1/2)(1 + x / √(1 + x²))` (Eq. (2), p. 2). -/
noncomputable def activation (x : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + x / Real.sqrt (1 + x ^ 2))

/-- Ground-state convention `σ_z = diag(-1, 1)` where `|0⟩` has eigenvalue `-1` and `|1⟩` has `+1` (p. 4). -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]

/-- Pauli `σ_x = !![0, 1; 1, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Perceptron Ising Hamiltonian `H(x, Ω) = (1/2)(x σ_z + Ω σ_x)` (Eq. (3), p. 2). -/
noncomputable def perceptronHam (x Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (x • pauliZ + Ω • pauliX)

/-- Reduced eigenstate `|Φ(u)⟩ = [√(1 - f(u)), √(f(u))]` (Eq. (4), p. 2). -/
noncomputable def eigenState (u : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (1 - activation u), Real.sqrt (activation u)]

/-- Quantum perceptron unitary `U(x) = [[√(1 - f(x)), -√(f(x))], [√(f(x)), √(1 - f(x))]]` (Eqs. (1), (11)). -/
noncomputable def perceptronGate (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (1 - activation x), -Real.sqrt (activation x); Real.sqrt (activation x), Real.sqrt (1 - activation x)]

/-! ## Section 2: Bit/Pauli conversions and multi-qubit potential evaluations -/

/-- Bit-to-Pauli map `0 ↦ -1`, `1 ↦ +1` (p. 4: `s_i = (1 + z_i)/2`). -/
def bitToSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Boolean-to-bit map `false ↦ 0`, `true ↦ 1`. -/
def bitToReal (b : Bool) : ℝ := if b then 1 else 0

/-- 3-bit integer `A = a₁ + 2 a₂ + 4 a₃` with `a₁` LSB (Fig. 2(c), p. 5). -/
def bits3ToNat (a₁ a₂ a₃ : Bool) : ℕ :=
  (if a₁ then 1 else 0) + 2 * (if a₂ then 1 else 0) + 4 * (if a₃ then 1 else 0)

/-- Primality predicate on `{0, …, 7}` matching Fig. 2(c) (`{2, 3, 5, 7}`). -/
def isPrime3 (a₁ a₂ a₃ : Bool) : Bool :=
  let n := bits3ToNat a₁ a₂ a₃
  n == 2 || n == 3 || n == 5 || n == 7

/-- Threshold classifier `score > τ` returning `Bool`. -/
noncomputable def thresh (τ x : ℝ) : Prop := x > τ

/-! ## Internal algebraic helpers for `activation` -/

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma abs_lt_sqrt_one_add_sq (x : ℝ) : |x| < Real.sqrt (1 + x ^ 2) := by
  have h1 : x ^ 2 < 1 + x ^ 2 := by linarith
  have h2 : |x| ^ 2 < (Real.sqrt (1 + x ^ 2)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (le_of_lt (one_add_sq_pos x))]
    exact h1
  nlinarith [abs_nonneg x, Real.sqrt_nonneg (1 + x ^ 2)]

private lemma activation_bounds (x : ℝ) : 0 < activation x ∧ activation x < 1 := by
  have hsqrt : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (one_add_sq_pos x)
  have habs := abs_lt_sqrt_one_add_sq x
  have h1 : -Real.sqrt (1 + x ^ 2) < x := by linarith [neg_abs_le x]
  have h2 : x < Real.sqrt (1 + x ^ 2) := by linarith [le_abs_self x]
  have hd1 : -1 < x / Real.sqrt (1 + x ^ 2) := by
    rw [lt_div_iff₀ hsqrt]; linarith
  have hd2 : x / Real.sqrt (1 + x ^ 2) < 1 := by
    rw [div_lt_iff₀ hsqrt]; linarith
  unfold activation
  constructor <;> linarith

private lemma sqrt_activation_prod (x : ℝ) :
    Real.sqrt (activation x) * Real.sqrt (1 - activation x) = 1 / (2 * Real.sqrt (1 + x ^ 2)) := by
  have hb := activation_bounds x
  have hpos : 0 < 1 + x ^ 2 := one_add_sq_pos x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have hmul : activation x * (1 - activation x) = (1 / (2 * Real.sqrt (1 + x ^ 2))) ^ 2 := by
    unfold activation
    have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hne]
    nlinarith [hsq]
  rw [← Real.sqrt_mul (le_of_lt hb.1), hmul, Real.sqrt_sq (by positivity)]

/-! ## Theorem 1: Perceptron activation, Ising eigenstate, and Heisenberg identity (Eqs. (1)–(4), (10)–(11)) -/

/-- **Eqs. (1)–(4), (10)–(11) (pp. 2, 4): Perceptron activation, Ising eigenstate, and Heisenberg readout.**
(i) `0 < f(x) < 1`, `f(x) > 1/2 ↔ x > 0`, and `1 - f(x) = f(-x)`;
(ii) For every `x : ℝ` and `Ω > 0`, `|Φ(x/Ω)⟩` (Eq. (4)) is an exact eigenstate of the Ising
     Hamiltonian `H(x, Ω) = (1/2)(x σ_z + Ω σ_x)` (Eq. (3)) with eigenvalue `(1/2) √(x² + Ω²)`;
(iii) `U(x)ᵀ U(x) = 1`, `U(x)ᵀ σ_z U(x) = (1 - 2 f(x)) σ_z + 2 √(f(x)(1 - f(x))) σ_x` (Eq. (11)),
      and the readout probability Eq. (10) `(1/2)(1 + ⟨0|U(x)ᵀ σ_z U(x)|0⟩)` equals `f(x)` identically. -/
theorem eq1_to_eq11_perceptron_eigenstate_and_heisenberg (x Ω : ℝ) (hΩ : 0 < Ω) :
    (0 < activation x ∧ activation x < 1) ∧
    (activation x > 1 / 2 ↔ x > 0) ∧
    (1 - activation x = activation (-x)) ∧
    (perceptronHam x Ω *ᵥ eigenState (x / Ω) =
      ((1 / 2 : ℝ) * Real.sqrt (x ^ 2 + Ω ^ 2)) • eigenState (x / Ω)) ∧
    ((perceptronGate x)ᵀ * perceptronGate x = 1) ∧
    ((perceptronGate x)ᵀ * pauliZ * perceptronGate x =
      (1 - 2 * activation x) • pauliZ +
        (2 * Real.sqrt (activation x * (1 - activation x))) • pauliX) ∧
    ((1 / 2 : ℝ) * (1 + ((perceptronGate x)ᵀ * pauliZ * perceptronGate x) 0 0) = activation x) := by
  have hb := activation_bounds x
  have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (one_add_sq_pos x)
  have hgt : activation x > 1 / 2 ↔ x > 0 := by
    unfold activation
    constructor <;> intro h
    · have : 0 < x / Real.sqrt (1 + x ^ 2) := by linarith
      exact (div_pos_iff_of_pos_right hsqrt_pos).mp this
    · have : 0 < x / Real.sqrt (1 + x ^ 2) := div_pos h hsqrt_pos
      linarith
  have hsym : 1 - activation x = activation (-x) := by
    unfold activation
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    rw [hsq]
    ring
  have hheis : (perceptronGate x)ᵀ * pauliZ * perceptronGate x =
      (1 - 2 * activation x) • pauliZ +
        (2 * Real.sqrt (activation x * (1 - activation x))) • pauliX := by
    have hsq1 : Real.sqrt (1 - activation x) ^ 2 = 1 - activation x := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (activation x) ^ 2 = activation x := Real.sq_sqrt (le_of_lt hb.1)
    have hmul : Real.sqrt (activation x) * Real.sqrt (1 - activation x) =
        Real.sqrt (activation x * (1 - activation x)) := (Real.sqrt_mul (le_of_lt hb.1) _).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [perceptronGate, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [hsq1, hsq2, hmul]
  refine ⟨hb, hgt, hsym, ?_, ?_, hheis, ?_⟩
  · -- Eigenstate equation H(x, Ω) |Φ(x/Ω)⟩ = (1/2) √(x² + Ω²) |Φ(x/Ω)⟩
    set u := x / Ω
    have hu_bounds := activation_bounds u
    have h1u : 0 < 1 + u ^ 2 := one_add_sq_pos u
    have hsu_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u
    have hsu_sq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (le_of_lt h1u)
    have hrad : Real.sqrt (x ^ 2 + Ω ^ 2) = Ω * Real.sqrt (1 + u ^ 2) := by
      have hΩne : Ω ≠ 0 := ne_of_gt hΩ
      have heq : x ^ 2 + Ω ^ 2 = Ω ^ 2 * (1 + u ^ 2) := by
        dsimp [u]; field_simp [hΩne]; ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hΩ)]
    have hprod := sqrt_activation_prod u
    have ha_sq : Real.sqrt (activation u) ^ 2 = activation u :=
      Real.sq_sqrt (le_of_lt hu_bounds.1)
    have hb_sq : Real.sqrt (1 - activation u) ^ 2 = 1 - activation u :=
      Real.sq_sqrt (by linarith)
    have hsq_a_pos : 0 < Real.sqrt (activation u) := Real.sqrt_pos.mpr hu_bounds.1
    have hsq_b_pos : 0 < Real.sqrt (1 - activation u) := Real.sqrt_pos.mpr (by linarith)
    have hrel0 : -u * Real.sqrt (1 - activation u) + Real.sqrt (activation u) =
        Real.sqrt (1 + u ^ 2) * Real.sqrt (1 - activation u) := by
      have hkey : (-u * Real.sqrt (1 - activation u) + Real.sqrt (activation u)) *
          Real.sqrt (1 - activation u) =
          (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 - activation u)) *
          Real.sqrt (1 - activation u) := by
        have hne : Real.sqrt (1 + u ^ 2) ≠ 0 := ne_of_gt hsu_pos
        calc (-u * Real.sqrt (1 - activation u) + Real.sqrt (activation u)) *
              Real.sqrt (1 - activation u)
            = -u * Real.sqrt (1 - activation u) ^ 2 +
                Real.sqrt (activation u) * Real.sqrt (1 - activation u) := by ring
          _ = -u * (1 - activation u) + 1 / (2 * Real.sqrt (1 + u ^ 2)) := by
                rw [hb_sq, hprod]
          _ = Real.sqrt (1 + u ^ 2) * (1 - activation u) := by
                unfold activation
                field_simp [hne]
                nlinarith [hsu_sq]
          _ = (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 - activation u)) *
              Real.sqrt (1 - activation u) := by
                rw [mul_assoc, ← sq, hb_sq]
      exact mul_right_cancel₀ (ne_of_gt hsq_b_pos) hkey
    have hrel1 : Real.sqrt (1 - activation u) + u * Real.sqrt (activation u) =
        Real.sqrt (1 + u ^ 2) * Real.sqrt (activation u) := by
      have hkey : (Real.sqrt (1 - activation u) + u * Real.sqrt (activation u)) *
          Real.sqrt (activation u) =
          (Real.sqrt (1 + u ^ 2) * Real.sqrt (activation u)) *
          Real.sqrt (activation u) := by
        have hne : Real.sqrt (1 + u ^ 2) ≠ 0 := ne_of_gt hsu_pos
        calc (Real.sqrt (1 - activation u) + u * Real.sqrt (activation u)) *
              Real.sqrt (activation u)
            = Real.sqrt (activation u) * Real.sqrt (1 - activation u) +
                u * Real.sqrt (activation u) ^ 2 := by ring
          _ = 1 / (2 * Real.sqrt (1 + u ^ 2)) + u * activation u := by
                rw [ha_sq, hprod]
          _ = Real.sqrt (1 + u ^ 2) * activation u := by
                unfold activation
                field_simp [hne]
                nlinarith [hsu_sq]
          _ = (Real.sqrt (1 + u ^ 2) * Real.sqrt (activation u)) *
              Real.sqrt (activation u) := by
                rw [mul_assoc, ← sq, ha_sq]
      exact mul_right_cancel₀ (ne_of_gt hsq_a_pos) hkey
    have hx : x = Ω * u := by dsimp [u]; field_simp [ne_of_gt hΩ]
    funext i
    fin_cases i
    · simp [perceptronHam, eigenState, pauliZ, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hrad, hx]
      linear_combination (Ω / 2) * hrel0
    · simp [perceptronHam, eigenState, pauliZ, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hrad, hx]
      linear_combination (Ω / 2) * hrel1
  · have hsq1 : Real.sqrt (1 - activation x) ^ 2 = 1 - activation x := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (activation x) ^ 2 = activation x := Real.sq_sqrt (le_of_lt hb.1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [perceptronGate, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [hsq1, hsq2]
  · rw [hheis]
    simp [pauliZ, pauliX]

/-! ## Theorem 2: XOR and CNOT non-separability without cross term vs explicit solutions (Eqs. (12), (14)–(17), (22)) -/

/-- **Eqs. (12), (14)–(17), (22) & Fig. 3 (pp. 4–6): XOR and CNOT with vs without `w_m σ₁ᶻ σ₂ᶻ`.**
(i) For any threshold `τ` and weights `(w₁, w₂, b)`, NO affine potential `w₁ s₁ + w₂ s₂ + b`
    separates XOR in either `{0, 1}` bits or `{-1, +1}` spins (Eqs. (14)–(17) contradiction at `w_m = 0`).
(ii) With the cross term `w_m`, the bit potential `s₁ + s₂ - 2 s₁ s₂` (and its exact Pauli spin
     translation `1/2 - (1/2) z₁ z₂`) realizes XOR at threshold `1/2` on all 4 inputs; pairing with
     the linear first-qubit identity `s₁ > 1/2` realizes the complete CNOT truth table (Fig. 3). -/
theorem eq12_to_eq22_xor_and_cnot_representability :
    (∀ (w₁ w₂ b τ : ℝ),
      ¬ (∀ b₁ b₂ : Bool,
          (w₁ * bitToReal b₁ + w₂ * bitToReal b₂ + b > τ) ↔ (b₁ != b₂))) ∧
    (∀ (w₁ w₂ b τ : ℝ),
      ¬ (∀ b₁ b₂ : Bool,
          (w₁ * bitToSpin b₁ + w₂ * bitToSpin b₂ + b > τ) ↔ (b₁ != b₂))) ∧
    (∀ b₁ b₂ : Bool,
      let s₁ := bitToReal b₁
      let s₂ := bitToReal b₂
      let z₁ := bitToSpin b₁
      let z₂ := bitToSpin b₂
      (s₁ + s₂ - 2 * s₁ * s₂ = (1 / 2 : ℝ) - (1 / 2 : ℝ) * (z₁ * z₂)) ∧
      ((s₁ > 1 / 2) ↔ b₁ = true) ∧
      ((s₁ + s₂ - 2 * s₁ * s₂ > 1 / 2) ↔ (b₁ != b₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ b τ h
    have h00 : ¬ (w₁ * bitToReal false + w₂ * bitToReal false + b > τ) := by
      simpa using (h false false).mp
    have h01 : w₁ * bitToReal false + w₂ * bitToReal true + b > τ := (h false true).mpr rfl
    have h10 : w₁ * bitToReal true + w₂ * bitToReal false + b > τ := (h true false).mpr rfl
    have h11 : ¬ (w₁ * bitToReal true + w₂ * bitToReal true + b > τ) := by
      simpa using (h true true).mp
    simp only [bitToReal, Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
    linarith
  · intro w₁ w₂ b τ h
    have h00 : ¬ (w₁ * bitToSpin false + w₂ * bitToSpin false + b > τ) := by
      simpa using (h false false).mp
    have h01 : w₁ * bitToSpin false + w₂ * bitToSpin true + b > τ := (h false true).mpr rfl
    have h10 : w₁ * bitToSpin true + w₂ * bitToSpin false + b > τ := (h true false).mpr rfl
    have h11 : ¬ (w₁ * bitToSpin true + w₂ * bitToSpin true + b > τ) := by
      simpa using (h true true).mp
    simp only [bitToSpin, Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
    linarith
  · intro b₁ b₂
    cases b₁ <;> cases b₂ <;> simp [bitToReal, bitToSpin] <;> norm_num

/-! ## Theorem 3: 3-bit Prime Search (Eq. (18), Fig. 2(c), p. 5) -/

/-- **Eq. (18) & Fig. 2(c) (p. 5): 3-bit prime-number search with `w_m σ₂ᶻ σ₃ᶻ`.**
Under the LSB binary encoding `A = a₁ + 2 a₂ + 4 a₃ ∈ {0, …, 7}` (primes `{2, 3, 5, 7}`):
(i) No affine potential `w₁ s₁ + w₂ s₂ + w₃ s₃ + b` (in `{0, 1}` or `{-1, +1}`) separates primes
    from non-primes (since inputs `1 = (1,0,0)` and `6 = (0,1,1)` are non-prime while `2 = (0,1,0)`
    and `5 = (1,0,1)` are prime, yet `(1) + (6) = (2) + (5)` coordinatewise);
(ii) The explicit potential `2 s₂ + s₃ - 2 s₂ s₃ + s₁` (threshold `1`, or shifted `- 1/2` at
     threshold `1/2`), together with its exact `{-1, +1}` Pauli translation
     `(1/2) z₁ + (1/2) z₂ + (3/2) - (1/2) z₂ z₃`, matches `isPrime3` on all 8 inputs of Fig. 2(c). -/
theorem eq18_three_bit_prime_search :
    (∀ (w₁ w₂ w₃ b τ : ℝ),
      ¬ (∀ a₁ a₂ a₃ : Bool,
          (w₁ * bitToReal a₁ + w₂ * bitToReal a₂ + w₃ * bitToReal a₃ + b > τ) ↔
            isPrime3 a₁ a₂ a₃ = true)) ∧
    (∀ (w₁ w₂ w₃ b τ : ℝ),
      ¬ (∀ a₁ a₂ a₃ : Bool,
          (w₁ * bitToSpin a₁ + w₂ * bitToSpin a₂ + w₃ * bitToSpin a₃ + b > τ) ↔
            isPrime3 a₁ a₂ a₃ = true)) ∧
    (∀ a₁ a₂ a₃ : Bool,
      let s₁ := bitToReal a₁
      let s₂ := bitToReal a₂
      let s₃ := bitToReal a₃
      let z₁ := bitToSpin a₁
      let z₂ := bitToSpin a₂
      let z₃ := bitToSpin a₃
      (2 * s₂ + s₃ - 2 * s₂ * s₃ + s₁ =
        (1 / 2 : ℝ) * z₁ + (1 / 2 : ℝ) * z₂ + (3 / 2 : ℝ) - (1 / 2 : ℝ) * (z₂ * z₃)) ∧
      ((2 * s₂ + s₃ - 2 * s₂ * s₃ + s₁ > 1) ↔ isPrime3 a₁ a₂ a₃ = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ w₃ b τ h
    have h1 : ¬ (w₁ * bitToReal true + w₂ * bitToReal false + w₃ * bitToReal false + b > τ) := by
      simpa [isPrime3, bits3ToNat] using (h true false false).mp
    have h6 : ¬ (w₁ * bitToReal false + w₂ * bitToReal true + w₃ * bitToReal true + b > τ) := by
      simpa [isPrime3, bits3ToNat] using (h false true true).mp
    have h2 : w₁ * bitToReal false + w₂ * bitToReal true + w₃ * bitToReal false + b > τ :=
      (h false true false).mpr (by decide)
    have h5 : w₁ * bitToReal true + w₂ * bitToReal false + w₃ * bitToReal true + b > τ :=
      (h true false true).mpr (by decide)
    simp only [bitToReal, Bool.false_eq_true, ↓reduceIte] at h1 h6 h2 h5
    linarith
  · intro w₁ w₂ w₃ b τ h
    have h1 : ¬ (w₁ * bitToSpin true + w₂ * bitToSpin false + w₃ * bitToSpin false + b > τ) := by
      simpa [isPrime3, bits3ToNat] using (h true false false).mp
    have h6 : ¬ (w₁ * bitToSpin false + w₂ * bitToSpin true + w₃ * bitToSpin true + b > τ) := by
      simpa [isPrime3, bits3ToNat] using (h false true true).mp
    have h2 : w₁ * bitToSpin false + w₂ * bitToSpin true + w₃ * bitToSpin false + b > τ :=
      (h false true false).mpr (by decide)
    have h5 : w₁ * bitToSpin true + w₂ * bitToSpin false + w₃ * bitToSpin true + b > τ :=
      (h true false true).mpr (by decide)
    simp only [bitToSpin, Bool.false_eq_true, ↓reduceIte] at h1 h6 h2 h5
    linarith
  · intro a₁ a₂ a₃
    cases a₁ <;> cases a₂ <;> cases a₃ <;>
      simp [bitToReal, bitToSpin, isPrime3, bits3ToNat] <;> norm_num

/-! ## Theorem 4: Toffoli Gate (Eq. (23), Fig. 5, pp. 6–7) -/

/-- **Eq. (23) & Fig. 5 (pp. 6–7): Toffoli gate representability and bit-vs-spin convention boundary.**
The Toffoli third output is `y₃ = b₃ ⊕ (b₁ ∧ b₂)`:
(i) No affine potential (without multi-qubit terms) separates `y₃`;
(ii) In the `{0, 1}` bit convention of Eqs. (14)–(17) and Fig. 5, Eq. (23)'s potential
     `s₁ + s₂ + 2 s₃ - 1/2 - 4 s₁ s₂ s₃ > 1/2` realizes `y₃` exactly on all 8 inputs;
(iii) Convention boundary: in the `{-1, +1}` Pauli-eigenvalue convention WITHOUT pairwise terms
      `z_i z_j`, `w₁ z₁ + w₂ z₂ + w₃ z₃ + b + w_m z₁ z₂ z₃` cannot separate `y₃` (comparing
      `001, 111` forces `w₁ + w₂ < 0` whereas `110, 000` forces `w₁ + w₂ > 0`). -/
theorem eq23_toffoli_representability_and_spin_convention :
    (∀ (w₁ w₂ w₃ b τ : ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToReal b₁ + w₂ * bitToReal b₂ + w₃ * bitToReal b₃ + b > τ) ↔
            (b₃ != (b₁ && b₂)))) ∧
    (∀ b₁ b₂ b₃ : Bool,
      let s₁ := bitToReal b₁
      let s₂ := bitToReal b₂
      let s₃ := bitToReal b₃
      ((s₁ > 1 / 2) ↔ b₁ = true) ∧
      ((s₂ > 1 / 2) ↔ b₂ = true) ∧
      ((s₁ + s₂ + 2 * s₃ - (1 / 2 : ℝ) - 4 * (s₁ * s₂ * s₃) > 1 / 2) ↔
        (b₃ != (b₁ && b₂)))) ∧
    (∀ (w₁ w₂ w₃ b wm τ : ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToSpin b₁ + w₂ * bitToSpin b₂ + w₃ * bitToSpin b₃ + b +
            wm * (bitToSpin b₁ * bitToSpin b₂ * bitToSpin b₃) > τ) ↔
            (b₃ != (b₁ && b₂)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ w₃ b τ h
    have h000 : ¬ (w₁ * bitToReal false + w₂ * bitToReal false + w₃ * bitToReal false + b > τ) := by
      simpa using (h false false false).mp
    have h111 : ¬ (w₁ * bitToReal true + w₂ * bitToReal true + w₃ * bitToReal true + b > τ) := by
      simpa using (h true true true).mp
    have h001 : w₁ * bitToReal false + w₂ * bitToReal false + w₃ * bitToReal true + b > τ :=
      (h false false true).mpr rfl
    have h110 : w₁ * bitToReal true + w₂ * bitToReal true + w₃ * bitToReal false + b > τ :=
      (h true true false).mpr rfl
    simp only [bitToReal, Bool.false_eq_true, ↓reduceIte] at h000 h111 h001 h110
    linarith
  · intro b₁ b₂ b₃
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [bitToReal] <;> norm_num
  · intro w₁ w₂ w₃ b wm τ h
    have h001 : w₁ * bitToSpin false + w₂ * bitToSpin false + w₃ * bitToSpin true + b +
        wm * (bitToSpin false * bitToSpin false * bitToSpin true) > τ :=
      (h false false true).mpr rfl
    have h111 : ¬ (w₁ * bitToSpin true + w₂ * bitToSpin true + w₃ * bitToSpin true + b +
        wm * (bitToSpin true * bitToSpin true * bitToSpin true) > τ) := by
      simpa using (h true true true).mp
    have h110 : w₁ * bitToSpin true + w₂ * bitToSpin true + w₃ * bitToSpin false + b +
        wm * (bitToSpin true * bitToSpin true * bitToSpin false) > τ :=
      (h true true false).mpr rfl
    have h000 : ¬ (w₁ * bitToSpin false + w₂ * bitToSpin false + w₃ * bitToSpin false + b +
        wm * (bitToSpin false * bitToSpin false * bitToSpin false) > τ) := by
      simpa using (h false false false).mp
    simp only [bitToSpin, Bool.false_eq_true, ↓reduceIte] at h001 h111 h110 h000
    linarith

/-! ## Theorem 5: Confirmed Erratum `e001` — Fredkin Obstruction & Correction (Eqs. (24)–(25), Fig. 6) -/

/-- **Confirmed Erratum `e001` (Eqs. (24)–(25) & Fig. 6, pp. 7–8): Fredkin obstruction and correction.**
For the Fredkin (Controlled-SWAP) truth table `y₁ = b₁`, `y₂ = if b₁ then b₃ else b₂`,
`y₃ = if b₁ then b₂ else b₃`:
(i) **General additive-in-control obstruction**: for ANY real shift `w₁` and ANY function `g : Bool → Bool → ℝ`
    (independent of `b₁`), `w₁ * u(b₁) + g b₂ b₃ > τ` CANNOT represent `y₃` (nor `y₂`) for either
    `u = bitToReal` or `u = bitToSpin`. In particular, the printed Fredkin potential Eqs. (24)–(25)
    `w₃₁ σ₁ᶻ + w₃₂ σ₂ᶻ + w₃₃ σ₃ᶻ + b₃ + w_m σ₂ᶻ σ₃ᶻ` fails in BOTH `{0, 1}` and `{-1, +1}` conventions
    because flipping `b₁` shifts the score by a constant (`w₁` or `2 w₁`), whereas `(001→1, 101→0)`
    forces `w₁ < 0` while `(010→0, 110→1)` forces `w₁ > 0`.
(ii) **Required correction**: adding control-coupled two-body terms `s₁ s₂` and `s₁ s₃` yields exact
     potentials `x₂ = s₂ + s₁ s₃ - s₁ s₂` and `x₃ = s₃ + s₁ s₂ - s₁ s₃` (with exact Pauli spin
     equivalents `(1/2) + (z₂ + z₃)/4 + (z₁ z₃ - z₁ z₂)/4` and `(1/2) + (z₂ + z₃)/4 + (z₁ z₂ - z₁ z₃)/4`)
     that match the full 8-row Fredkin truth table of Fig. 6(a) at threshold `1/2`. -/
theorem erratum_e001_eq24_eq25_fredkin_obstruction_and_correction :
    (∀ (w₁ w₂ w₃ b wm τ : ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToReal b₁ + w₂ * bitToReal b₂ + w₃ * bitToReal b₃ + b +
            wm * (bitToReal b₂ * bitToReal b₃) > τ) ↔
            (if b₁ then b₂ else b₃) = true)) ∧
    (∀ (w₁ w₂ w₃ b wm τ : ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToSpin b₁ + w₂ * bitToSpin b₂ + w₃ * bitToSpin b₃ + b +
            wm * (bitToSpin b₂ * bitToSpin b₃) > τ) ↔
            (if b₁ then b₂ else b₃) = true)) ∧
    (∀ (w₁ τ : ℝ) (g : Bool → Bool → ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToReal b₁ + g b₂ b₃ > τ) ↔ (if b₁ then b₂ else b₃) = true)) ∧
    (∀ (w₁ τ : ℝ) (g : Bool → Bool → ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToReal b₁ + g b₂ b₃ > τ) ↔ (if b₁ then b₃ else b₂) = true)) ∧
    (∀ b₁ b₂ b₃ : Bool,
      let s₁ := bitToReal b₁
      let s₂ := bitToReal b₂
      let s₃ := bitToReal b₃
      let z₁ := bitToSpin b₁
      let z₂ := bitToSpin b₂
      let z₃ := bitToSpin b₃
      (s₂ + s₁ * s₃ - s₁ * s₂ =
        (1 / 2 : ℝ) + (z₂ + z₃) / 4 + (z₁ * z₃ - z₁ * z₂) / 4) ∧
      (s₃ + s₁ * s₂ - s₁ * s₃ =
        (1 / 2 : ℝ) + (z₂ + z₃) / 4 + (z₁ * z₂ - z₁ * z₃) / 4) ∧
      ((s₁ > 1 / 2) ↔ b₁ = true) ∧
      ((s₂ + s₁ * s₃ - s₁ * s₂ > 1 / 2) ↔ (if b₁ then b₃ else b₂) = true) ∧
      ((s₃ + s₁ * s₂ - s₁ * s₃ > 1 / 2) ↔ (if b₁ then b₂ else b₃) = true)) := by
  have hgen3 : ∀ (w₁ τ : ℝ) (g : Bool → Bool → ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToReal b₁ + g b₂ b₃ > τ) ↔ (if b₁ then b₂ else b₃) = true) := by
    intro w₁ τ g h
    have h001 : w₁ * bitToReal false + g false true > τ := (h false false true).mpr rfl
    have h101 : ¬ (w₁ * bitToReal true + g false true > τ) := by
      simpa using (h true false true).mp
    have h010 : ¬ (w₁ * bitToReal false + g true false > τ) := by
      simpa using (h false true false).mp
    have h110 : w₁ * bitToReal true + g true false > τ := (h true true false).mpr rfl
    simp only [bitToReal, Bool.false_eq_true, ↓reduceIte] at h001 h101 h010 h110
    linarith
  have hgen2 : ∀ (w₁ τ : ℝ) (g : Bool → Bool → ℝ),
      ¬ (∀ b₁ b₂ b₃ : Bool,
          (w₁ * bitToReal b₁ + g b₂ b₃ > τ) ↔ (if b₁ then b₃ else b₂) = true) := by
    intro w₁ τ g h
    have h001 : ¬ (w₁ * bitToReal false + g false true > τ) := by
      simpa using (h false false true).mp
    have h101 : w₁ * bitToReal true + g false true > τ := (h true false true).mpr rfl
    have h010 : w₁ * bitToReal false + g true false > τ := (h false true false).mpr rfl
    have h110 : ¬ (w₁ * bitToReal true + g true false > τ) := by
      simpa using (h true true false).mp
    simp only [bitToReal, Bool.false_eq_true, ↓reduceIte] at h001 h101 h010 h110
    linarith
  refine ⟨?_, ?_, hgen3, hgen2, ?_⟩
  · intro w₁ w₂ w₃ b wm τ h
    exact hgen3 w₁ τ
      (fun b₂ b₃ => w₂ * bitToReal b₂ + w₃ * bitToReal b₃ + b + wm * (bitToReal b₂ * bitToReal b₃))
      (fun b₁ b₂ b₃ => by simpa [add_assoc] using h b₁ b₂ b₃)
  · intro w₁ w₂ w₃ b wm τ h
    have h001 : w₁ * bitToSpin false + w₂ * bitToSpin false + w₃ * bitToSpin true + b +
        wm * (bitToSpin false * bitToSpin true) > τ := (h false false true).mpr rfl
    have h101 : ¬ (w₁ * bitToSpin true + w₂ * bitToSpin false + w₃ * bitToSpin true + b +
        wm * (bitToSpin false * bitToSpin true) > τ) := by
      simpa using (h true false true).mp
    have h010 : ¬ (w₁ * bitToSpin false + w₂ * bitToSpin true + w₃ * bitToSpin false + b +
        wm * (bitToSpin true * bitToSpin false) > τ) := by
      simpa using (h false true false).mp
    have h110 : w₁ * bitToSpin true + w₂ * bitToSpin true + w₃ * bitToSpin false + b +
        wm * (bitToSpin true * bitToSpin false) > τ := (h true true false).mpr rfl
    simp only [bitToSpin, Bool.false_eq_true, ↓reduceIte] at h001 h101 h010 h110
    linarith
  · intro b₁ b₂ b₃
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [bitToReal, bitToSpin] <;> norm_num

end QatlibQuantumMachineLearning.Papers.MultiQubitQNN23
