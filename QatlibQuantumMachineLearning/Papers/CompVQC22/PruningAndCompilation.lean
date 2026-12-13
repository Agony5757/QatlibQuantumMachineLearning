module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Quantum Neural Network Compression (CompVQC):
# Pruning Levels, Global-Phase Unobservability, Basis-Gate Decompositions, and Compilation-Aware Levels

Formalization of the mathematical and quantum-circuit results of:
* Zhirui Hu, Peiyan Dong, Zhepeng Wang, Youzuo Lin, Yanzhi Wang, and Weiwen Jiang,
  "Quantum Neural Network Compression", ICLR 2022 / arXiv:2207.01578v2 (2022).

Covers:
* **Section 3.2 ①, Eqs. (5)–(8), p. 4**:
  - Gate matrices `RX(θ)`, `CRX(γ) = diag(1, 1) ⊕ RX(γ)`, the pruning levels `RX(0) = RX(4π) = I` and
    `CRX(0) = CRX(4π) = I` (Eq. (7)), and the relative-phase values `RX(2π) = -I` (prunable) versus
    `CRX(2π) = diag(1, 1, -1, -1)` (not prunable) (Eq. (8)).
* **Section 3.2 ① Lemma 3.1, p. 4**:
  - A gate acting as `c • I` with `|c| = 1` leaves every basis-outcome probability and every observable
    expectation unchanged; `CRX(2π)` is not of this form and maps the Bell statistic
    `⟨Φ⁺|·|Φ⁺⟩` from `1` to `0` (`⟨v|·|v⟩ = 0` for `v = |00⟩ + |11⟩`, `⟨v|v⟩ = 2`).
  - On `[0, 4π]`, the pruning levels of `RX`, `RY`, `RZ` are exactly `{0, 2π, 4π}` and those of `CRY`
    are exactly `{0, 4π}` (consistent with the Fig. 4(a), (b), (d), (e) pruning marks).
* **Section 3.2 ② Eq. (9) & Table 1, pp. 3–4**:
  - `RZ(5π/2) · SX · RZ(θ + π) · SX · RZ(π/2) = i · RX(θ)` (5 basis gates),
    `RZ(-π) · SX · RZ(-π) = e^{iπ/4} · RX(3π/2)` (3 gates), `RX(π/2) = e^{-iπ/4} · SX` (1 gate),
    each up to a global phase, with compiled depths `5`, `3`, `1` matching Table 1.
* **Section 3.2 ② Lemma 3.2, Table 1, Fig. 4(d), Corollary 3.1, pp. 4–5**:
  - The maximum compiled depth of `RX` on IBM is `5` and of `CRY` is `10`; quantization levels are
    exactly the parameters of strictly smaller compiled depth; for `CRY` the Fig. 4(d) table
    `T = {0, π, 2π, 3π, 4π}` splits into pruning levels `{0, 4π}`, strict quantization levels
    `{π, 2π, 3π}`; a compiler with `RX` in its basis set has no quantization level (compilation awareness).
* **Confirmed Erratum `e001` (Fig. 4(f) and the sentence below it, p. 5)**:
  - Fig. 4(f) lists `π` among the compression levels of `CRZ` and the text states that Fig. 4(e)–(f)
    contain only pruning levels; but `CRZ(π) = diag(1, 1, 1, -1)` (Qiskit convention; the `CZ` gate,
    a relative phase on `|11⟩` of the kind Eq. (8) declares non-prunable for `CRX(2π)`) and
    `CRZ'(π) = diag(-i, -i, -i, i)` (symmetric convention) are both not of the form `c • I` and both
    send `⟨v|·|v⟩` to `0` for `v = |00⟩ + |11⟩`, so `π` is not a pruning level of `CRZ` under Lemma 3.1.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CompVQC22

open scoped BigOperators Matrix

/-! ## Section 1: Gate definitions (Eqs. (5)–(6)), pruning and quantization levels (Lemmas 3.1–3.2) -/

/-- Unit-modulus phase factor `e^{i x}`. -/
noncomputable def qphase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- Two-by-two matrix `!![a, b; c, d]`. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, d]

/-- Diagonal two-by-two matrix `diag(p, q)`. -/
def diag2 (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := mat2 p 0 0 q

/-- Diagonal four-by-four matrix `diag(p, q, r, s)`. -/
def diag4 (p q r s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![p, 0, 0, 0; 0, q, 0, 0; 0, 0, r, 0; 0, 0, 0, s]

/-- Controlled block `diag(1, 1) ⊕ V` on `{|00⟩, |01⟩, |10⟩, |11⟩}`. -/
def ctrl4 (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, V 0 0, V 0 1; 0, 0, V 1 0, V 1 1]

/-- Single-qubit `Z`-rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diag2 (qphase (-θ / 2)) (qphase (θ / 2))

/-- Single-qubit `X`-rotation `R_x(θ) = [[cos θ/2, -i sin θ/2], [-i sin θ/2, cos θ/2]]` (Eq. (5)). -/
noncomputable def rxGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Real.cos (θ / 2) : ℂ) (-Complex.I * (Real.sin (θ / 2) : ℂ))
    (-Complex.I * (Real.sin (θ / 2) : ℂ)) (Real.cos (θ / 2) : ℂ)

/-- Single-qubit `Y`-rotation `R_y(θ) = [[cos θ/2, -sin θ/2], [sin θ/2, cos θ/2]]`. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Real.cos (θ / 2) : ℂ) (-(Real.sin (θ / 2) : ℂ)) (Real.sin (θ / 2) : ℂ) (Real.cos (θ / 2) : ℂ)

/-- `SX = √X = ½ [[1 + i, 1 - i], [1 - i, 1 + i]]`. -/
noncomputable def sxGate : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((1 + Complex.I) / 2) ((1 - Complex.I) / 2) ((1 - Complex.I) / 2) ((1 + Complex.I) / 2)

/-- Controlled-`X` rotation `CRX(γ) = diag(1, 1) ⊕ RX(γ)` (Eq. (6)). -/
noncomputable def crxGate (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := ctrl4 (rxGate γ)

/-- Controlled-`Y` rotation `CRY(γ) = diag(1, 1) ⊕ RY(γ)`. -/
noncomputable def cryGate (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := ctrl4 (ryGate γ)

/-- Controlled-`Z` rotation `CRZ(γ) = diag(1, 1, 1, e^{iγ})` (Qiskit convention). -/
noncomputable def crzGate (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := diag4 1 1 1 (qphase γ)

/-- Symmetric-convention controlled-`Z` rotation `CRZ'(γ) = diag(e^{-iγ/2}, e^{-iγ/2}, e^{-iγ/2}, e^{iγ/2})`. -/
noncomputable def crzSymGate (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diag4 (qphase (-γ / 2)) (qphase (-γ / 2)) (qphase (-γ / 2)) (qphase (γ / 2))

/-- **Lemma 3.1** pruning level: `G(θ)` acts as `c • 1` for a unit-modulus scalar `c` (i.e. `±I`). -/
def IsPruningLevel {n : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) : Prop :=
  ∃ c : ℂ, star c * c = 1 ∧ G θ = c • 1

/-- **Lemma 3.2** quantization level: the compiled depth `len β` is strictly below the maximum compiled depth. -/
def IsQuantizationLevel (len : ℝ → ℕ) (β : ℝ) : Prop :=
  ∃ M, (∀ σ, len σ ≤ M) ∧ (∃ τ, len τ = M) ∧ len β < M

/-- Compiled depth of `RX(θ)` on IBM quantum processors (Table 1; parameters in `[0, 4π]`). -/
noncomputable def rxCompiledDepth (θ : ℝ) : ℕ :=
  if θ = 0 then 0
  else if θ = Real.pi then 1
  else if θ = 2 * Real.pi then 0
  else if θ = 3 * Real.pi then 1
  else if θ = 4 * Real.pi then 0
  else if θ = Real.pi / 2 then 1
  else if θ = 3 * Real.pi / 2 then 3
  else if θ = 5 * Real.pi / 2 then 1
  else if θ = 7 * Real.pi / 2 then 3
  else 5

/-- Compiled depth of `CRY(θ)` on IBM quantum processors (Table 1; parameters in `[0, 4π]`). -/
noncomputable def cryCompiledDepth (θ : ℝ) : ℕ :=
  if θ = 0 then 0
  else if θ = Real.pi then 8
  else if θ = 2 * Real.pi then 6
  else if θ = 3 * Real.pi then 8
  else if θ = 4 * Real.pi then 0
  else if θ = Real.pi / 2 then 10
  else if θ = 3 * Real.pi / 2 then 10
  else if θ = 5 * Real.pi / 2 then 10
  else if θ = 7 * Real.pi / 2 then 10
  else 10

/-- Unnormalized Bell vector `|00⟩ + |11⟩` (norm² `= 2`, so `bellVec / √2 = |Φ⁺⟩`). -/
def bellVec : Fin 4 → ℂ := ![1, 0, 0, 1]

/-! ## Phase arithmetic -/

private lemma qphase_add (x y : ℝ) : qphase (x + y) = qphase x * qphase y := by
  simp only [qphase]
  rw [show ((x + y : ℝ) : ℂ) * Complex.I = (x : ℂ) * Complex.I + (y : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add]

private lemma qphase_neg (x : ℝ) : qphase (-x) = (qphase x)⁻¹ := by
  simp only [qphase, show ((-x : ℝ) : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.exp_neg _

private lemma qphase_eq (x : ℝ) : qphase x = (Real.cos x : ℂ) + (Real.sin x) * Complex.I := by
  simp [qphase, Complex.exp_mul_I]

private lemma qphase_pi : qphase Real.pi = -1 := by
  rw [qphase_eq, Real.cos_pi, Real.sin_pi]; push_cast; ring

private lemma qphase_half_pi : qphase (Real.pi / 2) = Complex.I := by
  rw [qphase_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring

private lemma qphase_neg_half_pi : qphase (-Real.pi / 2) = -Complex.I := by
  rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, qphase_eq, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma qphase_two_pi : qphase (2 * Real.pi) = 1 := by
  rw [qphase_eq, Real.cos_two_pi, Real.sin_two_pi]; push_cast; ring

private lemma qphase_neg_pi : qphase (-Real.pi) = -1 := by
  rw [qphase_neg, qphase_pi]; ring

private lemma qphase_three_half_pi : qphase (3 * Real.pi / 2) = -Complex.I := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, qphase_add, qphase_half_pi, qphase_pi]
  ring

private lemma qphase_ne_zero (x : ℝ) : qphase x ≠ 0 := by
  simp [qphase]

/-! ## Generic small-matrix algebra (abstract entries) -/

private lemma mat2_mul (a b c d e f g h : ℂ) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma smul_mat2 (k a b c d : ℂ) :
    k • mat2 a b c d = mat2 (k * a) (k * b) (k * c) (k * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma diag2_mul_mat2_mul_diag2 (A B C D a b c d : ℂ) :
    diag2 A B * mat2 a b c d * diag2 C D =
      mat2 (A * a * C) (A * b * D) (B * c * C) (B * d * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2, mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diag2_sx_diag2_sx_diag2 (A B C D u v p q : ℂ) :
    diag2 A B * mat2 u v v u * diag2 p q * mat2 u v v u * diag2 C D =
      mat2 (A * (u * (p * u) + v * (q * v)) * C) (A * (u * (p * v) + v * (q * u)) * D)
        (B * (v * (p * u) + u * (q * v)) * C) (B * (v * (p * v) + u * (q * u)) * D) := by
  rw [diag2_mul_mat2_mul_diag2, diag2, mat2_mul, mat2_mul]
  congr 1 <;> ring

private lemma diag4_mulVec (p q r s w x y z : ℂ) :
    diag4 p q r s *ᵥ ![w, x, y, z] = ![p * w, q * x, r * y, s * z] := by
  funext i
  fin_cases i <;> simp [diag4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma ctrl4_mulVec (V : Matrix (Fin 2) (Fin 2) ℂ) (w x y z : ℂ) :
    ctrl4 V *ᵥ ![w, x, y, z] = ![w, x, V 0 0 * y + V 0 1 * z, V 1 0 * y + V 1 1 * z] := by
  funext i
  fin_cases i <;> simp [ctrl4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma mat2_apply01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := by simp [mat2]

private lemma mat2_apply10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := by simp [mat2]

private lemma diag2_apply00 (p q : ℂ) : diag2 p q 0 0 = p := by simp [diag2, mat2]
private lemma diag2_apply11 (p q : ℂ) : diag2 p q 1 1 = q := by simp [diag2, mat2]

private lemma diag4_apply00 (p q r s : ℂ) : diag4 p q r s 0 0 = p := by simp [diag4]

private lemma diag4_apply33 (p q r s : ℂ) : diag4 p q r s 3 3 = s := by simp [diag4]

private lemma ctrl4_apply32 (V : Matrix (Fin 2) (Fin 2) ℂ) : ctrl4 V 3 2 = V 1 0 := by simp [ctrl4]

private lemma smul_one_diag {n : ℕ} (c : ℂ) (i : Fin n) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ)) i i = c := by simp

private lemma crx_two_pi : crxGate (2 * Real.pi) =
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crxGate, ctrl4, rxGate, mat2, Real.cos_pi, Real.sin_pi]

/-! ## Pruning levels: Eqs. (5)–(8) -/

private lemma bellVec_norm : ∑ x, star (bellVec x) * bellVec x = 2 := by
  simp [bellVec, Fin.sum_univ_four]
  ring

private lemma diag4_crz_pi : crzGate Real.pi = diag4 1 1 1 (-1) := by
  rw [crzGate, qphase_pi]

private lemma diag4_crx_two_pi : crxGate (2 * Real.pi) = diag4 1 1 (-1) (-1) := crx_two_pi

private lemma diag4_crzsym_pi : crzSymGate Real.pi = diag4 (-Complex.I) (-Complex.I) (-Complex.I) Complex.I := by
  rw [crzSymGate, qphase_neg_half_pi, qphase_half_pi]

private lemma bell_expect_diag4 (p q r s : ℂ) (h : p + s = 0) :
    ∑ x, star (bellVec x) * ((diag4 p q r s *ᵥ bellVec) x) = 0 := by
  rw [show bellVec = ![1, 0, 0, 1] from rfl, diag4_mulVec]
  simp [Fin.sum_univ_four]
  exact h

/-- **Pruning levels of `RX` and `CRX` (Section 3.2 ①, Eqs. (5)–(8), p. 4)**:
(i) Eq. (7): `RX(0) = RX(4π) = I` and `CRX(0) = CRX(4π) = I`, so `0` and `4π` are pruning levels;
(ii) Eq. (8): `RX(2π) = -I` only flips the global phase and is prunable, while
`CRX(2π) = diag(1, 1, -1, -1)` flips the target register conditioned on control `|1⟩` and is not of
the form `c • I` with `|c| = 1`, hence is not a pruning level. -/
theorem eq5_eq6_eq7_eq8_pruning_levels_and_relative_phase :
    rxGate 0 = 1 ∧
    rxGate (4 * Real.pi) = 1 ∧
    crxGate 0 = 1 ∧
    crxGate (4 * Real.pi) = 1 ∧
    rxGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    crxGate (2 * Real.pi) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] ∧
    ¬ IsPruningLevel crxGate (2 * Real.pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, crx_two_pi, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rxGate, mat2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rxGate, mat2, show (4 * Real.pi) / 2 = 2 * Real.pi by ring, Real.cos_two_pi,
        Real.sin_two_pi]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [crxGate, ctrl4, rxGate, mat2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crxGate, ctrl4, rxGate, mat2, show (4 * Real.pi) / 2 = 2 * Real.pi by ring,
        Real.cos_two_pi, Real.sin_two_pi]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rxGate, mat2, Real.cos_pi, Real.sin_pi]
  · intro h
    unfold IsPruningLevel at h
    obtain ⟨c, -, hc⟩ := h
    have h00 := congrFun (congrFun hc 0) 0
    have h33 := congrFun (congrFun hc 3) 3
    rw [crx_two_pi] at h00 h33
    simp at h00 h33
    rw [← h00] at h33
    norm_num at h33

/-! ## Lemma 3.1: global-phase gates are unobservable -/

/-- **Lemma 3.1 (Section 3.2 ①, p. 4): gates acting as `c • I` with `|c| = 1` are prunable.**
For every register `ι`, state vector `ψ`, and observable `O`:
(i) `(c • I) ψ = c ψ`;
(ii) every basis-outcome probability `|ψ x|²` is unchanged;
(iii) every expectation `⟨ψ| O |ψ⟩ = ∑_x ψ(x)* (Oψ)(x)` is unchanged.
The gate `CRX(2π)` of Eq. (8) fails the hypothesis on the Bell vector `v = |00⟩ + |11⟩`
(`∑_x |v x|² = 2`): `⟨v| CRX(2π) |v⟩ = 0`, whereas any prunable gate `d • I` gives
`⟨v| d I |v⟩ = 2 d ≠ 0`; for the normalized state `|Φ⁺⟩ = v / √2` the outcome probability on
`|Φ⁺⟩` changes from `1` to `0`. -/
theorem lemma3_1_global_phase_gates_are_unobservable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (hc : star c * c = 1) (ψ : ι → ℂ) (O : Matrix ι ι ℂ) :
    ((c • (1 : Matrix ι ι ℂ)) *ᵥ ψ = c • ψ) ∧
    (∀ x : ι,
      star (((c • (1 : Matrix ι ι ℂ)) *ᵥ ψ) x) * (((c • (1 : Matrix ι ι ℂ)) *ᵥ ψ) x)
        = star (ψ x) * ψ x) ∧
    (∑ x, star (((c • (1 : Matrix ι ι ℂ)) *ᵥ ψ) x) * ((O *ᵥ ((c • (1 : Matrix ι ι ℂ)) *ᵥ ψ)) x)
      = ∑ x, star (ψ x) * ((O *ᵥ ψ) x)) ∧
    (∑ x, star (bellVec x) * bellVec x = 2) ∧
    (∑ x, star (bellVec x) * ((crxGate (2 * Real.pi) *ᵥ bellVec) x) = 0) ∧
    (∀ d : ℂ, star d * d = 1 →
      ∑ x, star (bellVec x) * (((d • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ bellVec) x) = d * 2) := by
  have hG : (c • (1 : Matrix ι ι ℂ)) *ᵥ ψ = c • ψ := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨hG, ?_, ?_, bellVec_norm, ?_, ?_⟩
  · intro x
    rw [hG]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul]
    calc star (ψ x) * star c * (c * ψ x) = star (ψ x) * (star c * c) * ψ x := by ring
      _ = star (ψ x) * ψ x := by rw [hc, mul_one]
  · rw [hG]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, star_mul]
    have hterm : ∀ x : ι,
      star (ψ x) * star c * (c * (O *ᵥ ψ) x) = star (ψ x) * (O *ᵥ ψ) x := by
      intro x
      calc star (ψ x) * star c * (c * (O *ᵥ ψ) x) = star (ψ x) * (star c * c) * (O *ᵥ ψ) x := by ring
        _ = star (ψ x) * (O *ᵥ ψ) x := by rw [hc, mul_one]
    exact Finset.sum_congr rfl fun x _ => hterm x
  · rw [diag4_crx_two_pi]
    exact bell_expect_diag4 1 1 (-1) (-1) (by ring)
  · intro d _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← bellVec_norm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-! ## Eq. (9): basis-gate decompositions of `RX` and Table 1 depths -/

private lemma grid_diseq : Real.pi / 4 ≠ 0 ∧ Real.pi / 4 ≠ Real.pi ∧ Real.pi / 4 ≠ 2 * Real.pi ∧
    Real.pi / 4 ≠ 3 * Real.pi ∧ Real.pi / 4 ≠ 4 * Real.pi ∧ Real.pi / 4 ≠ Real.pi / 2 ∧
    Real.pi / 4 ≠ 3 * Real.pi / 2 ∧ Real.pi / 4 ≠ 5 * Real.pi / 2 ∧
    Real.pi / 4 ≠ 7 * Real.pi / 2 ∧
    Real.pi / 2 ≠ 0 ∧ Real.pi / 2 ≠ Real.pi ∧ Real.pi / 2 ≠ 2 * Real.pi ∧
    Real.pi / 2 ≠ 3 * Real.pi ∧ Real.pi / 2 ≠ 4 * Real.pi ∧
    3 * Real.pi / 2 ≠ 0 ∧ 3 * Real.pi / 2 ≠ Real.pi ∧ 3 * Real.pi / 2 ≠ 2 * Real.pi ∧
    3 * Real.pi / 2 ≠ 3 * Real.pi ∧ 3 * Real.pi / 2 ≠ 4 * Real.pi ∧
    Real.pi ≠ 2 * Real.pi ∧ Real.pi ≠ 3 * Real.pi ∧ Real.pi ≠ 4 * Real.pi ∧
    2 * Real.pi ≠ 3 * Real.pi ∧ 2 * Real.pi ≠ 4 * Real.pi ∧ 3 * Real.pi ≠ 4 * Real.pi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> intro h <;> nlinarith [Real.pi_pos]

/-- **Eq. (9) basis-gate decompositions of `RX` (Section 3.2 ②, p. 3) and Table 1 depths (p. 4)**:
(i) `RZ(5π/2) · SX · RZ(θ + π) · SX · RZ(π/2) = i · RX(θ)` (5 sequential basis gates);
(ii) `RZ(-π) · SX · RZ(-π) = e^{iπ/4} · RX(3π/2)` (3 basis gates);
(iii) `RX(π/2) = e^{-iπ/4} · SX` (1 basis gate);
each equality holds up to the displayed global phase. The IBM compiled depths of Table 1 agree with
the gate counts: `5` for a generic parameter (`θ = π/4`), `3` for `θ = 3π/2`, and `1` for `θ = π/2`. -/
theorem eq9_rx_basis_decompositions_and_table1_depth (θ : ℝ) :
    rzGate (5 * Real.pi / 2) * sxGate * rzGate (θ + Real.pi) * sxGate * rzGate (Real.pi / 2) =
      Complex.I • rxGate θ ∧
    rzGate (-Real.pi) * sxGate * rzGate (-Real.pi) = qphase (Real.pi / 4) • rxGate (3 * Real.pi / 2) ∧
    rxGate (Real.pi / 2) = (qphase (Real.pi / 4))⁻¹ • sxGate ∧
    rxCompiledDepth (Real.pi / 4) = 5 ∧
    rxCompiledDepth (3 * Real.pi / 2) = 3 ∧
    rxCompiledDepth (Real.pi / 2) = 1 := by
  have ha : qphase (-(θ + Real.pi) / 2) = -Complex.I * qphase (-θ / 2) := by
    rw [show (-(θ + Real.pi) / 2 : ℝ) = -θ / 2 + -Real.pi / 2 by ring, qphase_add, qphase_neg_half_pi]
    ring
  have hb : qphase ((θ + Real.pi) / 2) = Complex.I * qphase (θ / 2) := by
    rw [show ((θ + Real.pi) / 2 : ℝ) = θ / 2 + Real.pi / 2 by ring, qphase_add, qphase_half_pi]
    ring
  have hP1 : qphase (θ / 2) = (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2)) * Complex.I := qphase_eq _
  have hP2 : qphase (-θ / 2) = (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2)) * Complex.I := by
    rw [show (-θ / 2 : ℝ) = -(θ / 2) by ring, qphase_eq, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  obtain ⟨w, hw0⟩ : ∃ w : ℂ, w = qphase (Real.pi / 4) := ⟨_, rfl⟩
  have w1 : qphase (-(5 * Real.pi / 2) / 2) = Complex.I * w := by
    rw [hw0, show (-(5 * Real.pi / 2) / 2 : ℝ) = Real.pi / 4 + -Real.pi / 2 + -Real.pi by ring,
      qphase_add, qphase_add, qphase_neg_half_pi, qphase_neg_pi]
    ring
  have w2 : qphase ((5 * Real.pi / 2) / 2) = -w := by
    rw [hw0, show ((5 * Real.pi / 2) / 2 : ℝ) = Real.pi / 4 + Real.pi by ring, qphase_add,
      qphase_pi]
    ring
  have w3 : qphase (-(Real.pi / 2) / 2) = -Complex.I * w := by
    rw [hw0, show (-(Real.pi / 2) / 2 : ℝ) = Real.pi / 4 + -Real.pi / 2 by ring, qphase_add,
      qphase_neg_half_pi]
    ring
  have w4 : qphase ((Real.pi / 2) / 2) = w := by
    rw [hw0]; congr 1; ring
  have wsqp : w ^ 2 = Complex.I := by
    rw [hw0, pow_two, ← qphase_add, show (Real.pi / 4 : ℝ) + Real.pi / 4 = Real.pi / 2 by ring]
    exact qphase_half_pi
  have hw : w = (Real.sqrt 2 : ℂ) * ((1 + Complex.I) / 2) := by
    rw [hw0, qphase_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hw' : w⁻¹ = (Real.sqrt 2 : ℂ) * ((1 - Complex.I) / 2) := by
    rw [hw0, ← qphase_neg, qphase_eq, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
  have hI5 : Complex.I ^ 5 = Complex.I := by linear_combination Complex.I * hI4
  have hI6 : Complex.I ^ 6 = -1 := by linear_combination Complex.I ^ 2 * hI4 + hI2
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rzGate, rzGate, rzGate, sxGate, diag2_sx_diag2_sx_diag2, rxGate, smul_mat2]
    congr 1 <;>
      simp only [w1, w2, w3, w4, ha, hb, hP1, hP2] <;>
      ring_nf <;> simp only [wsqp, hI2, hI3, hI4, hI5, hI6] <;> ring_nf <;>
      simp only [hI2] <;> ring
  · have k1 : qphase (- -Real.pi / 2) = Complex.I := by
      rw [show (- -Real.pi / 2 : ℝ) = Real.pi / 2 by ring]; exact qphase_half_pi
    have k2 : qphase (-Real.pi / 2) = -Complex.I := qphase_neg_half_pi
    have hc : Real.cos ((3 * Real.pi / 2) / 2) = -(Real.sqrt 2) / 2 := by
      rw [show ((3 * Real.pi / 2) / 2 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
      ring
    have hs : Real.sin ((3 * Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
      rw [show ((3 * Real.pi / 2) / 2 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    rw [rzGate, sxGate, diag2_mul_mat2_mul_diag2, rxGate, smul_mat2]
    congr 1 <;>
      simp only [k1, k2, hc, hs, ← hw0, hw] <;>
      push_cast <;> ring_nf <;> simp only [hsq2, hI2, hI3] <;> ring
  · have hc4 : Real.cos ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
      rw [show ((Real.pi / 2) / 2 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hs4 : Real.sin ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
      rw [show ((Real.pi / 2) / 2 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    rw [rxGate, sxGate, smul_mat2]
    congr 1 <;>
      simp only [hc4, hs4, ← hw0, hw'] <;>
      push_cast <;> ring_nf <;> simp only [hI2] <;> ring
  · simp [rxCompiledDepth, grid_diseq]
  · simp [rxCompiledDepth, grid_diseq]
  · simp [rxCompiledDepth, grid_diseq]

/-! ## Lemma 3.1 on `[0, 4π]`: pruning levels of `RX`, `RY`, `RZ`, `CRY` -/

private lemma two_pi_grid {θ : ℝ} {n : ℤ} (hθ : θ = 2 * (n : ℝ) * Real.pi) (h0 : 0 ≤ θ)
    (h4 : θ ≤ 4 * Real.pi) : θ = 0 ∨ θ = 2 * Real.pi ∨ θ = 4 * Real.pi := by
  have hn0 : 0 ≤ n := by
    by_contra hn
    have hn1 : n ≤ -1 := by omega
    have hn2 : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
    have : θ < 0 := by rw [hθ]; nlinarith [Real.pi_pos]
    linarith
  have hn2 : n ≤ 2 := by
    by_contra hn
    have hn3 : 3 ≤ n := by omega
    have hn4 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have : 4 * Real.pi < θ := by rw [hθ]; nlinarith [Real.pi_pos]
    linarith
  interval_cases n
  · exact Or.inl (by rw [hθ]; push_cast; ring)
  · exact Or.inr (Or.inl (by rw [hθ]; push_cast; ring))
  · exact Or.inr (Or.inr (by rw [hθ]; push_cast; ring))

private lemma pruning_levels_grid {n : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℂ) (θ : ℝ)
    (h0 : 0 ≤ θ) (h4 : θ ≤ 4 * Real.pi)
    (hG0 : G 0 = 1) (hG2 : G (2 * Real.pi) = -(1 : Matrix (Fin n) (Fin n) ℂ))
    (hG4 : G (4 * Real.pi) = 1)
    (hoff : ∀ c : ℂ, G θ = c • 1 → Real.sin (θ / 2) = 0) :
    IsPruningLevel G θ ↔ (θ = 0 ∨ θ = 2 * Real.pi ∨ θ = 4 * Real.pi) := by
  constructor
  · intro h
    unfold IsPruningLevel at h
    obtain ⟨c, -, hc⟩ := h
    have hs := hoff c hc
    rw [Real.sin_eq_zero_iff] at hs
    obtain ⟨k, hk⟩ := hs
    exact two_pi_grid (θ := θ) (n := k) (by linear_combination (-2) * hk) h0 h4
  · intro h
    show ∃ c : ℂ, star c * c = 1 ∧ G θ = c • 1
    rcases h with h | h | h
    · exact ⟨1, by simp, by rw [h, hG0]; simp⟩
    · exact ⟨-1, by simp, by rw [h, hG2]; simp⟩
    · exact ⟨1, by simp, by rw [h, hG4]; simp⟩

private lemma pruning_levels_grid_of_four_pi {n : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) (h0 : 0 ≤ θ) (h4 : θ ≤ 4 * Real.pi)
    (hG0 : G 0 = 1) (hG4 : G (4 * Real.pi) = 1)
    (h2 : ¬ ∃ c : ℂ, star c * c = 1 ∧ G (2 * Real.pi) = c • 1)
    (hoff : ∀ c : ℂ, G θ = c • 1 → Real.sin (θ / 2) = 0) :
    IsPruningLevel G θ ↔ (θ = 0 ∨ θ = 4 * Real.pi) := by
  constructor
  · intro h
    unfold IsPruningLevel at h
    obtain ⟨c, hcs, hc⟩ := h
    have hs := hoff c hc
    rw [Real.sin_eq_zero_iff] at hs
    obtain ⟨k, hk⟩ := hs
    rcases two_pi_grid (θ := θ) (n := k) (by linear_combination (-2) * hk) h0 h4 with h | h | h
    · exact Or.inl h
    · exact absurd ⟨c, hcs, by rw [← h]; exact hc⟩ h2
    · exact Or.inr h
  · intro h
    show ∃ c : ℂ, star c * c = 1 ∧ G θ = c • 1
    rcases h with h | h
    · exact ⟨1, by simp, by rw [h, hG0]; simp⟩
    · exact ⟨1, by simp, by rw [h, hG4]; simp⟩

/-- **Lemma 3.1 on `[0, 4π]` (Section 3.2 ①, p. 4; Fig. 4(a), (b), (d), (e), p. 5)**:
For parameters restricted to `[0, 4π]`, the pruning levels of `RX`, `RY` and `RZ` are exactly
`{0, 2π, 4π}` (`G(0) = G(4π) = I`, `G(2π) = -I`), while the pruning levels of `CRY` are exactly
`{0, 4π}`: `CRY(2π) = diag(1, 1, -1, -1)` flips only the target register conditioned on the control,
so it is not of the form `c • I` with `|c| = 1` (in Fig. 4(d) it is a quantization level). -/
theorem lemma3_1_rx_ry_rz_cry_pruning_levels (θ : ℝ) (h0 : 0 ≤ θ) (h4 : θ ≤ 4 * Real.pi) :
    (IsPruningLevel rxGate θ ↔ (θ = 0 ∨ θ = 2 * Real.pi ∨ θ = 4 * Real.pi)) ∧
    (IsPruningLevel ryGate θ ↔ (θ = 0 ∨ θ = 2 * Real.pi ∨ θ = 4 * Real.pi)) ∧
    (IsPruningLevel rzGate θ ↔ (θ = 0 ∨ θ = 2 * Real.pi ∨ θ = 4 * Real.pi)) ∧
    (IsPruningLevel cryGate θ ↔ (θ = 0 ∨ θ = 4 * Real.pi)) ∧
    ryGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    rzGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    cryGate (2 * Real.pi) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
  have hrx0 : rxGate 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rxGate, mat2]
  have hry0 : ryGate 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ryGate, mat2]
  have hrz0 : rzGate 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rzGate, diag2, mat2, qphase]
  have hcy0 : cryGate 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cryGate, ctrl4, ryGate, mat2]
  have hrx2 : rxGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rxGate, mat2, Real.cos_pi, Real.sin_pi]
  have hry2 : ryGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ryGate, mat2, Real.cos_pi, Real.sin_pi]
  have hrz2 : rzGate (2 * Real.pi) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have e1 : qphase (-(2 * Real.pi) / 2) = -1 := by
      rw [show (-(2 * Real.pi) / 2 : ℝ) = -Real.pi by ring, qphase_neg_pi]
    have e2 : qphase ((2 * Real.pi) / 2) = -1 := by
      rw [show ((2 * Real.pi) / 2 : ℝ) = Real.pi by ring, qphase_pi]
    rw [rzGate, e1, e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, mat2]
  have hcy2 : cryGate (2 * Real.pi) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cryGate, ctrl4, ryGate, mat2, Real.cos_pi, Real.sin_pi]
  have hcy2np : ¬ ∃ c : ℂ, star c * c = 1 ∧ cryGate (2 * Real.pi) = c • 1 := by
    rintro ⟨c, -, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h22 := congrFun (congrFun hc 2) 2
    rw [hcy2] at h00 h22
    simp at h00 h22
    rw [← h00] at h22
    norm_num at h22
  have hrx4 : rxGate (4 * Real.pi) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rxGate, mat2, show (4 * Real.pi) / 2 = 2 * Real.pi by ring, Real.cos_two_pi,
        Real.sin_two_pi]
  have hry4 : ryGate (4 * Real.pi) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ryGate, mat2, show (4 * Real.pi) / 2 = 2 * Real.pi by ring, Real.cos_two_pi,
        Real.sin_two_pi]
  have hrz4 : rzGate (4 * Real.pi) = 1 := by
    have e1 : qphase (-(4 * Real.pi) / 2) = 1 := by
      rw [show (-(4 * Real.pi) / 2 : ℝ) = -(2 * Real.pi) by ring, qphase_neg, qphase_two_pi]
      ring
    have e2 : qphase ((4 * Real.pi) / 2) = 1 := by
      rw [show ((4 * Real.pi) / 2 : ℝ) = 2 * Real.pi by ring]; exact qphase_two_pi
    rw [rzGate, e1, e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, mat2]
  have hcy4 : cryGate (4 * Real.pi) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cryGate, ctrl4, ryGate, mat2, show (4 * Real.pi) / 2 = 2 * Real.pi by ring,
        Real.cos_two_pi, Real.sin_two_pi]
  refine ⟨pruning_levels_grid rxGate θ h0 h4 hrx0 hrx2 hrx4 ?_,
    pruning_levels_grid ryGate θ h0 h4 hry0 hry2 hry4 ?_,
    pruning_levels_grid rzGate θ h0 h4 hrz0 hrz2 hrz4 ?_,
    pruning_levels_grid_of_four_pi cryGate θ h0 h4 hcy0 hcy4 hcy2np ?_, hry2, hrz2, hcy2⟩
  · intro c hc
    have h01 : rxGate θ 0 1 = 0 := by rw [hc]; simp
    rw [rxGate, mat2_apply01] at h01
    rcases mul_eq_zero.mp h01 with h | h
    · exact absurd h (by simp)
    · exact Complex.ofReal_eq_zero.mp h
  · intro c hc
    have h10 : ryGate θ 1 0 = 0 := by rw [hc]; simp
    rw [ryGate, mat2_apply10] at h10
    exact Complex.ofReal_eq_zero.mp h10
  · intro c hc
    have h00 : qphase (-θ / 2) = c := by
      have := congrFun (congrFun hc 0) 0
      rw [rzGate] at this
      simp only [diag2_apply00, smul_one_diag] at this
      exact this
    have h11 : qphase (θ / 2) = c := by
      have := congrFun (congrFun hc 1) 1
      rw [rzGate] at this
      simp only [diag2_apply11, smul_one_diag] at this
      exact this
    rw [show (-θ / 2 : ℝ) = -(θ / 2) by ring, qphase_neg] at h00
    have hsq : qphase (θ / 2) * qphase (θ / 2) = 1 := by
      nth_rewrite 1 [h11]
      rw [← h00]
      exact inv_mul_cancel₀ (qphase_ne_zero _)
    have h1 : qphase θ = 1 := by
      rw [← qphase_add, show (θ / 2 : ℝ) + θ / 2 = θ by ring] at hsq
      exact hsq
    have hre := congrArg Complex.re h1
    rw [qphase_eq] at hre
    have hc1 : Real.cos θ = 1 := by norm_num at hre; exact hre
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff θ).mp hc1
    rcases two_pi_grid (θ := θ) (n := k) (by rw [← hk]; ring) h0 h4 with h | h | h
    · rw [h]; simp
    · rw [h]; simp [Real.sin_pi]
    · rw [h, show (4 * Real.pi) / 2 = 2 * Real.pi by ring]; exact Real.sin_two_pi
  · intro c hc
    have h32 : cryGate θ 3 2 = 0 := by rw [hc]; simp
    rw [cryGate, ctrl4_apply32, ryGate, mat2_apply10] at h32
    exact Complex.ofReal_eq_zero.mp h32

/-! ## Lemma 3.2, Table 1, Fig. 4(d) and Corollary 3.1 -/

private lemma quantization_iff_of_max (len : ℝ → ℕ) (M : ℕ) (τ : ℝ) (hτ : len τ = M)
    (hle : ∀ σ, len σ ≤ M) : ∀ β, IsQuantizationLevel len β ↔ len β < M := by
  intro β
  constructor
  · intro h
    unfold IsQuantizationLevel at h
    obtain ⟨M', hle', ⟨τ', hτ'⟩, hlt⟩ := h
    have hM' : M' = M := by
      apply le_antisymm
      · have := hle τ'; rw [hτ'] at this; exact this
      · have := hle' τ; rw [hτ] at this; exact this
    rw [hM'] at hlt
    exact hlt
  · intro h
    show ∃ M, (∀ σ, len σ ≤ M) ∧ (∃ τ, len τ = M) ∧ len β < M
    exact ⟨M, hle, ⟨τ, hτ⟩, h⟩

/-- **Lemma 3.2, Table 1, Fig. 4(d) and Corollary 3.1 (Section 3.2 ②–③, pp. 4–5)**:
(i) The maximum IBM compiled depth of `RX` is `5` (attained at every non-listed parameter) and of `CRY`
    is `10`; by Lemma 3.2 a parameter is a quantization level iff its compiled depth is below the maximum;
    `3π/2` is a quantization level of `RX` (depth `3`).
(ii) Corollary 3.1 (compilation awareness): for a compiler whose basis set already contains `RX`
    (constant depth `1`) there is no quantization level at all.
(iii) Fig. 4(d): on the compression-level table `T(CRY) = {0, π, 2π, 3π, 4π}`, the parameters of
    compiled depth `0` are exactly `{0, 4π}` (pruning levels) and those of depth strictly between
    `0` and `10` are exactly `{π, 2π, 3π}` (quantization levels). -/
theorem lemma3_2_table1_levels_and_cor3_1_compilation_awareness :
    (∀ σ, rxCompiledDepth σ ≤ 5) ∧
    rxCompiledDepth (Real.pi / 4) = 5 ∧
    (∀ β, IsQuantizationLevel rxCompiledDepth β ↔ rxCompiledDepth β < 5) ∧
    IsQuantizationLevel rxCompiledDepth (3 * Real.pi / 2) ∧
    (¬ ∃ β, IsQuantizationLevel (fun _ => (1 : ℕ)) β) ∧
    (∀ σ, cryCompiledDepth σ ≤ 10) ∧
    cryCompiledDepth (Real.pi / 4) = 10 ∧
    (∀ β, β = 0 ∨ β = Real.pi ∨ β = 2 * Real.pi ∨ β = 3 * Real.pi ∨ β = 4 * Real.pi →
      ((cryCompiledDepth β = 0) ↔ (β = 0 ∨ β = 4 * Real.pi)) ∧
      ((0 < cryCompiledDepth β ∧ cryCompiledDepth β < 10) ↔
        (β = Real.pi ∨ β = 2 * Real.pi ∨ β = 3 * Real.pi)) ∧
      IsQuantizationLevel cryCompiledDepth β) := by
  have hrx : ∀ σ, rxCompiledDepth σ ≤ 5 := by
    intro σ
    unfold rxCompiledDepth
    split_ifs <;> norm_num
  have hrxatt : rxCompiledDepth (Real.pi / 4) = 5 := by
    simp [rxCompiledDepth, grid_diseq]
  have hrxq : ∀ β, IsQuantizationLevel rxCompiledDepth β ↔ rxCompiledDepth β < 5 :=
    quantization_iff_of_max _ 5 (Real.pi / 4) hrxatt hrx
  have hcy : ∀ σ, cryCompiledDepth σ ≤ 10 := by
    intro σ
    unfold cryCompiledDepth
    split_ifs <;> norm_num
  have hcyatt : cryCompiledDepth (Real.pi / 4) = 10 := by
    simp [cryCompiledDepth, grid_diseq]
  have hcyq : ∀ β, IsQuantizationLevel cryCompiledDepth β ↔ cryCompiledDepth β < 10 :=
    quantization_iff_of_max _ 10 (Real.pi / 4) hcyatt hcy
  refine ⟨hrx, hrxatt, hrxq, (hrxq _).2 (by simp [rxCompiledDepth, grid_diseq]), ?_, hcy, hcyatt, ?_⟩
  · intro h
    obtain ⟨β, hβ⟩ := h
    unfold IsQuantizationLevel at hβ
    obtain ⟨M, hle, ⟨τ, hτ⟩, hlt⟩ := hβ
    have hM : (1 : ℕ) = M := by simpa using hτ
    rw [← hM] at hlt
    simp at hlt
  · intro β hβ
    rcases hβ with h | h | h | h | h
    · rw [h]
      exact ⟨by simp [cryCompiledDepth],
        by simp [cryCompiledDepth]; exact Real.pi_ne_zero.symm,
        (hcyq _).2 (by simp [cryCompiledDepth])⟩
    · rw [h]
      exact ⟨by simp [cryCompiledDepth], by simp [cryCompiledDepth],
        (hcyq _).2 (by simp [cryCompiledDepth])⟩
    · rw [h]
      exact ⟨by simp [cryCompiledDepth], by simp [cryCompiledDepth],
        (hcyq _).2 (by simp [cryCompiledDepth])⟩
    · rw [h]
      exact ⟨by simp [cryCompiledDepth], by simp [cryCompiledDepth],
        (hcyq _).2 (by simp [cryCompiledDepth])⟩
    · rw [h]
      exact ⟨by simp [cryCompiledDepth], by simp [cryCompiledDepth],
        (hcyq _).2 (by simp [cryCompiledDepth])⟩

/-! ## Erratum `e001`: `CRZ(π)` is not a pruning level (Fig. 4(f), p. 5) -/

/-- **Confirmed erratum `e001` (Fig. 4(f) and the sentence "Figures 4(e)-(f) only contain the pruning
levels without quantization levels", p. 5)**: Fig. 4(f) lists `π` as a compression level of `CRZ`.
Under the Qiskit convention `CRZ(γ) = diag(1, 1, 1, e^{iγ})`, `CRZ(π) = diag(1, 1, 1, -1)` (the
controlled-`Z` gate) puts a relative phase `-1` on `|11⟩` only, exactly the kind of matrix that
Eq. (8) declares non-prunable for `CRX(2π) = diag(1, 1, -1, -1)`; under the symmetric convention
`CRZ'(π) = diag(-i, -i, -i, i)`. Neither is of the form `c • I` with `|c| = 1`, and both send the
Bell statistic `⟨v|·|v⟩` (`v = |00⟩ + |11⟩`, `⟨v|v⟩ = 2`) to `0`. -/
theorem erratum_e001_fig4f_crz_pi_is_not_a_pruning_level :
    crzGate Real.pi = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] ∧
    crxGate (2 * Real.pi) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] ∧
    ¬ IsPruningLevel crzGate Real.pi ∧
    ¬ IsPruningLevel crzSymGate Real.pi ∧
    (∑ x, star (bellVec x) * bellVec x = 2) ∧
    (∑ x, star (bellVec x) * ((crzGate Real.pi *ᵥ bellVec) x) = 0) ∧
    (∑ x, star (bellVec x) * ((crzSymGate Real.pi *ᵥ bellVec) x) = 0) := by
  have h00 : crzGate Real.pi 0 0 = (1 : ℂ) := by
    rw [crzGate]; exact diag4_apply00 1 1 1 (qphase Real.pi)
  have h33 : crzGate Real.pi 3 3 = qphase Real.pi := by
    rw [crzGate]; exact diag4_apply33 1 1 1 (qphase Real.pi)
  have s00 : crzSymGate Real.pi 0 0 = -Complex.I := by
    rw [crzSymGate]; exact diag4_apply00 (qphase (-Real.pi / 2)) (qphase (-Real.pi / 2))
      (qphase (-Real.pi / 2)) (qphase (Real.pi / 2)) |>.trans qphase_neg_half_pi
  have s33 : crzSymGate Real.pi 3 3 = Complex.I := by
    rw [crzSymGate]; exact diag4_apply33 (qphase (-Real.pi / 2)) (qphase (-Real.pi / 2))
      (qphase (-Real.pi / 2)) (qphase (Real.pi / 2)) |>.trans qphase_half_pi
  refine ⟨?_, crx_two_pi, ?_, ?_, bellVec_norm, ?_, ?_⟩
  · rw [diag4_crz_pi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag4]
  · intro h
    obtain ⟨c, -, hc⟩ := h
    have h1 : crzGate Real.pi 0 0 = c :=
      (congrFun (congrFun hc 0) 0).trans (smul_one_diag c 0)
    have h2 : crzGate Real.pi 3 3 = c :=
      (congrFun (congrFun hc 3) 3).trans (smul_one_diag c 3)
    rw [h00] at h1
    rw [h33, qphase_pi] at h2
    rw [← h1] at h2
    norm_num at h2
  · intro h
    obtain ⟨c, -, hc⟩ := h
    have h1 : crzSymGate Real.pi 0 0 = c :=
      (congrFun (congrFun hc 0) 0).trans (smul_one_diag c 0)
    have h2 : crzSymGate Real.pi 3 3 = c :=
      (congrFun (congrFun hc 3) 3).trans (smul_one_diag c 3)
    rw [s00] at h1
    rw [s33] at h2
    rw [← h1] at h2
    norm_num [Complex.ext_iff] at h2
  · rw [diag4_crz_pi]
    exact bell_expect_diag4 1 1 1 (-1) (by simp)
  · rw [diag4_crzsym_pi]
    exact bell_expect_diag4 (-Complex.I) (-Complex.I) (-Complex.I) Complex.I (by simp)

end QatlibQuantumMachineLearning.Papers.CompVQC22
