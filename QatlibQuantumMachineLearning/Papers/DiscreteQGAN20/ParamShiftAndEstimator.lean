module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Quantum Generative Adversarial Network for Generating Discrete Distribution (`DiscreteQGAN20`):
# Exact Parameter-Shift Derivatives for Controlled-Phase and Rotation Gates, Generator Gradient, and Two-Mini-Batch Estimator

Formalization of the mathematical and circuit-gradient results of:
* Haozhen Situ, Zhimin He, Yuyi Wang, Lvzhou Li, and Shenggen Zheng,
  "Quantum generative adversarial network for generating discrete distribution",
  Information Sciences 538, 193–208 (2020) / arXiv:1807.01235v6 (2020).

Covers:
* **Section 2.1–2.2 & Section 3 (pp. 4–6, 9–11): Circuit parameter counts, BAS size, and GAN equilibrium**:
  - General `N`-qubit `L`-layer generator: `3N` single-qubit rotations + `2N` entangling gates
    (`R_x` + `CP`) = `5NL` parameters; MPS generator (`N` nodes, `V + 1` active qubits, `L` layers
    per node): `5NL(V + 1)` parameters (matching Section 3.2 values `80, 120, 160, 180` for `N = 4`).
  - Bars-and-Stripes (`m × m`): `2^m + 2^m - 2 = 2^(m + 1) - 2` distinct patterns (`6` for `m = 2`).
  - Equilibrium loss at `D(x) = 1/2`: `J_D = J_G = -log(1/2) = log 2` (Eqs. (8), (11), p. 11).
* **Section 2.4 Eqs. (16)–(19) (pp. 7–8): Analytic parameter-shift for controlled-phase / projector gates**:
  - For any orthogonal projector `P` (`Pᴴ = P`, `P * P = P`) on a finite register `ι` (instantiated
    at `|11⟩⟨11|` for Eq. (7) `CP(θ) = diag(1, 1, 1, e^{iθ})` and embedded in any `N`-qubit circuit
    between arbitrary matrices `U_L, U_R`):
    - `U_P(θ) = 1 + (e^{iθ} - 1) P` is unitary and satisfies `U_P(θ + φ) = U_P(θ) U_P(φ)`;
    - Eq. (18) commutator identity: `[P, σ] = -(i/2) (U_P(π/2) σ U_P(π/2)ᴴ - U_P(-π/2) σ U_P(-π/2)ᴴ)`;
    - Eq. (19) exact calculus derivative: for every Hermitian `ρ₀` and basis outcome `x`,
      `d/dθ P_θ(x) = (1/2)(P_{θ + π/2}(x) - P_{θ - π/2}(x))`.
* **Section 2.4 Eq. (20) (p. 8): Analytic parameter-shift for `R_x`, `R_y`, `R_z` rotation gates**:
  - For any Hermitian involution `G` (`Gᴴ = G`, `G * G = 1`, instantiated at 1-qubit Pauli `X, Y, Z`
    matching Eq. (4)): `R_G(θ) = cos(θ/2) • 1 - i sin(θ/2) • G` is unitary, satisfies
    `R_G(θ + φ) = R_G(θ) R_G(φ)`, and obeys the exact calculus parameter-shift identity Eq. (20):
    `d/dθ P_θ(x) = (1/2)(P_{θ + π/2}(x) - P_{θ - π/2}(x))`.
* **Section 2.4 Eqs. (11)–(12), (21)–(22) (pp. 7–8): Generator objective gradient & two-mini-batch estimator**:
  - For `J_G(θ) = -∑_x P_θ(x) log D(x)` (Eq. (11)), Eq. (21) holds analytically:
    `d/dθ J_G(θ) = (1/2) E_{P_{θ-}}[log D] - (1/2) E_{P_{θ+}}[log D]`.
  - Under independent sampling of `B ≥ 1` samples from `P_{θ+}` and `B` samples from `P_{θ-}`
    (product probability law on `(Fin B → Ω) × (Fin B → Ω)`), the Eq. (22) mini-batch estimator
    `ĝ(x⁺, x⁻) = (1 / (2B)) (∑_k log D(x⁻_k) - ∑_k log D(x⁺_k))` is strictly unbiased
    (`E[ĝ] = d/dθ J_G`) with exact variance `(Var_{P_{θ-}}(log D) + Var_{P_{θ+}}(log D)) / (4B)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DiscreteQGAN20

open scoped BigOperators Matrix

/-! ## Section 1: Circuit gates (Eqs. (4), (7)), parameter counts, and BAS size -/

/-- General projector-phase gate `U_P(θ) = 1 + (e^{iθ} - 1) P` on a finite register `ι`. -/
noncomputable def projPhaseGate {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) (θ : ℝ) :
    Matrix ι ι ℂ :=
  (1 : Matrix ι ι ℂ) + (Complex.exp ((θ : ℂ) * Complex.I) - 1) • P

/-- Two-qubit `|11⟩⟨11|` projector on `Fin 4`. -/
def proj11 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

/-- Controlled-phase gate `CP(θ) = diag(1, 1, 1, e^{iθ})` (Eq. (7), p. 5). -/
noncomputable def cpGate (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := projPhaseGate proj11 θ

/-- General involutory-generator rotation `R_G(θ) = cos(θ/2) • 1 - i sin(θ/2) • G`. -/
noncomputable def involRotGate {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℂ) (θ : ℝ) :
    Matrix ι ι ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix ι ι ℂ) +
    (-Complex.I * (Real.sin (θ / 2) : ℂ)) • G

/-- Single-qubit Pauli matrices `X`, `Y`, `Z`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Circuit outcome weight `⟨x| U_L G(θ) U_R ρ₀ (U_L G(θ) U_R)† |x⟩` (real part for Born probability). -/
noncomputable def circuitProb {ι : Type*} [Fintype ι]
    (U_L U_R ρ₀ : Matrix ι ι ℂ) (G : ℝ → Matrix ι ι ℂ) (θ : ℝ) (x : ι) : ℝ :=
  ((U_L * G θ * U_R * ρ₀ * (U_L * G θ * U_R)ᴴ) x x).re

/-- Generator objective `J_G(θ) = -∑_x P_θ(x) log D(x)` (Eq. (11), p. 7). -/
noncomputable def generatorObj {ι : Type*} [Fintype ι]
    (P : ℝ → ι → ℝ) (D : ι → ℝ) (θ : ℝ) : ℝ :=
  -∑ x : ι, P θ x * Real.log (D x)

/-- Two-mini-batch gradient estimator Eq. (22) (p. 8) for general scalar score `f(x) = log D(x)`. -/
noncomputable def miniBatchGradEst {Ω : Type*} {B : ℕ}
    (f : Ω → ℝ) (xPlus xMinus : Fin B → Ω) : ℝ :=
  (1 / (2 * (B : ℝ))) * ((∑ k : Fin B, f (xMinus k)) - (∑ k : Fin B, f (xPlus k)))

/-- Product-distribution expectation of `h : (Fin B → Ω) → ℝ` under `B` i.i.d. draws from `p`. -/
def iidExpect {Ω : Type*} [Fintype Ω] {B : ℕ} (p : Ω → ℝ) (h : (Fin B → Ω) → ℝ) : ℝ :=
  ∑ s : Fin B → Ω, (∏ k : Fin B, p (s k)) * h s

/-- Joint independent expectation over `x⁺ ~ p⁺^B` and `x⁻ ~ p⁻^B`. -/
def jointBatchExpect {Ω : Type*} [Fintype Ω] {B : ℕ}
    (pPlus pMinus : Ω → ℝ) (h : (Fin B → Ω) → (Fin B → Ω) → ℝ) : ℝ :=
  ∑ sP : Fin B → Ω, ∑ sM : Fin B → Ω,
    (∏ k : Fin B, pPlus (sP k)) * (∏ k : Fin B, pMinus (sM k)) * h sP sM

/-- General `N`-qubit `L`-layer generator parameter count `5 N L` (Section 2.1, p. 6). -/
def generalCircuitParams (N L : ℕ) : ℕ := 5 * N * L

/-- MPS generator parameter count `5 N L (V + 1)` (Section 2.2, p. 6). -/
def mpsCircuitParams (N L V : ℕ) : ℕ := 5 * N * L * (V + 1)

/-- Number of distinct `m × m` Bars-and-Stripes patterns `2^(m + 1) - 2` (Section 3, p. 10). -/
def basPatternCount (m : ℕ) : ℕ := 2 ^ (m + 1) - 2

/-! ## Internal algebraic helpers -/

private lemma cexp_mul_I_conj (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

private lemma projPhaseGate_conjTranspose {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hPh : Pᴴ = P) (θ : ℝ) :
    (projPhaseGate P θ)ᴴ = projPhaseGate P (-θ) := by
  unfold projPhaseGate
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hPh,
    star_sub, star_one, cexp_mul_I_conj]
  push_cast
  rfl

private lemma projPhaseGate_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP2 : P * P = P) (θ φ : ℝ) :
    projPhaseGate P θ * projPhaseGate P φ = projPhaseGate P (θ + φ) := by
  unfold projPhaseGate
  have hexp : Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hP2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hexp]
  ring

private lemma projPhaseGate_zero {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) :
    projPhaseGate P 0 = 1 := by
  unfold projPhaseGate
  simp

private lemma projPhaseGate_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hPh : Pᴴ = P) (hP2 : P * P = P) (θ : ℝ) :
    (projPhaseGate P θ)ᴴ * projPhaseGate P θ = 1 ∧
    projPhaseGate P θ * (projPhaseGate P θ)ᴴ = 1 := by
  rw [projPhaseGate_conjTranspose P hPh θ, projPhaseGate_mul P hP2, projPhaseGate_mul P hP2]
  simp [projPhaseGate_zero]

private lemma projPhaseGate_commutator_eq18 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P σ : Matrix ι ι ℂ) (hPh : Pᴴ = P) (_hP2 : P * P = P) :
    P * σ - σ * P =
      (-Complex.I / 2) •
        (projPhaseGate P (Real.pi / 2) * σ * (projPhaseGate P (Real.pi / 2))ᴴ -
         projPhaseGate P (-(Real.pi / 2)) * σ * (projPhaseGate P (-(Real.pi / 2)))ᴴ) := by
  have hep : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hem : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I]
    rw [show ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hUp : projPhaseGate P (Real.pi / 2) = 1 + (Complex.I - 1) • P := by
    unfold projPhaseGate; rw [hep]
  have hUm : projPhaseGate P (-(Real.pi / 2)) = 1 + (-Complex.I - 1) • P := by
    unfold projPhaseGate; rw [hem]
  rw [projPhaseGate_conjTranspose P hPh, projPhaseGate_conjTranspose P hPh, neg_neg, hUp, hUm]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

private lemma involRotGate_conjTranspose {ι : Type*} [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hGh : Gᴴ = G) (θ : ℝ) :
    (involRotGate G θ)ᴴ = involRotGate G (-θ) := by
  unfold involRotGate
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hGh]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [show (-θ / 2 : ℝ) = -(θ / 2) by ring, Real.cos_neg, Real.sin_neg]
  push_cast
  congr 2
  ring

private lemma involRotGate_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG2 : G * G = 1) (θ φ : ℝ) :
    involRotGate G θ * involRotGate G φ = involRotGate G (θ + φ) := by
  unfold involRotGate
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hG2]
  have hcos : Real.cos ((θ + φ) / 2) =
      Real.cos (θ / 2) * Real.cos (φ / 2) - Real.sin (θ / 2) * Real.sin (φ / 2) := by
    rw [show (θ + φ) / 2 = θ / 2 + φ / 2 by ring, Real.cos_add]
  have hsin : Real.sin ((θ + φ) / 2) =
      Real.sin (θ / 2) * Real.cos (φ / 2) + Real.cos (θ / 2) * Real.sin (φ / 2) := by
    rw [show (θ + φ) / 2 = θ / 2 + φ / 2 by ring, Real.sin_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hcos, hsin]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

private lemma involRotGate_zero {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℂ) :
    involRotGate G 0 = 1 := by
  unfold involRotGate
  simp

private lemma involRotGate_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hGh : Gᴴ = G) (hG2 : G * G = 1) (θ : ℝ) :
    (involRotGate G θ)ᴴ * involRotGate G θ = 1 ∧
    involRotGate G θ * (involRotGate G θ)ᴴ = 1 := by
  rw [involRotGate_conjTranspose G hGh θ, involRotGate_mul G hG2, involRotGate_mul G hG2]
  simp [involRotGate_zero]

/-! ## Calculus lemma: sinusoidal family `a + b cos θ + c sin θ` has exact `π/2` parameter-shift derivative -/

private lemma hasDerivAt_trig_param_shift (a b c θ : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * Real.cos t + c * Real.sin t)
      ((1 / 2 : ℝ) * ((a + b * Real.cos (θ + Real.pi / 2) + c * Real.sin (θ + Real.pi / 2)) -
        (a + b * Real.cos (θ - Real.pi / 2) + c * Real.sin (θ - Real.pi / 2)))) θ := by
  have hd : HasDerivAt (fun t : ℝ => a + b * Real.cos t + c * Real.sin t)
      (0 + b * (-Real.sin θ) + c * Real.cos θ) θ :=
    ((hasDerivAt_const θ a).add ((Real.hasDerivAt_cos θ).const_mul b)).add
      ((Real.hasDerivAt_sin θ).const_mul c)
  convert hd using 1
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring

/-! ## Theorem 1: Circuit parameter counts, BAS size, and equilibrium loss -/

/-- **Sections 2.1–2.2 & Section 3 (pp. 4–6, 9–11): Parameter counts, BAS size, and GAN equilibrium.**
(i) General generator `5NL` and MPS generator `5NL(V + 1)` match Section 3.2's four parameter counts
    (`80, 120, 160, 180` for `N = 4`);
(ii) `m × m` Bars-and-Stripes count `2^m + 2^m - 2 = 2^(m + 1) - 2` (`6` for `m = 2`);
(iii) At Nash equilibrium `D(x) = 1/2`, both `J_D` (Eq. (8)) and `J_G` (Eq. (11)) equal `-log(1/2) = log 2`. -/
theorem sec2_sec3_circuit_counts_bas_and_equilibrium
    {Ω : Type*} [Fintype Ω] (N L _V m : ℕ) (_hm : 1 ≤ m)
    (pd pg : Ω → ℝ) (hpd : ∑ x, pd x = 1) (hpg : ∑ x, pg x = 1) :
    generalCircuitParams N L = 3 * N * L + 2 * N * L ∧
    mpsCircuitParams 4 2 1 = 80 ∧
    mpsCircuitParams 4 2 2 = 120 ∧
    mpsCircuitParams 4 2 3 = 160 ∧
    mpsCircuitParams 4 3 2 = 180 ∧
    basPatternCount m = 2 ^ m + 2 ^ m - 2 ∧
    basPatternCount 2 = 6 ∧
    -(1 / 2 : ℝ) * ((∑ x, pd x * Real.log (1 / 2 : ℝ)) +
      (∑ x, pg x * Real.log (1 - (1 / 2 : ℝ)))) = Real.log 2 ∧
    -(∑ x, pg x * Real.log (1 / 2 : ℝ)) = Real.log 2 := by
  have hlog : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
    rw [pow_succ]; omega
  refine ⟨by unfold generalCircuitParams; ring, by decide, by decide, by decide, by decide,
    by unfold basPatternCount; rw [h2m], by decide, ?_, ?_⟩
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Finset.sum_mul, ← Finset.sum_mul, hpd, hpg]
    linarith [hlog]
  · rw [← Finset.sum_mul, hpg, one_mul, hlog]

/-! ## Theorem 2: Exact parameter-shift rule for controlled-phase / projector gates (Eqs. (16)–(19)) -/

/-- **Section 2.4 Eqs. (7), (16)–(19) (pp. 5, 7–8): Controlled-phase / projector-gate parameter-shift rule.**
For ANY finite register `ι`, orthogonal projector `P` (`Pᴴ = P`, `P * P = P`), surrounding circuit
matrices `U_L, U_R`, initial state `ρ₀`, outcome `x`, and angle `θ`:
(i) `U_P(θ)` is unitary and forms a one-parameter group `U_P(θ + φ) = U_P(θ) U_P(φ)`, instantiated at
    `CP(θ) = diag(1, 1, 1, e^{iθ})` (`P = |11⟩⟨11|`);
(ii) Eq. (18) commutator identity holds exactly:
     `[P, σ] = -(i/2) (U_P(π/2) σ U_P(π/2)ᴴ - U_P(-π/2) σ U_P(-π/2)ᴴ)`;
(iii) Eq. (19) exact calculus derivative:
      `HasDerivAt (fun t => circuitProb U_L U_R ρ₀ (projPhaseGate P) t x)
         ((1/2) * (circuitProb ... (θ + π/2) x - circuitProb ... (θ - π/2) x)) θ`. -/
theorem eq16_to_eq19_cp_projector_parameter_shift
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P U_L U_R ρ₀ σ : Matrix ι ι ℂ) (hPh : Pᴴ = P) (hP2 : P * P = P) (x : ι) (θ φ : ℝ) :
    cpGate θ = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, Complex.exp ((θ : ℂ) * Complex.I)] ∧
    (proj11ᴴ = proj11 ∧ proj11 * proj11 = proj11) ∧
    ((projPhaseGate P θ)ᴴ * projPhaseGate P θ = 1 ∧
      projPhaseGate P θ * (projPhaseGate P θ)ᴴ = 1) ∧
    (projPhaseGate P θ * projPhaseGate P φ = projPhaseGate P (θ + φ)) ∧
    (P * σ - σ * P =
      (-Complex.I / 2) •
        (projPhaseGate P (Real.pi / 2) * σ * (projPhaseGate P (Real.pi / 2))ᴴ -
         projPhaseGate P (-(Real.pi / 2)) * σ * (projPhaseGate P (-(Real.pi / 2)))ᴴ)) ∧
    HasDerivAt (fun t : ℝ => circuitProb U_L U_R ρ₀ (projPhaseGate P) t x)
      ((1 / 2 : ℝ) * (circuitProb U_L U_R ρ₀ (projPhaseGate P) (θ + Real.pi / 2) x -
        circuitProb U_L U_R ρ₀ (projPhaseGate P) (θ - Real.pi / 2) x)) θ := by
  have hcp : cpGate θ =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, Complex.exp ((θ : ℂ) * Complex.I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cpGate, projPhaseGate, proj11]
  have hp11 : proj11ᴴ = proj11 ∧ proj11 * proj11 = proj11 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [proj11]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [proj11, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hcp, hp11, projPhaseGate_unitary P hPh hP2 θ, projPhaseGate_mul P hP2 θ φ,
    projPhaseGate_commutator_eq18 P σ hPh hP2, ?_⟩
  -- Express circuitProb(t) = a + b cos t + c sin t using U_P(t) = Q + e^{it} P (Q = 1 - P).
  let Q : Matrix ι ι ℂ := 1 - P
  let A : Matrix ι ι ℂ := U_L * Q * U_R
  let B : Matrix ι ι ℂ := U_L * P * U_R
  let c0 : ℂ := (A * ρ₀ * Aᴴ + B * ρ₀ * Bᴴ) x x
  let cP : ℂ := (B * ρ₀ * Aᴴ) x x
  let cM : ℂ := (A * ρ₀ * Bᴴ) x x
  have hdecomp : ∀ t : ℝ,
      circuitProb U_L U_R ρ₀ (projPhaseGate P) t x =
        c0.re + (cP.re + cM.re) * Real.cos t + (-cP.im + cM.im) * Real.sin t := by
    intro t
    have hUt : U_L * projPhaseGate P t * U_R = A + Complex.exp ((t : ℂ) * Complex.I) • B := by
      have h1 : projPhaseGate P t = Q + Complex.exp ((t : ℂ) * Complex.I) • P := by
        unfold projPhaseGate
        dsimp only [Q]
        rw [sub_smul, one_smul]
        abel
      rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hUtH : (U_L * projPhaseGate P t * U_R)ᴴ =
        Aᴴ + Complex.exp ((-(t : ℂ)) * Complex.I) • Bᴴ := by
      rw [hUt, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, cexp_mul_I_conj]
    have heMul : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((-(t : ℂ)) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hmat : U_L * projPhaseGate P t * U_R * ρ₀ * (U_L * projPhaseGate P t * U_R)ᴴ =
        (A * ρ₀ * Aᴴ + B * ρ₀ * Bᴴ) +
        Complex.exp ((t : ℂ) * Complex.I) • (B * ρ₀ * Aᴴ) +
        Complex.exp ((-(t : ℂ)) * Complex.I) • (A * ρ₀ * Bᴴ) := by
      rw [hUtH, hUt]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, mul_comm (Complex.exp ((-(t : ℂ)) * Complex.I)), heMul, one_smul]
      abel
    unfold circuitProb
    rw [hmat]
    dsimp only [c0, cP, cM]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re]
    have hreP : (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t := by
      rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
        Complex.mul_re, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have himP : (Complex.exp ((t : ℂ) * Complex.I)).im = Real.sin t := by
      rw [Complex.exp_mul_I, Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im,
        Complex.mul_im, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hreM : (Complex.exp ((-(t : ℂ)) * Complex.I)).re = Real.cos t := by
      rw [show (-(t : ℂ)) * Complex.I = (((-t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
        Complex.mul_re, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_neg]
      ring
    have himM : (Complex.exp ((-(t : ℂ)) * Complex.I)).im = -Real.sin t := by
      rw [show (-(t : ℂ)) * Complex.I = (((-t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im,
        Complex.mul_im, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.sin_neg]
      ring
    rw [hreP, himP, hreM, himM]
    ring
  simp_rw [hdecomp]
  exact hasDerivAt_trig_param_shift c0.re (cP.re + cM.re) (-cP.im + cM.im) θ

/-! ## Theorem 3: Exact parameter-shift rule for `R_x`, `R_y`, `R_z` / involutory rotations (Eq. (20)) -/

/-- **Section 2.4 Eq. (4) & Eq. (20) (pp. 5, 8): Rotation-gate parameter-shift rule.**
For ANY finite register `ι`, Hermitian involution `G` (`Gᴴ = G`, `G * G = 1`, instantiated at 1-qubit
`pauliX, pauliY, pauliZ` giving Eq. (4) `Rx, Ry, Rz`), surrounding matrices `U_L, U_R`, state `ρ₀`,
outcome `x`, and angle `θ`:
(i) `R_G(θ) = cos(θ/2) • 1 - i sin(θ/2) • G` is unitary and satisfies `R_G(θ + φ) = R_G(θ) R_G(φ)`;
(ii) `pauliX, pauliY, pauliZ` are Hermitian involutions;
(iii) Eq. (20) exact calculus derivative:
      `HasDerivAt (fun t => circuitProb U_L U_R ρ₀ (involRotGate G) t x)
         ((1/2) * (circuitProb ... (θ + π/2) x - circuitProb ... (θ - π/2) x)) θ`. -/
theorem eq20_rotation_parameter_shift
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U_L U_R ρ₀ : Matrix ι ι ℂ) (hGh : Gᴴ = G) (hG2 : G * G = 1) (x : ι) (θ φ : ℝ) :
    (pauliXᴴ = pauliX ∧ pauliX * pauliX = 1) ∧
    (pauliYᴴ = pauliY ∧ pauliY * pauliY = 1) ∧
    (pauliZᴴ = pauliZ ∧ pauliZ * pauliZ = 1) ∧
    ((involRotGate G θ)ᴴ * involRotGate G θ = 1 ∧
      involRotGate G θ * (involRotGate G θ)ᴴ = 1) ∧
    (involRotGate G θ * involRotGate G φ = involRotGate G (θ + φ)) ∧
    HasDerivAt (fun t : ℝ => circuitProb U_L U_R ρ₀ (involRotGate G) t x)
      ((1 / 2 : ℝ) * (circuitProb U_L U_R ρ₀ (involRotGate G) (θ + Real.pi / 2) x -
        circuitProb U_L U_R ρ₀ (involRotGate G) (θ - Real.pi / 2) x)) θ := by
  have hX : pauliXᴴ = pauliX ∧ pauliX * pauliX = 1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hY : pauliYᴴ = pauliY ∧ pauliY * pauliY = 1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ : pauliZᴴ = pauliZ ∧ pauliZ * pauliZ = 1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hX, hY, hZ, involRotGate_unitary G hGh hG2 θ, involRotGate_mul G hG2 θ φ, ?_⟩
  -- Express circuitProb(t) = a + b cos t + c sin t via double-angle identities for cos²(t/2), sin²(t/2), sin(t/2)cos(t/2).
  let A : Matrix ι ι ℂ := U_L * U_R
  let B : Matrix ι ι ℂ := U_L * G * U_R
  let cAA : ℂ := (A * ρ₀ * Aᴴ) x x
  let cBB : ℂ := (B * ρ₀ * Bᴴ) x x
  let cAB : ℂ := (A * ρ₀ * Bᴴ) x x
  let cBA : ℂ := (B * ρ₀ * Aᴴ) x x
  have hdecomp : ∀ t : ℝ,
      circuitProb U_L U_R ρ₀ (involRotGate G) t x =
        ((cAA.re + cBB.re) / 2) + ((cAA.re - cBB.re) / 2) * Real.cos t +
          ((cBA.im - cAB.im) / 2) * Real.sin t := by
    intro t
    have hUt : U_L * involRotGate G t * U_R =
        (Real.cos (t / 2) : ℂ) • A + (-Complex.I * (Real.sin (t / 2) : ℂ)) • B := by
      unfold involRotGate
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul]
    have hUtH : (U_L * involRotGate G t * U_R)ᴴ =
        (Real.cos (t / 2) : ℂ) • Aᴴ + (Complex.I * (Real.sin (t / 2) : ℂ)) • Bᴴ := by
      rw [hUt, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
      simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hmat : U_L * involRotGate G t * U_R * ρ₀ * (U_L * involRotGate G t * U_R)ᴴ =
        ((Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ)) • (A * ρ₀ * Aᴴ) +
        (Complex.I * ((Real.cos (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ))) • (A * ρ₀ * Bᴴ) +
        (-Complex.I * ((Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ))) • (B * ρ₀ * Aᴴ) +
        ((Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) • (B * ρ₀ * Bᴴ) := by
      rw [hUtH, hUt]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul]
      have hI2 : (Complex.I * (Real.sin (t / 2) : ℂ)) * (-Complex.I * (Real.sin (t / 2) : ℂ)) =
          (Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ) := by
        calc (Complex.I * (Real.sin (t / 2) : ℂ)) * (-Complex.I * (Real.sin (t / 2) : ℂ))
            = -(Complex.I ^ 2) * ((Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) := by ring
          _ = (Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ) := by rw [Complex.I_sq]; ring
      have h1 : (Complex.I * (Real.sin (t / 2) : ℂ)) * (Real.cos (t / 2) : ℂ) =
          Complex.I * ((Real.cos (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) := by ring
      have h2 : (Real.cos (t / 2) : ℂ) * (-Complex.I * (Real.sin (t / 2) : ℂ)) =
          -Complex.I * ((Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ)) := by ring
      rw [hI2, h1, h2]
      abel
    unfold circuitProb
    rw [hmat]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hcos_sq : Real.cos (t / 2) * Real.cos (t / 2) = (1 + Real.cos t) / 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have hsin_sq : Real.sin (t / 2) * Real.sin (t / 2) = (1 - Real.cos t) / 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      nlinarith
    have hsin_cos : Real.sin (t / 2) * Real.cos (t / 2) = Real.sin t / 2 := by
      have := Real.sin_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have hcos_sin : Real.cos (t / 2) * Real.sin (t / 2) = Real.sin t / 2 := by
      rw [mul_comm, hsin_cos]
    dsimp only [cAA, cBB, cAB, cBA]
    rw [hcos_sq, hsin_sq, hsin_cos, hcos_sin]
    ring
  simp_rw [hdecomp]
  exact hasDerivAt_trig_param_shift ((cAA.re + cBB.re) / 2) ((cAA.re - cBB.re) / 2)
    ((cBA.im - cAB.im) / 2) θ

/-! ## Theorem 4: Generator objective gradient (Eqs. (11)–(12), (21)) and two-mini-batch estimator (Eq. (22)) -/

private lemma sum_prod_eq_prod_sum {Ω : Type*} [Fintype Ω] {B : ℕ} (p : Ω → ℝ) :
    (∑ s : Fin B → Ω, ∏ k : Fin B, p (s k)) = (∑ x : Ω, p x) ^ B := by
  rw [← Fintype.prod_sum (fun (_ : Fin B) (x : Ω) => p x)]
  simp

private lemma iidExpect_coord {Ω : Type*} [Fintype Ω] {B : ℕ}
    (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℝ) (i : Fin B) :
    iidExpect p (fun s => f (s i)) = ∑ x : Ω, p x * f x := by
  let g : Fin B → Ω → ℝ := fun k y => if k = i then p y * f y else p y
  have hg : (∏ k : Fin B, ∑ x : Ω, g k x) = ∑ x : Ω, p x * f x := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : Ω, g k x) (Finset.mem_univ i)]
    have hrest : (∏ k ∈ Finset.univ.erase i, ∑ x : Ω, g k x) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [g, (Finset.mem_erase.mp hk).1, ↓reduceIte]
      exact hp
    rw [hrest, mul_one]
    simp only [g, ↓reduceIte]
  unfold iidExpect
  have hfact : ∀ s : Fin B → Ω,
      (∏ k : Fin B, p (s k)) * f (s i) = ∏ k : Fin B, g k (s k) := by
    intro s
    have hi : i ∈ (Finset.univ : Finset (Fin B)) := Finset.mem_univ i
    rw [← Finset.mul_prod_erase Finset.univ (fun k => p (s k)) hi]
    symm
    rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (s k)) hi]
    simp only [g, ↓reduceIte]
    have hrest : (∏ k ∈ Finset.univ.erase i, g k (s k)) = ∏ k ∈ Finset.univ.erase i, p (s k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [g, (Finset.mem_erase.mp hk).1]
    rw [hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum, hg]

private lemma iidExpect_coord_pair {Ω : Type*} [Fintype Ω] {B : ℕ}
    (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℝ) (i j : Fin B) (hij : i ≠ j) :
    iidExpect p (fun s => f (s i) * f (s j)) = (∑ x : Ω, p x * f x) * (∑ x : Ω, p x * f x) := by
  let g : Fin B → Ω → ℝ := fun k y => if k = i ∨ k = j then p y * f y else p y
  have hg : (∏ k : Fin B, ∑ x : Ω, g k x) =
      (∑ x : Ω, p x * f x) * (∑ x : Ω, p x * f x) := by
    have hi : i ∈ (Finset.univ : Finset (Fin B)) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hi, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : Ω, g k x) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [g, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        or_self, ↓reduceIte]
      exact hp
    rw [hrest, mul_one]
    simp only [g, true_or, or_true, ↓reduceIte]
  unfold iidExpect
  have hfact : ∀ s : Fin B → Ω,
      (∏ k : Fin B, p (s k)) * (f (s i) * f (s j)) = ∏ k : Fin B, g k (s k) := by
    intro s
    have hi : i ∈ (Finset.univ : Finset (Fin B)) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => p (s k)) hi,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p (s k)) hj]
    symm
    rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (s k)) hi,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (s k)) hj]
    simp only [g, true_or, or_true, ↓reduceIte]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, g k (s k)) =
        ∏ k ∈ (Finset.univ.erase i).erase j, p (s k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [g, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum, hg]

/-- **Section 2.4 Eqs. (11)–(12), (21)–(22) (pp. 7–8): Generator gradient and two-mini-batch estimator.**
(i) Whenever each outcome probability satisfies the parameter-shift rule
    `HasDerivAt (fun t => P t x) ((1/2) * (P (θ + π/2) x - P (θ - π/2) x)) θ`, the generator
    objective `J_G(θ) = -∑_x P_θ(x) log D(x)` satisfies Eq. (21):
    `HasDerivAt (generatorObj P D) ((1/2) * ∑_x P(θ - π/2) x * log(D x) - (1/2) * ∑_x P(θ + π/2) x * log(D x)) θ`.
(ii) For ANY distributions `pPlus, pMinus` (`∑ pPlus = ∑ pMinus = 1`), score `f : Ω → ℝ`, and batch
     size `B ≥ 1`, under the independent product sampling law on `(Fin B → Ω) × (Fin B → Ω)`:
     - **Unbiasedness**: `E[ĝ] = (1/2)(μ⁻ - μ⁺)` where `μ± = ∑_x p±(x) f(x)`;
     - **Exact variance**: `E[(ĝ - (1/2)(μ⁻ - μ⁺))²] = (v⁻ + v⁺) / (4 B)` where
       `v± = ∑_x p±(x) (f(x) - μ±)²`. -/
theorem eq21_eq22_generator_gradient_and_minibatch_estimator
    {Ω : Type*} [Fintype Ω] (P : ℝ → Ω → ℝ) (D : Ω → ℝ) (θ : ℝ)
    (hshift : ∀ x : Ω, HasDerivAt (fun t => P t x)
      ((1 / 2 : ℝ) * (P (θ + Real.pi / 2) x - P (θ - Real.pi / 2) x)) θ)
    (B : ℕ) (hB : 0 < B) (pPlus pMinus : Ω → ℝ)
    (hpP : ∑ x, pPlus x = 1) (hpM : ∑ x, pMinus x = 1) (f : Ω → ℝ) :
    HasDerivAt (generatorObj P D)
      ((1 / 2 : ℝ) * (∑ x : Ω, P (θ - Real.pi / 2) x * Real.log (D x)) -
       (1 / 2 : ℝ) * (∑ x : Ω, P (θ + Real.pi / 2) x * Real.log (D x))) θ ∧
    (let μP := ∑ x : Ω, pPlus x * f x
     let μM := ∑ x : Ω, pMinus x * f x
     let vP := ∑ x : Ω, pPlus x * (f x - μP) ^ 2
     let vM := ∑ x : Ω, pMinus x * (f x - μM) ^ 2
     jointBatchExpect pPlus pMinus (miniBatchGradEst (B := B) f) = (1 / 2 : ℝ) * (μM - μP) ∧
     jointBatchExpect pPlus pMinus
       (fun sP sM => (miniBatchGradEst (B := B) f sP sM - (1 / 2 : ℝ) * (μM - μP)) ^ 2) =
       (vM + vP) / (4 * (B : ℝ))) := by
  constructor
  · have hsum : HasDerivAt (fun t => ∑ x : Ω, P t x * Real.log (D x))
        (∑ x : Ω, ((1 / 2 : ℝ) * (P (θ + Real.pi / 2) x - P (θ - Real.pi / 2) x)) *
          Real.log (D x)) θ := by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => (hshift x).mul_const (Real.log (D x)))
      exact h1
    have hneg := hsum.neg
    unfold generatorObj
    convert hneg using 1
    have hsplit : ∀ x : Ω,
        1 / 2 * (P (θ + Real.pi / 2) x - P (θ - Real.pi / 2) x) * Real.log (D x) =
          1 / 2 * (P (θ + Real.pi / 2) x * Real.log (D x)) -
          1 / 2 * (P (θ - Real.pi / 2) x * Real.log (D x)) := fun x => by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · dsimp only
    set μP := ∑ x : Ω, pPlus x * f x
    set μM := ∑ x : Ω, pMinus x * f x
    set vP := ∑ x : Ω, pPlus x * (f x - μP) ^ 2
    set vM := ∑ x : Ω, pMinus x * (f x - μM) ^ 2
    have hBR : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hB)
    have htotP : (∑ s : Fin B → Ω, ∏ k : Fin B, pPlus (s k)) = 1 := by
      rw [sum_prod_eq_prod_sum, hpP, one_pow]
    have htotM : (∑ s : Fin B → Ω, ∏ k : Fin B, pMinus (s k)) = 1 := by
      rw [sum_prod_eq_prod_sum, hpM, one_pow]
    have hmean_sum : ∀ (p : Ω → ℝ) (hp : ∑ x, p x = 1) (g : Ω → ℝ),
        iidExpect p (fun s : Fin B → Ω => ∑ k : Fin B, g (s k)) =
          (B : ℝ) * (∑ x : Ω, p x * g x) := by
      intro p hp g
      unfold iidExpect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin B,
          (∑ s : Fin B → Ω, (∏ j : Fin B, p (s j)) * g (s k)) = ∑ x : Ω, p x * g x :=
        fun k => iidExpect_coord p hp g k
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hvar_sum : ∀ (p : Ω → ℝ) (hp : ∑ x, p x = 1) (g : Ω → ℝ),
        (∑ x : Ω, p x * g x) = 0 →
        iidExpect p (fun s : Fin B → Ω => (∑ k : Fin B, g (s k)) ^ 2) =
          (B : ℝ) * (∑ x : Ω, p x * g x ^ 2) := by
      intro p hp g hg0
      have hsq : ∀ s : Fin B → Ω,
          (∑ k : Fin B, g (s k)) ^ 2 = ∑ i : Fin B, ∑ j : Fin B, g (s i) * g (s j) := by
        intro s; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      unfold iidExpect
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin B,
          (∑ s : Fin B → Ω, ∑ j : Fin B, (∏ k : Fin B, p (s k)) * (g (s i) * g (s j))) =
            ∑ x : Ω, p x * g x ^ 2 := by
        intro i
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single i]
        · have := iidExpect_coord p hp (fun x => g x ^ 2) i
          unfold iidExpect at this
          simpa [sq] using this
        · intro j _ hji
          have := iidExpect_coord_pair p hp g i j hji.symm
          unfold iidExpect at this
          rw [this, hg0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hcentP : (∑ x : Ω, pPlus x * (f x - μP)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpP, one_mul]
      dsimp only [μP]; ring
    have hcentM : (∑ x : Ω, pMinus x * (f x - μM)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpM, one_mul]
      dsimp only [μM]; ring
    have hmeanP := hmean_sum pPlus hpP f
    have hmeanM := hmean_sum pMinus hpM f
    have hmeanCP : iidExpect pPlus (fun s : Fin B → Ω => ∑ k : Fin B, (f (s k) - μP)) = 0 := by
      rw [hmean_sum pPlus hpP (fun x => f x - μP), hcentP, mul_zero]
    have hmeanCM : iidExpect pMinus (fun s : Fin B → Ω => ∑ k : Fin B, (f (s k) - μM)) = 0 := by
      rw [hmean_sum pMinus hpM (fun x => f x - μM), hcentM, mul_zero]
    have hvarP := hvar_sum pPlus hpP (fun x => f x - μP) hcentP
    have hvarM := hvar_sum pMinus hpM (fun x => f x - μM) hcentM
    constructor
    · unfold jointBatchExpect miniBatchGradEst
      have hsplit : ∀ sP sM : Fin B → Ω,
          (∏ k : Fin B, pPlus (sP k)) * (∏ k : Fin B, pMinus (sM k)) *
            ((1 / (2 * (B : ℝ))) * ((∑ k : Fin B, f (sM k)) - (∑ k : Fin B, f (sP k)))) =
          (1 / (2 * (B : ℝ))) *
            ((∏ k : Fin B, pPlus (sP k)) * ((∏ k : Fin B, pMinus (sM k)) * (∑ k : Fin B, f (sM k))) -
             ((∏ k : Fin B, pPlus (sP k)) * (∑ k : Fin B, f (sP k))) * (∏ k : Fin B, pMinus (sM k))) := by
        intro sP sM; ring
      simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      unfold iidExpect at hmeanP hmeanM
      rw [htotP, htotM, hmeanP, hmeanM]
      field_simp [hBR]
      ring
    · unfold jointBatchExpect miniBatchGradEst
      let SP : (Fin B → Ω) → ℝ := fun s => ∑ k : Fin B, (f (s k) - μP)
      let SM : (Fin B → Ω) → ℝ := fun s => ∑ k : Fin B, (f (s k) - μM)
      have hdiff : ∀ sP sM : Fin B → Ω,
          (1 / (2 * (B : ℝ))) * ((∑ k : Fin B, f (sM k)) - (∑ k : Fin B, f (sP k))) -
            (1 / 2 : ℝ) * (μM - μP) =
          (1 / (2 * (B : ℝ))) * (SM sM - SP sP) := by
        intro sP sM
        dsimp only [SM, SP]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hBR]
        ring
      simp_rw [hdiff]
      have hexp : ∀ sP sM : Fin B → Ω,
          (∏ k : Fin B, pPlus (sP k)) * (∏ k : Fin B, pMinus (sM k)) *
            ((1 / (2 * (B : ℝ))) * (SM sM - SP sP)) ^ 2 =
          (1 / (4 * (B : ℝ) ^ 2)) *
            ((∏ k : Fin B, pPlus (sP k)) * ((∏ k : Fin B, pMinus (sM k)) * SM sM ^ 2) +
             ((∏ k : Fin B, pPlus (sP k)) * SP sP ^ 2) * (∏ k : Fin B, pMinus (sM k)) -
             2 * (((∏ k : Fin B, pPlus (sP k)) * SP sP) * ((∏ k : Fin B, pMinus (sM k)) * SM sM))) := by
        intro sP sM; ring
      simp_rw [hexp]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmeanCP' : (∑ s : Fin B → Ω, (∏ k : Fin B, pPlus (s k)) * SP s) = 0 := hmeanCP
      have hmeanCM' : (∑ s : Fin B → Ω, (∏ k : Fin B, pMinus (s k)) * SM s) = 0 := hmeanCM
      have hvarP' : (∑ s : Fin B → Ω, (∏ k : Fin B, pPlus (s k)) * SP s ^ 2) = (B : ℝ) * vP := hvarP
      have hvarM' : (∑ s : Fin B → Ω, (∏ k : Fin B, pMinus (s k)) * SM s ^ 2) = (B : ℝ) * vM := hvarM
      rw [htotP, htotM, hmeanCP', hmeanCM', hvarP', hvarM']
      field_simp [hBR]
      ring

end QatlibQuantumMachineLearning.Papers.DiscreteQGAN20
