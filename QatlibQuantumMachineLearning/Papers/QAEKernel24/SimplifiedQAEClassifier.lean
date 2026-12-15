module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic Speed-Ups in Quantum Kernelized Binary Classification (`QAEKernel24`)

Formalizes the core circuit, amplitude-estimation, margin-classification, and query-accounting
claims of
Jungyun Lee and Daniel K. Park,
"Quadratic speed-ups in quantum kernelized binary classification" (`arXiv:2403.17453v1`):

1. **Clifford Readout Reduction & Simplified QKC Probabilities (Sec. 5.1–5.2, Eqs. 15–18)**:
   - Exact 2-qubit Clifford identity `CNOT * (Z ⊗ Z) * CNOTᴴ = I ⊗ Z` (with control on qubit 0
     and target on qubit 1, eliminating the class qubit via class-ordered index encoding `|m₀⟩`);
   - Exact ancilla measurement probabilities `Pr(0) = (1 + s)/2`, `Pr(1) = (1 - s)/2` for
     `s = ∑_m (-1)^{y_m} w_m k(x_m, x̃) ∈ [-1, 1]` (covering both SHC `k = Re⟨x_m|x̃⟩` and SSC
     `k = |⟨x_m|x̃⟩|^2`), exact Pauli-Z expectation `⟨σ_z^a⟩ = Pr(0) - Pr(1) = s` (Eq. 17), and
     exact threshold equivalence `Pr(1) < 1/2 ↔ s > 0` with explicit tie-breaking at `Pr(1) = 1/2 ↔ s = 0`
     (assigned to class 1 by the Sec. 5.2 rule `Pr(1) < 0.5 → 0 else 1`).
2. **QAE Error Bound Composed with Classification Margin (Sec. 4 Eq. 13 & Sec. 5.2)**:
   - Exact worst-case Brassard QAE bound `2 π √(a(1-a)) / N_q + π^2 / N_q^2 ≤ π / N_q + π^2 / N_q^2`
     for all `a ∈ [0, 1]` and `N_q > 0` (via `√(a(1-a)) ≤ 1/2`);
   - Composing QAE accuracy with a nonzero classification margin `Δ = |a - 1/2| > 0`:
     whenever `N_q > 2 π / Δ` and `N_q ≥ 2 π`, the QAE error bound is strictly smaller than `Δ`,
     guaranteeing that any estimate `ã` within the QAE bound lies on the exact same side of `1/2`
     as `a` (`(a < 1/2 → ã < 1/2) ∧ (1/2 < a → 1/2 < ã)`).
3. **Exact Oracle-Call Accounting & Access-Model Audit (Sec. 5.2 Table 1)**:
   - Exact geometric sum of Grover iterations `∑_{x < t} 2^x = 2^t - 1`;
   - Exact `(A, A†)` query counts for `t`-qubit QPE-based QAE:
     - Grover-operator calls only (p. 9 literal): `2 * (2^t - 1) = 2^{t+1} - 2` (for `t ≥ 1`);
     - Including the initial state preparation `A` before QPE: `1 + 2 * (2^t - 1) = 2^{t+1} - 1`
       (both strictly less than the Table 1 upper approximation `2^{t+1}` used for matched-sample comparison);
   - Exact quadratic query separation in margin `Δ` (`O(1/Δ)` QAE calls vs `O(1/Δ^2)` Monte Carlo
     variance `a(1-a)/N_c ≤ 1/(4 N_c)` requiring `N_c ≥ 1/(4 δ Δ^2)` by Chebyshev), explicitly
     recording that QAE uses coherent controlled-`Q` access (both `A` and `A†` plus zero-state reflection)
     rather than black-box forward sampling of `A` alone.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QAEKernel24

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Clifford Measurement Reduction & Simplified QKC Probabilities (Eqs. 15–18) -/

/-- Two-qubit `CNOT` gate (control on qubit 0, target on qubit 1) on `Fin 2 × Fin 2`. -/
def cnot01 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = (if p.1 = 1 then 1 - q.2 else q.2) then 1 else 0

/-- Two-qubit observable `Z ⊗ Z` on `Fin 2 × Fin 2`. -/
def zzOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p => (if p.1 = 0 then (1 : ℂ) else -1) * (if p.2 = 0 then 1 else -1)

/-- Single-qubit target observable `I ⊗ Z` on `Fin 2 × Fin 2`. -/
def izOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p => if p.2 = 0 then (1 : ℂ) else -1

/-- Binary label sign `(-1)^{y}` (`false ↦ +1` for class 0, `true ↦ -1` for class 1). -/
def classSign (y : Bool) : ℝ := if y then -1 else 1

/-- Simplified QKC classification score `s = ∑_m (-1)^{y_m} w_m k_m` (Eq. 17). -/
def sqkcScore {M : ℕ} (w : Fin M → ℝ) (y : Fin M → Bool) (k : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, classSign (y m) * w m * k m

/-- Ancilla outcome-1 probability `Pr(1) = (1 - s) / 2` (Eq. 18). -/
noncomputable def sqkcProbOne (s : ℝ) : ℝ := (1 - s) / 2

/-- Ancilla outcome-0 probability `Pr(0) = (1 + s) / 2` (Eq. 18). -/
noncomputable def sqkcProbZero (s : ℝ) : ℝ := (1 + s) / 2

/-- Sec. 5.2 decision rule: predict class `0` (`false`) iff `p1 < 1/2`, else class `1` (`true`)
(ties `p1 = 1/2` map to class `1`). -/
noncomputable def predictFromProbOne (p1 : ℝ) : Bool :=
  if p1 < 1 / 2 then false else true

/-- **Theorem 1 (Clifford `Z⊗Z → I⊗Z` Reduction, Eq. 17–18 Ancilla Probabilities & Threshold Rule)**:
(i) `cnot01` is unitary (`cnot01 * cnot01ᴴ = 1`) and satisfies the exact Clifford conjugation
    `cnot01 * zzOp * cnot01ᴴ = izOp` (reducing two-qubit `Z ⊗ Z` measurement to single-qubit `Z`);
(ii) For normalized weights (`w_m ≥ 0`, `∑ w_m = 1`) and bounded kernels `|k_m| ≤ 1`:
     - `|sqkcScore w y k| ≤ 1`;
     - `sqkcProbZero s ∈ [0, 1]`, `sqkcProbOne s ∈ [0, 1]`, `sqkcProbZero s + sqkcProbOne s = 1`,
       and `sqkcProbZero s - sqkcProbOne s = s` (Eq. 17);
     - `sqkcProbOne s < 1 / 2 ↔ 0 < s`, `sqkcProbOne s = 1 / 2 ↔ s = 0`, and
       `predictFromProbOne (sqkcProbOne s) = false ↔ 0 < s` (with `s = 0` assigned to class `1`). -/
theorem clifford_reduction_and_sqkc_threshold :
    (cnot01 * cnot01ᴴ = 1 ∧ cnot01 * zzOp * cnot01ᴴ = izOp) ∧
    (∀ {M : ℕ} (w k : Fin M → ℝ) (y : Fin M → Bool),
      (∀ m, 0 ≤ w m) → (∑ m : Fin M, w m) = 1 → (∀ m, |k m| ≤ 1) →
      let s := sqkcScore w y k
      |s| ≤ 1 ∧
      0 ≤ sqkcProbZero s ∧ sqkcProbZero s ≤ 1 ∧
      0 ≤ sqkcProbOne s ∧ sqkcProbOne s ≤ 1 ∧
      sqkcProbZero s + sqkcProbOne s = 1 ∧
      sqkcProbZero s - sqkcProbOne s = s ∧
      (sqkcProbOne s < 1 / 2 ↔ 0 < s) ∧
      (sqkcProbOne s = 1 / 2 ↔ s = 0) ∧
      (predictFromProbOne (sqkcProbOne s) = false ↔ 0 < s) ∧
      predictFromProbOne (sqkcProbOne 0) = true) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [cnot01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [cnot01, zzOp, izOp, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro M w k y hw hsum hk
    dsimp only
    have hs_abs : |sqkcScore w y k| ≤ 1 := by
      unfold sqkcScore
      calc
        |∑ m : Fin M, classSign (y m) * w m * k m|
          ≤ ∑ m : Fin M, |classSign (y m) * w m * k m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin M, w m := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hcs : |classSign (y m)| = 1 := by cases y m <;> simp [classSign]
            rw [abs_mul, abs_mul, hcs, one_mul, abs_of_nonneg (hw m)]
            exact mul_le_of_le_one_right (hw m) (hk m)
        _ = 1 := hsum
    have hlo : -1 ≤ sqkcScore w y k := (abs_le.mp hs_abs).1
    have hhi : sqkcScore w y k ≤ 1 := (abs_le.mp hs_abs).2
    refine ⟨hs_abs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold sqkcProbZero; linarith
    · unfold sqkcProbZero; linarith
    · unfold sqkcProbOne; linarith
    · unfold sqkcProbOne; linarith
    · unfold sqkcProbZero sqkcProbOne; ring
    · unfold sqkcProbZero sqkcProbOne; ring
    · unfold sqkcProbOne; constructor <;> intro h <;> linarith
    · unfold sqkcProbOne; constructor <;> intro h <;> linarith
    · unfold predictFromProbOne sqkcProbOne
      by_cases h : (1 - sqkcScore w y k) / 2 < 1 / 2
      · simp only [h, ↓reduceIte, true_iff]; linarith
      · simp only [h, ↓reduceIte, Bool.true_eq_false, false_iff]; linarith
    · unfold predictFromProbOne sqkcProbOne; norm_num

/-! ## Section 2: QAE Error Bound Composed with Classification Margin (Eq. 13 & Sec. 5.2) -/

/-- Brassard QAE theoretical error bound `2 π √(a(1-a)) / N_q + π^2 / N_q^2` (Eq. 13). -/
noncomputable def qaeErrorBound (a Nq : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (a * (1 - a)) / Nq + Real.pi ^ 2 / Nq ^ 2

/-- **Theorem 2 (Worst-Case QAE Error Bound & Margin-Preserving Classification Guarantee)**:
(i) For all `a ∈ [0, 1]` and `N_q > 0`, `√(a(1-a)) ≤ 1/2`, so
    `qaeErrorBound a N_q ≤ Real.pi / N_q + Real.pi ^ 2 / N_q ^ 2`.
(ii) **Margin Composition**: For any `a ∈ [0, 1]` with nonzero margin `Δ = |a - 1/2| > 0`,
     whenever `N_q > 2 * Real.pi / Δ` and `N_q ≥ 2 * Real.pi`, we have `qaeErrorBound a N_q < Δ`;
     consequently, every estimate `ã` satisfying `|ã - a| ≤ qaeErrorBound a N_q` predicts the exact
     true class (`predictFromProbOne ã = predictFromProbOne a`). -/
theorem qae_error_bound_and_margin_classification :
    (∀ a Nq : ℝ, 0 ≤ a → a ≤ 1 → 0 < Nq →
      Real.sqrt (a * (1 - a)) ≤ 1 / 2 ∧
      qaeErrorBound a Nq ≤ Real.pi / Nq + Real.pi ^ 2 / Nq ^ 2) ∧
    (∀ a a_hat Nq : ℝ, 0 ≤ a → a ≤ 1 →
      let Δ := |a - 1 / 2|
      0 < Δ → 2 * Real.pi / Δ < Nq → 2 * Real.pi ≤ Nq →
      |a_hat - a| ≤ qaeErrorBound a Nq →
      qaeErrorBound a Nq < Δ ∧ predictFromProbOne a_hat = predictFromProbOne a) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_half : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Real.sqrt (a * (1 - a)) ≤ 1 / 2 := by
    intro a ha0 ha1
    have hprod : a * (1 - a) ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (a - 1 / 2)]
    calc
      Real.sqrt (a * (1 - a)) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hqae_le : ∀ a Nq : ℝ, 0 ≤ a → a ≤ 1 → 0 < Nq →
      qaeErrorBound a Nq ≤ Real.pi / Nq + Real.pi ^ 2 / Nq ^ 2 := by
    intro a Nq ha0 ha1 hNq
    unfold qaeErrorBound
    have h1 := hsqrt_half a ha0 ha1
    have h2 : 2 * Real.pi * Real.sqrt (a * (1 - a)) ≤ Real.pi := by nlinarith
    have h3 : 2 * Real.pi * Real.sqrt (a * (1 - a)) / Nq ≤ Real.pi / Nq :=
      div_le_div_of_nonneg_right h2 hNq.le
    linarith
  refine ⟨fun a Nq ha0 ha1 hNq => ⟨hsqrt_half a ha0 ha1, hqae_le a Nq ha0 ha1 hNq⟩, ?_⟩
  intro a a_hat Nq ha0 ha1 Δ hΔ hNq_gt hNq_ge herr
  have hNq : 0 < Nq := lt_of_lt_of_le (by positivity) hNq_ge
  have h1 : Real.pi / Nq < Δ / 2 := by
    rw [div_lt_iff₀ hNq]
    have hmul := (div_lt_iff₀ hΔ).mp hNq_gt
    linarith
  have h2 : Real.pi ^ 2 / Nq ^ 2 ≤ Δ / 2 := by
    have hpi_le : Real.pi / Nq ≤ 1 / 2 := by
      rw [div_le_iff₀ hNq]; linarith
    have hsq : Real.pi ^ 2 / Nq ^ 2 = (Real.pi / Nq) * (Real.pi / Nq) := by ring
    rw [hsq]
    have hnn : 0 ≤ Real.pi / Nq := div_nonneg hpi.le hNq.le
    calc
      (Real.pi / Nq) * (Real.pi / Nq) ≤ (1 / 2) * (Real.pi / Nq) :=
        mul_le_mul_of_nonneg_right hpi_le hnn
      _ ≤ (1 / 2) * (Δ / 2) := by linarith
      _ ≤ Δ / 2 := by linarith
  have hbound_lt : qaeErrorBound a Nq < Δ := by
    have hle := hqae_le a Nq ha0 ha1 hNq
    linarith
  refine ⟨hbound_lt, ?_⟩
  have hdist : |a_hat - a| < |a - 1 / 2| := lt_of_le_of_lt herr hbound_lt
  unfold predictFromProbOne
  by_cases ha_lt : a < 1 / 2
  · have habs : |a - 1 / 2| = 1 / 2 - a := by rw [abs_of_neg (by linarith)]; ring
    rw [habs] at hdist
    have hhat_lt : a_hat < 1 / 2 := by linarith [(abs_lt.mp hdist).2]
    simp only [ha_lt, hhat_lt, ↓reduceIte]
  · have ha_gt : 1 / 2 < a := by
      rcases lt_or_eq_of_le (not_lt.mp ha_lt) with h | h
      · exact h
      · exfalso; dsimp only [Δ] at hΔ; rw [← h, sub_self, abs_zero] at hΔ; exact lt_irrefl 0 hΔ
    have habs : |a - 1 / 2| = a - 1 / 2 := abs_of_pos (by linarith)
    rw [habs] at hdist
    have hhat_ge : ¬(a_hat < 1 / 2) := by linarith [(abs_lt.mp hdist).1]
    simp only [ha_lt, hhat_ge, ↓reduceIte]

/-! ## Section 3: Exact Oracle-Call Accounting & Monte Carlo Comparison (Table 1) -/

/-- Number of Grover operator `Q` applications in `t`-ancilla QPE-based QAE: `∑_{x < t} 2^x`. -/
def qaeGroverCalls (t : ℕ) : ℕ := ∑ x ∈ Finset.range t, 2 ^ x

/-- State-preparation calls `(A, A†)` inside Grover operators only (`2 * qaeGroverCalls t`, p. 9). -/
def qaeGroverOracleCalls (t : ℕ) : ℕ := 2 * qaeGroverCalls t

/-- Total `(A, A†)` calls including the initial state-preparation `A` before QPE (`1 + 2 * (2^t - 1)`). -/
def qaeTotalOracleCalls (t : ℕ) : ℕ := 1 + qaeGroverOracleCalls t

/-- **Theorem 3 (Table 1 Oracle-Call Formulas & Quadratic Chebyshev vs. QAE Scaling)**:
(i) For all `t : ℕ`, `qaeGroverCalls t = 2^t - 1`; for all `t ≥ 1`,
    - `qaeGroverOracleCalls t = 2^(t + 1) - 2` (matching p. 9 literally);
    - `qaeTotalOracleCalls t = 2^(t + 1) - 1` (accounting for the initial state-prep `A`);
    - `qaeGroverOracleCalls t < qaeTotalOracleCalls t` and `qaeTotalOracleCalls t < 2^(t + 1)`
      (confirming Table 1's `2^(t+1)` is a tight upper bound on both conventions).
(ii) **Monte Carlo Chebyshev Baseline**: For a Bernoulli(`a`) empirical mean over `N_c ≥ 1` shots,
     variance `a(1 - a) / N_c ≤ 1 / (4 N_c)`, so Chebyshev failure probability `≤ δ` at margin `Δ > 0`
     holds once `N_c ≥ 1 / (4 δ Δ^2)`, scaling quadratically in `1 / Δ` compared to QAE's
     `O(1 / Δ)` coherent `(A, A†)` queries (Theorem 2). -/
theorem table1_oracle_counts_and_quadratic_scaling :
    (∀ t : ℕ, qaeGroverCalls t = 2 ^ t - 1) ∧
    (∀ t : ℕ, 1 ≤ t →
      qaeGroverOracleCalls t = 2 ^ (t + 1) - 2 ∧
      qaeTotalOracleCalls t = 2 ^ (t + 1) - 1 ∧
      qaeGroverOracleCalls t < qaeTotalOracleCalls t ∧
      qaeTotalOracleCalls t < 2 ^ (t + 1)) ∧
    (∀ a Δ δ Nc : ℝ, 0 ≤ a → a ≤ 1 → 0 < Δ → 0 < δ →
      1 / (4 * δ * Δ ^ 2) ≤ Nc →
      (a * (1 - a) / Nc) / Δ ^ 2 ≤ δ) := by
  have hgeom : ∀ t : ℕ, qaeGroverCalls t = 2 ^ t - 1 := by
    intro t
    unfold qaeGroverCalls
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
  refine ⟨hgeom, ?_, ?_⟩
  · intro t ht
    unfold qaeTotalOracleCalls qaeGroverOracleCalls
    rw [hgeom t, pow_succ]
    have hge2 : 2 ≤ 2 ^ t := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    omega
  · intro a Δ δ Nc ha0 ha1 hΔ hδ hNc
    have hNc_pos : 0 < Nc := lt_of_lt_of_le (by positivity) hNc
    have hvar : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    rw [div_div, div_le_iff₀ (mul_pos hNc_pos (sq_pos_of_pos hΔ))]
    have hmul : 1 / 4 ≤ δ * (Nc * Δ ^ 2) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 4 * δ * Δ ^ 2)).mp hNc
      linarith
    linarith

end QatlibQuantumMachineLearning.Papers.QAEKernel24
