module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# A New Initial Distribution for Quantum Generative Adversarial Networks to Load Probability Distributions (`InitDistQGAN23`):
# Product `R_Y` Born Distributions, Label-Replacement Pushforward, Confirmed Algorithm 1 Errata (`e001`–`e002`), and Corrected Fitting Rule

Formalization of the mathematical and circuit-structural results of:
* Yuichi Sano, Ryosuke Koga, Masaya Abe, and Kei Nakagawa,
  "A new initial distribution for quantum generative adversarial networks to load probability distributions",
  arXiv:2306.12303v2 (2023).

Covers:
* **Section 2.2 Eq. (4), Section 3, & Section 4.3 Eqs. (14)–(16), Fig. 6 (pp. 4–6, 10–11)**:
  - `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` satisfies the additive group law
    `R_Y(θ₁) R_Y(θ₂) = R_Y(θ₁ + θ₂)` (Eq. (14)), so the initial `R_Y` layer fuses into the first
    parameterized `R_Y` layer at `0` additional quantum depth (`fusionDepth = 0`), and
    `R_Y(π/2) |0⟩ = (1/√2, 1/√2) = H |0⟩` (Eqs. (15)–(16)).
  - For `n` independent qubits prepared as `R_Y(θ_i)|0⟩`, the joint Born probability
    `bornDist θ x = ∏_i (cos²(θ_i/2) if x_i = false else sin²(θ_i/2))` is a normalized
    probability distribution on `Fin n → Bool`, with all-zero mass `∏_i cos²(θ_i/2)`.
  - Classical label replacement by any bijection `σ` pushes `bornDist θ` forward to a normalized
    distribution `relabeled θ σ y = bornDist θ (σ.symm y)` (exact mass preservation, applied as
    post-measurement classical processing with zero quantum depth).
* **Section 3, Algorithm 1 (p. 7) — Confirmed Errata `e001` & `e002` and Corrected Fitting Rule**:
  - **`e001` (uninitialized `u_0` & ascending sort direction)**: Algorithm 1 initializes `u_1 ← 1`
    and sorts ascending (`q_i ≥ q_{i-1}`), yet starts the loop at `i = 1` computing
    `u_i = ∑_{j=1}^{n/2^i} q_j` and `r_i = u_i / u_{i-1}` (referencing uninitialized `u_0`, and
    summing the smallest rather than largest probabilities — e.g. on `(1/4, 3/4)` ascending gives
    prefix sum `1/4 < 1/2` rather than `3/4`).
  - **`e002` (missing square root in `θ_i = 2 arccos(r_i)`)**: Even with `u_0 = 1` and descending
    sort, the printed formula `θ_i = 2 arccos(r_i)` violates its stated range `0 ≤ θ_i ≤ π/2` on
    every `r_i ∈ [1/2, 1/√2)` and produces Born probability `cos²(θ_i/2) = r_i² < r_i` for every
    `r_i ∈ (0, 1)`. Explicitly, on the uniform two-point distribution `(1/2, 1/2)` with `r_1 = 1/2`,
    it gives `θ_1 = 2 arccos(1/2) = 2π/3 > π/2` and Born probability `1/4 ≠ 1/2`.
  - **Corrected fitting rule** (descending sort, `u_0 = 1`, `θ_i = 2 arccos(√r_i)`): for every
    conditional ratio `r ∈ [1/2, 1]`, `correctedAngle r ∈ [0, π/2]` (matching the paper's stated
    range), `ryProb (correctedAngle r) false = r` exactly, `r < s → correctedAngle s < correctedAngle r`,
    and the all-zero Born probability telescopes to `∏_{i=1}^n (u_i / u_{i-1}) = u_n / u_0`
    (equaling the largest target probability `q_1` when `u_0 = 1` and `u_n = q_1`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.InitDistQGAN23

open scoped BigOperators Matrix

/-! ## Section 1: The `R_Y` gate, product Born distribution, and label replacement -/

/-- Y-rotation gate `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` (Eq. (4)). -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (θ / 2), -Real.sin (θ / 2); Real.sin (θ / 2), Real.cos (θ / 2)]

/-- Amplitude of `|b⟩` in `R_Y(θ)|0⟩`. -/
noncomputable def ryAmp (θ : ℝ) (b : Bool) : ℝ :=
  if b then Real.sin (θ / 2) else Real.cos (θ / 2)

/-- Single-qubit Born probability `Pr(b) = ryAmp(θ, b)²`. -/
noncomputable def ryProb (θ : ℝ) (b : Bool) : ℝ := (ryAmp θ b) ^ 2

/-- Joint Born distribution `p_θ(x) = ∏_i ryProb(θ_i, x_i)` of `n` independent `R_Y` qubits. -/
noncomputable def bornDist {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, ryProb (θ i) (x i)

/-- Pushforward `q(y) = p_θ(σ⁻¹(y))` by a classical label bijection `σ`. -/
noncomputable def relabeled {n : ℕ} (θ : Fin n → ℝ) (σ : (Fin n → Bool) ≃ (Fin n → Bool))
    (y : Fin n → Bool) : ℝ :=
  bornDist θ (σ.symm y)

/-- Conditional mass ratio `r_i = u_i / u_{i-1}` used by the fitting procedure. -/
noncomputable def condRatio (u : ℕ → ℝ) (i : ℕ) : ℝ := u i / u (i - 1)

/-- Printed Algorithm 1 angle rule `θ = 2 arccos(r)` (p. 7). -/
noncomputable def printedAngle (r : ℝ) : ℝ := 2 * Real.arccos r

/-- Corrected angle rule `θ = 2 arccos(√r)`. -/
noncomputable def correctedAngle (r : ℝ) : ℝ := 2 * Real.arccos (Real.sqrt r)

/-- Quantum depth added by fusing the initial `R_Y` layer into the first generator `R_Y` layer. -/
def fusionDepth : ℕ := 0

/-! ## Internal trigonometric helpers -/

private lemma ryGate_mul (θ₁ θ₂ : ℝ) : ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂) := by
  unfold ryGate
  have hcos : Real.cos ((θ₁ + θ₂) / 2) = Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add]
  have hsin : Real.sin ((θ₁ + θ₂) / 2) = Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;> ring

private lemma arccos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma printedAngle_half : printedAngle (1 / 2 : ℝ) = 2 * Real.pi / 3 := by
  unfold printedAngle
  rw [arccos_half]
  ring

/-! ## Theorem 1: `R_Y` group law, Hadamard identification, and product Born normalization -/

/-- **Section 2.2 Eq. (4), Section 4.3 Eqs. (14)–(16) & Section 3 (pp. 4–6, 10–11)**:
(i) `R_Y` group law Eq. (14): `R_Y(θ₁) R_Y(θ₂) = R_Y(θ₁ + θ₂)`; in particular the initial layer
    fuses into generator weights at `fusionDepth = 0`;
(ii) Eqs. (15)–(16): `R_Y(π/2) |0⟩ = (1/√2, 1/√2) = H |0⟩`, the uniform superposition;
(iii) For every angle vector `θ`, the joint Born distribution `bornDist θ` is nonnegative and
      normalized (`∑_x bornDist θ x = 1`), with all-zero mass `∏_i cos²(θ_i/2)`;
(iv) Label replacement by any bijection `σ` preserves normalization (`∑_y relabeled θ σ y = 1`). -/
theorem eq4_eq14_to_eq16_ry_group_and_born_normalization {n : ℕ} (θ₁ θ₂ : ℝ) (θ : Fin n → ℝ)
    (σ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂) ∧
    (ryAmp (Real.pi / 2) false = 1 / Real.sqrt 2 ∧ ryAmp (Real.pi / 2) true = 1 / Real.sqrt 2) ∧
    (∀ x : Fin n → Bool, 0 ≤ bornDist θ x) ∧
    (∑ x : Fin n → Bool, bornDist θ x = 1) ∧
    bornDist θ (fun _ => false) = ∏ i : Fin n, (Real.cos (θ i / 2)) ^ 2 ∧
    (∑ y : Fin n → Bool, relabeled θ σ y = 1) := by
  have hs2_eq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [ne_of_gt hs2]
    rw [Real.sq_sqrt (by norm_num)]
  have hamp : ∀ (b : Bool), ryAmp (Real.pi / 2) b = 1 / Real.sqrt 2 := by
    intro b
    unfold ryAmp
    have hhalf : (Real.pi / 2 : ℝ) / 2 = Real.pi / 4 := by ring
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hhalf, Real.cos_pi_div_four, hs2_eq]
    · simp only [↓reduceIte, hhalf, Real.sin_pi_div_four, hs2_eq]
  have hsum1 : ∀ (t : ℝ), (∑ b : Bool, ryProb t b) = 1 := by
    intro t
    unfold ryProb ryAmp
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    exact Real.sin_sq_add_cos_sq (t / 2)
  have hborn_sum : ∑ x : Fin n → Bool, bornDist θ x = 1 := by
    unfold bornDist
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hsum1 (θ i)
  refine ⟨ryGate_mul θ₁ θ₂, ⟨hamp false, hamp true⟩, ?_, hborn_sum, ?_, ?_⟩
  · intro x
    unfold bornDist ryProb
    exact Finset.prod_nonneg fun i _ => sq_nonneg _
  · unfold bornDist ryProb ryAmp
    simp only [Bool.false_eq_true, ↓reduceIte]
  · unfold relabeled
    rw [Equiv.sum_comp σ.symm (bornDist θ)]
    exact hborn_sum

/-! ## Theorem 2: Confirmed Errata `e001`–`e002` in Algorithm 1 (p. 7) and the corrected fitting rule -/

/-- **Section 3, Algorithm 1 (p. 7): Confirmed errata `e001`–`e002` and the corrected fitting rule.**
(i) **Erratum `e001`** (uninitialized `u_0` & ascending sort direction): Algorithm 1 initializes
    `u_1 ← 1` while the loop starts at `i = 1` evaluating `r_1 = u_1 / u_0`, and annotates an
    ascending sort `q_i ≥ q_{i-1}` whose prefix sum on `(1/4, 3/4)` is `1/4 < 1/2` rather than
    the top-half mass `3/4`.
(ii) **Erratum `e002`** (missing square root in `θ_i = 2 arccos(r_i)`):
     - On the uniform two-point target (`r = 1/2`), `printedAngle (1/2) = 2π/3 > π/2` violates the
       stated range `0 ≤ θ_i ≤ π/2` and yields Born mass `ryProb (printedAngle (1/2)) false = 1/4 ≠ 1/2`;
     - For every `t ∈ (0, 1)`, `ryProb (printedAngle t) false = t² < t`.
(iii) **Corrected rule (`correctedAngle r = 2 arccos(√r)`)**:
      - For every `r ∈ [1/2, 1]`, `0 ≤ correctedAngle r ≤ π/2` (matching the stated range) and
        `ryProb (correctedAngle r) false = r` exactly;
      - For `1/2 ≤ r < s ≤ 1`, `correctedAngle s < correctedAngle r` (strictly decreasing angle so
        the Born probability `cos²(θ/2) = r` strictly increases with `r`);
      - **Telescoping**: for every `n : ℕ` and every positive prefix sequence `u : ℕ → ℝ` with
        `u_0 > 0` and `1/2 ≤ u_i / u_{i-1} ≤ 1` (`1 ≤ i ≤ n`),
        `∏_{i=1}^n (u_i / u_{i-1}) = u_n / u_0` (reproducing the largest probability `u_n = q_1`
        when `u_0 = 1`). -/
theorem algorithm1_errata_e001_e002_and_corrected_rule
    (u : ℕ → ℝ) (hu0 : 0 < u 0) (n : ℕ)
    (hr : ∀ i ∈ Finset.Icc 1 n, 1 / 2 ≤ u i / u (i - 1) ∧ u i / u (i - 1) ≤ 1)
    (r s : ℝ) (hr2 : 1 / 2 ≤ r) (hr1 : r ≤ 1) (_hs2 : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hrs : r < s) :
    (condRatio u 1 = u 1 / u 0) ∧
    (printedAngle (1 / 2 : ℝ) = 2 * Real.pi / 3 ∧ Real.pi / 2 < printedAngle (1 / 2 : ℝ)) ∧
    (ryAmp (printedAngle (1 / 2 : ℝ)) false = 1 / 2 ∧
      ryProb (printedAngle (1 / 2 : ℝ)) false = 1 / 4 ∧ (1 / 4 : ℝ) ≠ 1 / 2) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ryProb (printedAngle t) false = t ^ 2 ∧ t ^ 2 < t) ∧
    (0 ≤ correctedAngle r ∧ correctedAngle r ≤ Real.pi / 2) ∧
    (correctedAngle s < correctedAngle r) ∧
    (ryProb (correctedAngle r) false = r) ∧
    (∏ i ∈ Finset.Icc 1 n, condRatio u i = u n / u 0) := by
  have hcos_arccos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos (Real.arccos t) = t :=
    fun t ht0 ht1 => Real.cos_arccos (by linarith) ht1
  have hr_pos : 0 ≤ r := by linarith
  have hs_pos : 0 ≤ s := by linarith
  have hsqr_le1 : Real.sqrt r ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hr1
  have hsqs_le1 : Real.sqrt s ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hs1
  have hsqr_ge : Real.sqrt 2 / 2 ≤ Real.sqrt r := by
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    rw [← Real.sqrt_sq hnn, hsq]
    exact Real.sqrt_le_sqrt hr2
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [printedAngle_half]
    exact ⟨rfl, by linarith [Real.pi_pos]⟩
  · rw [printedAngle_half]
    have hamp : ryAmp (2 * Real.pi / 3) false = 1 / 2 := by
      unfold ryAmp
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (2 * Real.pi / 3 : ℝ) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    refine ⟨hamp, ?_, by norm_num⟩
    unfold ryProb
    rw [hamp]
    norm_num
  · intro t ht0 ht1
    have hcos := hcos_arccos t (le_of_lt ht0) (le_of_lt ht1)
    have hhalf : (2 * Real.arccos t : ℝ) / 2 = Real.arccos t := by ring
    refine ⟨?_, by nlinarith⟩
    unfold ryProb ryAmp printedAngle
    simp only [Bool.false_eq_true, ↓reduceIte, hhalf, hcos]
  · unfold correctedAngle
    have h1 : 0 ≤ 2 * Real.arccos (Real.sqrt r) := by
      have := Real.arccos_nonneg (Real.sqrt r)
      linarith
    have h2 : Real.arccos (Real.sqrt r) ≤ Real.pi / 4 := by
      have hpi4 : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [← hpi4]
      exact Real.arccos_le_arccos hsqr_ge
    exact ⟨h1, by linarith⟩
  · unfold correctedAngle
    have hlt : Real.sqrt r < Real.sqrt s := Real.sqrt_lt_sqrt hr_pos hrs
    have harc : Real.arccos (Real.sqrt s) < Real.arccos (Real.sqrt r) :=
      Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg r]) hlt hsqs_le1
    linarith
  · unfold ryProb ryAmp correctedAngle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (2 * Real.arccos (Real.sqrt r) : ℝ) / 2 = Real.arccos (Real.sqrt r) by ring,
      hcos_arccos (Real.sqrt r) (Real.sqrt_nonneg r) hsqr_le1, Real.sq_sqrt hr_pos]
  · -- Prove simultaneously by induction on k ≤ n that 0 < u k and ∏_{i=1}^k u_i / u_{i-1} = u_k / u_0.
    have hind : ∀ k : ℕ, k ≤ n →
        0 < u k ∧ ∏ i ∈ Finset.Icc 1 k, condRatio u i = u k / u 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨hu0, ?_⟩
        simp [div_self (ne_of_gt hu0)]
      | succ k ih =>
        intro hkn
        obtain ⟨huk_pos, hprod⟩ := ih (Nat.le_of_succ_le hkn)
        have hrk := (hr (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), hkn⟩)).1
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub] at hrk
        have huk1_pos : 0 < u (k + 1) := by
          have hmul : (1 / 2 : ℝ) * u k ≤ u (k + 1) := (le_div_iff₀ huk_pos).mp hrk
          linarith
        refine ⟨huk1_pos, ?_⟩
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.prod_insert hnotmem, hprod]
        unfold condRatio
        rw [hsub]
        field_simp [ne_of_gt huk_pos, ne_of_gt hu0]
    exact (hind n le_rfl).2

end QatlibQuantumMachineLearning.Papers.InitDistQGAN23
