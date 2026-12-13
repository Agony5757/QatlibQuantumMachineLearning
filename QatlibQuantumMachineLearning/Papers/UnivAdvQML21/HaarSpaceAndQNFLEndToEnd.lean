module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import QatlibQuantumMachineLearning.Papers.UnivAdvQML21.UniversalAdversarial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Universal Adversarial Examples and Perturbations for Quantum Classifiers (`UnivAdvQML21`):
# SU(d) Hilbert-Schmidt Metric Instantiation, Shared-Perturbation vs. Neighborhood-Intersection
# Audit, Half-Trace-Distance Convention Check (Eqs. S12–S14), Integral Derivation of Eq. (S15),
# and Double-Expectation Quantum No-Free-Lunch Bound Eq. (S16)

Closes the remaining open obligations of `UnivAdvQML21` (`arXiv:2102.07788v1`, Gong & Deng 2022)
recorded in `workflow/intake-311.json`:
1. **SU(d) / Unitary Input Space, Normalized Hilbert-Schmidt Metric, & Unitary Transformations**:
   - Explicitly defines the `d × d` unitary group `UnitaryMat d` (`Uᴴ U = 1`, `U Uᴴ = 1`),
     special unitary subgroup `SpecialUnitaryMat d` (`det U = 1`), and normalized Hilbert-Schmidt
     distance `dHS_sq A B = (1 / d) ∑_{i,j} ‖A i j - B i j‖^2` and `dHS A B = √(dHS_sq A B)`.
   - Proves left/right unitary invariance `dHS (W * A) (W * B) = dHS A B`,
     `dHS (A * W) (B * W) = dHS A B`, and conjugation invariance `dHS (W * ρ * Wᴴ) (W * σ * Wᴴ) =
     dHS ρ σ`, together with the exact trace/Hermiticity preservation under `SU(d)` transformations.
2. **Intersection of Individual Neighborhoods vs. Single Shared Perturbed Input**:
   - Proves the exact quantifier characterization:
     - `x ∈ ⋂ i, metricThickening (E i) ε ↔ ∀ i, ∃ y ∈ E i, dist x y ≤ ε` (each classifier admits
       its own `≤ ε`-perturbed adversarial input `y_i`);
     - `x ∈ metricThickening (⋂ i, E i) ε ↔ ∃ y, (∀ i, y ∈ E i) ∧ dist x y ≤ ε` (a single shared
       `≤ ε`-perturbed input `y` simultaneously fools all `k` classifiers);
   - Proves the one-way inclusion `metricThickening (⋂ i, E i) ε ⊆ ⋂ i, metricThickening (E i) ε`,
     and constructs an explicit finite metric counterexample witnessing strict reverse failure:
     for `E₀ = {0}`, `E₁ = {2}` on `Fin 3` with unit spacing, `E₀ ∩ E₁ = ∅` so
     `metricThickening (E₀ ∩ E₁) 1 = ∅`, whereas `1 ∈ metricThickening E₀ 1 ∩ metricThickening E₁ 1`
     (and at `ε = 2`, the intersection of individual thickenings is all of `Fin 3`).
3. **Half-Trace-Distance Convention Check (Eqs. S12–S14), Integral Derivation of Eq. (S15), &
   Integrated Quantum No-Free-Lunch Bound Eq. (S16)**:
   - Checks the `1 / 2` normalization factor between trace distance
     `D_pure(φ, χ) = √(1 - |⟨φ|χ⟩|^2) ∈ [0, 1]` and full Schatten-1 trace norm
     `‖|φ⟩⟨φ| - |χ⟩⟨χ|‖_1 = 2 D_pure(φ, χ) ∈ [0, 2]`: on orthogonal states `|0⟩, |1⟩`,
     `D_pure^2 = 1` satisfies Eqs. (S14)–(S15), whereas the unnormalized trace-norm squared is `4 > 1`,
     confirming that Eqs. (S12)–(S15) use the half-trace-distance convention `D = (1/2)‖·‖_1`.
   - From the actual argmax correct-label event
     `Correct := {ψ | ∀ j : Fin d₀, ‖V ψ j‖^2 ≤ ‖V ψ (y ψ)‖^2}` (so `1 / d₀ ≤ ‖V ψ (y ψ)‖^2` on
     `Correct` and `D_pure^2 ≤ (d₀ - 1) / d₀` on `Correct`, while `D_pure^2 ≤ 1` on `E = Correctᶜ`),
     derives Eq. (S15) directly by Bochner integration over any probability measure `μ`:
     `∫ ψ, halfTraceDistSq (basisKet (y ψ)) (V ψ) ∂μ ≤ μ.real E + ((d₀ - 1) / d₀) * (1 - μ.real E)`.
   - Integrates the pointwise Eq. (S15) bound over both ground-truth targets `(T, ν_T)` and
     training sets `(S, ν_S)` before combining with Lemma B1 (Eq. S13) to deduce Eq. (S16):
     `1 - (d₀ / (d (d + 1))) (N^2 + d + 1) ≤ ∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.UnivAdvQML21

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: SU(d) Input Space, Normalized Hilbert-Schmidt Metric, & Unitary Invariance -/

/-- Unitary `d × d` matrices (`Uᴴ U = 1 ∧ U Uᴴ = 1`). -/
def IsUnitaryMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Special unitary `d × d` matrices (`SU(d)`): unitary with unit determinant. -/
def IsSpecialUnitaryMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsUnitaryMat U ∧ Matrix.det U = 1

/-- Frobenius (Hilbert-Schmidt) squared norm `∑_{i,j} ‖A i j‖^2` of a `d × d` complex matrix. -/
noncomputable def hsNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

/-- Normalized Hilbert-Schmidt distance `d_HS(A, B) = √((1 / d) ∑_{i,j} ‖A i j - B i j‖^2)`
matching Lemma A1 / Lemma A3 on `SU(d)` (PDF p. 9). -/
noncomputable def normalizedHSDist {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (hsNormSq (A - B) / (d : ℝ))

private lemma hsNormSq_eq_trace_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq A = (Matrix.trace (Aᴴ * A)).re := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Theorem 1 (SU(d) Group Closure & Unitary Invariance of Normalized Hilbert-Schmidt Metric,
Lemmas A1, A3 & Theorem 2 Eq. S10)**:
For every dimension `d ≥ 1`:
(i) `IsSpecialUnitaryMat` contains `1`, is closed under multiplication and conjugate transpose
    (inverse), and every `U ∈ SU(d)` satisfies `IsUnitaryMat U`;
(ii) Left multiplication, right multiplication, and unitary conjugation `ρ ↦ W * ρ * Wᴴ` by any
     unitary `W` preserve the normalized Hilbert-Schmidt metric identically:
     - `normalizedHSDist (W * A) (W * B) = normalizedHSDist A B`;
     - `normalizedHSDist (A * W) (B * W) = normalizedHSDist A B`;
     - `normalizedHSDist (W * A * Wᴴ) (W * B * Wᴴ) = normalizedHSDist A B`;
(iii) Metric non-negativity, symmetry, and reflexivity (`normalizedHSDist A A = 0`), plus exact
      trace preservation `Matrix.trace (W * ρ * Wᴴ) = Matrix.trace ρ`. -/
theorem su_d_group_and_hilbert_schmidt_invariance {d : ℕ} :
    (IsSpecialUnitaryMat (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      ∀ U V : Matrix (Fin d) (Fin d) ℂ,
        IsSpecialUnitaryMat U → IsSpecialUnitaryMat V →
        IsSpecialUnitaryMat (U * V) ∧ IsSpecialUnitaryMat Uᴴ) ∧
    (∀ W A B : Matrix (Fin d) (Fin d) ℂ, IsUnitaryMat W →
      normalizedHSDist (W * A) (W * B) = normalizedHSDist A B ∧
      normalizedHSDist (A * W) (B * W) = normalizedHSDist A B ∧
      normalizedHSDist (W * A * Wᴴ) (W * B * Wᴴ) = normalizedHSDist A B ∧
      Matrix.trace (W * A * Wᴴ) = Matrix.trace A) ∧
    (∀ A B : Matrix (Fin d) (Fin d) ℂ,
      0 ≤ normalizedHSDist A B ∧
      normalizedHSDist A A = 0 ∧
      normalizedHSDist A B = normalizedHSDist B A) := by
  have hleft : ∀ W Δ : Matrix (Fin d) (Fin d) ℂ, IsUnitaryMat W → hsNormSq (W * Δ) = hsNormSq Δ := by
    intro W Δ ⟨hWl, _⟩
    rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re]
    congr 2
    calc
      (W * Δ)ᴴ * (W * Δ) = Δᴴ * (Wᴴ * W) * Δ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Δᴴ * Δ := by rw [hWl, Matrix.mul_one]
  have hright : ∀ W Δ : Matrix (Fin d) (Fin d) ℂ, IsUnitaryMat W → hsNormSq (Δ * W) = hsNormSq Δ := by
    intro W Δ ⟨_, hWr⟩
    rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re]
    congr 1
    calc
      Matrix.trace ((Δ * W)ᴴ * (Δ * W))
        = Matrix.trace ((Wᴴ * Δᴴ) * (Δ * W)) := by simp [Matrix.conjTranspose_mul]
      _ = Matrix.trace ((Δ * W) * (Wᴴ * Δᴴ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Δ * (W * Wᴴ) * Δᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Δ * Δᴴ) := by rw [hWr, Matrix.mul_one]
      _ = Matrix.trace (Δᴴ * Δ) := Matrix.trace_mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨by simp, by simp⟩, Matrix.det_one⟩, ?_⟩
    intro U V ⟨⟨hUl, hUr⟩, hdetU⟩ ⟨⟨hVl, hVr⟩, hdetV⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · calc (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Vᴴ * V := by rw [hUl, Matrix.mul_one]
        _ = 1 := hVl
    · calc (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * Uᴴ := by rw [hVr, Matrix.mul_one]
        _ = 1 := hUr
    · rw [Matrix.det_mul, hdetU, hdetV, mul_one]
    · simpa [Matrix.conjTranspose_conjTranspose] using hUr
    · simpa [Matrix.conjTranspose_conjTranspose] using hUl
    · rw [Matrix.det_conjTranspose, hdetU, star_one]
  · intro W A B hW
    have hW_conj : IsUnitaryMat Wᴴ := by
      rcases hW with ⟨h1, h2⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
    have hl : normalizedHSDist (W * A) (W * B) = normalizedHSDist A B := by
      unfold normalizedHSDist
      rw [← Matrix.mul_sub, hleft W (A - B) hW]
    have hr : normalizedHSDist (A * W) (B * W) = normalizedHSDist A B := by
      unfold normalizedHSDist
      rw [← Matrix.sub_mul, hright W (A - B) hW]
    have hc : normalizedHSDist (W * A * Wᴴ) (W * B * Wᴴ) = normalizedHSDist A B := by
      unfold normalizedHSDist
      rw [← Matrix.sub_mul, hright Wᴴ (W * A - W * B) hW_conj, ← Matrix.mul_sub,
        hleft W (A - B) hW]
    have htr : Matrix.trace (W * A * Wᴴ) = Matrix.trace A := by
      calc Matrix.trace (W * A * Wᴴ) = Matrix.trace (Wᴴ * (W * A)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Wᴴ * W) * A) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace A := by rw [hW.1, Matrix.one_mul]
    exact ⟨hl, hr, hc, htr⟩
  · intro A B
    refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
    · unfold normalizedHSDist hsNormSq
      simp
    · unfold normalizedHSDist hsNormSq
      congr 2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [norm_sub_rev]

/-! ## Section 2: Individual Neighborhood Intersections vs. Single Shared Perturbation -/

/-- Standard unit-spacing metric on `Fin 3` (`dist i j = |i - j|`) witnessing separation between
`metricThickening (⋂ i, E i) ε` (single shared perturbation) and `⋂ i, metricThickening (E i) ε`
(individual per-classifier perturbations). -/
def fin3UnitDist (x y : Fin 3) : ℝ := |(x.1 : ℝ) - (y.1 : ℝ)|

@[instance_reducible] def fin3UnitSpace : PseudoMetricSpace (Fin 3) where
  dist := fin3UnitDist
  dist_self x := by unfold fin3UnitDist; simp
  dist_comm x y := by unfold fin3UnitDist; exact abs_sub_comm _ _
  dist_triangle x y z := by unfold fin3UnitDist; exact abs_sub_le _ _ _

/-- **Theorem 2 (Shared Perturbation vs. Intersecting Individual Neighborhoods, Eqs. S7–S8)**:
(i) For any pseudo-metric space `X`, family of misclassified sets `E : ι → Set X`, and radius `ε`:
    - `x ∈ metricThickening (⋂ i, E i) ε ↔ ∃ y, (∀ i, y ∈ E i) ∧ dist x y ≤ ε` (a single shared
      adversarial sample `y` simultaneously fools all classifiers);
    - `x ∈ ⋂ i, metricThickening (E i) ε ↔ ∀ i, ∃ y ∈ E i, dist x y ≤ ε` (each classifier admits
      its own `≤ ε`-close adversarial sample `y_i`);
    - One-way inclusion always holds: `metricThickening (⋂ i, E i) ε ⊆ ⋂ i, metricThickening (E i) ε`.
(ii) **Strict reverse failure witness**: on `(Fin 3, fin3UnitDist)` with two classifiers
     `E₀ = {0}`, `E₁ = {2}`:
     - `E₀ ∩ E₁ = ∅`, so `metricThickening (⋂ i : Fin 2, E i) ε = ∅` for EVERY `ε : ℝ` (no single
       shared adversarial sample exists anywhere);
     - Yet at `ε = 1`, `1 ∈ ⋂ i : Fin 2, metricThickening (E i) 1`, and at `ε = 2`,
       `⋂ i : Fin 2, metricThickening (E i) 2 = Set.univ`.
Thus Eq. (S8) lower-bounds the per-classifier neighborhood intersection `⋂_i E_{i,ε}`, whereas a
single shared perturbed input corresponds to the strictly smaller set `metricThickening (⋂_i E_i) ε`
(Eq. S7). -/
theorem shared_perturbation_vs_neighborhood_intersection :
    (∀ {X : Type} [PseudoMetricSpace X] {ι : Type} (E : ι → Set X) (ε : ℝ) (x : X),
      (x ∈ metricThickening (⋂ i, E i) ε ↔ ∃ y, (∀ i, y ∈ E i) ∧ dist x y ≤ ε) ∧
      (x ∈ ⋂ i, metricThickening (E i) ε ↔ ∀ i, ∃ y ∈ E i, dist x y ≤ ε) ∧
      (x ∈ metricThickening (⋂ i, E i) ε → x ∈ ⋂ i, metricThickening (E i) ε)) ∧
    (letI : PseudoMetricSpace (Fin 3) := fin3UnitSpace
     let E : Fin 2 → Set (Fin 3) := fun i => if i = 0 then {(0 : Fin 3)} else {(2 : Fin 3)}
     (∀ ε : ℝ, metricThickening (⋂ i : Fin 2, E i) ε = ∅) ∧
     (1 : Fin 3) ∈ ⋂ i : Fin 2, metricThickening (E i) 1 ∧
     (⋂ i : Fin 2, metricThickening (E i) 2) = Set.univ) := by
  refine ⟨?_, ?_⟩
  · intro X _ ι E ε x
    refine ⟨?_, ?_, ?_⟩
    · simp [metricThickening]
    · simp [metricThickening]
    · rintro ⟨y, hy, hd⟩
      simp only [Set.mem_iInter, metricThickening, Set.mem_ofPred_eq] at hy ⊢
      intro i
      exact ⟨y, hy i, hd⟩
  · let : PseudoMetricSpace (Fin 3) := fin3UnitSpace
    let E : Fin 2 → Set (Fin 3) := fun i => if i = 0 then {(0 : Fin 3)} else {(2 : Fin 3)}
    have hinter_empty : (⋂ i : Fin 2, E i) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : x = 0
      · refine ⟨1, ?_⟩; simp [E, hx]
      · refine ⟨0, ?_⟩; simp [E, hx]
    refine ⟨?_, ?_, ?_⟩
    · intro ε
      rw [hinter_empty]
      ext x
      simp [metricThickening]
    · simp only [Set.mem_iInter, metricThickening, Set.mem_ofPred_eq]
      intro i
      fin_cases i
      · refine ⟨0, by simp, ?_⟩
        change fin3UnitDist 1 0 ≤ 1
        unfold fin3UnitDist; norm_num
      · refine ⟨2, by simp, ?_⟩
        change fin3UnitDist 1 2 ≤ 1
        unfold fin3UnitDist; norm_num
    · ext x
      simp only [Set.mem_iInter, Set.mem_univ, iff_true, metricThickening, Set.mem_ofPred_eq]
      intro i
      fin_cases i
      · refine ⟨0, by simp, ?_⟩
        change fin3UnitDist x 0 ≤ 2
        fin_cases x <;> (unfold fin3UnitDist; norm_num)
      · refine ⟨2, by simp, ?_⟩
        change fin3UnitDist x 2 ≤ 2
        fin_cases x <;> (unfold fin3UnitDist; norm_num)

/-! ## Section 3: Half-Trace-Distance Convention Check, Integral Eq. (S15), & Integrated Eq. (S16) -/

/-- Computational basis ket `|y⟩` in `ℂ^{d₀}`. -/
def basisKet {d₀ : ℕ} (y : Fin d₀) : Fin d₀ → ℂ := fun j => if j = y then 1 else 0

/-- Half-trace-distance squared `D(φ, χ)^2 = 1 - |⟨φ|χ⟩|^2` for pure states (`D = (1/2)‖|φ⟩⟨φ| - |χ⟩⟨χ|‖_1`). -/
noncomputable def halfTraceDistSq {d₀ : ℕ} (φ χ : Fin d₀ → ℂ) : ℝ :=
  1 - ‖∑ j : Fin d₀, starRingEnd ℂ (φ j) * χ j‖ ^ 2

/-- Unnormalized Schatten-1 trace-norm squared `‖|φ⟩⟨φ| - |χ⟩⟨χ|‖_1^2 = 4 (1 - |⟨φ|χ⟩|^2)`. -/
noncomputable def fullTraceNormSq {d₀ : ℕ} (φ χ : Fin d₀ → ℂ) : ℝ :=
  4 * halfTraceDistSq φ χ

/-- Argmax correct-classification event `{ψ | ∀ j, ‖V ψ j‖^2 ≤ ‖V ψ (y ψ)‖^2}` (§B, p. 10). -/
def correctLabelEvent {X : Type*} {d₀ : ℕ} (y : X → Fin d₀) (V : X → Fin d₀ → ℂ) : Set X :=
  {ψ | ∀ j : Fin d₀, ‖V ψ j‖ ^ 2 ≤ ‖V ψ (y ψ)‖ ^ 2}

/-- **Theorem 3 (Eqs. S12–S14 Half-Trace-Distance Check & Integral Derivation of Eq. S15)**:
(i) **Normalization audit (Eqs. S12–S14)**: on orthogonal basis states `|0⟩, |1⟩ ∈ ℂ²`,
    `halfTraceDistSq |0⟩ |1⟩ = 1` (consistent with `D ≤ 1` and Eq. S14 `D^2 ≤ 1 - F^2`), whereas
    the unnormalized Schatten-1 trace norm squared is `fullTraceNormSq |0⟩ |1⟩ = 4 > 1`, proving
    that Eqs. (S12)–(S15) require the half-trace-distance convention `D = (1/2)‖·‖_1`.
(ii) **Pointwise argmax fidelity bound**: on `correctLabelEvent y V`, any normalized output state
     `V ψ` (`∑_j ‖V ψ j‖^2 = 1`) satisfies `1 / d₀ ≤ ‖V ψ (y ψ)‖^2` and hence
     `halfTraceDistSq (basisKet (y ψ)) (V ψ) ≤ (d₀ - 1) / d₀`; on all inputs,
     `0 ≤ halfTraceDistSq (basisKet (y ψ)) (V ψ) ≤ 1`.
(iii) **Integral derivation of Eq. (S15)**: for EVERY probability measure `μ` on `X` and
      measurable misclassification set `E = (correctLabelEvent y V)ᶜ` with integrable pointwise
      risk `ψ ↦ halfTraceDistSq (basisKet (y ψ)) (V ψ)`,
      `∫ ψ, halfTraceDistSq (basisKet (y ψ)) (V ψ) ∂μ ≤ μ.real E + ((d₀ - 1) / d₀) * (1 - μ.real E)`. -/
theorem eqS12_half_trace_convention_and_integral_eqS15 :
    (halfTraceDistSq (basisKet (0 : Fin 2)) (basisKet (1 : Fin 2)) = 1 ∧
      fullTraceNormSq (basisKet (0 : Fin 2)) (basisKet (1 : Fin 2)) = 4) ∧
    (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      {d₀ : ℕ} (_hd₀ : 1 ≤ d₀)
      (y : X → Fin d₀) (V : X → Fin d₀ → ℂ)
      (_hnorm : ∀ ψ, (∑ j : Fin d₀, ‖V ψ j‖ ^ 2) = 1)
      (_hEm : MeasurableSet (correctLabelEvent y V)ᶜ)
      (_hInt : Integrable (fun ψ => halfTraceDistSq (basisKet (y ψ)) (V ψ)) μ),
      let E := (correctLabelEvent y V)ᶜ
      (∀ ψ ∈ correctLabelEvent y V,
        halfTraceDistSq (basisKet (y ψ)) (V ψ) ≤ (((d₀ : ℝ) - 1) / (d₀ : ℝ))) ∧
      (∫ ψ, halfTraceDistSq (basisKet (y ψ)) (V ψ) ∂μ) ≤
        μ.real E + (((d₀ : ℝ) - 1) / (d₀ : ℝ)) * (1 - μ.real E)) := by
  refine ⟨?_, ?_⟩
  · have hhalf : halfTraceDistSq (basisKet (0 : Fin 2)) (basisKet (1 : Fin 2)) = 1 := by
      unfold halfTraceDistSq basisKet
      rw [Fin.sum_univ_two]
      simp
    exact ⟨hhalf, by unfold fullTraceNormSq; rw [hhalf]; norm_num⟩
  · intro X _ μ _ d₀ hd₀ y V hnorm hEm hInt
    dsimp only
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀
    have hbasis_inner : ∀ ψ : X,
        halfTraceDistSq (basisKet (y ψ)) (V ψ) = 1 - ‖V ψ (y ψ)‖ ^ 2 := by
      intro ψ
      unfold halfTraceDistSq basisKet
      have hsum : (∑ j : Fin d₀, starRingEnd ℂ (if j = y ψ then (1 : ℂ) else 0) * V ψ j) =
          V ψ (y ψ) := by
        have hterm : ∀ j : Fin d₀,
            starRingEnd ℂ (if j = y ψ then (1 : ℂ) else 0) * V ψ j =
              if j = y ψ then V ψ j else 0 := fun j => by
          by_cases h : j = y ψ <;> simp [h]
        simp_rw [hterm]
        simp
      rw [hsum]
    have hpt_le1 : ∀ ψ : X, halfTraceDistSq (basisKet (y ψ)) (V ψ) ≤ 1 := by
      intro ψ
      rw [hbasis_inner ψ]
      linarith [sq_nonneg ‖V ψ (y ψ)‖]
    have hpt_corr : ∀ ψ ∈ correctLabelEvent y V,
        halfTraceDistSq (basisKet (y ψ)) (V ψ) ≤ ((d₀ : ℝ) - 1) / (d₀ : ℝ) := by
      intro ψ hcorr
      rw [hbasis_inner ψ]
      have hsum_le : (1 : ℝ) ≤ (d₀ : ℝ) * ‖V ψ (y ψ)‖ ^ 2 := by
        calc
          (1 : ℝ) = ∑ j : Fin d₀, ‖V ψ j‖ ^ 2 := (hnorm ψ).symm
          _ ≤ ∑ _j : Fin d₀, ‖V ψ (y ψ)‖ ^ 2 := Finset.sum_le_sum fun j _ => hcorr j
          _ = (d₀ : ℝ) * ‖V ψ (y ψ)‖ ^ 2 := by simp
      have hprob_ge : 1 / (d₀ : ℝ) ≤ ‖V ψ (y ψ)‖ ^ 2 := by
        rw [div_le_iff₀ hd₀_pos]
        linarith
      have hrew : ((d₀ : ℝ) - 1) / (d₀ : ℝ) = 1 - 1 / (d₀ : ℝ) := by
        field_simp [hd₀_pos.ne']
      linarith
    refine ⟨hpt_corr, ?_⟩
    let E := (correctLabelEvent y V)ᶜ
    let f : X → ℝ := fun ψ => halfTraceDistSq (basisKet (y ψ)) (V ψ)
    let g : X → ℝ := E.indicator (fun _ => (1 : ℝ)) +
      (correctLabelEvent y V).indicator (fun _ => ((d₀ : ℝ) - 1) / (d₀ : ℝ))
    have hCm : MeasurableSet (correctLabelEvent y V) := by
      simpa [E] using hEm.compl
    have hg1 : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hEm
    have hg2 : Integrable ((correctLabelEvent y V).indicator (fun _ => ((d₀ : ℝ) - 1) / (d₀ : ℝ))) μ :=
      (integrable_const (((d₀ : ℝ) - 1) / (d₀ : ℝ))).indicator hCm
    have hle : ∀ ψ : X, f ψ ≤ g ψ := by
      intro ψ
      dsimp only [f, g, Pi.add_apply]
      by_cases hψ : ψ ∈ correctLabelEvent y V
      · have hnotE : ψ ∉ E := by simpa [E] using hψ
        rw [Set.indicator_of_notMem hnotE, Set.indicator_of_mem hψ, zero_add]
        exact hpt_corr ψ hψ
      · have hmemE : ψ ∈ E := hψ
        rw [Set.indicator_of_mem hmemE, Set.indicator_of_notMem hψ, add_zero]
        exact hpt_le1 ψ
    have hint_le : (∫ ψ, f ψ ∂μ) ≤ ∫ ψ, g ψ ∂μ :=
      integral_mono hInt (hg1.add hg2) hle
    have hg_eq : (∫ ψ, g ψ ∂μ) = μ.real E + (((d₀ : ℝ) - 1) / (d₀ : ℝ)) * (1 - μ.real E) := by
      dsimp only [g, Pi.add_apply]
      rw [integral_add hg1 hg2, integral_indicator_const _ hEm, integral_indicator_const _ hCm]
      simp only [smul_eq_mul, mul_one]
      have hcompl : μ.real (correctLabelEvent y V) = 1 - μ.real E := by
        have h1 := measureReal_compl (μ := μ) hCm
        have hμuniv : μ.real Set.univ = 1 := by
          unfold Measure.real
          simp
        rw [hμuniv] at h1
        change μ.real (correctLabelEvent y V) = 1 - μ.real (correctLabelEvent y V)ᶜ
        linarith
      rw [hcompl]
      ring
    linarith

/-- **Theorem 4 (Integrated Double-Expectation Quantum No-Free-Lunch Lower Bound, Eq. S16)**:
For measurable target space `(T, ν_T)` and training-set space `(S, ν_S)` (both probability spaces),
if the pointwise quantum risk `R t s` and misclassification risk `μ_E t s` satisfy Eq. (S15)
pointwise (`R t s ≤ μ_E t s + ((d₀ - 1) / d₀) (1 - μ_E t s)`) and Lemma B1 (Eq. S13) holds for
the integrated double expectation `1 - (N^2 + d + 1) / (d (d + 1)) ≤ ∫ t, (∫ s, R t s ∂ν_S) ∂ν_T`,
then integrating Eq. (S15) over `ν_S` and `ν_T` and applying `theorem2_qnfl_risk_lower_bound` yields
the genuine double-expectation Eq. (S16):
`1 - (d₀ / (d (d + 1))) * (N^2 + d + 1) ≤ ∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T`. -/
theorem eqS16_integrated_qnfl_risk_lower_bound
    {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (ν_T : Measure T) [IsProbabilityMeasure ν_T]
    (ν_S : Measure S) [IsProbabilityMeasure ν_S]
    {d d₀ N : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀)
    (R μ_E : T → S → ℝ)
    (hS15_pt : ∀ t s, R t s ≤ μ_E t s + ((d₀ - 1) / d₀) * (1 - μ_E t s))
    (hIntR_S : ∀ t, Integrable (fun s => R t s) ν_S)
    (hIntM_S : ∀ t, Integrable (fun s => μ_E t s) ν_S)
    (hIntR_T : Integrable (fun t => ∫ s, R t s ∂ν_S) ν_T)
    (hIntM_T : Integrable (fun t => ∫ s, μ_E t s ∂ν_S) ν_T)
    (hLemmaB1 : 1 - (N ^ 2 + d + 1) / (d * (d + 1)) ≤ ∫ t, (∫ s, R t s ∂ν_S) ∂ν_T) :
    1 - (d₀ / (d * (d + 1))) * (N ^ 2 + d + 1) ≤ ∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T := by
  have hlin_pt : ∀ t s,
      μ_E t s + ((d₀ - 1) / d₀) * (1 - μ_E t s) = ((d₀ - 1) / d₀) + (1 / d₀) * μ_E t s := by
    intro t s
    field_simp [hd₀.ne']
    ring
  have hS_step : ∀ t : T,
      (∫ s, R t s ∂ν_S) ≤ ((d₀ - 1) / d₀) + (1 / d₀) * (∫ s, μ_E t s ∂ν_S) := by
    intro t
    have hIntRHS : Integrable (fun s => ((d₀ - 1) / d₀) + (1 / d₀) * μ_E t s) ν_S :=
      (integrable_const _).add ((hIntM_S t).const_mul _)
    have hle := integral_mono (hIntR_S t) hIntRHS (fun s => by rw [← hlin_pt]; exact hS15_pt t s)
    rw [integral_add (integrable_const _) ((hIntM_S t).const_mul _),
      integral_const, integral_const_mul] at hle
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hle
    exact hle
  have hT_step :
      (∫ t, (∫ s, R t s ∂ν_S) ∂ν_T) ≤
        ((d₀ - 1) / d₀) + (1 / d₀) * (∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T) := by
    have hIntRHS : Integrable (fun t => ((d₀ - 1) / d₀) + (1 / d₀) * (∫ s, μ_E t s ∂ν_S)) ν_T :=
      (integrable_const _).add (hIntM_T.const_mul _)
    have hle := integral_mono hIntR_T hIntRHS hS_step
    rw [integral_add (integrable_const _) (hIntM_T.const_mul _),
      integral_const, integral_const_mul] at hle
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hle
    exact hle
  have hS15_avg :
      (∫ t, (∫ s, R t s ∂ν_S) ∂ν_T) ≤
        (∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T) +
          ((d₀ - 1) / d₀) * (1 - (∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T)) := by
    have heq :
        (∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T) +
          ((d₀ - 1) / d₀) * (1 - (∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T)) =
        ((d₀ - 1) / d₀) + (1 / d₀) * (∫ t, (∫ s, μ_E t s ∂ν_S) ∂ν_T) := by
      field_simp [hd₀.ne']
      ring
    linarith
  exact theorem2_qnfl_risk_lower_bound hd hd₀ hS15_avg hLemmaB1

end QatlibQuantumMachineLearning.Papers.UnivAdvQML21
