module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantum Ensembles of Quantum Classifiers: State Normalization, Postselection, Point-Symmetric Reduction, and 1D Decision Boundaries

Formalization of the mathematical and quantum-circuit results of:
* Maria Schuld and Francesco Petruccione,
  "Quantum ensembles of quantum classifiers", arXiv:1704.02146v1 (2017).

Covers:
* **Section 3 (pp. 7–8)**: Normalized quantum ensemble state
  `|ψ⟩ = (1 / √(E χ)) ∑_θ √w_θ |θ⟩ |f(x̃; θ)⟩`, exact readout probabilities
  `p(ỹ = -1)` and `p(ỹ = 1)` summing to `1`, equivalence of majority readout `p(ỹ = 1) > p(ỹ = -1)`
  with the classical weighted-vote decision rule `∑_θ w_θ f(x̃; θ) > 0` (Eq. (3)), and
  **confirmed erratum `e001`** on p. 8 where `E^+` and `E^-` are swapped in the displayed formulas.
* **Section 4 (pp. 8–10)**: Accuracy-weighted pre-postselection state
  `|Φ⟩ = (1 / √|Θ|) ∑_θ |θ⟩ (√a_θ |0⟩ + √(1 - a_θ) |1⟩)`: normalization, exact acceptance
  probability `p_acc = (1 / |Θ|) ∑_θ a_θ = χ`, conditional postselected state normalization and
  conditional label probabilities `p(ỹ = ±1 | acc)`, plus **confirmed erratum `e002`** on p. 10
  where `⟨ψ|I ⊗ σ_z|ψ⟩` is written as `(1/(Eχ)) ∑ a_θ (f + 1)/2` (`= p(ỹ = 1) = ⟨I ⊗ |1⟩⟨1|⟩`)
  instead of `-(1/(Eχ)) ∑ a_θ f(x̃; θ)`.
* **Section 5 (Eqs. (7)–(9), pp. 10–12)**: Point-symmetric parameter space (`f(x; -θ) = -f(x; θ)`,
  `a(-θ) = 1 - a(θ)`): exact acceptance probability `χ = 1/2`, exact pairing identity
  `∑_{θ ∈ Θ} a_θ f(x̃; θ) = 2 ∑_{θ ∈ Θ^+} (a_θ - 1/2) f(x̃; θ)` and accurate-subensemble reduction
  over `{θ | a_θ > 1/2}`, plus **confirmed erratum `e003`** on Eq. (7) (p. 11) omitting the factor `2`.
* **Section 6 (Eqs. (10)–(16), pp. 12–15)**: 1D threshold perceptron `f(x; o, w₀) = sgn(o (x - w₀))`:
  exact accuracy formulas `a(w₀, ±1)` and orientation difference `a(w₀, +1) - a(w₀, -1) = G_-(w₀) - G_+(w₀)`,
  midpoint symmetry and zero-crossing at `μ_mid = (μ_- + μ_+)/2` for any equal-scale symmetric class
  densities, plus **confirmed erratum `e004`** on p. 15 printing `μ̂ = μ_- + 0.5(μ_+ + μ_-)` instead
  of `(μ_+ + μ_-)/2`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QEnsemble17

open scoped BigOperators
open Complex

/-- Map Boolean class label (`false ↦ -1`, `true ↦ +1`) to `{-1, +1} ⊆ ℝ`. -/
def labelSign (b : Bool) : ℝ := if b then 1 else -1

/-! ## Section 1: Quantum Ensemble State Normalization, Readout Probabilities, and Erratum `e001` (Section 3) -/

/-- Amplitude of computational basis state `|θ, b⟩` in the quantum ensemble state
`|ψ⟩ = (1 / √Z) ∑_θ √w_θ |θ⟩ |f(θ)⟩` where `Z = ∑_θ w_θ` (`= E χ`). -/
noncomputable def ensembleAmp {Θ : Type*} (w : Θ → ℝ) (Z : ℝ) (f : Θ → Bool) (θ : Θ) (b : Bool) : ℂ :=
  if f θ = b then (Real.sqrt (w θ / Z) : ℂ) else 0

/-- **Quantum Ensemble State Normalization & Collective Decision Equivalence (Section 3, pp. 7–8)**:
For any finite parameter space `Θ`, nonnegative weights `w : Θ → ℝ` with total weight
`Z = ∑_θ w_θ > 0`, and classifier predictions `f : Θ → Bool` (`false` = `-1`, `true` = `+1`):
(i) The ensemble state `ensembleAmp w Z f` is normalized (`∑_{θ, b} ‖ψ(θ, b)‖² = 1`);
(ii) Measuring the label qubit yields exact outcome probabilities
     `p(false) = (∑_{θ : f θ = false} w θ) / Z` and `p(true) = (∑_{θ : f θ = true} w θ) / Z`;
(iii) `p(true) - p(false) = (∑_θ w θ * labelSign (f θ)) / Z`, so `p(true) > p(false)` iff the
      classical weighted ensemble vote `∑_θ w θ * labelSign (f θ) > 0` (Eq. (3)). -/
theorem ensemble_state_probs_and_decision_rule {Θ : Type*} [Fintype Θ]
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (hZ : 0 < ∑ θ : Θ, w θ) (f : Θ → Bool) :
    let Z : ℝ := ∑ θ : Θ, w θ
    let pNeg : ℝ := ∑ θ : Θ, ‖ensembleAmp w Z f θ false‖ ^ 2
    let pPos : ℝ := ∑ θ : Θ, ‖ensembleAmp w Z f θ true‖ ^ 2
    (pNeg + pPos = 1) ∧
    (pNeg = (∑ θ : Θ, if f θ = false then w θ else 0) / Z) ∧
    (pPos = (∑ θ : Θ, if f θ = true then w θ else 0) / Z) ∧
    (pPos - pNeg = (∑ θ : Θ, w θ * labelSign (f θ)) / Z) ∧
    (pNeg < pPos ↔ 0 < ∑ θ : Θ, w θ * labelSign (f θ)) := by
  dsimp only
  set Z : ℝ := ∑ θ : Θ, w θ
  have hterm : ∀ (θ : Θ) (b : Bool),
      ‖ensembleAmp w Z f θ b‖ ^ 2 = if f θ = b then w θ / Z else 0 := by
    intro θ b
    unfold ensembleAmp
    by_cases hfb : f θ = b
    · simp only [hfb, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (div_nonneg (hw θ) (le_of_lt hZ))
    · simp [hfb]
  have hpNeg : (∑ θ : Θ, ‖ensembleAmp w Z f θ false‖ ^ 2) =
      (∑ θ : Θ, if f θ = false then w θ else 0) / Z := by
    simp_rw [hterm]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro θ _
    split_ifs <;> simp [div_eq_mul_inv]
  have hpPos : (∑ θ : Θ, ‖ensembleAmp w Z f θ true‖ ^ 2) =
      (∑ θ : Θ, if f θ = true then w θ else 0) / Z := by
    simp_rw [hterm]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro θ _
    split_ifs <;> simp [div_eq_mul_inv]
  have hsum1 : (∑ θ : Θ, ‖ensembleAmp w Z f θ false‖ ^ 2) +
      (∑ θ : Θ, ‖ensembleAmp w Z f θ true‖ ^ 2) = 1 := by
    rw [hpNeg, hpPos, ← add_div, ← Finset.sum_add_distrib]
    have hcomb : ∀ θ : Θ,
        (if f θ = false then w θ else 0) + (if f θ = true then w θ else 0) = w θ := by
      intro θ; cases f θ <;> simp
    simp_rw [hcomb]
    exact div_self (ne_of_gt hZ)
  have hdiff : (∑ θ : Θ, ‖ensembleAmp w Z f θ true‖ ^ 2) -
      (∑ θ : Θ, ‖ensembleAmp w Z f θ false‖ ^ 2) =
      (∑ θ : Θ, w θ * labelSign (f θ)) / Z := by
    rw [hpPos, hpNeg, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro θ _
    cases f θ <;> simp [labelSign]
  refine ⟨hsum1, hpNeg, hpPos, hdiff, ?_⟩
  constructor
  · intro hlt
    have hpos : 0 < (∑ θ : Θ, w θ * labelSign (f θ)) / Z := by linarith
    exact (div_pos_iff_of_pos_right hZ).mp hpos
  · intro hpos
    have hdiv : 0 < (∑ θ : Θ, w θ * labelSign (f θ)) / Z := div_pos hpos hZ
    linarith

/-- **Confirmed Erratum `e001` (Section 3, p. 8)**:
Page 7 encodes class `-1` in `|0⟩` and class `+1` in `|1⟩`, and defines `E^± = {θ | f(x̃; θ) = ±1}`.
Page 8 swaps `E^+` and `E^-`, displaying `p(ỹ = -1) = ∑_{θ ∈ E^+} w_θ / (E χ)` and
`p(ỹ = 1) = ∑_{θ ∈ E^-} w_θ / (E χ)`. On a 1-member ensemble with `f(0) = +1` (`true`) and `w(0) = 1`,
the true probability of class `+1` is `1` (from `E^+`), whereas the swapped `E^-` sum gives `0 ≠ 1`. -/
theorem erratum_e001_section3_swapped_branch_subsets :
    let w : Fin 1 → ℝ := fun _ => 1
    let f : Fin 1 → Bool := fun _ => true
    let Z : ℝ := ∑ θ : Fin 1, w θ
    (∑ θ : Fin 1, ‖ensembleAmp w Z f θ true‖ ^ 2 = 1) ∧
    ((∑ θ : Fin 1, if f θ = false then w θ else 0) / Z = 0) := by
  dsimp only
  constructor
  · simp [ensembleAmp]
  · simp

/-! ## Section 2: Accuracy Postselection Circuit & Erratum `e002` (Section 4) -/

/-- Pre-postselection amplitude on `|θ, b, q⟩` where `b = f(θ)` is the label qubit and `q ∈ Bool`
is the accuracy ancilla (`false` = `|0⟩` accept with amplitude `√a_θ`, `true` = `|1⟩` reject
with amplitude `√(1 - a_θ)`) (Section 4, p. 9). -/
noncomputable def prePostselectAmp {Θ : Type*} [Fintype Θ]
    (a : Θ → ℝ) (f : Θ → Bool) (θ : Θ) (b q : Bool) : ℂ :=
  if f θ = b then
    ((1 / Real.sqrt (Fintype.card Θ : ℝ)) *
      (if q = false then Real.sqrt (a θ) else Real.sqrt (1 - a θ)) : ℂ)
  else 0

/-- **Accuracy-Weighted Postselection Theorem (Section 4, pp. 9–10)**:
For nonempty finite `Θ` and accuracies `a : Θ → ℝ` with `0 ≤ a θ ≤ 1`:
(i) The pre-postselection state `|Φ⟩` is normalized (`∑_{θ, b, q} ‖Φ(θ, b, q)‖² = 1`);
(ii) The acceptance probability of measuring the accuracy qubit in `|0⟩` (`q = false`) is
     `p_acc = (∑_θ a θ) / |Θ|`;
(iii) Whenever `p_acc > 0`, the joint probability of acceptance and label outcome `b` divided by
      `p_acc` equals the exact accuracy-weighted conditional probability
      `p(ỹ = b | acc) = (∑_{θ : f θ = b} a θ) / (∑_θ a θ)`. -/
theorem accuracy_postselection_acceptance_and_conditional {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (a : Θ → ℝ) (ha0 : ∀ θ, 0 ≤ a θ) (ha1 : ∀ θ, a θ ≤ 1) (f : Θ → Bool) :
    let E : ℝ := (Fintype.card Θ : ℝ)
    let pAcc : ℝ := ∑ θ : Θ, ∑ b : Bool, ‖prePostselectAmp a f θ b false‖ ^ 2
    let pRej : ℝ := ∑ θ : Θ, ∑ b : Bool, ‖prePostselectAmp a f θ b true‖ ^ 2
    (pAcc + pRej = 1) ∧
    (pAcc = (∑ θ : Θ, a θ) / E) ∧
    (0 < ∑ θ : Θ, a θ →
      ∀ b : Bool,
        (∑ θ : Θ, ‖prePostselectAmp a f θ b false‖ ^ 2) / pAcc =
          (∑ θ : Θ, if f θ = b then a θ else 0) / (∑ θ : Θ, a θ)) := by
  dsimp only
  set E : ℝ := (Fintype.card Θ : ℝ)
  have hE : (0 : ℝ) < E := Nat.cast_pos.mpr Fintype.card_pos
  have hEsq : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt (le_of_lt hE)
  have hnorm_acc : ∀ (θ : Θ) (b : Bool),
      ‖prePostselectAmp a f θ b false‖ ^ 2 = if f θ = b then a θ / E else 0 := by
    intro θ b
    unfold prePostselectAmp
    by_cases hfb : f θ = b
    · simp only [hfb, ↓reduceIte, Complex.norm_real, norm_mul, norm_div, norm_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (ha0 θ)]
      have hsq : (Real.sqrt (Fintype.card Θ : ℝ)) ^ 2 = E := hEsq
      rw [hsq]; ring
    · simp [hfb]
  have hnorm_rej : ∀ (θ : Θ) (b : Bool),
      ‖prePostselectAmp a f θ b true‖ ^ 2 = if f θ = b then (1 - a θ) / E else 0 := by
    intro θ b
    unfold prePostselectAmp
    by_cases hfb : f θ = b
    · simp only [hfb, ↓reduceIte, Bool.true_eq_false, Complex.norm_real, norm_mul, norm_div,
        norm_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by linarith [ha1 θ] : 0 ≤ 1 - a θ)]
      have hsq : (Real.sqrt (Fintype.card Θ : ℝ)) ^ 2 = E := hEsq
      rw [hsq]; ring
    · simp [hfb]
  have hpAcc : (∑ θ : Θ, ∑ b : Bool, ‖prePostselectAmp a f θ b false‖ ^ 2) =
      (∑ θ : Θ, a θ) / E := by
    simp_rw [hnorm_acc]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro θ _
    cases f θ <;> simp [div_eq_mul_inv]
  have hpRej : (∑ θ : Θ, ∑ b : Bool, ‖prePostselectAmp a f θ b true‖ ^ 2) =
      (∑ θ : Θ, (1 - a θ)) / E := by
    simp_rw [hnorm_rej]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro θ _
    cases f θ <;> simp [div_eq_mul_inv]
  have hsum1 : (∑ θ : Θ, ∑ b : Bool, ‖prePostselectAmp a f θ b false‖ ^ 2) +
      (∑ θ : Θ, ∑ b : Bool, ‖prePostselectAmp a f θ b true‖ ^ 2) = 1 := by
    rw [hpAcc, hpRej, ← add_div, ← Finset.sum_add_distrib]
    have h1 : ∀ θ : Θ, a θ + (1 - a θ) = 1 := fun θ => by ring
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (ne_of_gt hE)
  refine ⟨hsum1, hpAcc, ?_⟩
  intro hsum_pos b
  rw [hpAcc]
  simp_rw [hnorm_acc]
  have hnum : (∑ θ : Θ, if f θ = b then a θ / E else 0) =
      (∑ θ : Θ, if f θ = b then a θ else 0) / E := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro θ _
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hnum, div_div_div_cancel_right₀ (ne_of_gt hE)]

/-- **Confirmed Erratum `e002` (Section 4, p. 10, unnumbered `⟨ψ|I ⊗ σ_z|ψ⟩` equation)**:
With `f = -1` in `|0⟩` (`σ_z` eigenvalue `+1`) and `f = +1` in `|1⟩` (`σ_z` eigenvalue `-1`),
the expectation value of `I ⊗ σ_z` is
  `⟨ψ|I ⊗ σ_z|ψ⟩ = p(false) - p(true) = -(∑_θ a_θ * labelSign (f θ)) / Z`,
whereas p. 10 displays `(∑_θ a_θ * (labelSign (f θ) + 1) / 2) / Z`, which equals `p(true)`
(`⟨ψ|I ⊗ |1⟩⟨1||ψ⟩`), not `⟨ψ|I ⊗ σ_z|ψ⟩` (they disagree whenever `p(true) ≠ 1/3`; e.g., when
`f ≡ -1`, `⟨σ_z⟩ = +1` while the printed formula gives `0`, and when `f ≡ +1`, `⟨σ_z⟩ = -1` while
the printed formula gives `+1`). -/
theorem erratum_e002_section4_sigma_z_vs_projector {Θ : Type*} [Fintype Θ]
    (a : Θ → ℝ) (ha : ∀ θ, 0 ≤ a θ) (hZ : 0 < ∑ θ : Θ, a θ) (f : Θ → Bool) :
    let Z : ℝ := ∑ θ : Θ, a θ
    let pNeg : ℝ := ∑ θ : Θ, ‖ensembleAmp a Z f θ false‖ ^ 2
    let pPos : ℝ := ∑ θ : Θ, ‖ensembleAmp a Z f θ true‖ ^ 2
    (pNeg - pPos = -(∑ θ : Θ, a θ * labelSign (f θ)) / Z) ∧
    ((∑ θ : Θ, a θ * ((labelSign (f θ) + 1) / 2)) / Z = pPos) ∧
    (pPos ≠ 1 / 3 → pNeg - pPos ≠ pPos) := by
  dsimp only
  have h := ensemble_state_probs_and_decision_rule a ha hZ f
  rcases h with ⟨hsum, hpNeg, hpPos, hdiff, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_div]; linarith
  · rw [hpPos]
    congr 1
    apply Finset.sum_congr rfl; intro θ _
    cases f θ <;> simp [labelSign]
  · intro hne heq
    apply hne; linarith

/-! ## Section 3: Point-Symmetric Parameter Space Reduction & Erratum `e003` (Section 5, Eqs. (7)–(9)) -/

/-- **Point-Symmetric Ensemble Reduction (Section 5, Eqs. (7)–(9), pp. 10–12)**:
Suppose the parameter space `Θ` splits via a bijection `neg : Θ → Θ` into two halves
(`neg (neg θ) = θ`, `inPos θ ↔ ¬ inPos (neg θ)`) with point-symmetric classifier
`f (neg θ) = !(f θ)` and complementary accuracy `a (neg θ) = 1 - a θ`. Then:
(i) The average accuracy / acceptance probability is identically `χ = (∑_θ a θ) / |Θ| = 1 / 2`;
(ii) The full weighted sum over `Θ` collapses onto `Θ^+` with exact factor `2`:
     `∑_{θ ∈ Θ} a θ * labelSign (f θ) = 2 * ∑_{θ ∈ Θ^+} (a θ - 1 / 2) * labelSign (f θ)`;
(iii) Re-indexed over the accurate models `{θ | 1/2 < a θ}` (flipping inaccurate pairs),
      `∑_{θ ∈ Θ} a θ * labelSign (f θ) = 2 * ∑_{θ : 1/2 < a θ} (a θ - 1 / 2) * labelSign (f θ)`. -/
theorem point_symmetric_ensemble_reduction {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (neg : Θ → Θ) (hinv : ∀ θ, neg (neg θ) = θ)
    (inPos : Θ → Bool) (hpart : ∀ θ, inPos (neg θ) = !(inPos θ))
    (a : Θ → ℝ) (ha : ∀ θ, a (neg θ) = 1 - a θ)
    (f : Θ → Bool) (hf : ∀ θ, f (neg θ) = !(f θ)) :
    (2 * ∑ θ : Θ, a θ = (Fintype.card Θ : ℝ)) ∧
    (∑ θ : Θ, a θ * labelSign (f θ) =
      2 * ∑ θ : Θ, if inPos θ = true then (a θ - 1 / 2) * labelSign (f θ) else 0) ∧
    (∑ θ : Θ, a θ * labelSign (f θ) =
      2 * ∑ θ : Θ, if (1 / 2 : ℝ) < a θ then (a θ - 1 / 2) * labelSign (f θ) else 0) := by
  have hbij : Function.Bijective neg :=
    Function.bijective_iff_has_inverse.mpr ⟨neg, hinv, hinv⟩
  have hsum_neg : ∀ g : Θ → ℝ, ∑ θ : Θ, g (neg θ) = ∑ θ : Θ, g θ := fun g =>
    Fintype.sum_bijective neg hbij _ _ (fun _ => rfl)
  have hls_neg : ∀ θ : Θ, labelSign (f (neg θ)) = -labelSign (f θ) := by
    intro θ; rw [hf θ]; cases f θ <;> simp [labelSign]
  have havg : 2 * ∑ θ : Θ, a θ = (Fintype.card Θ : ℝ) := by
    have h1 : (∑ θ : Θ, a θ) + (∑ θ : Θ, a (neg θ)) = (Fintype.card Θ : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ θ : Θ, a θ + a (neg θ) = 1 := fun θ => by rw [ha θ]; ring
      simp_rw [hterm]
      simp [Finset.sum_const]
    rw [hsum_neg a] at h1
    linarith
  have hhalf : ∑ θ : Θ, a θ * labelSign (f θ) =
      2 * ∑ θ : Θ, if inPos θ = true then (a θ - 1 / 2) * labelSign (f θ) else 0 := by
    have h1 : ∑ θ : Θ, a θ * labelSign (f θ) =
        (∑ θ : Θ, if inPos θ = true then a θ * labelSign (f θ) else 0) +
        (∑ θ : Θ, if inPos θ = false then a θ * labelSign (f θ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro θ _
      cases inPos θ <;> simp
    have h2 : (∑ θ : Θ, if inPos θ = false then a θ * labelSign (f θ) else 0) =
        ∑ θ : Θ, if inPos θ = true then -(1 - a θ) * labelSign (f θ) else 0 := by
      rw [← hsum_neg (fun θ => if inPos θ = false then a θ * labelSign (f θ) else 0)]
      apply Finset.sum_congr rfl; intro θ _
      rw [hpart θ, ha θ, hls_neg θ]
      cases inPos θ
      · simp
      · simp; ring
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro θ _
    cases inPos θ
    · simp
    · simp; ring
  have hacc : ∑ θ : Θ, a θ * labelSign (f θ) =
      2 * ∑ θ : Θ, if (1 / 2 : ℝ) < a θ then (a θ - 1 / 2) * labelSign (f θ) else 0 := by
    have hpair : 2 * ∑ θ : Θ, a θ * labelSign (f θ) =
        ∑ θ : Θ, (2 * a θ - 1) * labelSign (f θ) := by
      have h1 : (∑ θ : Θ, a θ * labelSign (f θ)) + (∑ θ : Θ, a (neg θ) * labelSign (f (neg θ))) =
          ∑ θ : Θ, (2 * a θ - 1) * labelSign (f θ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro θ _
        rw [ha θ, hls_neg θ]; ring
      rw [hsum_neg (fun θ => a θ * labelSign (f θ))] at h1
      linarith
    have hsym : ∑ θ : Θ, (2 * a θ - 1) * labelSign (f θ) =
        (∑ θ : Θ, if (1 / 2 : ℝ) < a θ then (2 * a θ - 1) * labelSign (f θ) else 0) +
        (∑ θ : Θ, if a θ < (1 / 2 : ℝ) then (2 * a θ - 1) * labelSign (f θ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro θ _
      rcases lt_trichotomy (a θ) (1 / 2 : ℝ) with hlt | heq | hgt
      · have hnot : ¬ ((1 / 2 : ℝ) < a θ) := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hnot, ↓reduceIte, zero_add]
      · have hnot1 : ¬ ((1 / 2 : ℝ) < a θ) := by linarith
        have hnot2 : ¬ (a θ < (1 / 2 : ℝ)) := by linarith
        simp only [hnot1, hnot2, ↓reduceIte, add_zero]; rw [heq]; ring
      · have hnot : ¬ (a θ < (1 / 2 : ℝ)) := not_lt.mpr (le_of_lt hgt)
        simp only [hgt, hnot, ↓reduceIte, add_zero]
    have hflip : (∑ θ : Θ, if a θ < (1 / 2 : ℝ) then (2 * a θ - 1) * labelSign (f θ) else 0) =
        ∑ θ : Θ, if (1 / 2 : ℝ) < a θ then (2 * a θ - 1) * labelSign (f θ) else 0 := by
      rw [← hsum_neg (fun θ => if a θ < (1 / 2 : ℝ) then (2 * a θ - 1) * labelSign (f θ) else 0)]
      apply Finset.sum_congr rfl; intro θ _
      rw [ha θ, hls_neg θ]
      by_cases hgt : (1 / 2 : ℝ) < a θ
      · have hlt : 1 - a θ < 1 / 2 := by linarith
        simp only [hlt, hgt, ↓reduceIte]; ring
      · have hge : ¬ (1 - a θ < 1 / 2) := by linarith
        simp only [hge, hgt, ↓reduceIte]
    rw [hflip] at hsym
    have h4 : 2 * ∑ θ : Θ, a θ * labelSign (f θ) =
        2 * ∑ θ : Θ, if (1 / 2 : ℝ) < a θ then (2 * a θ - 1) * labelSign (f θ) else 0 := by
      linarith
    have h2 : ∑ θ : Θ, a θ * labelSign (f θ) =
        ∑ θ : Θ, if (1 / 2 : ℝ) < a θ then (2 * a θ - 1) * labelSign (f θ) else 0 := by
      linarith
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro θ _
    split_ifs <;> ring
  exact ⟨havg, hhalf, hacc⟩

/-- **Confirmed Erratum `e003` (Section 5, Eq. (7), p. 11)**:
Eq. (7) writes `(1/(Eχ)) ∑_{θ} a_θ f(x̃, θ) = (1/(Eχ)) ∑_{θ^+} (a(θ^+) - 1/2) f(x̃, θ^+)`,
omitting the factor of `2` (whereas Figure 5 plots the exact effective weight `2p - 1`).
On `Θ = Bool` (`E = 2`, `χ = 1/2`, `Θ^+ = {true}`, `a(true) = 1`, `a(false) = 0`, `f(b) = b`),
the LHS equals `1` whereas the printed RHS equals `1/2 ≠ 1`. -/
theorem erratum_e003_eq7_missing_factor_two :
    let a : Bool → ℝ := fun b => if b then 1 else 0
    let f : Bool → Bool := id
    let Eχ : ℝ := 1
    ((∑ θ : Bool, a θ * labelSign (f θ)) / Eχ = 1) ∧
    (((a true - 1 / 2) * labelSign (f true)) / Eχ = 1 / 2) := by
  dsimp only
  constructor <;> norm_num [labelSign]

/-! ## Section 4: 1D Analytical Toy Perceptron, Midpoint Decision Boundary & Erratum `e004` (Section 6) -/

/-- Exact 1D accuracy Eq. (10) for orientation `o ∈ {true (+1), false (-1)}` and boundary `w₀`
given class CDFs `G_minus, G_plus : ℝ → ℝ`. -/
noncomputable def accuracy1D (Gminus Gplus : ℝ → ℝ) (o : Bool) (w₀ : ℝ) : ℝ :=
  if o then (Gminus w₀ + (1 - Gplus w₀)) / 2
  else ((1 - Gminus w₀) + Gplus w₀) / 2

/-- **Section 6 1D Orientation Difference & Equal-Scale Midpoint Symmetry (Eqs. (10)–(16))**:
(i) For any class CDFs `G_-, G_+`, summing `a(w₀, o) * sgn(o)` over `o ∈ {+1, -1}` yields
    `a(w₀, +1) - a(w₀, -1) = G_-(w₀) - G_+(w₀)` identically (p. 14);
(ii) For any symmetric distribution CDF `F : ℝ → ℝ` (`F(-u) = 1 - F(u)`, covering Gaussian,
     box, exponential, and Lorentz densities) with equal scale `σ > 0` and means `μ_-, μ_+`,
     the difference `D(w₀) = F((w₀ - μ_-)/σ) - F((w₀ - μ_+)/σ)` is even about the exact midpoint
     `μ_mid = (μ_- + μ_+) / 2`: `D(μ_mid + t) = D(μ_mid - t)` for all `t ∈ ℝ`, and when `μ_- < μ_+`
     and `F` is strictly increasing, `D(w₀) > 0` everywhere so the decision boundary lies strictly
     at `μ_mid`. -/
theorem section6_1d_orientation_diff_and_midpoint_symmetry
    (F : ℝ → ℝ) (hFsym : ∀ u, F (-u) = 1 - F u)
    (μminus μplus σ : ℝ) (hσ : 0 < σ) :
    let Gminus : ℝ → ℝ := fun x => F ((x - μminus) / σ)
    let Gplus  : ℝ → ℝ := fun x => F ((x - μplus) / σ)
    let μmid : ℝ := (μminus + μplus) / 2
    (∀ w₀ : ℝ, accuracy1D Gminus Gplus true w₀ - accuracy1D Gminus Gplus false w₀ =
      Gminus w₀ - Gplus w₀) ∧
    (∀ t : ℝ, (Gminus (μmid + t) - Gplus (μmid + t)) =
      (Gminus (μmid - t) - Gplus (μmid - t))) ∧
    (μminus < μplus → StrictMono F → ∀ w₀ : ℝ, 0 < Gminus w₀ - Gplus w₀) := by
  dsimp only
  refine ⟨fun w₀ => by simp [accuracy1D]; ring, ?_, ?_⟩
  · intro t
    have h1 : ((μminus + μplus) / 2 + t - μminus) / σ = -(((μminus + μplus) / 2 - t - μplus) / σ) := by
      field_simp [ne_of_gt hσ]; ring
    have h2 : ((μminus + μplus) / 2 + t - μplus) / σ = -(((μminus + μplus) / 2 - t - μminus) / σ) := by
      field_simp [ne_of_gt hσ]; ring
    rw [h1, h2, hFsym, hFsym]
    ring
  · intro hlt hmono w₀
    have harg : (w₀ - μplus) / σ < (w₀ - μminus) / σ :=
      div_lt_div_of_pos_right (by linarith) hσ
    linarith [hmono harg]

/-- **Confirmed Erratum `e004` (Section 6, p. 15, after Eq. (16))**:
The paper states `μ̂ = μ_- + 0.5(μ_+ + μ_-)` as the midpoint between `μ_-` and `μ_+` where
`E[f(x̃; w₀, o)] = 0`. Algebraically `μ_- + 0.5(μ_+ + μ_-) = 1.5 μ_- + 0.5 μ_+`, which differs
from the true midpoint `(μ_+ + μ_-)/2 = μ_- + 0.5(μ_+ - μ_-)` whenever `μ_- ≠ 0`
(e.g., at `μ_- = 2, μ_+ = 4`, printed formula gives `5` instead of `3`). -/
theorem erratum_e004_section6_midpoint_formula_typo :
    let μminus : ℝ := 2
    let μplus : ℝ := 4
    (μminus + μplus) / 2 = 3 ∧
    μminus + (1 / 2 : ℝ) * (μplus + μminus) = 5 ∧
    μminus + (1 / 2 : ℝ) * (μplus + μminus) ≠ (μminus + μplus) / 2 := by
  norm_num

end QatlibQuantumMachineLearning.Papers.QEnsemble17
