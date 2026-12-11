module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic

/-!
# Universal Adversarial Examples and Perturbations for Quantum Classifiers (Gong & Deng 2022)

Formalizes the mathematical core of Weiyuan Gong and Dong-Ling Deng,
*Universal adversarial examples and perturbations for quantum classifiers*
(National Science Review 9(6), nwab130, 2022; arXiv:2102.07788v1):

- **Eq. (S8)**: Bonferroni / De Morgan lower bound for simultaneous adversarial risk across
  `k` quantum classifiers: `μ(⋂_i E_{i, ε}) ≥ ∑_i μ(E_{i, ε}) - (k - 1)`.
- **Lemma A2 (repaired) & Erratum `e001`**: In Supplementary Section A (PDF p. 9), the
  printed proof of Lemma A2 sets `ε = ε₁ + ε₂` and asserts `ε² < ε₁² + ε₂²`, omitting the
  positive cross term `2 ε₁ ε₂`. We formalize:
  1. The sharp additive two-step concentration theorem (`ε ≥ ε₁ + ε₂`);
  2. The repaired quadratic sufficient bound with the exact Cauchy–Schwarz factor of `2`:
     `ε² > (2 / (β d)) ln(α² / (μ(E) (1 - R)))`;
  3. A concrete 3-point `(√2, 1/4)`-normal Lévy metric probability space witnessing that
     the printed quadratic bound Eq. (S3) `ε² ≥ (1 / (β d)) ln(α² / (μ(E) (1 - R)))` is
     insufficient without the factor of `2`.
- **Lemma A3**: Ricci curvature isoperimetric specialization `d² / (4(d - 1)) > d / 4`
  yielding the `(√2, 1/4)`-normal Lévy bound on `SU(d)`.
- **Theorem 1 (repaired)**: Universal adversarial risk lower bound across `k` classifiers
  with the repaired quadratic threshold `ε² > (8 / d) ln(2 k / (μ_min (1 - R₀)))`,
  preserving the `O(√(ln k / d))` scaling of Eq. (1).
- **Theorem 2**: Measure-preserving unitary perturbation invariance `μ(Û⁻¹(E)) = μ(E)`
  (Eq. S10), two-sided Hoeffding empirical risk concentration (Eq. 3 / S11), and the
  Quantum No-Free-Lunch lower bound `E[μ(E)] ≥ 1 - d₀ (N² + d + 1) / (d (d + 1))`
  derived from Lemma B1 (Eq. 4 / Eqs. S13–S16).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnivAdvQML21

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical

/-- Closed `ε`-neighborhood (metric thickening) `E_ε = {x | ∃ y ∈ E, dist x y ≤ ε}`. -/
def metricThickening {X : Type*} [PseudoMetricSpace X] (E : Set X) (ε : ℝ) : Set X :=
  {x | ∃ y ∈ E, dist x y ≤ ε}

/-- Definition A1 (Eq. S1): `(X, dist, μ)` belongs to the `(α, β)`-normal Lévy family at
dimension `d` if every subset `H₀` of probability at least `1 / 2` expands under closed
`ε`-thickening to probability at least `1 - α exp(-β ε² d)`. -/
def IsNormalLevy {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (d α β : ℝ) : Prop :=
  ∀ (H₀ : Set X) (ε : ℝ), 0 ≤ ε → (1 / 2 : ℝ) ≤ μ.real H₀ →
    1 - μ.real (metricThickening H₀ ε) ≤ α * Real.exp (-β * ε ^ 2 * d)

private theorem subset_metricThickening {X : Type*} [PseudoMetricSpace X]
    (E : Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    E ⊆ metricThickening E ε := by
  intro x hx
  exact ⟨x, hx, by simpa using hε⟩

private theorem metricThickening_mono {X : Type*} [PseudoMetricSpace X]
    (E : Set X) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    metricThickening E ε₁ ⊆ metricThickening E ε₂ := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, hy, hxy.trans h⟩

private theorem metricThickening_add {X : Type*} [PseudoMetricSpace X]
    (E : Set X) (ε₁ ε₂ : ℝ) :
    metricThickening (metricThickening E ε₁) ε₂ ⊆ metricThickening E (ε₁ + ε₂) := by
  rintro x ⟨z, ⟨y, hy, hzy⟩, hxz⟩
  exact ⟨y, hy, (dist_triangle x z y).trans (by linarith)⟩

private theorem disjoint_of_compl_thickening {X : Type*} [PseudoMetricSpace X]
    (E : Set X) (ε : ℝ) :
    Disjoint E (metricThickening (metricThickening E ε)ᶜ ε) := by
  rw [Set.disjoint_left]
  rintro x hxE ⟨y, hyC, hxy⟩
  apply hyC
  exact ⟨x, hxE, by rwa [dist_comm]⟩

/-- **Eq. (S8) (Bonferroni / De Morgan universal risk lower bound, PDF p. 9)**:
For `k` measurable adversarial sets `A_1, …, A_k`, the simultaneous universal adversarial
risk satisfies `μ(⋂_i A_i) ≥ ∑_i μ(A_i) - (k - 1)`. -/
theorem eqS8_bonferroni_universal_risk {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ}
    (A : Fin k → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i : Fin k, μ.real (A i)) - ((k : ℝ) - 1) ≤ μ.real (⋂ i : Fin k, A i) := by
  have hmeas_inter : MeasurableSet (⋂ i : Fin k, A i) := MeasurableSet.iInter hA
  have hcompl_inter : μ.real (⋂ i : Fin k, A i)ᶜ = 1 - μ.real (⋂ i : Fin k, A i) := by
    rw [probReal_compl_eq_one_sub hmeas_inter]
  have hcompl_each : ∀ i : Fin k, μ.real (A i)ᶜ = 1 - μ.real (A i) :=
    fun i => probReal_compl_eq_one_sub (hA i)
  have hunion : μ.real (⋂ i : Fin k, A i)ᶜ ≤ ∑ i : Fin k, μ.real (A i)ᶜ := by
    rw [Set.compl_iInter]
    exact measureReal_iUnion_fintype_le (fun i => (A i)ᶜ)
  rw [hcompl_inter] at hunion
  simp_rw [hcompl_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hunion
  linarith

/-- **Lemma A2 (sharp additive two-step form, PDF p. 9)**:
In an `(α, β)`-normal Lévy space at dimension `d > 0`, if `ε₁, ε₂ ≥ 0` satisfy
`ε₁² > (1 / (β d)) ln(α / μ(E))` and `ε₂² ≥ (1 / (β d)) ln(α / (1 - R))`, then any
perturbation radius `ε ≥ ε₁ + ε₂` guarantees adversarial risk `μ(E_ε) ≥ R`. -/
theorem lemmaA2_repaired_additive {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {d α β : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β)
    (hLevy : IsNormalLevy μ d α β)
    (E : Set X) (hEm : MeasurableSet E)
    {ε₁ ε₂ ε R : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ ≤ ε)
    (hEm_thick : MeasurableSet (metricThickening E ε₁))
    (hμE : 0 < μ.real E) (hR : R < 1)
    (h1 : (1 / (β * d)) * Real.log (α / μ.real E) < ε₁ ^ 2)
    (h2 : (1 / (β * d)) * Real.log (α / (1 - R)) ≤ ε₂ ^ 2) :
    R ≤ μ.real (metricThickening E ε) := by
  have hβd : 0 < β * d := mul_pos hβ hd
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  -- Step 1: μ.real (E_{ε₁}) ≥ 1/2
  have hhalf : (1 / 2 : ℝ) ≤ μ.real (metricThickening E ε₁) := by
    by_contra hlt
    have hlt : μ.real (metricThickening E ε₁) < 1 / 2 := lt_of_not_ge hlt
    let H₀ : Set X := (metricThickening E ε₁)ᶜ
    have hH₀ : (1 / 2 : ℝ) ≤ μ.real H₀ := by
      have hc : μ.real H₀ = 1 - μ.real (metricThickening E ε₁) :=
        probReal_compl_eq_one_sub hEm_thick
      linarith
    have hlev1 : 1 - μ.real (metricThickening H₀ ε₁) ≤ α * Real.exp (-β * ε₁ ^ 2 * d) :=
      hLevy H₀ ε₁ hε₁ hH₀
    have hdisj : Disjoint E (metricThickening H₀ ε₁) :=
      disjoint_of_compl_thickening E ε₁
    have hsum_le_one : μ.real E + μ.real (metricThickening H₀ ε₁) ≤ 1 := by
      have hunion : μ (E ∪ metricThickening H₀ ε₁) = μ E + μ (metricThickening H₀ ε₁) :=
        measure_union' hdisj hEm
      have hle_univ : μ (E ∪ metricThickening H₀ ε₁) ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _)
      rw [hunion, measure_univ] at hle_univ
      have hreal : (μ E + μ (metricThickening H₀ ε₁)).toReal ≤ (1 : ENNReal).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top hle_univ
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hreal
      simpa [Measure.real] using hreal
    have hexp1 : α * Real.exp (-β * ε₁ ^ 2 * d) < μ.real E := by
      have hlog_lt : Real.log (α / μ.real E) < β * ε₁ ^ 2 * d := by
        have h1' : Real.log (α / μ.real E) / (β * d) < ε₁ ^ 2 := by
          have : Real.log (α / μ.real E) / (β * d) = (1 / (β * d)) * Real.log (α / μ.real E) := by
            ring
          linarith
        have hmul := (div_lt_iff₀ hβd).mp h1'
        linarith
      have hlt_exp : α / μ.real E < Real.exp (β * ε₁ ^ 2 * d) := by
        calc
          α / μ.real E = Real.exp (Real.log (α / μ.real E)) :=
            (Real.exp_log (div_pos hα hμE)).symm
          _ < Real.exp (β * ε₁ ^ 2 * d) := Real.exp_lt_exp.mpr hlog_lt
      have hpos_exp : 0 < Real.exp (β * ε₁ ^ 2 * d) := Real.exp_pos _
      have hmul_lt : α < μ.real E * Real.exp (β * ε₁ ^ 2 * d) := by
        have := (div_lt_iff₀ hμE).mp hlt_exp
        linarith
      calc
        α * Real.exp (-β * ε₁ ^ 2 * d)
          = α * (Real.exp (β * ε₁ ^ 2 * d))⁻¹ := by
              rw [show -β * ε₁ ^ 2 * d = -(β * ε₁ ^ 2 * d) by ring, Real.exp_neg]
        _ < (μ.real E * Real.exp (β * ε₁ ^ 2 * d)) * (Real.exp (β * ε₁ ^ 2 * d))⁻¹ := by
              exact mul_lt_mul_of_pos_right hmul_lt (inv_pos.mpr hpos_exp)
        _ = μ.real E := by field_simp [hpos_exp.ne']
    linarith
  -- Step 2: expand E_{ε₁} by ε₂
  have hlev2 :
      1 - μ.real (metricThickening (metricThickening E ε₁) ε₂) ≤
        α * Real.exp (-β * ε₂ ^ 2 * d) :=
    hLevy (metricThickening E ε₁) ε₂ hε₂ hhalf
  have hexp2 : α * Real.exp (-β * ε₂ ^ 2 * d) ≤ 1 - R := by
    have hlog_le : Real.log (α / (1 - R)) ≤ β * ε₂ ^ 2 * d := by
      have h2' : Real.log (α / (1 - R)) / (β * d) ≤ ε₂ ^ 2 := by
        have : Real.log (α / (1 - R)) / (β * d) = (1 / (β * d)) * Real.log (α / (1 - R)) := by
          ring
        linarith
      have hmul := (div_le_iff₀ hβd).mp h2'
      linarith
    have hle_exp : α / (1 - R) ≤ Real.exp (β * ε₂ ^ 2 * d) := by
      calc
        α / (1 - R) = Real.exp (Real.log (α / (1 - R))) :=
          (Real.exp_log (div_pos hα h1R)).symm
        _ ≤ Real.exp (β * ε₂ ^ 2 * d) := Real.exp_le_exp.mpr hlog_le
    have hpos_exp : 0 < Real.exp (β * ε₂ ^ 2 * d) := Real.exp_pos _
    have hmul_le : α ≤ (1 - R) * Real.exp (β * ε₂ ^ 2 * d) := by
      have := (div_le_iff₀ h1R).mp hle_exp
      linarith
    calc
      α * Real.exp (-β * ε₂ ^ 2 * d)
        = α * (Real.exp (β * ε₂ ^ 2 * d))⁻¹ := by
            rw [show -β * ε₂ ^ 2 * d = -(β * ε₂ ^ 2 * d) by ring, Real.exp_neg]
      _ ≤ ((1 - R) * Real.exp (β * ε₂ ^ 2 * d)) * (Real.exp (β * ε₂ ^ 2 * d))⁻¹ := by
            exact mul_le_mul_of_nonneg_right hmul_le (inv_pos.mpr hpos_exp).le
      _ = 1 - R := by field_simp [hpos_exp.ne']
  have hmono :
      μ.real (metricThickening (metricThickening E ε₁) ε₂) ≤ μ.real (metricThickening E ε) :=
    measureReal_mono
      ((metricThickening_add E ε₁ ε₂).trans (metricThickening_mono E hε))
      (measure_ne_top μ _)
  linarith

/-- **Lemma A2 (repaired quadratic form, fixing Eq. S3)**:
Accounting for the cross term `(ε₁ + ε₂)² ≤ 2(ε₁² + ε₂²)` omitted on PDF p. 9, any
`ε ≥ 0` satisfying `ε² > (2 / (β d)) ln(α² / (μ(E) (1 - R)))` guarantees `μ(E_ε) ≥ R`. -/
theorem lemmaA2_repaired_quadratic {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {d α β : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β)
    (hLevy : IsNormalLevy μ d α β)
    (E : Set X) (hEm : MeasurableSet E)
    (hThickMeas : ∀ r : ℝ, 0 ≤ r → MeasurableSet (metricThickening E r))
    {ε R : ℝ} (hε : 0 ≤ ε)
    (hμE : 0 < μ.real E) (hμE_le : μ.real E ≤ α)
    (hR : R < 1) (h1R_le : 1 - R ≤ α)
    (hquad : (2 / (β * d)) * Real.log (α ^ 2 / (μ.real E * (1 - R))) < ε ^ 2) :
    R ≤ μ.real (metricThickening E ε) := by
  have hβd : 0 < β * d := mul_pos hβ hd
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  set A : ℝ := (1 / (β * d)) * Real.log (α / μ.real E)
  set B : ℝ := (1 / (β * d)) * Real.log (α / (1 - R))
  have hA_nonneg : 0 ≤ A := by
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg ((one_le_div hμE).mpr hμE_le)
  have hB_nonneg : 0 ≤ B := by
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg ((one_le_div h1R).mpr h1R_le)
  have hlog_add :
      Real.log (α ^ 2 / (μ.real E * (1 - R))) =
        Real.log (α / μ.real E) + Real.log (α / (1 - R)) := by
    rw [← Real.log_mul (div_pos hα hμE).ne' (div_pos hα h1R).ne']
    congr 1
    field_simp [hμE.ne', h1R.ne']
  have hsum_lt : 2 * (A + B) < ε ^ 2 := by
    have : 2 * (A + B) = (2 / (β * d)) * Real.log (α ^ 2 / (μ.real E * (1 - R))) := by
      rw [hlog_add]
      dsimp only [A, B]
      ring
    linarith
  have hcs : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ 2 * (A + B) := by
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nonneg
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nonneg
    nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
  have hsqrt_lt : Real.sqrt A + Real.sqrt B < ε := by
    have hlt_sq : (Real.sqrt A + Real.sqrt B) ^ 2 < ε ^ 2 := lt_of_le_of_lt hcs hsum_lt
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  let ε₂ : ℝ := Real.sqrt B
  let ε₁ : ℝ := ε - ε₂
  have hε₂_nonneg : 0 ≤ ε₂ := Real.sqrt_nonneg B
  have hε₁_gt : Real.sqrt A < ε₁ := by dsimp only [ε₁, ε₂]; linarith
  have hε₁_nonneg : 0 ≤ ε₁ := le_trans (Real.sqrt_nonneg A) hε₁_gt.le
  have h1 : A < ε₁ ^ 2 := by
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nonneg
    nlinarith [Real.sqrt_nonneg A]
  have h2 : B ≤ ε₂ ^ 2 := by
    dsimp only [ε₂]
    rw [Real.sq_sqrt hB_nonneg]
  have hadd : ε₁ + ε₂ ≤ ε := by dsimp only [ε₁]; linarith
  exact lemmaA2_repaired_additive μ hd hα hβ hLevy E hEm hε₁_nonneg hε₂_nonneg hadd
    (hThickMeas ε₁ hε₁_nonneg) hμE hR h1 h2

/-- **Erratum `e001` algebraic witness (PDF p. 9, right column)**:
The inequality `(ε₁ + ε₂)² < ε₁² + ε₂²` printed in the proof of Lemma A2 is false for
all positive `ε₁, ε₂ > 0`. -/
theorem lemmaA2_step_p9_ineq_false {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h2 : 0 < ε₂) :
    ¬ ((ε₁ + ε₂) ^ 2 < ε₁ ^ 2 + ε₂ ^ 2) := by
  nlinarith

/-- Explicit 3-point metric space on `Fin 3` with spacing `4`: `dist(i, j) = 4 |i - j|`. -/
def threePointDist (x y : Fin 3) : ℝ :=
  4 * |(x : ℝ) - (y : ℝ)|

@[instance_reducible]
private def threePointMetric : PseudoMetricSpace (Fin 3) where
  dist := threePointDist
  dist_self x := by simp [threePointDist]
  dist_comm x y := by simp [threePointDist, abs_sub_comm]
  dist_triangle x y z := by
    simp only [threePointDist]
    have h := abs_sub_le (x : ℝ) (y : ℝ) (z : ℝ)
    linarith

/-- **Erratum `e001` counterexample to printed Lemma A2 Eq. (S3) & Lemma A1 Eq. (S2)**:
There exists a finite metric probability space `(Fin 3, dist, μ)` satisfying the exact
`(√2, 1/4)`-normal Lévy condition at `d = 1`, a measurable set `E = {0}`, a target risk
`R < 1`, and a radius `ε = 7` such that the printed Eq. (S3) / Eq. (S2) threshold holds
strictly (`(1 / (β d)) ln(α² / (μ(E)(1 - R))) < ε²`), yet `μ(E_ε) < R`. -/
theorem lemmaA2_printed_eqS3_counterexample :
    ∃ (m : PseudoMetricSpace (Fin 3)) (μ : Measure (Fin 3)),
      letI : PseudoMetricSpace (Fin 3) := m
      IsProbabilityMeasure μ ∧
      IsNormalLevy μ 1 (Real.sqrt 2) (1 / 4) ∧
      ∃ (E : Set (Fin 3)) (R ε : ℝ),
        0 < μ.real E ∧ R < 1 ∧ 0 ≤ ε ∧
        (1 / ((1 / 4 : ℝ) * 1)) *
          Real.log ((Real.sqrt 2) ^ 2 / (μ.real E * (1 - R))) < ε ^ 2 ∧
        μ.real (metricThickening E ε) < R := by
  let _inst : PseudoMetricSpace (Fin 3) := threePointMetric
  set p : ℝ := (1 / 2 : ℝ) * Real.sqrt 2 * Real.exp (-4)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    have h2 : (2 : ℝ) < 2 ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h2
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp4_ge16 : (16 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have hexpm4_le : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 16)]
    linarith
  have hp_pos : 0 < p := by
    dsimp only [p]
    positivity
  have hp_lt_quarter : p < 1 / 4 := by
    dsimp only [p]
    nlinarith [Real.exp_pos (-4)]
  have h12p_nonneg : 0 ≤ 1 - 2 * p := by linarith
  let μ : Measure (Fin 3) :=
    ENNReal.ofReal p • Measure.dirac 0 +
    ENNReal.ofReal (1 - 2 * p) • Measure.dirac 1 +
    ENNReal.ofReal p • Measure.dirac 2
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le h12p_nonneg,
      ← ENNReal.ofReal_add (by linarith) hp_pos.le]
    have hsum : p + (1 - 2 * p) + p = 1 := by ring
    rw [hsum, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_pt : ∀ (S : Set (Fin 3)),
      μ.real S = (if (0 : Fin 3) ∈ S then p else 0) +
        (if (1 : Fin 3) ∈ S then 1 - 2 * p else 0) +
        (if (2 : Fin 3) ∈ S then p else 0) := by
    intro S
    have hm : MeasurableSet S := MeasurableSet.of_discrete
    have hind_ne_top : ∀ x : Fin 3, S.indicator (1 : Fin 3 → ENNReal) x ≠ ⊤ := by
      intro x
      simp only [Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    unfold Measure.real
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hm, smul_eq_mul]
    rw [ENNReal.toReal_add, ENNReal.toReal_add]
    · simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero,
        apply_ite ENNReal.toReal, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal h12p_nonneg]
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top 0)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top 1)
    · exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top 0),
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top 1)⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind_ne_top 2)
  have hdist_eq : ∀ x y : Fin 3, dist x y = threePointDist x y := fun _ _ => rfl
  have hLevy : IsNormalLevy μ 1 (Real.sqrt 2) (1 / 4) := by
    intro H₀ r hr hhalf
    have h1in : (1 : Fin 3) ∈ H₀ := by
      by_contra hnot
      rw [hμ_pt H₀] at hhalf
      simp only [hnot, ↓reduceIte] at hhalf
      split_ifs at hhalf <;> linarith
    by_cases hr4 : 4 ≤ r
    · have huniv : metricThickening H₀ r = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        refine ⟨1, h1in, ?_⟩
        rw [hdist_eq]
        fin_cases x <;> simp [threePointDist] <;> norm_num <;> linarith
      rw [huniv, hμ_pt Set.univ]
      simp only [Set.mem_univ, ↓reduceIte]
      have : 1 - (p + (1 - 2 * p) + p) = 0 := by ring
      rw [this]
      positivity
    · have hr4 : r < 4 := lt_of_not_ge hr4
      have h1thick : (1 : Fin 3) ∈ metricThickening H₀ r :=
        subset_metricThickening H₀ hr h1in
      have hle_2p : 1 - μ.real (metricThickening H₀ r) ≤ 2 * p := by
        rw [hμ_pt (metricThickening H₀ r)]
        simp only [h1thick, ↓reduceIte]
        split_ifs <;> linarith
      have hexp_mono : Real.exp (-4) ≤ Real.exp (-(1 / 4 : ℝ) * r ^ 2 * 1) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have h2p_eq : 2 * p = Real.sqrt 2 * Real.exp (-4) := by
        dsimp only [p]; ring
      calc
        1 - μ.real (metricThickening H₀ r) ≤ 2 * p := hle_2p
        _ = Real.sqrt 2 * Real.exp (-4) := h2p_eq
        _ ≤ Real.sqrt 2 * Real.exp (-(1 / 4 : ℝ) * r ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left hexp_mono hsqrt2_pos.le
  refine ⟨threePointMetric, μ, hprob, hLevy, {(0 : Fin 3)}, 1 - p / 2, 7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ_pt]
    simp only [Set.mem_singleton_iff, Fin.reduceEq, ↓reduceIte, add_zero]
    exact hp_pos
  · linarith
  · norm_num
  · -- Verify printed Eq. (S3) holds strictly at ε = 7
    have hμE : μ.real {(0 : Fin 3)} = p := by
      rw [hμ_pt]
      simp only [Set.mem_singleton_iff, Fin.reduceEq, ↓reduceIte, add_zero]
    rw [hμE]
    have harg : (Real.sqrt 2) ^ 2 / (p * (1 - (1 - p / 2))) = 8 * Real.exp 8 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hsq2]
      dsimp only [p]
      have h8 : Real.exp (-4) * Real.exp (-4) = (Real.exp 8)⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1; norm_num
      have hexp8_ne : Real.exp 8 ≠ 0 := (Real.exp_pos 8).ne'
      have hsimp :
          (1 / 2 * Real.sqrt 2 * Real.exp (-4)) *
            (1 - (1 - 1 / 2 * Real.sqrt 2 * Real.exp (-4) / 2)) =
          (1 / 4 : ℝ) * (Real.exp 8)⁻¹ := by
        calc
          (1 / 2 * Real.sqrt 2 * Real.exp (-4)) *
              (1 - (1 - 1 / 2 * Real.sqrt 2 * Real.exp (-4) / 2))
            = (1 / 8 : ℝ) * ((Real.sqrt 2) ^ 2) * (Real.exp (-4) * Real.exp (-4)) := by ring
          _ = (1 / 4 : ℝ) * (Real.exp 8)⁻¹ := by rw [hsq2, h8]; ring
      rw [hsimp]
      field_simp [hexp8_ne]
      norm_num
    rw [harg]
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog_calc : Real.log (8 * Real.exp 8) = 3 * Real.log 2 + 8 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 8).ne', Real.log_exp]
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      ring
    rw [hlog_calc]
    linarith
  · -- Verify μ.real (metricThickening {0} 7) = 1 - p < 1 - p / 2
    have hthick : metricThickening {(0 : Fin 3)} (7 : ℝ) = {(0 : Fin 3), (1 : Fin 3)} := by
      ext x
      simp only [metricThickening, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
        hdist_eq, Set.mem_insert_iff]
      fin_cases x <;> simp [threePointDist] <;> norm_num
    rw [hthick, hμ_pt]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, ↓reduceIte,
      Fin.reduceEq, or_true, or_self]
    linarith

/-- **Lemma A3 (Ricci isoperimetric specialization, Eqs. S4–S6, PDF p. 9)**:
For `d ≥ 2`, `SU(d)` with Ricci lower bound `R(H) = d / 2` satisfies
`d R(H) / (2 (d - 1)) = d² / (4 (d - 1)) ≥ d / 4`, turning Eq. (S4) into the
`(√2, 1/4)`-normal Lévy bound Eq. (S6). -/
theorem lemmaA3_ricci_to_normal_levy {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {d : ℝ} (hd : 2 ≤ d)
    (hRicci : ∀ (H₀ : Set X) (ε : ℝ), 0 ≤ ε → (1 / 2 : ℝ) ≤ μ.real H₀ →
      1 - μ.real (metricThickening H₀ ε) ≤
        Real.sqrt 2 * Real.exp (-ε ^ 2 * d * (d / 2) / (2 * (d - 1)))) :
    IsNormalLevy μ d (Real.sqrt 2) (1 / 4) := by
  intro H₀ ε hε hhalf
  have h1 := hRicci H₀ ε hε hhalf
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
  apply Real.exp_le_exp.mpr
  have hd1 : 0 < d - 1 := by linarith
  have hfrac : d / 4 ≤ d * (d / 2) / (2 * (d - 1)) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hmul := mul_le_mul_of_nonneg_left hfrac hε2
  calc
    -ε ^ 2 * d * (d / 2) / (2 * (d - 1))
      = -(ε ^ 2 * (d * (d / 2) / (2 * (d - 1)))) := by ring
    _ ≤ -(ε ^ 2 * (d / 4)) := by linarith
    _ = -(1 / 4) * ε ^ 2 * d := by ring

/-- **Theorem 1 (repaired, PDF pp. 3 & 9–10)**:
For `k ≥ 1` quantum classifiers with misclassified sets `E_1, …, E_k` in a
`(√2, 1/4)`-normal Lévy space at dimension `d > 0` and minimum risk `0 < μ_min ≤ μ(E_i)`,
any perturbation radius `ε ≥ 0` satisfying
`ε² > (8 / d) ln(2 k / (μ_min (1 - R₀)))`
guarantees universal adversarial risk `μ(⋂_i E_{i, ε}) ≥ R₀`.
(The constant `8 / d` fixes the missing factor of `2` from Erratum `e001` in Eq. (1) while
preserving the `O(√(ln k / d))` asymptotic scaling.) -/
theorem theorem1_universal_adversarial_repaired {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℝ} (hd : 0 < d)
    (hLevy : IsNormalLevy μ d (Real.sqrt 2) (1 / 4))
    {k : ℕ} (hk : 1 ≤ k)
    (E : Fin k → Set X) (hEm : ∀ i, MeasurableSet (E i))
    (hThickMeas : ∀ i (r : ℝ), 0 ≤ r → MeasurableSet (metricThickening (E i) r))
    {μ_min R₀ ε : ℝ} (hμ_min_pos : 0 < μ_min)
    (hμ_min : ∀ i, μ_min ≤ μ.real (E i))
    (hR₀ : R₀ < 1) (hR₀_ge : 0 ≤ R₀) (hε : 0 ≤ ε)
    (hbound : (8 / d) * Real.log ((2 * (k : ℝ)) / (μ_min * (1 - R₀))) < ε ^ 2) :
    R₀ ≤ μ.real (⋂ i : Fin k, metricThickening (E i) ε) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1R₀ : 0 < 1 - R₀ := sub_pos.mpr hR₀
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  let R_i : ℝ := ((k : ℝ) - 1 + R₀) / (k : ℝ)
  have h1Ri : 1 - R_i = (1 - R₀) / (k : ℝ) := by
    dsimp only [R_i]
    field_simp [hk_pos.ne']
    ring
  have hRi_lt1 : R_i < 1 := by
    have : 0 < 1 - R_i := by rw [h1Ri]; positivity
    linarith
  have h1Ri_le : 1 - R_i ≤ Real.sqrt 2 := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : (1 - R₀) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      linarith
    linarith
  have heach : ∀ i : Fin k, R_i ≤ μ.real (metricThickening (E i) ε) := by
    intro i
    have hμEi_pos : 0 < μ.real (E i) := lt_of_lt_of_le hμ_min_pos (hμ_min i)
    have hμEi_le : μ.real (E i) ≤ Real.sqrt 2 := by
      have hle1 : μ.real (E i) ≤ 1 := by
        unfold Measure.real
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
          (by rw [ENNReal.ofReal_one]; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      linarith
    have hquad_i :
        (2 / ((1 / 4 : ℝ) * d)) *
          Real.log ((Real.sqrt 2) ^ 2 / (μ.real (E i) * (1 - R_i))) < ε ^ 2 := by
      have harg_le :
          (Real.sqrt 2) ^ 2 / (μ.real (E i) * (1 - R_i)) ≤
            (2 * (k : ℝ)) / (μ_min * (1 - R₀)) := by
        rw [Real.sq_sqrt (by norm_num), h1Ri]
        have hrew : 2 / (μ.real (E i) * ((1 - R₀) / (k : ℝ))) =
            (2 * (k : ℝ)) / (μ.real (E i) * (1 - R₀)) := by
          field_simp [hk_pos.ne', hμEi_pos.ne', h1R₀.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hμ_min_pos h1R₀)
          (mul_le_mul_of_nonneg_right (hμ_min i) h1R₀.le)
      have hlog_le :
          Real.log ((Real.sqrt 2) ^ 2 / (μ.real (E i) * (1 - R_i))) ≤
            Real.log ((2 * (k : ℝ)) / (μ_min * (1 - R₀))) := by
        apply Real.log_le_log
        · rw [Real.sq_sqrt (by norm_num), h1Ri]; positivity
        · exact harg_le
      have hcoef : (2 / ((1 / 4 : ℝ) * d)) = 8 / d := by field_simp [hd.ne']; ring
      rw [hcoef]
      calc
        (8 / d) * Real.log ((Real.sqrt 2) ^ 2 / (μ.real (E i) * (1 - R_i)))
          ≤ (8 / d) * Real.log ((2 * (k : ℝ)) / (μ_min * (1 - R₀))) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ < ε ^ 2 := hbound
    exact lemmaA2_repaired_quadratic μ hd (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
      hLevy (E i) (hEm i) (hThickMeas i) hε hμEi_pos hμEi_le hRi_lt1 h1Ri_le hquad_i
  have hbonf := eqS8_bonferroni_universal_risk μ
    (fun i => metricThickening (E i) ε) (fun i => hThickMeas i ε hε)
  have hsum_ge : (k : ℝ) * R_i ≤ ∑ i : Fin k, μ.real (metricThickening (E i) ε) := by
    calc
      (k : ℝ) * R_i = ∑ _i : Fin k, R_i := by simp
      _ ≤ ∑ i : Fin k, μ.real (metricThickening (E i) ε) :=
          Finset.sum_le_sum fun i _ => heach i
  have hkRi : (k : ℝ) * R_i - ((k : ℝ) - 1) = R₀ := by
    dsimp only [R_i]
    field_simp [hk_pos.ne']
    ring
  linarith

/-- **Theorem 2, Part 1 (Eq. S10, unitary perturbation invariance, PDF p. 10)**:
Applying a measure-preserving unitary transformation `Û` leaves the misclassification
probability invariant: `μ(Û⁻¹(E)) = μ(E)`. -/
theorem theorem2_unitary_invariance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : X → X) (hU : MeasurePreserving U μ μ)
    (E : Set X) (hEm : MeasurableSet E) :
    μ.real (U ⁻¹' E) = μ.real E := by
  unfold Measure.real
  rw [hU.measure_preimage hEm.nullMeasurableSet]

/-- **Theorem 2, Part 2 (Eq. 3 / Eq. S11, Hoeffding empirical risk concentration, PDF pp. 6 & 10)**:
For `n ≥ 1` independent `{0, 1}`-valued misclassification indicators `X_1, …, X_n` with
common mean `p = μ(E)`, the empirical error rate `R_E = (1 / n) ∑_i X_i` satisfies
`P(|R_E - p| ≥ √(ln(2 / δ) / (2 n))) ≤ δ` for every `0 < δ ≤ 1`. -/
theorem theorem2_hoeffding_empirical_risk {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Ω → ℝ) (hIndep : iIndepFun X μ)
    (hMeas : ∀ i, AEMeasurable (X i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = p)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    μ.real {ω | Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ))) ≤
      |(∑ i : Fin n, X i ω) / (n : ℝ) - p|} ≤ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith))
  let t : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = Real.log (2 / δ) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (div_nonneg hlog_nonneg (by positivity))
  let Y : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ x, X i x ∂μ
  let Z : Fin n → Ω → ℝ := fun i ω => -(Y i ω)
  have hYIndep : iIndepFun Y μ :=
    hIndep.comp (fun i x => x - ∫ ω, X i ω ∂μ) (fun _ => by fun_prop)
  have hZIndep : iIndepFun Z μ :=
    hYIndep.comp (fun _ x => -x) (fun _ => by fun_prop)
  have hY (i : Fin n) : HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) μ := by
    have hParam : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs]
    rw [← hParam]
    exact hasSubgaussianMGF_of_mem_Icc (hMeas i) (h01 i)
  have hZ (i : Fin n) : HasSubgaussianMGF (Z i) (1 / 4 : ℝ≥0) μ := (hY i).neg
  have htn : 0 ≤ t * (n : ℝ) := mul_nonneg ht_nonneg hn_pos.le
  have tail (A : Fin n → Ω → ℝ) (hi : iIndepFun A μ)
      (hA : ∀ i, HasSubgaussianMGF (A i) (1 / 4 : ℝ≥0) μ) :
      μ.real {ω | t * (n : ℝ) ≤ ∑ i : Fin n, A i ω} ≤
        Real.exp (-2 * (n : ℝ) * t ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
      (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hA i) htn
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hn_pos.ne']
    ring
  let y := {ω | t * (n : ℝ) ≤ ∑ i : Fin n, Y i ω}
  let z := {ω | t * (n : ℝ) ≤ ∑ i : Fin n, Z i ω}
  have hexp_eq : 2 * Real.exp (-2 * (n : ℝ) * t ^ 2) = δ := by
    have hexp_arg : -2 * (n : ℝ) * t ^ 2 = -Real.log (2 / δ) := by
      rw [ht_sq]
      field_simp [hn_pos.ne']
    rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ_pos)]
    field_simp [hδ_pos.ne']
  calc
    μ.real {ω | t ≤ |(∑ i : Fin n, X i ω) / (n : ℝ) - p|}
      ≤ μ.real (y ∪ z) := by
        apply measureReal_mono _ (measure_ne_top μ _)
        intro ω hω
        have hp_eq : p = (∑ i : Fin n, ∫ x, X i x ∂μ) / (n : ℝ) := by
          simp_rw [hmean]
          simp [hn_pos.ne']
        change t ≤ |(∑ i : Fin n, X i ω) / (n : ℝ) - p| at hω
        rw [hp_eq, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos,
          le_div_iff₀ hn_pos, le_abs] at hω
        rcases hω with h | h
        · exact Or.inl h
        · right
          change t * (n : ℝ) ≤ ∑ i : Fin n, -(Y i ω)
          rwa [Finset.sum_neg_distrib]
    _ ≤ μ.real y + μ.real z := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) + Real.exp (-2 * (n : ℝ) * t ^ 2) :=
        add_le_add (tail Y hYIndep hY) (tail Z hZIndep hZ)
    _ = 2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := (two_mul _).symm
    _ = δ := hexp_eq

/-- **Theorem 2, Part 3 (Eq. 4 & Eqs. S13–S16, Quantum No-Free-Lunch lower bound, PDF pp. 6 & 10)**:
Given the trace-distance upper bound Eq. (S15) `R_t ≤ μ_E + ((d₀ - 1) / d₀) (1 - μ_E)`
and Lemma B1 (Eq. S13) `R_t ≥ 1 - (N² + d + 1) / (d (d + 1))`, the expected
misclassification risk satisfies `μ_E ≥ 1 - (d₀ / (d (d + 1))) (N² + d + 1)`. -/
theorem theorem2_qnfl_risk_lower_bound {d d₀ N R_t μ_E : ℝ}
    (hd : 0 < d) (hd₀ : 0 < d₀)
    (hS15 : R_t ≤ μ_E + ((d₀ - 1) / d₀) * (1 - μ_E))
    (hLemmaB1 : 1 - (N ^ 2 + d + 1) / (d * (d + 1)) ≤ R_t) :
    1 - (d₀ / (d * (d + 1))) * (N ^ 2 + d + 1) ≤ μ_E := by
  have hS15_rew : μ_E + ((d₀ - 1) / d₀) * (1 - μ_E) = (d₀ - 1 + μ_E) / d₀ := by
    field_simp [hd₀.ne']
    ring
  have hcomb : 1 - (N ^ 2 + d + 1) / (d * (d + 1)) ≤ (d₀ - 1 + μ_E) / d₀ := by
    linarith
  have hmul : d₀ * (1 - (N ^ 2 + d + 1) / (d * (d + 1))) ≤ d₀ - 1 + μ_E := by
    have := (le_div_iff₀ hd₀).mp hcomb
    linarith
  have hd_prod : d * (d + 1) ≠ 0 := (mul_pos hd (by linarith)).ne'
  have hident :
      d₀ * (1 - (N ^ 2 + d + 1) / (d * (d + 1))) - (d₀ - 1) =
        1 - (d₀ / (d * (d + 1))) * (N ^ 2 + d + 1) := by
    field_simp [hd_prod]
    ring
  linarith

end QatlibQuantumMachineLearning.Papers.UnivAdvQML21
