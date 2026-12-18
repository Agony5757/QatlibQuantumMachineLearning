module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMachineLearning.Papers.RedResQFM25.AnalyticReconstruction

set_option autoImplicit false

/-!
# Finite-Shot Reconstruction Stability, Resource Accounting, and Surrogate Spectra (`RedResQFM25`)

Formalization of Appendix A (Algorithm 1 & complexity analysis), Appendix B.2 (circuit symmetry),
and Appendix B.3 (Eqs. (B3)–(B5), Minkowski frequency spectra and convex surrogate logistic loss) of:
Jonas Jäger, Philipp Elsässer, and Elham Torabian,
*Quantum feature-map learning with reduced resource overhead*, arXiv:2510.03389v2 (2025/2026).

## Main Results
- **Finite-shot reconstruction stability (`reconstructSinusoid_perturbation_bound`)**:
  Exact uniform worst-case sensitivity factor `3` (`|f̃(α) - f(α)| ≤ 3 δ` when `z₀, z₊, z₋` have
  shot error `≤ δ`, dropping to `2 δ` when `z₀` is noiseless), proved sharp at `α = α₀ + π`.
- **Dimension-free finite-shot uniform concentration (`reconstructSinusoid_hoeffding_uniform_bound`)**:
  First-principles Hoeffding + union bound over `M_var` candidates and `E` data points/pairs showing
  that `N_shots ≥ (9 (b - a)² / (2 ε²)) log(2 E (2 M_var + 1) / δ)` guarantees `|f̃(α) - f(α)| ≤ ε`
  simultaneously for all candidates, points, and ALL `α ∈ ℝ` (hence all `d` features and all weights
  `θ ∈ [-1, 1]`), strictly independent of `d` and `T_max`.
- **Exact Algorithm 1 circuit/shot accounting (`qflair_quantum_overhead_strict_savings`,
  `qflair_overhead_ratio_tendsto_zero`)**:
  Separates fixed gates `M_fix`, variational gates `M_var`, data points `N` (or `N(N-1)/2` pairs),
  and shots `N_shots`; proves strict savings whenever `2 < d · T_max` and vanishing overhead ratio
  as `d → ∞`.
- **Confirmed Erratum `e001` (`erratum_appA_classical_complexity_depends_on_M`)**:
  Refutes Appendix A (p. 15)'s claim that Algorithm 1 decouples into quantum `O(M)` and classical
  `O(d T_max)`: because the classical `(k, θ)` search runs inside the `for m = 1..M` gate loop over
  all `N` samples, exact classical cost is `(M_w T_max + M_wd d T_max) N`, which cannot be bounded
  by any constant multiple of `d T_max` as `M_wd` grows.
- **Minkowski frequency spectrum & convex surrogate logistic loss (App. B.3 Eqs. (B3)–(B5))**:
  Proves symmetry, `|Ω| = 2 |Ω_+| + 1`, `|Ω| ≤ 3^L`, exact exponential cardinality `|Ω| = 3^L` for
  ternary-independent (incommensurate) weights vs. linear collapse `|Ω| = 2 L + 1` for unweighted
  unit encodings, and global convexity of the Eq. (B5) logistic surrogate objective.
-/

namespace QatlibQuantumMachineLearning.Papers.RedResQFM25

open MeasureTheory ProbabilityTheory Filter

public section

/-! ## Section 1: Finite-Shot Reconstruction Stability & Dimension-Free Hoeffding Bound -/

/-- **Finite-Shot Reconstruction Stability (Exact Sharp Constants `3` and `2`)**:
1. For any center `α₀`, target angle `α`, and estimates `(z̃₀, z̃₊, z̃₋)` within `δ ≥ 0` of
   `(z₀, z₊, z₋)`, the reconstructed curve satisfies `|f̃(α) - f(α)| ≤ 3 δ`.
2. If `z₀` is exact (`z̃₀ = z₀`, e.g., at initialization `U = I`), the bound sharpens to `2 δ`.
3. Both constants `3` and `2` are exact and attained at `α = α₀ + π` (for every `α₀` and `δ ≥ 0`). -/
theorem reconstructSinusoid_perturbation_bound :
    (∀ (α0 α z0 zp zm z0' zp' zm' δ : ℝ), 0 ≤ δ →
      |z0' - z0| ≤ δ → |zp' - zp| ≤ δ → |zm' - zm| ≤ δ →
      |reconstructSinusoid α0 z0' zp' zm' α - reconstructSinusoid α0 z0 zp zm α| ≤ 3 * δ) ∧
    (∀ (α0 α z0 zp zm zp' zm' δ : ℝ), 0 ≤ δ →
      |zp' - zp| ≤ δ → |zm' - zm| ≤ δ →
      |reconstructSinusoid α0 z0 zp' zm' α - reconstructSinusoid α0 z0 zp zm α| ≤ 2 * δ) ∧
    (∀ (α0 z0 zp zm δ : ℝ), 0 ≤ δ →
      |reconstructSinusoid α0 (z0 - δ) (zp + δ) (zm + δ) (α0 + Real.pi) -
        reconstructSinusoid α0 z0 zp zm (α0 + Real.pi)| = 3 * δ ∧
      |reconstructSinusoid α0 z0 (zp + δ) (zm + δ) (α0 + Real.pi) -
        reconstructSinusoid α0 z0 zp zm (α0 + Real.pi)| = 2 * δ) := by
  have hdiff_lin : ∀ (α0 α z0 zp zm z0' zp' zm' : ℝ),
      reconstructSinusoid α0 z0' zp' zm' α - reconstructSinusoid α0 z0 zp zm α =
        (z0' - z0) * Real.cos (α - α0) +
        (zp' - zp) * ((1 - Real.cos (α - α0) + Real.sin (α - α0)) / 2) +
        (zm' - zm) * ((1 - Real.cos (α - α0) - Real.sin (α - α0)) / 2) := by
    intro α0 α z0 zp zm z0' zp' zm'
    rw [reconstructSinusoid_eq_linear, reconstructSinusoid_eq_linear]
    ring
  have hcoeff_sum : ∀ θ : ℝ,
      |(1 - Real.cos θ + Real.sin θ) / 2| + |(1 - Real.cos θ - Real.sin θ) / 2| ≤ 2 := by
    intro θ
    have hc : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hs : -1 ≤ Real.sin θ ∧ Real.sin θ ≤ 1 := ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
    have h1 : 0 ≤ 1 - Real.cos θ := by linarith
    have hab : ∀ a b : ℝ, |a + b| + |a - b| = 2 * max |a| |b| := by
      intro a b
      rcases le_total (a + b) 0 with h1 | h1 <;> rcases le_total (a - b) 0 with h2 | h2 <;>
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp only [abs_of_nonneg, abs_of_nonpos, h1, h2, ha, hb, max_def] <;>
        split_ifs <;> linarith
    have hrewrite :
        |(1 - Real.cos θ + Real.sin θ) / 2| + |(1 - Real.cos θ - Real.sin θ) / 2| =
        (|(1 - Real.cos θ) + Real.sin θ| + |(1 - Real.cos θ) - Real.sin θ|) / 2 := by
      rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num, add_div]
    rw [hrewrite, hab (1 - Real.cos θ) (Real.sin θ)]
    have hmax : max |1 - Real.cos θ| |Real.sin θ| ≤ 2 := by
      apply max_le
      · rw [abs_of_nonneg h1]; linarith
      · rw [abs_le]; constructor <;> linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro α0 α z0 zp zm z0' zp' zm' δ hδ h0 hp hm
    rw [hdiff_lin]
    set θ := α - α0
    calc
      |(z0' - z0) * Real.cos θ +
          (zp' - zp) * ((1 - Real.cos θ + Real.sin θ) / 2) +
          (zm' - zm) * ((1 - Real.cos θ - Real.sin θ) / 2)|
          ≤ |(z0' - z0) * Real.cos θ| +
            |(zp' - zp) * ((1 - Real.cos θ + Real.sin θ) / 2)| +
            |(zm' - zm) * ((1 - Real.cos θ - Real.sin θ) / 2)| := by
              have h1 := abs_add_le ((z0' - z0) * Real.cos θ +
                (zp' - zp) * ((1 - Real.cos θ + Real.sin θ) / 2))
                ((zm' - zm) * ((1 - Real.cos θ - Real.sin θ) / 2))
              have h2 := abs_add_le ((z0' - z0) * Real.cos θ)
                ((zp' - zp) * ((1 - Real.cos θ + Real.sin θ) / 2))
              linarith
      _ = |z0' - z0| * |Real.cos θ| +
          |zp' - zp| * |(1 - Real.cos θ + Real.sin θ) / 2| +
          |zm' - zm| * |(1 - Real.cos θ - Real.sin θ) / 2| := by
            rw [abs_mul, abs_mul, abs_mul]
      _ ≤ δ * 1 + δ * |(1 - Real.cos θ + Real.sin θ) / 2| +
          δ * |(1 - Real.cos θ - Real.sin θ) / 2| := by
            have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
            have t1 : |z0' - z0| * |Real.cos θ| ≤ δ * 1 :=
              mul_le_mul h0 hcos (abs_nonneg _) hδ
            have t2 : |zp' - zp| * |(1 - Real.cos θ + Real.sin θ) / 2| ≤
                δ * |(1 - Real.cos θ + Real.sin θ) / 2| :=
              mul_le_mul_of_nonneg_right hp (abs_nonneg _)
            have t3 : |zm' - zm| * |(1 - Real.cos θ - Real.sin θ) / 2| ≤
                δ * |(1 - Real.cos θ - Real.sin θ) / 2| :=
              mul_le_mul_of_nonneg_right hm (abs_nonneg _)
            linarith
      _ = δ * (1 + (|(1 - Real.cos θ + Real.sin θ) / 2| +
          |(1 - Real.cos θ - Real.sin θ) / 2|)) := by ring
      _ ≤ δ * (1 + 2) := by
            have hc := hcoeff_sum θ
            nlinarith
      _ = 3 * δ := by ring
  · intro α0 α z0 zp zm zp' zm' δ hδ hp hm
    rw [hdiff_lin]
    set θ := α - α0
    simp only [sub_self, zero_mul, zero_add]
    calc
      |(zp' - zp) * ((1 - Real.cos θ + Real.sin θ) / 2) +
          (zm' - zm) * ((1 - Real.cos θ - Real.sin θ) / 2)|
          ≤ |(zp' - zp) * ((1 - Real.cos θ + Real.sin θ) / 2)| +
            |(zm' - zm) * ((1 - Real.cos θ - Real.sin θ) / 2)| := abs_add_le _ _
      _ = |zp' - zp| * |(1 - Real.cos θ + Real.sin θ) / 2| +
          |zm' - zm| * |(1 - Real.cos θ - Real.sin θ) / 2| := by rw [abs_mul, abs_mul]
      _ ≤ δ * |(1 - Real.cos θ + Real.sin θ) / 2| +
          δ * |(1 - Real.cos θ - Real.sin θ) / 2| := by
            have t2 : |zp' - zp| * |(1 - Real.cos θ + Real.sin θ) / 2| ≤
                δ * |(1 - Real.cos θ + Real.sin θ) / 2| :=
              mul_le_mul_of_nonneg_right hp (abs_nonneg _)
            have t3 : |zm' - zm| * |(1 - Real.cos θ - Real.sin θ) / 2| ≤
                δ * |(1 - Real.cos θ - Real.sin θ) / 2| :=
              mul_le_mul_of_nonneg_right hm (abs_nonneg _)
            linarith
      _ = δ * (|(1 - Real.cos θ + Real.sin θ) / 2| +
          |(1 - Real.cos θ - Real.sin θ) / 2|) := by ring
      _ ≤ δ * 2 := mul_le_mul_of_nonneg_left (hcoeff_sum θ) hδ
      _ = 2 * δ := by ring
  · intro α0 z0 zp zm δ hδ
    constructor
    · rw [hdiff_lin]
      have hsub : α0 + Real.pi - α0 = Real.pi := by ring
      rw [hsub, Real.cos_pi, Real.sin_pi]
      have h3 : (z0 - δ - z0) * -1 + (zp + δ - zp) * ((1 - -1 + 0) / 2) +
          (zm + δ - zm) * ((1 - -1 - 0) / 2) = 3 * δ := by ring
      rw [h3, abs_of_nonneg (by linarith)]
    · rw [hdiff_lin]
      have hsub : α0 + Real.pi - α0 = Real.pi := by ring
      rw [hsub, Real.cos_pi, Real.sin_pi]
      have h2 : (z0 - z0) * -1 + (zp + δ - zp) * ((1 - -1 + 0) / 2) +
          (zm + δ - zm) * ((1 - -1 - 0) / 2) = 2 * δ := by ring
      rw [h2, abs_of_nonneg (by linarith)]

private theorem hoeffding_two_sided_avg_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {a b : ℝ} (hab : a < b)
    (X : Fin m → Ω → ℝ) (hindep : iIndepFun X μ)
    (hmeas : ∀ k : Fin m, AEMeasurable (X k) μ)
    (hmem : ∀ k : Fin m, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc a b)
    (mean : ℝ) (hmean : ∀ k : Fin m, ∫ ω, X k ω ∂μ = mean) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, X k ω) - mean|} ≤
      2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let c : NNReal := ⟨((b - a) / 2) ^ 2, sq_nonneg _⟩
  let Y : Fin m → Ω → ℝ := fun k ω => X k ω - mean
  have hY_meas : ∀ k, AEMeasurable (Y k) μ := fun k => (hmeas k).sub_const mean
  have hY_indep : iIndepFun Y μ := hindep.comp (fun _ x => x - mean) (fun _ => measurable_sub_const mean)
  have hY_subg : ∀ k, HasSubgaussianMGF (Y k) c μ := by
    intro k
    have hmean_mem : mean ∈ Set.Icc a b := by
      rw [← hmean k]
      have hlo : ∫ _ : Ω, a ∂μ ≤ ∫ ω, X k ω ∂μ := by
        refine integral_mono_ae (integrable_const a)
          (Integrable.of_mem_Icc a b (hmeas k) (hmem k)) ?_
        filter_upwards [hmem k] with ω hω using hω.1
      have hhi : ∫ ω, X k ω ∂μ ≤ ∫ _ : Ω, b ∂μ := by
        refine integral_mono_ae (Integrable.of_mem_Icc a b (hmeas k) (hmem k))
          (integrable_const b) ?_
        filter_upwards [hmem k] with ω hω using hω.2
      simp only [integral_const, probReal_univ, one_smul] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hY_Icc : ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (a - mean) (b - mean) := by
      filter_upwards [hmem k] with ω hω
      exact ⟨sub_le_sub_right hω.1 mean, sub_le_sub_right hω.2 mean⟩
    have hY_int : ∫ ω, Y k ω ∂μ = 0 := by
      rw [integral_sub (Integrable.of_mem_Icc a b (hmeas k) (hmem k)) (integrable_const mean),
        hmean k, integral_const, probReal_univ, one_smul, sub_self]
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas k) hY_Icc hY_int
    have hc_eq : ((‖b - mean - (a - mean)‖₊ / 2) ^ 2 : NNReal) = c := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, c,
        Real.norm_eq_abs]
      rw [show b - mean - (a - mean) = b - a by ring, abs_of_pos (sub_pos.mpr hab)]
      rfl
    rwa [hc_eq] at hsub
  have hsum_subg : HasSubgaussianMGF (fun ω => ∑ k : Fin m, Y k ω) (∑ _k : Fin m, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep (fun k _ => hY_subg k)
  have hneg_subg : HasSubgaussianMGF (fun ω => -(∑ k : Fin m, Y k ω)) (∑ _k : Fin m, c) μ :=
    hsum_subg.neg
  have hpos_m : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsum_c : ((∑ _k : Fin m, c : NNReal) : ℝ) = (m : ℝ) * ((b - a) ^ 2 / 4) := by
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (m : ℝ) * ((b - a) / 2) ^ 2 = (m : ℝ) * ((b - a) ^ 2 / 4)
    ring
  have hmt : 0 ≤ (m : ℝ) * t := mul_nonneg hpos_m.le ht
  have hup := hsum_subg.measure_ge_le hmt
  have hdn := hneg_subg.measure_ge_le hmt
  have hexp_eq : -((m : ℝ) * t) ^ 2 / (2 * ↑(∑ _k : Fin m, c)) =
      -2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    rw [hsum_c]
    field_simp [hpos_m.ne', hba_pos.ne']
    ring
  rw [hexp_eq] at hup hdn
  have hsub_set : {ω | t ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, X k ω) - mean|} ⊆
      {ω | (m : ℝ) * t ≤ ∑ k : Fin m, Y k ω} ∪ {ω | (m : ℝ) * t ≤ -(∑ k : Fin m, Y k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hrewrite : (1 / (m : ℝ)) * (∑ k : Fin m, X k ω) - mean =
        (∑ k : Fin m, Y k ω) / (m : ℝ) := by
      have hYsum : ∑ k : Fin m, Y k ω = (∑ k : Fin m, X k ω) - (m : ℝ) * mean := by
        simp [Y, Finset.sum_sub_distrib]
      rw [hYsum]
      field_simp [hpos_m.ne']
    rw [hrewrite, abs_div, abs_of_pos hpos_m, le_div_iff₀ hpos_m] at hω
    rcases le_or_gt 0 (∑ k : Fin m, Y k ω) with h | h
    · left; rwa [abs_of_nonneg h, mul_comm] at hω
    · right; rwa [abs_of_neg h, mul_comm] at hω
  calc
    μ.real {ω | t ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, X k ω) - mean|}
        ≤ μ.real ({ω | (m : ℝ) * t ≤ ∑ k : Fin m, Y k ω} ∪
            {ω | (m : ℝ) * t ≤ -(∑ k : Fin m, Y k ω)}) :=
          measureReal_mono hsub_set
    _ ≤ μ.real {ω | (m : ℝ) * t ≤ ∑ k : Fin m, Y k ω} +
        μ.real {ω | (m : ℝ) * t ≤ -(∑ k : Fin m, Y k ω)} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) +
        Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := add_le_add hup hdn
    _ = 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by ring

/-- **Dimension-Free Finite-Shot Uniform Reconstruction Bound (App. A.1 + Finite-Shot Analysis)**:
Suppose `E` data points (QNN: `E = N`) or pairs (QSVM: `E = N(N-1)/2`) and `M_var` variational gate
candidates are each evaluated with `N_shots ≥ 1` independent shots bounded in `[a, b]` (`a < b`)
at the shared zero-angle circuit (`E` circuits) and the two shifted angles `±π/2` (`2 M_var E`
circuits), giving a total of `E (2 M_var + 1)` circuit evaluations.
Then the probability that ANY candidate `m`, ANY point `e`, and ANY continuous angle `α ∈ ℝ`
(hence simultaneously ALL `d` data features and ALL weights `θ ∈ [-1, 1]`) has reconstruction error
`|f̃_{m,e}(α) - f_{m,e}(α)| ≥ ε` is at most
`2 E (2 M_var + 1) exp(-2 N_shots ε² / (9 (b - a)²))`,
and is `≤ δ` whenever `N_shots ≥ (9 (b - a)² / (2 ε²)) log(2 E (2 M_var + 1) / δ)` — completely
independent of the feature dimension `d` and classical optimization budget `T_max`. -/
theorem reconstructSinusoid_hoeffding_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M_var E N_shots : ℕ} (hN : 0 < N_shots) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (z0 : Fin E → ℝ) (zp zm : Fin M_var → Fin E → ℝ)
    (X0 : Fin E → Fin N_shots → Ω → ℝ)
    (Xp Xm : Fin M_var → Fin E → Fin N_shots → Ω → ℝ)
    (hX0_ind : ∀ e, iIndepFun (X0 e) μ)
    (hXp_ind : ∀ m e, iIndepFun (Xp m e) μ)
    (hXm_ind : ∀ m e, iIndepFun (Xm m e) μ)
    (hX0_meas : ∀ e k, AEMeasurable (X0 e k) μ)
    (hXp_meas : ∀ m e k, AEMeasurable (Xp m e k) μ)
    (hXm_meas : ∀ m e k, AEMeasurable (Xm m e k) μ)
    (hX0_mem : ∀ e k, ∀ᵐ ω ∂μ, X0 e k ω ∈ Set.Icc a b)
    (hXp_mem : ∀ m e k, ∀ᵐ ω ∂μ, Xp m e k ω ∈ Set.Icc a b)
    (hXm_mem : ∀ m e k, ∀ᵐ ω ∂μ, Xm m e k ω ∈ Set.Icc a b)
    (hX0_mean : ∀ e k, ∫ ω, X0 e k ω ∂μ = z0 e)
    (hXp_mean : ∀ m e k, ∫ ω, Xp m e k ω ∂μ = zp m e)
    (hXm_mean : ∀ m e k, ∫ ω, Xm m e k ω ∂μ = zm m e) :
    let Z0hat : Fin E → Ω → ℝ := fun e ω => (1 / (N_shots : ℝ)) * ∑ k : Fin N_shots, X0 e k ω
    let Zphat : Fin M_var → Fin E → Ω → ℝ := fun m e ω =>
      (1 / (N_shots : ℝ)) * ∑ k : Fin N_shots, Xp m e k ω
    let Zmhat : Fin M_var → Fin E → Ω → ℝ := fun m e ω =>
      (1 / (N_shots : ℝ)) * ∑ k : Fin N_shots, Xm m e k ω
    μ.real {ω | ∃ (m : Fin M_var) (e : Fin E) (α : ℝ),
        ε < |reconstructSinusoid 0 (Z0hat e ω) (Zphat m e ω) (Zmhat m e ω) α -
             reconstructSinusoid 0 (z0 e) (zp m e) (zm m e) α|} ≤
      2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) *
        Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) ∧
    (∀ {δ : ℝ}, 0 < δ → 1 ≤ E →
      (9 * (b - a) ^ 2 / (2 * ε ^ 2)) *
        Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ) ≤ (N_shots : ℝ) →
      2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) *
        Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) ≤ δ) := by
  intro Z0hat Zphat Zmhat
  have ht_nn : 0 ≤ ε / 3 := by linarith
  have hE0 : ∀ e : Fin E,
      μ.real {ω | ε / 3 ≤ |Z0hat e ω - z0 e|} ≤
        2 * Real.exp (-2 * (N_shots : ℝ) * (ε / 3) ^ 2 / (b - a) ^ 2) :=
    fun e => hoeffding_two_sided_avg_Icc hN hab (X0 e) (hX0_ind e) (hX0_meas e) (hX0_mem e)
      (z0 e) (hX0_mean e) ht_nn
  have hEp : ∀ m : Fin M_var, ∀ e : Fin E,
      μ.real {ω | ε / 3 ≤ |Zphat m e ω - zp m e|} ≤
        2 * Real.exp (-2 * (N_shots : ℝ) * (ε / 3) ^ 2 / (b - a) ^ 2) :=
    fun m e => hoeffding_two_sided_avg_Icc hN hab (Xp m e) (hXp_ind m e) (hXp_meas m e)
      (hXp_mem m e) (zp m e) (hXp_mean m e) ht_nn
  have hEm : ∀ m : Fin M_var, ∀ e : Fin E,
      μ.real {ω | ε / 3 ≤ |Zmhat m e ω - zm m e|} ≤
        2 * Real.exp (-2 * (N_shots : ℝ) * (ε / 3) ^ 2 / (b - a) ^ 2) :=
    fun m e => hoeffding_two_sided_avg_Icc hN hab (Xm m e) (hXm_ind m e) (hXm_meas m e)
      (hXm_mem m e) (zm m e) (hXm_mean m e) ht_nn
  have hexp_simp : -2 * (N_shots : ℝ) * (ε / 3) ^ 2 / (b - a) ^ 2 =
      -2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2) := by
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba_ne]
    ring
  let B0 : Set Ω := ⋃ e : Fin E, {ω | ε / 3 ≤ |Z0hat e ω - z0 e|}
  let Bp : Set Ω := ⋃ m : Fin M_var, ⋃ e : Fin E, {ω | ε / 3 ≤ |Zphat m e ω - zp m e|}
  let Bm : Set Ω := ⋃ m : Fin M_var, ⋃ e : Fin E, {ω | ε / 3 ≤ |Zmhat m e ω - zm m e|}
  have hsub : {ω | ∃ (m : Fin M_var) (e : Fin E) (α : ℝ),
        ε < |reconstructSinusoid 0 (Z0hat e ω) (Zphat m e ω) (Zmhat m e ω) α -
             reconstructSinusoid 0 (z0 e) (zp m e) (zm m e) α|} ⊆ B0 ∪ (Bp ∪ Bm) := by
    intro ω ⟨m, e, α, hgt⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, B0, Bp, Bm, not_or, not_exists,
      not_le] at hnot
    have h0 : |Z0hat e ω - z0 e| ≤ ε / 3 := (hnot.1 e).le
    have hp : |Zphat m e ω - zp m e| ≤ ε / 3 := (hnot.2.1 m e).le
    have hm : |Zmhat m e ω - zm m e| ≤ ε / 3 := (hnot.2.2 m e).le
    have hbd := reconstructSinusoid_perturbation_bound.1 0 α (z0 e) (zp m e) (zm m e)
      (Z0hat e ω) (Zphat m e ω) (Zmhat m e ω) (ε / 3) ht_nn h0 hp hm
    linarith
  have hB0 : μ.real B0 ≤ (E : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) := by
    calc
      μ.real B0 ≤ ∑ e : Fin E, μ.real {ω | ε / 3 ≤ |Z0hat e ω - z0 e|} := by
        simpa [B0] using measureReal_biUnion_finset_le (μ := μ) Finset.univ
          (fun e : Fin E => {ω | ε / 3 ≤ |Z0hat e ω - z0 e|})
      _ ≤ ∑ _e : Fin E, 2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) :=
        Finset.sum_le_sum fun e _ => by rw [← hexp_simp]; exact hE0 e
      _ = (E : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) := by simp
  have hBp : μ.real Bp ≤
      ((M_var * E : ℕ) : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) := by
    calc
      μ.real Bp ≤ ∑ m : Fin M_var, μ.real (⋃ e : Fin E, {ω | ε / 3 ≤ |Zphat m e ω - zp m e|}) := by
        simpa [Bp] using measureReal_biUnion_finset_le (μ := μ) Finset.univ
          (fun m : Fin M_var => ⋃ e : Fin E, {ω | ε / 3 ≤ |Zphat m e ω - zp m e|})
      _ ≤ ∑ m : Fin M_var, ∑ e : Fin E, μ.real {ω | ε / 3 ≤ |Zphat m e ω - zp m e|} :=
        Finset.sum_le_sum fun m _ => by
          simpa using measureReal_biUnion_finset_le (μ := μ) Finset.univ
            (fun e : Fin E => {ω | ε / 3 ≤ |Zphat m e ω - zp m e|})
      _ ≤ ∑ _m : Fin M_var, ∑ _e : Fin E,
          2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun e _ => by
          rw [← hexp_simp]; exact hEp m e
      _ = ((M_var * E : ℕ) : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) := by
        simp [Nat.cast_mul, mul_assoc]
  have hBm : μ.real Bm ≤
      ((M_var * E : ℕ) : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) := by
    calc
      μ.real Bm ≤ ∑ m : Fin M_var, μ.real (⋃ e : Fin E, {ω | ε / 3 ≤ |Zmhat m e ω - zm m e|}) := by
        simpa [Bm] using measureReal_biUnion_finset_le (μ := μ) Finset.univ
          (fun m : Fin M_var => ⋃ e : Fin E, {ω | ε / 3 ≤ |Zmhat m e ω - zm m e|})
      _ ≤ ∑ m : Fin M_var, ∑ e : Fin E, μ.real {ω | ε / 3 ≤ |Zmhat m e ω - zm m e|} :=
        Finset.sum_le_sum fun m _ => by
          simpa using measureReal_biUnion_finset_le (μ := μ) Finset.univ
            (fun e : Fin E => {ω | ε / 3 ≤ |Zmhat m e ω - zm m e|})
      _ ≤ ∑ _m : Fin M_var, ∑ _e : Fin E,
          2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun e _ => by
          rw [← hexp_simp]; exact hEm m e
      _ = ((M_var * E : ℕ) : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) := by
        simp [Nat.cast_mul, mul_assoc]
  refine ⟨?_, ?_⟩
  · calc
      μ.real {ω | ∃ (m : Fin M_var) (e : Fin E) (α : ℝ),
          ε < |reconstructSinusoid 0 (Z0hat e ω) (Zphat m e ω) (Zmhat m e ω) α -
               reconstructSinusoid 0 (z0 e) (zp m e) (zm m e) α|}
          ≤ μ.real (B0 ∪ (Bp ∪ Bm)) := measureReal_mono hsub
      _ ≤ μ.real B0 + μ.real (Bp ∪ Bm) := measureReal_union_le _ _
      _ ≤ μ.real B0 + (μ.real Bp + μ.real Bm) := by linarith [measureReal_union_le (μ := μ) Bp Bm]
      _ ≤ (E : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) +
          (((M_var * E : ℕ) : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))) +
           ((M_var * E : ℕ) : ℝ) * (2 * Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)))) := by
            linarith
      _ = 2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) *
          Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) := by
            push_cast; ring
  · intro δ hδ hE hshot
    have hE_pos : (0 : ℝ) < ((E * (2 * M_var + 1) : ℕ) : ℝ) := by
      have : 0 < E * (2 * M_var + 1) := Nat.mul_pos hE (by omega)
      exact_mod_cast this
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hden_pos : 0 < 9 * (b - a) ^ 2 := by positivity
    have hnum_pos : 0 < 2 * ε ^ 2 := by positivity
    have hlog_le : Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ) ≤
        2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2) := by
      have h1 : Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ) ≤
          (N_shots : ℝ) / (9 * (b - a) ^ 2 / (2 * ε ^ 2)) := by
        rw [le_div_iff₀ (div_pos hden_pos hnum_pos), mul_comm]
        exact hshot
      calc
        Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ)
            ≤ (N_shots : ℝ) / (9 * (b - a) ^ 2 / (2 * ε ^ 2)) := h1
        _ = 2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2) := by
            field_simp [hden_pos.ne', hnum_pos.ne']
    have hexp_le : Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) ≤
        δ / (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ)) := by
      have hneg : -2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2) ≤
          -Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ) := by
        have hrew : -2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2) =
            -(2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2)) := by ring
        rw [hrew]; linarith
      calc
        Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))
            ≤ Real.exp (-Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ)) :=
              Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ)))⁻¹ :=
              Real.exp_neg _
        _ = (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) / δ)⁻¹ := by
              rw [Real.exp_log (div_pos (by positivity) hδ)]
        _ = δ / (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ)) := by rw [inv_div]
    calc
      2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) *
          Real.exp (-2 * (N_shots : ℝ) * ε ^ 2 / (9 * (b - a) ^ 2))
          ≤ 2 * ((E * (2 * M_var + 1) : ℕ) : ℝ) *
            (δ / (2 * ((E * (2 * M_var + 1) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ := by field_simp [hE_pos.ne']

/-! ## Section 2: Exact Algorithm 1 Quantum & Classical Accounting and Confirmed Erratum `e001` -/

/-- Exact Q-FLAIR quantum circuit evaluations per iteration for QNN with `M_fix` fixed gates,
`M_var` variational gates (2 shifted circuits each after `z₀` reuse), and `N` training samples
(Appendix A, Algorithm 1). -/
def qflairQnnCircuits (M_fix M_var N : ℕ) : ℕ :=
  (M_fix + 2 * M_var) * N

/-- Exact Q-FLAIR quantum circuit evaluations per iteration for QSVM exploiting Gram symmetry
`κ(x_i, x_j) = κ(x_j, x_i)` and exact unit diagonal `κ(x_i, x_i) = 1`, giving `N (N - 1) / 2`
unordered pairs (Appendix B.2, p. 16). -/
def qflairQsvmCircuits (M_fix M_var N : ℕ) : ℕ :=
  (M_fix + 2 * M_var) * (N * (N - 1) / 2)

/-- Naive iterative feature-map search quantum circuit evaluations per iteration for QNN without
analytic reconstruction: `M_fix` fixed gates, `M_w` weight-only gates (`T_max` evaluations each),
and `M_wd` weight-and-data gates (`d * T_max` evaluations each) across `N` samples. -/
def naiveQnnCircuits (M_fix M_w M_wd d T_max N : ℕ) : ℕ :=
  (M_fix + M_w * T_max + M_wd * d * T_max) * N

/-- Naive iterative feature-map search quantum circuit evaluations per iteration for QSVM across
`N (N - 1) / 2` unordered pairs. -/
def naiveQsvmCircuits (M_fix M_w M_wd d T_max N : ℕ) : ℕ :=
  (M_fix + M_w * T_max + M_wd * d * T_max) * (N * (N - 1) / 2)

/-- Total quantum measurement shots for a circuit count and per-circuit shot budget `N_shots`. -/
def totalShots (circuits N_shots : ℕ) : ℕ :=
  circuits * N_shots

/-- Exact Algorithm 1 classical model-loss evaluation count per iteration (lines 4–31 of Algorithm 1):
inside the outer `for m = 1..M` gate loop, each weight-only candidate executes `T_max` evaluations
and each weight-and-data candidate executes `d * T_max` evaluations over all `N` training samples. -/
def alg1ClassicalEvals (M_w M_wd d T_max N : ℕ) : ℕ :=
  (M_w * T_max + M_wd * d * T_max) * N

/-- **Exact Per-Iteration Quantum Resource Savings (Algorithm 1 & Appendix B.2)**:
For `M_var = M_w + M_wd` with `M_wd ≥ 1`, `2 ≤ T_max`, and `2 < d * T_max`:
1. Q-FLAIR uses strictly fewer quantum circuits and strictly fewer shots than naive search for QNN
   (when `N ≥ 1`) and QSVM (when `N ≥ 2`), with exact circuit savings
   `(M_w * (T_max - 2) + M_wd * (d * T_max - 2)) * E`.
2. `qflairQnnCircuits` and `qflairQsvmCircuits` are strictly invariant with respect to `d` and
   `T_max`. -/
theorem qflair_quantum_overhead_strict_savings
    {M_fix M_w M_wd d T_max N N_shots : ℕ}
    (hMwd : 1 ≤ M_wd) (hT : 2 ≤ T_max) (hdT : 2 < d * T_max)
    (hN : 1 ≤ N) (hshots : 1 ≤ N_shots) :
    qflairQnnCircuits M_fix (M_w + M_wd) N < naiveQnnCircuits M_fix M_w M_wd d T_max N ∧
    totalShots (qflairQnnCircuits M_fix (M_w + M_wd) N) N_shots <
      totalShots (naiveQnnCircuits M_fix M_w M_wd d T_max N) N_shots ∧
    (2 ≤ N →
      qflairQsvmCircuits M_fix (M_w + M_wd) N < naiveQsvmCircuits M_fix M_w M_wd d T_max N ∧
      totalShots (qflairQsvmCircuits M_fix (M_w + M_wd) N) N_shots <
        totalShots (naiveQsvmCircuits M_fix M_w M_wd d T_max N) N_shots) := by
  have hbase : M_fix + 2 * (M_w + M_wd) < M_fix + M_w * T_max + M_wd * d * T_max := by
    have h1 : 2 * M_w ≤ M_w * T_max := by nlinarith
    have h2 : 2 * M_wd < M_wd * (d * T_max) := by
      have := Nat.mul_lt_mul_of_pos_left hdT hMwd
      linarith
    have h3 : M_wd * (d * T_max) = M_wd * d * T_max := by ring
    omega
  have hqnn : qflairQnnCircuits M_fix (M_w + M_wd) N < naiveQnnCircuits M_fix M_w M_wd d T_max N :=
    Nat.mul_lt_mul_of_pos_right hbase hN
  refine ⟨hqnn, Nat.mul_lt_mul_of_pos_right hqnn hshots, fun hN2 => ?_⟩
  have hpairs : 0 < N * (N - 1) / 2 := by
    have hprod : 2 ≤ N * (N - 1) := by
      have : 1 ≤ N - 1 := by omega
      nlinarith
    exact Nat.div_pos hprod (by omega)
  have hqsvm : qflairQsvmCircuits M_fix (M_w + M_wd) N < naiveQsvmCircuits M_fix M_w M_wd d T_max N :=
    Nat.mul_lt_mul_of_pos_right hbase hpairs
  exact ⟨hqsvm, Nat.mul_lt_mul_of_pos_right hqsvm hshots⟩

/-- **Asymptotic Quantum Overhead Decoupling from Feature Dimension `d`**:
For fixed pool sizes (`M_wd ≥ 1`), `T_max ≥ 1`, and `N ≥ 1`, the ratio of Q-FLAIR quantum circuits
to naive search quantum circuits tends to `0` as `d → ∞`. -/
theorem qflair_overhead_ratio_tendsto_zero
    {M_fix M_w M_wd T_max N : ℕ} (hMwd : 1 ≤ M_wd) (hT : 1 ≤ T_max) (hN : 1 ≤ N) :
    Tendsto
      (fun d : ℕ =>
        (qflairQnnCircuits M_fix (M_w + M_wd) N : ℝ) /
          (naiveQnnCircuits M_fix M_w M_wd d T_max N : ℝ))
      atTop (nhds 0) := by
  let num : ℝ := (qflairQnnCircuits M_fix (M_w + M_wd) N : ℝ)
  have hslope : (0 : ℝ) < ((M_wd * T_max * N : ℕ) : ℝ) := by
    have : 0 < M_wd * T_max * N := Nat.mul_pos (Nat.mul_pos hMwd hT) hN
    exact_mod_cast this
  have hbound : ∀ d : ℕ, 1 ≤ d →
      0 ≤ (qflairQnnCircuits M_fix (M_w + M_wd) N : ℝ) /
          (naiveQnnCircuits M_fix M_w M_wd d T_max N : ℝ) ∧
      (qflairQnnCircuits M_fix (M_w + M_wd) N : ℝ) /
          (naiveQnnCircuits M_fix M_w M_wd d T_max N : ℝ) ≤
        (num / ((M_wd * T_max * N : ℕ) : ℝ)) / (d : ℝ) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hden_ge : ((M_wd * T_max * N : ℕ) : ℝ) * (d : ℝ) ≤
        (naiveQnnCircuits M_fix M_w M_wd d T_max N : ℝ) := by
      have hnat : M_wd * T_max * N * d ≤ naiveQnnCircuits M_fix M_w M_wd d T_max N := by
        unfold naiveQnnCircuits
        rw [show M_wd * T_max * N * d = (M_wd * d * T_max) * N by ring]
        exact Nat.mul_le_mul_right N (Nat.le_add_left _ _)
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (naiveQnnCircuits M_fix M_w M_wd d T_max N : ℝ) :=
      lt_of_lt_of_le (mul_pos hslope hd_pos) hden_ge
    refine ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le, ?_⟩
    rw [div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hslope hd_pos) hden_ge
  have htop : Tendsto (fun d : ℕ => (num / ((M_wd * T_max * N : ℕ) : ℝ)) / (d : ℝ))
      atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd using (hbound d hd).1
  · filter_upwards [eventually_ge_atTop 1] with d hd using (hbound d hd).2

/-- **Confirmed Erratum `e001` (Appendix A Classical Complexity Scaling `O(d T_max)` vs `Θ(M d T_max)`)**:
Appendix A (p. 15) writes that the per-iteration runtime decouples into quantum complexity `O(M)`
and classical complexity `O(d T_max)`. In Algorithm 1 (lines 4–31), however, the classical inner
search over `k ∈ {1,...,d}` and `θ` (`T_max` evaluations) executes *inside* the `for m = 1..M`
candidate gate loop over all `N` samples (`alg1ClassicalEvals = (M_w T_max + M_wd d T_max) N`).
Consequently, for every fixed `d, T_max, N ≥ 1`, NO constant `C` independent of `M_wd` bounds
`alg1ClassicalEvals 0 M_wd d T_max N ≤ C * (d * T_max)` for all `M_wd`, refuting the `O(d T_max)`
classical scaling claim when `M` varies. -/
theorem erratum_appA_classical_complexity_depends_on_M :
    (∀ M_w M_wd d T_max N : ℕ,
      alg1ClassicalEvals M_w M_wd d T_max N = (M_w * T_max + M_wd * d * T_max) * N) ∧
    (∀ (d T_max N : ℕ), 1 ≤ d → 1 ≤ T_max → 1 ≤ N →
      ∀ C : ℝ, ∃ M_wd : ℕ,
        C * ((d * T_max : ℕ) : ℝ) < (alg1ClassicalEvals 0 M_wd d T_max N : ℝ)) := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro d T_max N hd hT hN C
  obtain ⟨M_wd, hM⟩ := exists_nat_gt C
  refine ⟨M_wd, ?_⟩
  have hdT_pos : (0 : ℝ) < ((d * T_max : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hd hT
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hval : (alg1ClassicalEvals 0 M_wd d T_max N : ℝ) =
      (M_wd : ℝ) * (N : ℝ) * ((d * T_max : ℕ) : ℝ) := by
    unfold alg1ClassicalEvals
    push_cast
    ring
  rw [hval]
  have hMN : C < (M_wd : ℝ) * (N : ℝ) := by
    have hM_nn : (0 : ℝ) ≤ (M_wd : ℝ) := Nat.cast_nonneg M_wd
    nlinarith
  exact mul_lt_mul_of_pos_right hMN hdT_pos

/-! ## Section 3: Classical Surrogate Frequency Spectrum & Convex Logistic Loss (App. B.3) -/

/-- Ternary frequency-difference coefficient `{-1, 0, +1}` generated by an involutory encoding gate
`R(θ_ℓ x_k)` (Appendix B.3 Eq. (B4)). -/
def signVal : Fin 3 → ℝ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- 1D weighted Minkowski frequency spectrum `Ω = ∑_{ℓ=1}^L {-w_ℓ, 0, +w_ℓ}` induced by `L`
data-encoding gates with weights `w : Fin L → ℝ` (Appendix B.3 Eq. (B4)). -/
noncomputable def weightedSpectrum {L : ℕ} (w : Fin L → ℝ) : Finset ℝ :=
  Finset.univ.image (fun s : Fin L → Fin 3 => ∑ ℓ : Fin L, signVal (s ℓ) * w ℓ)

private def negFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

private theorem signVal_negFin3 (x : Fin 3) : signVal (negFin3 x) = -signVal x := by
  fin_cases x <;> simp [negFin3, signVal]

/-- Symmetry and zero membership of the Minkowski frequency spectrum: `0 ∈ Ω` and
`ω ∈ Ω ↔ -ω ∈ Ω` (Appendix B.3, p. 17). -/
theorem weightedSpectrum_symm_and_zero {L : ℕ} (w : Fin L → ℝ) :
    (0 : ℝ) ∈ weightedSpectrum w ∧
    ∀ ω : ℝ, ω ∈ weightedSpectrum w ↔ -ω ∈ weightedSpectrum w := by
  have h0 : (0 : ℝ) ∈ weightedSpectrum w := by
    unfold weightedSpectrum
    refine Finset.mem_image.mpr ⟨fun _ => ⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [signVal]
  have hneg_imp : ∀ ω : ℝ, ω ∈ weightedSpectrum w → -ω ∈ weightedSpectrum w := by
    intro ω hω
    rcases Finset.mem_image.mp hω with ⟨s, _, rfl⟩
    refine Finset.mem_image.mpr ⟨fun ℓ => negFin3 (s ℓ), Finset.mem_univ _, ?_⟩
    simp only [signVal_negFin3, neg_mul, Finset.sum_neg_distrib]
  refine ⟨h0, fun ω => ⟨hneg_imp ω, fun h => by simpa using hneg_imp (-ω) h⟩⟩

/-- **Appendix B.3 Exact Half-Spectrum Cardinality (`|Ω| = 2 |Ω_+| + 1`, p. 17)**:
Partitioning `Ω = Ω_+ ∪ (-Ω_+) ∪ {0}` gives exact Fourier coefficient count
`|Ω| = 2 |Ω_+| + 1`, and universally `|Ω| ≤ 3^L`. -/
theorem weightedSpectrum_card_eq_two_pos_add_one {L : ℕ} (w : Fin L → ℝ) :
    (weightedSpectrum w).card = 2 * ((weightedSpectrum w).filter (fun ω => 0 < ω)).card + 1 ∧
    (weightedSpectrum w).card ≤ 3 ^ L := by
  open Classical in
  let Ω := weightedSpectrum w
  let Ωpos := Ω.filter (fun ω => 0 < ω)
  let Ωneg := Ω.filter (fun ω => ω < 0)
  have h0 : (0 : ℝ) ∈ Ω := (weightedSpectrum_symm_and_zero w).1
  have hsym := (weightedSpectrum_symm_and_zero w).2
  have hneg_card : Ωneg.card = Ωpos.card := by
    refine Finset.card_bij (fun ω _ => -ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Ωneg, Ωpos, Finset.mem_filter] at hω ⊢
      exact ⟨(hsym ω).mp hω.1, by linarith⟩
    · intro a _ b _ hab; linarith
    · intro y hy
      simp only [Ωneg, Ωpos, Finset.mem_filter] at hy ⊢
      refine ⟨-y, ⟨?_, by linarith⟩, by ring⟩
      exact (hsym (-y)).mpr (by simpa using hy.1)
  have hunion : Ω = Ωpos ∪ (Ωneg ∪ {0}) := by
    ext x
    simp only [Ωpos, Ωneg, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · right; left; exact ⟨hx, hlt⟩
      · right; right; rfl
      · left; exact ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | rfl)
      · exact hx
      · exact hx
      · exact h0
  have hdisj1 : Disjoint Ωpos (Ωneg ∪ {0}) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Ωpos, Ωneg, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hx hy
    rcases hy with ⟨_, hlt⟩ | rfl <;> linarith
  have hdisj2 : Disjoint Ωneg {0} := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Ωneg, Finset.mem_filter, Finset.mem_singleton] at hx hy
    linarith
  have hcard : Ω.card = 2 * Ωpos.card + 1 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2, Finset.card_singleton, hneg_card]
    omega
  have hle : Ω.card ≤ 3 ^ L := by
    calc
      Ω.card ≤ (Finset.univ : Finset (Fin L → Fin 3)).card := Finset.card_image_le
      _ = 3 ^ L := by simp
  exact ⟨hcard, hle⟩

private theorem balanced_ternary_sum_bound (L : ℕ) (c : Fin L → ℤ) (hc : ∀ ℓ, |c ℓ| ≤ 2) :
    |∑ ℓ : Fin L, c ℓ * (3 : ℤ) ^ (ℓ : ℕ)| ≤ (3 : ℤ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun ℓ => c ℓ.castSucc) (fun ℓ => hc ℓ.castSucc)
    have hlast : |c (Fin.last k) * (3 : ℤ) ^ k| ≤ 2 * (3 : ℤ) ^ k := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ k)]
      exact mul_le_mul_of_nonneg_right (hc (Fin.last k)) (by positivity)
    have htri := abs_add_le (∑ x : Fin k, c x.castSucc * (3 : ℤ) ^ (x : ℕ))
      (c (Fin.last k) * (3 : ℤ) ^ k)
    have hpow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last] at htri hprev hlast ⊢
    linarith

private def signInt : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private theorem signInt_cast (x : Fin 3) : (signInt x : ℝ) = signVal x := by
  fin_cases x <;> simp [signInt, signVal]

private theorem signInt_injective : Function.Injective signInt := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [signInt] at h ⊢

/-- **Appendix B.3 Exponential vs. Linear Frequency-Spectrum Scaling (Eq. (B4) & Fig. 9)**:
1. For ternary-independent weights `w ℓ = 3^ℓ` (modeling incommensurate Q-FLAIR weights without
   frequency collisions), the spectrum attains the full exponential cardinality `|Ω| = 3^L`.
2. For standard unweighted integer encodings `w ℓ = 1`, frequency collisions collapse the spectrum
   to linear cardinality `|Ω| = 2 L + 1`. -/
theorem weightedSpectrum_exp_vs_linear (L : ℕ) :
    (weightedSpectrum (fun ℓ : Fin L => (3 : ℝ) ^ (ℓ : ℕ))).card = 3 ^ L ∧
    (weightedSpectrum (fun _ : Fin L => (1 : ℝ))).card = 2 * L + 1 := by
  constructor
  · have hinj : Function.Injective
        (fun s : Fin L → Fin 3 => ∑ ℓ : Fin L, signVal (s ℓ) * (3 : ℝ) ^ (ℓ : ℕ)) := by
      intro s t hst
      have hcast : ∀ u : Fin L → Fin 3,
          ∑ ℓ : Fin L, signVal (u ℓ) * (3 : ℝ) ^ (ℓ : ℕ) =
            ((∑ ℓ : Fin L, signInt (u ℓ) * (3 : ℤ) ^ (ℓ : ℕ) : ℤ) : ℝ) := by
        intro u
        push_cast
        refine Finset.sum_congr rfl fun ℓ _ => by rw [signInt_cast]
      dsimp only at hst
      rw [hcast s, hcast t] at hst
      have hint : ∑ ℓ : Fin L, (signInt (s ℓ) - signInt (t ℓ)) * (3 : ℤ) ^ (ℓ : ℕ) = 0 := by
        have h0 : ∑ ℓ : Fin L, signInt (s ℓ) * (3 : ℤ) ^ (ℓ : ℕ) =
            ∑ ℓ : Fin L, signInt (t ℓ) * (3 : ℤ) ^ (ℓ : ℕ) := Int.cast_injective hst
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_self]
      have hzero : ∀ (n : ℕ) (u v : Fin n → Fin 3),
          ∑ ℓ : Fin n, (signInt (u ℓ) - signInt (v ℓ)) * (3 : ℤ) ^ (ℓ : ℕ) = 0 →
          u = v := by
        intro n
        induction n with
        | zero => intro u v _; ext ℓ; exact Fin.elim0 ℓ
        | succ k ih =>
          intro u v hsum
          rw [Fin.sum_univ_castSucc] at hsum
          simp only [Fin.val_castSucc, Fin.val_last] at hsum
          have hdiff_bd : ∀ ℓ : Fin k, |signInt (u ℓ.castSucc) - signInt (v ℓ.castSucc)| ≤ 2 := by
            intro ℓ
            have hall : ∀ x : Fin 3, |signInt x| ≤ 1 := by decide
            have hu := hall (u ℓ.castSucc)
            have hv := hall (v ℓ.castSucc)
            have h1 := abs_sub (signInt (u ℓ.castSucc)) (signInt (v ℓ.castSucc))
            linarith
          have htail := balanced_ternary_sum_bound k
            (fun ℓ => signInt (u ℓ.castSucc) - signInt (v ℓ.castSucc)) hdiff_bd
          have hlast_eq : signInt (u (Fin.last k)) - signInt (v (Fin.last k)) = 0 := by
            by_contra hne
            have hge1 : 1 ≤ |signInt (u (Fin.last k)) - signInt (v (Fin.last k))| := by
              exact Int.one_le_abs hne
            have hbig : (3 : ℤ) ^ k ≤
                |(signInt (u (Fin.last k)) - signInt (v (Fin.last k))) * (3 : ℤ) ^ k| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ k)]
              nlinarith [pow_pos (by decide : (0 : ℤ) < 3) k]
            have heq_neg :
                (signInt (u (Fin.last k)) - signInt (v (Fin.last k))) * (3 : ℤ) ^ k =
                -(∑ x : Fin k, (signInt (u x.castSucc) - signInt (v x.castSucc)) * (3 : ℤ) ^ (x : ℕ)) := by
              linarith
            rw [heq_neg, abs_neg] at hbig
            linarith
          have hlast : u (Fin.last k) = v (Fin.last k) :=
            signInt_injective (sub_eq_zero.mp hlast_eq)
          rw [hlast_eq, zero_mul, add_zero] at hsum
          have hinit := ih (fun x => u x.castSucc) (fun x => v x.castSucc) hsum
          funext ℓ
          refine Fin.lastCases ?_ (fun x => congrFun hinit x) ℓ
          exact hlast
      exact hzero L s t hint
    unfold weightedSpectrum
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · have himg : weightedSpectrum (fun _ : Fin L => (1 : ℝ)) =
        (Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z : ℤ => (z : ℝ)) := by
      ext x
      simp only [weightedSpectrum, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_Icc, mul_one]
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨∑ ℓ : Fin L, signInt (s ℓ), ⟨?_, ?_⟩, ?_⟩
        · have hlo : ∀ ℓ : Fin L, (-1 : ℤ) ≤ signInt (s ℓ) :=
            fun ℓ => (by decide : ∀ x : Fin 3, (-1 : ℤ) ≤ signInt x) (s ℓ)
          have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun ℓ _ => hlo ℓ
          simpa using this
        · have hhi : ∀ ℓ : Fin L, signInt (s ℓ) ≤ 1 :=
            fun ℓ => (by decide : ∀ x : Fin 3, signInt x ≤ 1) (s ℓ)
          have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun ℓ _ => hhi ℓ
          simpa using this
        · push_cast
          refine Finset.sum_congr rfl fun ℓ _ => signInt_cast (s ℓ)
      · rintro ⟨z, ⟨hlo, hhi⟩, rfl⟩
        -- Represent integer z ∈ [-L, L] as a sum of L ternary signs in {-1, 0, 1}
        have hex : ∀ (n : ℕ) (k : ℤ), -(n : ℤ) ≤ k → k ≤ (n : ℤ) →
            ∃ s : Fin n → Fin 3, ∑ ℓ : Fin n, signInt (s ℓ) = k := by
          intro n
          induction n with
          | zero =>
            intro k h1 h2
            have hk : k = 0 := by omega
            refine ⟨Fin.elim0, by simp [hk]⟩
          | succ m ih =>
            intro k h1 h2
            by_cases hgt : (m : ℤ) < k
            · have hk : k = (m : ℤ) + 1 := by omega
              obtain ⟨s, hs⟩ := ih m (by omega) (le_refl _)
              refine ⟨Fin.snoc s ⟨2, by omega⟩, ?_⟩
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, hs, hk]
              rfl
            · by_cases hlt : k < -(m : ℤ)
              · have hk : k = -(m : ℤ) - 1 := by omega
                obtain ⟨s, hs⟩ := ih (-(m : ℤ)) (le_refl _) (by omega)
                refine ⟨Fin.snoc s ⟨0, by omega⟩, ?_⟩
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last, hs, hk]
                change -(m : ℤ) + (-1 : ℤ) = -(m : ℤ) - 1
                ring
              · obtain ⟨s, hs⟩ := ih k (by omega) (by omega)
                refine ⟨Fin.snoc s ⟨1, by omega⟩, ?_⟩
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]
                change k + 0 = k
                ring
        obtain ⟨s, hs⟩ := hex L z hlo hhi
        refine ⟨s, ?_⟩
        rw [← hs]
        push_cast
        refine Finset.sum_congr rfl fun ℓ _ => (signInt_cast (s ℓ)).symm
    rw [himg, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega

private theorem convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (1 + Real.exp t)) := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp x))
      (Real.exp t / (1 + Real.exp t)) t := by
    intro t
    have hpos : 1 + Real.exp t ≠ 0 := by positivity
    have hinner : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_add (1 : ℝ)
    exact hinner.log hpos
  have hderiv : deriv (fun x : ℝ => Real.log (1 + Real.exp x)) =
      fun t : ℝ => Real.exp t / (1 + Real.exp t) := by
    ext t; exact (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp x / (1 + Real.exp x))
      (Real.exp t / (1 + Real.exp t) ^ 2) t := by
    intro t
    have hpos : 1 + Real.exp t ≠ 0 := by positivity
    have hnum : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_add (1 : ℝ)
    have hq := hnum.div hden hpos
    convert hq using 1
    ring
  refine convexOn_of_deriv2_nonneg convex_univ ?_ ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun t => (hd1 t).continuousAt).continuousOn
  · intro t _; exact (hd1 t).differentiableAt.differentiableWithinAt
  · intro t _; rw [hderiv]; exact (hd2 t).differentiableAt.differentiableWithinAt
  · intro t _
    change 0 ≤ deriv (deriv (fun x : ℝ => Real.log (1 + Real.exp x))) t
    rw [hderiv, (hd2 t).deriv]
    positivity

/-- **Appendix B.3 Eq. (B5) (Global Convexity of Classical Surrogate Logistic Regression)**:
For any finite training set with labels `y : Fin N → ℝ` and Fourier feature vectors
`φ : Fin N → Fin P → ℝ`, the negative log-likelihood objective
`L(θ) = ∑_{j=1}^N log(1 + exp(-y_j ⟨θ, φ_j⟩))` is globally convex on `ℝ^P`. -/
theorem surrogate_logistic_loss_convex {N P : ℕ} (y : Fin N → ℝ) (φ : Fin N → Fin P → ℝ) :
    ConvexOn ℝ Set.univ
      (fun θ : Fin P → ℝ => ∑ j : Fin N, Real.log (1 + Real.exp (-y j * (θ ⬝ᵥ φ j)))) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlin : -y j * ((a • u + b • v) ⬝ᵥ φ j) =
      a * (-y j * (u ⬝ᵥ φ j)) + b * (-y j * (v ⬝ᵥ φ j)) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin]
  exact convexOn_log_one_add_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end

end QatlibQuantumMachineLearning.Papers.RedResQFM25
