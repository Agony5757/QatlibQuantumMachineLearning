module

public import QatlibQuantumMachineLearning.Papers.DetRandQKern22.RandomFeatures
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-shot and random-frequency approximation bounds and errata `e001`, `e003`

This module formalizes Section IV.A (DQF shot-noise bound, Appendix E.2 Eqs. (E7)–(E12)) and
Section IV.B (Theorem 3 Eqs. (36)–(38), Appendix F.2 Eqs. (F5)–(F20)) of arXiv:2209.01958v1,
together with Lean-verified refutations for errata `e001` and `e003` and fully repaired
concentration theorems:

* **DQF error propagation & repaired finite-shot bound (`c003`)**:
  - Deterministic Eq. (E7) ⇒ Eq. (E8): uniform Pauli error `≤ ε / (3 N_q)` implies
    `|z̃(x)ᵀ z̃(x') - Q(x, x')| ≤ (2/3) ε + ε² / (9 N_q) < ε` for `0 < ε < 1`.
  - First-principles two-sided Hoeffding bound for `N_shot` i.i.d. bounded `[-1, 1]` estimators,
    yielding the repaired DQF shot requirement `N_shot ≥ (18 N_q² / ε²) log(2 M N_q² / δ)`
    (fixing the missing `N_q²` union-bound factor in Eq. (E10)–(E11)).
* **Confirmed Erratum `e001` (Counterexample to Eq. (E10))**:
  For `M = 1`, `n_q = 6` (`N_q = 64`, `K = 4095` independent non-identity Pauli measurements on
  the maximally mixed state `ρ = I / 64`), `ε = 1/2`, and `N_shot = 54 · 64²`, the exact failure
  probability `1 - (1 - p)^K` strictly exceeds `64/65 > 2 · 1 · exp(-N_shot ε² / (18 N_q²))`,
  refuting Eq. (E10) via exact Rademacher 4th/8th moment identities and Paley–Zygmund.
* **Confirmed Erratum `e003` (Refutation of Appendix F.2 Eqs. (F8), (F9)⇒(F10), and (F11))**:
  - Explicit 1-qubit counterexample to Eq. (F8) (`9/16 > 1/16`, missing cross terms);
  - Explicit 1-qubit counterexample showing Eq. (F9) does NOT imply Eq. (F10), both for linear
    `f(u) = 1 - u` (`8/9 > 1/8`) and for the positive-definite Gaussian kernel `f(u) = exp(-u)`
    (`|exp(-25/18) - exp(-1/2)| > 1/4 > 1/8 = ε/2`);
  - Exact positive expectation `E[‖c̃(x) - c(x)‖₂²] = (N_q² - 1) / (N_q² N_shot) > 0` for
    `ρ = I / N_q`, refuting the implicit zero-mean Hoeffding step in Eq. (F11).
* **Repaired Two-Experiment Theorem 3 (`c003`)**:
  - Exact repaired quadratic perturbation bound replacing Eq. (F8):
    `|(N_q / 4) ‖c̃(x) - c̃(x')‖₂² - (N_q / 4) ‖c(x) - c(x')‖₂²| ≤ √(2 N_q) η + N_q η²`.
  - Repaired Experiment 1 (quantum shots): `N_shot ≥ (72 N_q L_f² / ε²) log(4 M N_q² / δ)` gives
    `ℙ_shot(sup |Q̃ - Q| ≥ ε/2) ≤ δ/2` (for `0 < ε ≤ L_f`).
  - Repaired Experiment 2 (random frequencies): for finite `X_data` (`|X_data| = M`),
    `D = 2K ≥ (16 / ε²) log(4 M² / δ)` gives `ℙ_freq(sup |zᵀ z' - Q̃| ≥ ε/2) ≤ δ/2`, and we
    also formalize the algebraic Eq. (F15) → Eq. (F19) implication with corrected `σ_p²`.
  - Combined product-measure theorem (`ν_shot.prod ν_freq`) via triangle inequality Eq. (F6) and
    `Filter.Tendsto` vanishing failure probability as `N_shot, D → ∞`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DetRandQKern22

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23 (traceFeature pauliObs)

noncomputable section

/-! ### First-principles two-sided Hoeffding inequality for `[-1, 1]` averages -/

/-- Two-sided Hoeffding inequality for the sample mean of `N ≥ 1` independent random variables
taking values almost surely in `[-1, 1]` with common mean `m`. -/
theorem hoeffding_two_sided_avg_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (X : Fin N → Ω → ℝ) (hIndep : iIndepFun X μ)
    (hMeas : ∀ r, AEMeasurable (X r) μ)
    (hBound : ∀ r, ∀ᵐ ω ∂μ, X r ω ∈ Set.Icc (-1 : ℝ) 1)
    {m : ℝ} (hMean : ∀ r, ∫ ω, X r ω ∂μ = m)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (N : ℝ)) * (∑ r : Fin N, X r ω) - m|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hParam : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    ext
    norm_num
  have hSubPos : ∀ r : Fin N, HasSubgaussianMGF (fun ω => X r ω - m) 1 μ := by
    intro r
    have h := hasSubgaussianMGF_of_mem_Icc (hMeas r) (hBound r)
    rw [hMean r, hParam] at h
    exact h
  have hSubNeg : ∀ r : Fin N, HasSubgaussianMGF (fun ω => m - X r ω) 1 μ := by
    intro r
    have hneg_meas : AEMeasurable (fun ω => -X r ω) μ := (hMeas r).neg
    have hneg_bnd : ∀ᵐ ω ∂μ, -X r ω ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [hBound r] with ω ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hneg_mean : ∫ ω, (-X r ω) ∂μ = -m := by
      rw [integral_neg, hMean r]
    have h := hasSubgaussianMGF_of_mem_Icc hneg_meas hneg_bnd
    rw [hneg_mean, hParam] at h
    exact h.congr (ae_of_all _ fun ω => by ring)
  have hIndepPos : iIndepFun (fun r ω => X r ω - m) μ :=
    hIndep.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  have hIndepNeg : iIndepFun (fun r ω => m - X r ω) μ :=
    hIndep.comp (fun _ x => m - x) (fun _ => measurable_const.sub measurable_id)
  have hUpper :
      μ.real {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (X r ω - m)} ≤
        Real.exp (-(N : ℝ) * t ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepPos
      (c := fun _ => (1 : ℝ≥0)) (s := Finset.univ) (fun r _ => hSubPos r)
      (mul_nonneg hNpos.le ht)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    field_simp [hNpos.ne']
  have hLower :
      μ.real {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (m - X r ω)} ≤
        Real.exp (-(N : ℝ) * t ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepNeg
      (c := fun _ => (1 : ℝ≥0)) (s := Finset.univ) (fun r _ => hSubNeg r)
      (mul_nonneg hNpos.le ht)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    field_simp [hNpos.ne']
  have hSubSet :
      {ω | t ≤ |(1 / (N : ℝ)) * (∑ r : Fin N, X r ω) - m|} ⊆
        {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (X r ω - m)} ∪
          {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (m - X r ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hsum1 : ∑ r : Fin N, (X r ω - m) = (∑ r : Fin N, X r ω) - (N : ℝ) * m := by
      simp [Finset.sum_sub_distrib]
    have hsum2 : ∑ r : Fin N, (m - X r ω) = (N : ℝ) * m - (∑ r : Fin N, X r ω) := by
      simp [Finset.sum_sub_distrib]
    have hmul : (N : ℝ) * t ≤ |(∑ r : Fin N, X r ω) - (N : ℝ) * m| := by
      have heq : (N : ℝ) * |(1 / (N : ℝ)) * (∑ r : Fin N, X r ω) - m| =
          |(∑ r : Fin N, X r ω) - (N : ℝ) * m| := by
        rw [← abs_of_pos hNpos, ← abs_mul, abs_of_pos hNpos]
        congr 1
        field_simp [hNpos.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hω hNpos.le
    rw [hsum1, hsum2]
    rcases le_abs.mp hmul with h1 | h2
    · left; exact h1
    · right; linarith
  calc
    μ.real {ω | t ≤ |(1 / (N : ℝ)) * (∑ r : Fin N, X r ω) - m|}
        ≤ μ.real ({ω | (N : ℝ) * t ≤ ∑ r : Fin N, (X r ω - m)} ∪
            {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (m - X r ω)}) :=
          measureReal_mono hSubSet
    _ ≤ μ.real {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (X r ω - m)} +
          μ.real {ω | (N : ℝ) * t ≤ ∑ r : Fin N, (m - X r ω)} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-(N : ℝ) * t ^ 2 / 2) + Real.exp (-(N : ℝ) * t ^ 2 / 2) :=
          add_le_add hUpper hLower
    _ = 2 * Real.exp (-(N : ℝ) * t ^ 2 / 2) := by ring

/-! ### DQF deterministic error propagation (Eq. (E7) ⇒ (E8)) & repaired shot bound -/

/-- **Appendix E.2, Eq. (E7) ⇒ Eq. (E8)**: if every globally lifted Pauli expectation on `q` is
estimated within `ε / (3 N_q)` (with `0 < ε < 1`), then the empirical DQF inner product
`z̃(x)ᵀ z̃(x')` approximates `Tr(ρ^(q)(x) ρ^(q)(x'))` within `(2/3) ε + ε² / (9 N_q) < ε`. -/
theorem dqf_error_le_of_coord_error {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n))
    (Ptildeρ Ptildeσ : (Fin q.card → Fin 4) → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a, |Ptildeρ a - liftedPauliExpectation q Φ ρ a| ≤ ε / (3 * (subsystemDim q : ℝ)))
    (hσ : ∀ a, |Ptildeσ a - liftedPauliExpectation q Φ σ a| ≤ ε / (3 * (subsystemDim q : ℝ))) :
    |(∑ a : Fin q.card → Fin 4,
        (Ptildeρ a / Real.sqrt (subsystemDim q : ℝ)) *
          (Ptildeσ a / Real.sqrt (subsystemDim q : ℝ))) -
        rdmInnerProduct q Φ ρ σ| < ε := by
  have hNpos : (0 : ℝ) < (subsystemDim q : ℝ) := subsystemDim_real_pos q
  have hNge1 : (1 : ℝ) ≤ (subsystemDim q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (subsystemDim_pos q)
  have hsq : Real.sqrt (subsystemDim q : ℝ) * Real.sqrt (subsystemDim q : ℝ) =
      (subsystemDim q : ℝ) := Real.mul_self_sqrt hNpos.le
  rw [rdmInnerProduct_eq_pauli]
  have hrewrite :
      (∑ a : Fin q.card → Fin 4,
          (Ptildeρ a / Real.sqrt (subsystemDim q : ℝ)) *
            (Ptildeσ a / Real.sqrt (subsystemDim q : ℝ))) -
        (1 / (subsystemDim q : ℝ)) *
          ∑ a : Fin q.card → Fin 4,
            liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a =
      (1 / (subsystemDim q : ℝ)) *
        ∑ a : Fin q.card → Fin 4,
          (Ptildeρ a * Ptildeσ a -
            liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [div_mul_div_comm, hsq]
    ring
  rw [hrewrite, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (subsystemDim q : ℝ))]
  let δ0 : ℝ := ε / (3 * (subsystemDim q : ℝ))
  have hδ0_nonneg : 0 ≤ δ0 := by positivity
  have hterm : ∀ a : Fin q.card → Fin 4,
      |Ptildeρ a * Ptildeσ a -
        liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a| ≤
        2 * δ0 + δ0 ^ 2 := by
    intro a
    set μρ := liftedPauliExpectation q Φ ρ a
    set μσ := liftedPauliExpectation q Φ σ a
    set eρ := Ptildeρ a - μρ
    set eσ := Ptildeσ a - μσ
    have hsplit : Ptildeρ a * Ptildeσ a - μρ * μσ = eρ * μσ + μρ * eσ + eρ * eσ := by
      simp only [eρ, eσ]; ring
    have hμρ : |μρ| ≤ 1 := liftedPauliExpectation_abs_le_one q Φ ρ a
    have hμσ : |μσ| ≤ 1 := liftedPauliExpectation_abs_le_one q Φ σ a
    have heρ : |eρ| ≤ δ0 := hρ a
    have heσ : |eσ| ≤ δ0 := hσ a
    calc
      |Ptildeρ a * Ptildeσ a - μρ * μσ|
          = |eρ * μσ + μρ * eσ + eρ * eσ| := by rw [hsplit]
      _ ≤ |eρ * μσ| + |μρ * eσ| + |eρ * eσ| := by
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |eρ| * |μσ| + |μρ| * |eσ| + |eρ| * |eσ| := by
            simp only [abs_mul]
      _ ≤ δ0 * 1 + 1 * δ0 + δ0 * δ0 := by
            gcongr
      _ = 2 * δ0 + δ0 ^ 2 := by ring
  have hcard : (Fintype.card (Fin q.card → Fin 4) : ℝ) = (subsystemDim q : ℝ) ^ 2 := by
    simp only [Fintype.card_fun, Fintype.card_fin, subsystemDim]
    have h4 : (4 : ℕ) ^ q.card = (2 ^ q.card) ^ 2 := by
      calc (4 : ℕ) ^ q.card = (2 ^ 2) ^ q.card := by norm_num
        _ = 2 ^ (2 * q.card) := by rw [← pow_mul]
        _ = 2 ^ (q.card * 2) := by rw [mul_comm]
        _ = (2 ^ q.card) ^ 2 := by rw [pow_mul]
    exact_mod_cast h4
  have hsum :
      |∑ a : Fin q.card → Fin 4,
          (Ptildeρ a * Ptildeσ a -
            liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a)| ≤
        (subsystemDim q : ℝ) ^ 2 * (2 * δ0 + δ0 ^ 2) := by
    calc
      _ ≤ ∑ a : Fin q.card → Fin 4,
            |Ptildeρ a * Ptildeσ a -
              liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin q.card → Fin 4, (2 * δ0 + δ0 ^ 2) :=
            Finset.sum_le_sum fun a _ => hterm a
      _ = (Fintype.card (Fin q.card → Fin 4) : ℝ) * (2 * δ0 + δ0 ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (subsystemDim q : ℝ) ^ 2 * (2 * δ0 + δ0 ^ 2) := by rw [hcard]
  have hbound :
      (1 / (subsystemDim q : ℝ)) *
        |∑ a : Fin q.card → Fin 4,
          (Ptildeρ a * Ptildeσ a -
            liftedPauliExpectation q Φ ρ a * liftedPauliExpectation q Φ σ a)| ≤
        (2 / 3) * ε + ε ^ 2 / (9 * (subsystemDim q : ℝ)) := by
    calc
      _ ≤ (1 / (subsystemDim q : ℝ)) * ((subsystemDim q : ℝ) ^ 2 * (2 * δ0 + δ0 ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 / 3) * ε + ε ^ 2 / (9 * (subsystemDim q : ℝ)) := by
            simp only [δ0]
            field_simp [hNpos.ne']
            ring
  have hlt : (2 / 3) * ε + ε ^ 2 / (9 * (subsystemDim q : ℝ)) < ε := by
    have hsq_lt : ε ^ 2 < ε := by nlinarith
    have hdiv : ε ^ 2 / (9 * (subsystemDim q : ℝ)) ≤ ε ^ 2 / 9 := by
      apply div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num)
      linarith
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- **Repaired DQF finite-shot bound (fixing Appendix E.2, Eqs. (E10)–(E12))**:
for `M` data states and `N_q²` globally lifted Pauli expectations each estimated from `N_shot`
independent `[-1, 1]` measurements, the union-bound failure probability is at most
`2 M N_q² exp(-N_shot ε² / (18 N_q²))`, which is `≤ δ` whenever
`N_shot ≥ (18 N_q² / ε²) log(2 M N_q² / δ)`. -/
theorem dqf_shot_bound_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M Nshot : ℕ} (hNshot : 0 < Nshot)
    (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : Fin M → MState (Reg n))
    (X : Fin M → (Fin q.card → Fin 4) → Fin Nshot → Ω → ℝ)
    (hIndep : ∀ i a, iIndepFun (X i a) μ)
    (hMeas : ∀ i a r, AEMeasurable (X i a r) μ)
    (hBound : ∀ i a r, ∀ᵐ ω ∂μ, X i a r ω ∈ Set.Icc (-1 : ℝ) 1)
    (hMean : ∀ i a r, ∫ ω, X i a r ω ∂μ = liftedPauliExpectation q Φ (ρ i) a)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    let Ptilde : Fin M → (Fin q.card → Fin 4) → Ω → ℝ :=
      fun i a ω => (1 / (Nshot : ℝ)) * ∑ r : Fin Nshot, X i a r ω
    let ztilde : Fin M → (Fin q.card → Fin 4) → Ω → ℝ :=
      fun i a ω => Ptilde i a ω / Real.sqrt (subsystemDim q : ℝ)
    μ.real {ω | ∃ i j : Fin M,
        ε ≤ |(∑ a : Fin q.card → Fin 4, ztilde i a ω * ztilde j a ω) -
              rdmInnerProduct q Φ (ρ i) (ρ j)|} ≤
      2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
        Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) ∧
    (((18 * (subsystemDim q : ℝ) ^ 2 / ε ^ 2) *
        Real.log (2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) ≤ (Nshot : ℝ)) →
      μ.real {ω | ∃ i j : Fin M,
        ε ≤ |(∑ a : Fin q.card → Fin 4, ztilde i a ω * ztilde j a ω) -
              rdmInnerProduct q Φ (ρ i) (ρ j)|} ≤ δ) := by
  intro Ptilde ztilde
  have hNpos : (0 : ℝ) < (subsystemDim q : ℝ) := subsystemDim_real_pos q
  let t : ℝ := ε / (3 * (subsystemDim q : ℝ))
  have ht : 0 ≤ t := by positivity
  let Bad : Fin M × (Fin q.card → Fin 4) → Set Ω :=
    fun p => {ω | t ≤ |Ptilde p.1 p.2 ω - liftedPauliExpectation q Φ (ρ p.1) p.2|}
  have hSub :
      {ω | ∃ i j : Fin M,
        ε ≤ |(∑ a : Fin q.card → Fin 4, ztilde i a ω * ztilde j a ω) -
              rdmInnerProduct q Φ (ρ i) (ρ j)|} ⊆
        ⋃ p : Fin M × (Fin q.card → Fin 4), Bad p := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Bad, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    rcases hω with ⟨i, j, hij⟩
    have hlt := dqf_error_le_of_coord_error q Φ (ρ i) (ρ j)
      (fun a => Ptilde i a ω) (fun a => Ptilde j a ω) hε0 hε1
      (fun a => (hnot (i, a)).le) (fun a => (hnot (j, a)).le)
    exact not_lt_of_ge hij hlt
  have hEach : ∀ p : Fin M × (Fin q.card → Fin 4),
      μ.real (Bad p) ≤
        2 * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) := by
    intro p
    have h := hoeffding_two_sided_avg_Icc hNshot (X p.1 p.2) (hIndep p.1 p.2)
      (hMeas p.1 p.2) (hBound p.1 p.2) (hMean p.1 p.2) ht
    refine h.trans_eq ?_
    congr 2
    simp only [t]
    field_simp [hNpos.ne']
    ring
  have hcard : (Fintype.card (Fin M × (Fin q.card → Fin 4)) : ℝ) =
      (M : ℝ) * (subsystemDim q : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, subsystemDim]
    congr 1
    have h4 : (4 : ℕ) ^ q.card = (2 ^ q.card) ^ 2 := by
      calc (4 : ℕ) ^ q.card = (2 ^ 2) ^ q.card := by norm_num
        _ = 2 ^ (2 * q.card) := by rw [← pow_mul]
        _ = 2 ^ (q.card * 2) := by rw [mul_comm]
        _ = (2 ^ q.card) ^ 2 := by rw [pow_mul]
    exact_mod_cast h4
  have hTail :
      μ.real {ω | ∃ i j : Fin M,
        ε ≤ |(∑ a : Fin q.card → Fin 4, ztilde i a ω * ztilde j a ω) -
              rdmInnerProduct q Φ (ρ i) (ρ j)|} ≤
      2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
        Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) := by
    calc
      μ.real {ω | ∃ i j : Fin M,
          ε ≤ |(∑ a : Fin q.card → Fin 4, ztilde i a ω * ztilde j a ω) -
                rdmInnerProduct q Φ (ρ i) (ρ j)|}
          ≤ μ.real (⋃ p ∈ (Finset.univ : Finset (Fin M × (Fin q.card → Fin 4))), Bad p) := by
            refine measureReal_mono (fun ω hω => ?_) (measure_ne_top μ _)
            rcases Set.mem_iUnion.mp (hSub hω) with ⟨p, hp⟩
            exact Set.mem_biUnion (Finset.mem_univ p) hp
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin M × (Fin q.card → Fin 4))), μ.real (Bad p) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M × (Fin q.card → Fin 4))),
            (2 * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2))) :=
            Finset.sum_le_sum fun p _ => hEach p
      _ = (Fintype.card (Fin M × (Fin q.card → Fin 4)) : ℝ) *
            (2 * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2))) := by simp
      _ = 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
            Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) := by
            rw [hcard]; ring
  refine ⟨hTail, ?_⟩
  intro hShot
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · refine hTail.trans ?_
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact hδ.le
  · refine hTail.trans ?_
    have hCpos : (0 : ℝ) < 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 := by positivity
    have hRatioPos : (0 : ℝ) < 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ := by positivity
    have hexp :
        -(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2) ≤
          -Real.log (2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) := by
      have hmul := mul_le_mul_of_nonneg_left hShot
        (by positivity : (0 : ℝ) ≤ ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2))
      have hcancel :
          (ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) *
            ((18 * (subsystemDim q : ℝ) ^ 2 / ε ^ 2) *
              Real.log (2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ)) =
          Real.log (2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) := by
        field_simp [hNpos.ne', hε0.ne']
      rw [hcancel] at hmul
      have hr : (ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) * (Nshot : ℝ) =
          (Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2) := by ring
      have hneg : -(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2) =
          -((Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2)) := by ring
      rw [hneg]
      linarith
    calc
      2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
          Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (subsystemDim q : ℝ) ^ 2))
          ≤ 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
              Real.exp (-Real.log (2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ)) := by
            gcongr
      _ = 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
            (2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hRatioPos]
      _ = δ := by field_simp [hCpos.ne', hδ.ne']

/-- Asymptotic decay of the repaired DQF failure bound as `N_shot → ∞`. -/
theorem dqf_shot_bound_tendsto_zero (M Nq : ℕ) (hNq : 0 < Nq) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun Nshot : ℕ =>
        2 * (M : ℝ) * (Nq : ℝ) ^ 2 * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2)))
      atTop (𝓝 0) := by
  have hrate : (0 : ℝ) < ε ^ 2 / (18 * (Nq : ℝ) ^ 2) := by positivity
  have h1 : Tendsto (fun Nshot : ℕ => (Nshot : ℝ) * (ε ^ 2 / (18 * (Nq : ℝ) ^ 2))) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hrate tendsto_natCast_atTop_atTop
  have h2 : Tendsto
      (fun Nshot : ℕ => Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine this.congr fun Nshot => ?_
    change Real.exp (-((Nshot : ℝ) * (ε ^ 2 / (18 * (Nq : ℝ) ^ 2)))) = _
    congr 1; ring
  simpa using (tendsto_const_nhds (x := 2 * (M : ℝ) * (Nq : ℝ) ^ 2)).mul h2

/-! ### Confirmed Erratum `e001`: Counterexample to printed Eq. (E10) union bound -/

/-- Exact uniform expectation over `N` i.i.d. fair `±1` Rademacher Pauli-measurement outcomes
(realized physically by measuring any non-identity Pauli observable on the maximally mixed
state `ρ = I / N_q`). -/
def radVal (b : Bool) : ℝ := if b then 1 else -1

def radSum {N : ℕ} (x : Fin N → Bool) : ℝ := ∑ r : Fin N, radVal (x r)

def radAvg {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ N) * ∑ x : Fin N → Bool, f x

private theorem radAvg_succ {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) :
    radAvg f =
      (1 / 2 : ℝ) * radAvg (fun x : Fin N → Bool => f (Fin.cons true x)) +
      (1 / 2 : ℝ) * radAvg (fun x : Fin N → Bool => f (Fin.cons false x)) := by
  unfold radAvg
  rw [pow_succ']
  have hsum : (∑ x : Fin (N + 1) → Bool, f x) =
      (∑ x : Fin N → Bool, f (Fin.cons true x)) + (∑ x : Fin N → Bool, f (Fin.cons false x)) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Bool))]
    rw [Fintype.sum_prod_type]
    simp [Fin.consEquiv]
  rw [hsum]
  ring

private theorem radAvg_const {N : ℕ} (c : ℝ) : radAvg (N := N) (fun _ => c) = c := by
  unfold radAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]
  norm_num

private theorem radAvg_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    radAvg (fun x => f x + g x) = radAvg f + radAvg g := by
  unfold radAvg
  rw [Finset.sum_add_distrib, mul_add]

private theorem radAvg_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    radAvg (fun x => c * f x) = c * radAvg f := by
  unfold radAvg
  rw [← Finset.mul_sum]
  ring

private theorem radSum_cons {N : ℕ} (b : Bool) (x : Fin N → Bool) :
    radSum (Fin.cons b x) = radVal b + radSum x := by
  unfold radSum
  rw [Fin.sum_univ_succ]
  rfl

private theorem radAvg_step_even {N : ℕ} (g : ℝ → ℝ) :
    radAvg (fun x : Fin (N + 1) → Bool => g (radSum x)) =
      radAvg (fun x : Fin N → Bool => (1 / 2 : ℝ) * (g (radSum x + 1) + g (radSum x - 1))) := by
  rw [radAvg_succ]
  simp only [radSum_cons, radVal, ite_true, Bool.false_eq_true, ite_false]
  rw [← radAvg_smul, ← radAvg_smul, ← radAvg_add]
  congr 1
  ext x
  have h1 : 1 + radSum x = radSum x + 1 := add_comm 1 (radSum x)
  have h2 : -1 + radSum x = radSum x - 1 := by ring
  rw [h1, h2]
  ring

private theorem radAvg_sq (N : ℕ) : radAvg (fun x : Fin N → Bool => (radSum x) ^ 2) = (N : ℝ) := by
  induction N with
  | zero =>
    unfold radAvg radSum
    simp
  | succ N ih =>
    rw [radAvg_step_even (fun s => s ^ 2)]
    have h : (fun x : Fin N → Bool => (1 / 2 : ℝ) * ((radSum x + 1) ^ 2 + (radSum x - 1) ^ 2)) =
        (fun x : Fin N → Bool => (radSum x) ^ 2 + 1) := by ext x; ring
    rw [h, radAvg_add, ih, radAvg_const, Nat.cast_succ]

private theorem radAvg_pow4 (N : ℕ) :
    radAvg (fun x : Fin N → Bool => (radSum x) ^ 4) = 3 * (N : ℝ) ^ 2 - 2 * (N : ℝ) := by
  induction N with
  | zero =>
    unfold radAvg radSum
    simp
  | succ N ih =>
    rw [radAvg_step_even (fun s => s ^ 4)]
    have h : (fun x : Fin N → Bool => (1 / 2 : ℝ) * ((radSum x + 1) ^ 4 + (radSum x - 1) ^ 4)) =
        (fun x : Fin N → Bool => ((radSum x) ^ 4 + 6 * (radSum x) ^ 2) + 1) := by ext x; ring
    rw [h, radAvg_add, radAvg_add, radAvg_smul, ih, radAvg_sq, radAvg_const, Nat.cast_succ]
    ring

private theorem radAvg_pow6_le (N : ℕ) :
    radAvg (fun x : Fin N → Bool => (radSum x) ^ 6) ≤ 15 * (N : ℝ) ^ 3 := by
  induction N with
  | zero =>
    unfold radAvg radSum
    simp
  | succ N ih =>
    rw [radAvg_step_even (fun s => s ^ 6)]
    have h : (fun x : Fin N → Bool => (1 / 2 : ℝ) * ((radSum x + 1) ^ 6 + (radSum x - 1) ^ 6)) =
        (fun x : Fin N → Bool =>
          (((radSum x) ^ 6 + 15 * (radSum x) ^ 4) + 15 * (radSum x) ^ 2) + 1) := by ext x; ring
    rw [h, radAvg_add, radAvg_add, radAvg_add, radAvg_smul, radAvg_smul,
      radAvg_pow4, radAvg_sq, radAvg_const, Nat.cast_succ]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hstep : 15 * (N : ℝ) ^ 3 + 15 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) + 15 * (N : ℝ) + 1 ≤
        15 * ((N : ℝ) + 1) ^ 3 := by
      have hdiff : 15 * ((N : ℝ) + 1) ^ 3 -
          (15 * (N : ℝ) ^ 3 + 15 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) + 15 * (N : ℝ) + 1) =
          60 * (N : ℝ) + 14 := by ring
      linarith
    linarith

private theorem radAvg_pow8_le (N : ℕ) :
    radAvg (fun x : Fin N → Bool => (radSum x) ^ 8) ≤ 105 * (N : ℝ) ^ 4 := by
  induction N with
  | zero =>
    unfold radAvg radSum
    simp
  | succ N ih =>
    rw [radAvg_step_even (fun s => s ^ 8)]
    have h : (fun x : Fin N → Bool => (1 / 2 : ℝ) * ((radSum x + 1) ^ 8 + (radSum x - 1) ^ 8)) =
        (fun x : Fin N → Bool =>
          ((((radSum x) ^ 8 + 28 * (radSum x) ^ 6) + 70 * (radSum x) ^ 4) +
            28 * (radSum x) ^ 2) + 1) := by ext x; ring
    rw [h, radAvg_add, radAvg_add, radAvg_add, radAvg_add,
      radAvg_smul, radAvg_smul, radAvg_smul, radAvg_pow4, radAvg_sq, radAvg_const, Nat.cast_succ]
    have h6 := radAvg_pow6_le N
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    have hstep : 105 * (N : ℝ) ^ 4 + 28 * (15 * (N : ℝ) ^ 3) +
        70 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) + 28 * (N : ℝ) + 1 ≤
        105 * ((N : ℝ) + 1) ^ 4 := by
      have hdiff : 105 * ((N : ℝ) + 1) ^ 4 -
          (105 * (N : ℝ) ^ 4 + 28 * (15 * (N : ℝ) ^ 3) +
            70 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) + 28 * (N : ℝ) + 1) =
          420 * (N : ℝ) ^ 2 + 532 * (N : ℝ) + 104 := by ring
      linarith
    linarith

/-- Exact probability that `N` fair `±1` Rademacher measurements deviate by at least `t`. -/
def radTailProb (N : ℕ) (t : ℝ) : ℝ :=
  radAvg (fun x : Fin N → Bool => if t ≤ |radSum x / (N : ℝ)| then 1 else 0)

private theorem radTailProb_bounds (N : ℕ) (t : ℝ) :
    0 ≤ radTailProb N t ∧ radTailProb N t ≤ 1 := by
  constructor
  · unfold radTailProb radAvg
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    split_ifs <;> norm_num
  · calc
      radTailProb N t
          ≤ radAvg (N := N) (fun _ => 1) := by
            unfold radTailProb radAvg
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
            split_ifs <;> norm_num
      _ = 1 := radAvg_const 1

/-- Fourth-moment Paley–Zygmund lower bound for the Rademacher tail probability:
whenever `N ≥ 8` and `N t² = 3/2`, `radTailProb N t ≥ 1 / 420`. -/
private theorem radTailProb_ge_inv_420 {N : ℕ} (hN : 8 ≤ N) {t : ℝ} (ht : 0 ≤ t)
    (hNt2 : (N : ℝ) * t ^ 2 = 3 / 2) :
    (1 / 420 : ℝ) ≤ radTailProb N t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let ind : (Fin N → Bool) → ℝ := fun x => if t ≤ |radSum x / (N : ℝ)| then 1 else 0
  have hsplit :
      radAvg (fun x : Fin N → Bool => (radSum x) ^ 4) ≤
        radAvg (fun x : Fin N → Bool => (radSum x) ^ 4 * ind x) + ((N : ℝ) * t) ^ 4 := by
    have hpt : ∀ x : Fin N → Bool,
        (radSum x) ^ 4 ≤ (radSum x) ^ 4 * ind x + ((N : ℝ) * t) ^ 4 := by
      intro x
      by_cases hx : t ≤ |radSum x / (N : ℝ)|
      · simp only [ind, hx, ite_true, mul_one]
        linarith [pow_nonneg (mul_nonneg hNpos.le ht) 4]
      · simp only [ind, hx, ite_false, mul_zero, zero_add]
        push Not at hx
        have habs : |radSum x| ≤ (N : ℝ) * t := by
          have h1 : |radSum x| / (N : ℝ) ≤ t := by
            rw [← abs_of_pos hNpos, ← abs_div]
            exact hx.le
          exact mul_comm t (N : ℝ) ▸ (div_le_iff₀ hNpos).mp h1
        have hsq : (radSum x) ^ 2 ≤ ((N : ℝ) * t) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (radSum x)]) habs
        have h4 : ((radSum x) ^ 2) ^ 2 ≤ (((N : ℝ) * t) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
        linarith
    calc
      radAvg (fun x : Fin N → Bool => (radSum x) ^ 4)
          ≤ radAvg (fun x : Fin N → Bool => (radSum x) ^ 4 * ind x + ((N : ℝ) * t) ^ 4) := by
            unfold radAvg
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = radAvg (fun x : Fin N → Bool => (radSum x) ^ 4 * ind x) + ((N : ℝ) * t) ^ 4 := by
            rw [radAvg_add, radAvg_const]
  have hCS :
      (radAvg (fun x : Fin N → Bool => (radSum x) ^ 4 * ind x)) ^ 2 ≤
        radAvg (fun x : Fin N → Bool => (radSum x) ^ 8) * radTailProb N t := by
    unfold radTailProb radAvg
    have hsumCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
      (fun x => (radSum x) ^ 4) (fun x => ind x)
    have hind_sq : ∀ x : Fin N → Bool, (ind x) ^ 2 = ind x := by
      intro x; simp only [ind]; split_ifs <;> norm_num
    have hpow8 : ∀ x : Fin N → Bool, ((radSum x) ^ 4) ^ 2 = (radSum x) ^ 8 := fun x => by ring
    simp_rw [hind_sq, hpow8] at hsumCS
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ N) ^ 2 := by positivity
    calc
      (((2 : ℝ)⁻¹ ^ N) * ∑ x : Fin N → Bool, (radSum x) ^ 4 * ind x) ^ 2
          = ((2 : ℝ)⁻¹ ^ N) ^ 2 * (∑ x : Fin N → Bool, (radSum x) ^ 4 * ind x) ^ 2 := by ring
      _ ≤ ((2 : ℝ)⁻¹ ^ N) ^ 2 *
            ((∑ x : Fin N → Bool, (radSum x) ^ 8) * ∑ x : Fin N → Bool, ind x) :=
            mul_le_mul_of_nonneg_left hsumCS hnonneg
      _ = (((2 : ℝ)⁻¹ ^ N) * ∑ x : Fin N → Bool, (radSum x) ^ 8) *
            (((2 : ℝ)⁻¹ ^ N) * ∑ x : Fin N → Bool, ind x) := by ring
  have hlow : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ radAvg (fun x : Fin N → Bool => (radSum x) ^ 4 * ind x) := by
    rw [radAvg_pow4] at hsplit
    have hNt4 : ((N : ℝ) * t) ^ 4 = (9 / 4 : ℝ) * (N : ℝ) ^ 2 := by
      calc ((N : ℝ) * t) ^ 4 = ((N : ℝ) * t ^ 2) ^ 2 * (N : ℝ) ^ 2 := by ring
        _ = (3 / 2 : ℝ) ^ 2 * (N : ℝ) ^ 2 := by rw [hNt2]
        _ = (9 / 4 : ℝ) * (N : ℝ) ^ 2 := by ring
    nlinarith
  have h8 := radAvg_pow8_le N
  have hp_nonneg : 0 ≤ radTailProb N t := (radTailProb_bounds N t).1
  have hsq_low : (1 / 4 : ℝ) * (N : ℝ) ^ 4 ≤
      105 * (N : ℝ) ^ 4 * radTailProb N t := by
    calc
      (1 / 4 : ℝ) * (N : ℝ) ^ 4
          = ((1 / 2 : ℝ) * (N : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (radAvg (fun x : Fin N → Bool => (radSum x) ^ 4 * ind x)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlow 2
      _ ≤ radAvg (fun x : Fin N → Bool => (radSum x) ^ 8) * radTailProb N t := hCS
      _ ≤ (105 * (N : ℝ) ^ 4) * radTailProb N t :=
            mul_le_mul_of_nonneg_right h8 hp_nonneg
  have hN4pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
  nlinarith

private theorem erratum_eqE10_abstract {Nq K Nshot : ℕ} {ε : ℝ}
    (hN8 : 8 ≤ Nshot) (hε0 : 0 < ε) (hε1 : ε < 1) (hNqpos : 0 < Nq)
    (hNt2 : (Nshot : ℝ) * (ε / (3 * (Nq : ℝ))) ^ 2 = 3 / 2)
    (hK9 : (9 : ℝ) ≤ (K : ℝ) / 420) :
    0 < ε ∧ ε < 1 ∧
      2 * (1 : ℝ) * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2)) <
        1 - (1 - radTailProb Nshot (ε / (3 * (Nq : ℝ)))) ^ K := by
  refine ⟨hε0, hε1, ?_⟩
  set p := radTailProb Nshot (ε / (3 * (Nq : ℝ)))
  have hNqR : (0 : ℝ) < (Nq : ℝ) := by exact_mod_cast hNqpos
  have hp_ge : (1 / 420 : ℝ) ≤ p :=
    radTailProb_ge_inv_420 hN8 (by positivity) hNt2
  have hp_le : p ≤ 1 := (radTailProb_bounds _ _).2
  have h1mp_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have h1mp_le : 1 - p ≤ Real.exp (-(1 / 420 : ℝ)) := by
    have hexp := Real.add_one_le_exp (-(1 / 420 : ℝ))
    linarith
  have hpow_le : (1 - p) ^ K ≤ Real.exp (-(K : ℝ) / 420) := by
    calc
      (1 - p) ^ K ≤ (Real.exp (-(1 / 420 : ℝ))) ^ K := pow_le_pow_left₀ h1mp_nonneg h1mp_le K
      _ = Real.exp ((K : ℝ) * (-(1 / 420 : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(K : ℝ) / 420) := by congr 1; ring
  have hpow_lt : Real.exp (-(K : ℝ) / 420) < 1 / 65 := by
    have hexp9 : (65 : ℝ) < Real.exp 9 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexpK : (65 : ℝ) < Real.exp ((K : ℝ) / 420) :=
      lt_of_lt_of_le hexp9 (Real.exp_le_exp.mpr hK9)
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 65) |>.mpr hexpK
  have h1mpK_gt : (64 / 65 : ℝ) < 1 - (1 - p) ^ K := by
    have hlt : (1 - p) ^ K < 1 / 65 := lt_of_le_of_lt hpow_le hpow_lt
    have hsub : (1 : ℝ) - 1 / 65 < 1 - (1 - p) ^ K := sub_lt_sub_left hlt 1
    exact lt_of_eq_of_lt (by norm_num) hsub
  have harg : -(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2) = -(3 / 4 : ℝ) := by
    have h : (Nshot : ℝ) * ε ^ 2 / (9 * (Nq : ℝ) ^ 2) = 3 / 2 := by
      have := hNt2
      field_simp [hNqR.ne'] at this ⊢
      linarith
    have hrel : -(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2) =
        -(1 / 2 : ℝ) * ((Nshot : ℝ) * ε ^ 2 / (9 * (Nq : ℝ) ^ 2)) := by ring
    rw [hrel, h]
    norm_num
  have hrhs_lt :
      2 * (1 : ℝ) * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2)) < 64 / 65 := by
    rw [harg, Real.exp_neg]
    have hexp34 : (65 / 32 : ℝ) < Real.exp (3 / 4) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hinv : (Real.exp (3 / 4))⁻¹ < 32 / 65 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 32 / 65)]
      linarith
    linarith
  exact lt_trans hrhs_lt h1mpK_gt

/-- **Confirmed Erratum `e001` (Counterexample to Appendix E.2, Eq. (E10))**:
Eq. (E10) claims that the probability that at least one Pauli expectation across `M` data points
violates Eq. (E7) (`|P̃_j - μ_j| ≤ ε / (3 N_q)`) is bounded by `2 M exp(-N_shot ε² / (18 N_q²))`,
omitting the union-bound factor `N_q²` (or `N_q² - 1` for non-identity Paulis).
For `M = 1`, `n_q = 6` (`N_q = 64`, `K = N_q² - 1 = 4095` independent non-identity Pauli
measurements on the maximally mixed state `ρ = I / 64`), `ε = 1/2 ∈ (0, 1)`, and
`N_shot = 54 · 64² = 221184`, the exact failure probability `1 - (1 - p)^K` strictly exceeds
`2 M exp(-N_shot ε² / (18 N_q²))`. -/
theorem erratum_eqE10_union_bound_counterexample :
    let nq : ℕ := 6
    let Nq : ℕ := 2 ^ nq
    let K : ℕ := Nq ^ 2 - 1
    let M : ℕ := 1
    let ε : ℝ := 1 / 2
    let Nshot : ℕ := 54 * Nq ^ 2
    0 < ε ∧ ε < 1 ∧
      2 * (M : ℝ) * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (18 * (Nq : ℝ) ^ 2)) <
        1 - (1 - radTailProb Nshot (ε / (3 * (Nq : ℝ)))) ^ K := by
  simpa only [Nat.cast_one] using
    erratum_eqE10_abstract (Nq := 2 ^ 6) (K := (2 ^ 6) ^ 2 - 1) (Nshot := 54 * (2 ^ 6) ^ 2)
      (ε := 1 / 2) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)

/-! ### Confirmed Erratum `e003`: Refutation of Appendix F.2 Eqs. (F8), (F9)⇒(F10), and (F11) -/

/-- **Confirmed Erratum `e003` (part 1 — Eq. (F8) drops cross terms)**:
Eq. (F8) claims `|‖c̃(x) - c̃(x')‖₂² - ‖c(x) - c(x')‖₂²| ≤ ‖c̃(x) - c(x)‖₂² + ‖c̃(x') - c(x')‖₂²`.
On `n_q = 1` (`N_q = 2`) with `c(x) = (1/2, 0, 0, 1/2)`, `c(x') = (1/2, 0, 0, -1/2)` (the exact
Pauli coordinates of `|0⟩⟨0|` and `|1⟩⟨1|`), and perturbations `c̃(x) = (1/2, 0, 0, 3/4)`,
`c̃(x') = c(x')`, the LHS is `9/16` while the RHS is `1/16`. -/
theorem erratum_eqF8_drops_cross_terms :
    let c : Fin 4 → ℝ := ![1 / 2, 0, 0, 1 / 2]
    let c' : Fin 4 → ℝ := ![1 / 2, 0, 0, -1 / 2]
    let ctilde : Fin 4 → ℝ := ![1 / 2, 0, 0, 3 / 4]
    let ctilde' : Fin 4 → ℝ := ![1 / 2, 0, 0, -1 / 2]
    (∑ a : Fin 4, (ctilde a - c a) ^ 2) + (∑ a : Fin 4, (ctilde' a - c' a) ^ 2) <
      |(∑ a : Fin 4, (ctilde a - ctilde' a) ^ 2) - (∑ a : Fin 4, (c a - c' a) ^ 2)| := by
  norm_num [Fin.sum_univ_four]

/-- **Confirmed Erratum `e003` (part 2 — Eq. (F9) does NOT imply Eq. (F10))**:
With `N_q = 2`, `L_f = 1`, `ε = 1/4`, `c(x) = (1/2, 0, 0, 1/2)`, `c(x') = (1/2, 0, 0, -1/2)`,
`c̃(x) = (1/2, 0, 0, 5/6)`, `c̃(x') = (1/2, 0, 0, -5/6)`, both vectors satisfy Eq. (F9)
`‖c̃ - c‖₂² = 1/9 < 1/8 = ε / (N_q L_f)`, yet Eq. (F10) `|Q̃ - Q| < ε / 2 = 1/8` fails for BOTH
the 1-Lipschitz linear map `f(u) = 1 - u` (`|Q̃ - Q| = 8/9 > 1/8`) AND the 1-Lipschitz
positive-definite Gaussian kernel `f(u) = exp(-u)` (`|exp(-25/18) - exp(-1/2)| > 1/4 > 1/8`). -/
theorem erratum_eqF9_not_implies_eqF10 :
    let Nq : ℝ := 2
    let Lf : ℝ := 1
    let ε : ℝ := 1 / 4
    let c : Fin 4 → ℝ := ![1 / 2, 0, 0, 1 / 2]
    let c' : Fin 4 → ℝ := ![1 / 2, 0, 0, -1 / 2]
    let ctilde : Fin 4 → ℝ := ![1 / 2, 0, 0, 5 / 6]
    let ctilde' : Fin 4 → ℝ := ![1 / 2, 0, 0, -5 / 6]
    let dExact : ℝ := (Nq / 4) * ∑ a : Fin 4, (c a - c' a) ^ 2
    let dEst : ℝ := (Nq / 4) * ∑ a : Fin 4, (ctilde a - ctilde' a) ^ 2
    (∑ a : Fin 4, (ctilde a - c a) ^ 2) < ε / (Nq * Lf) ∧
    (∑ a : Fin 4, (ctilde' a - c' a) ^ 2) < ε / (Nq * Lf) ∧
    ε / 2 < |(1 - dEst) - (1 - dExact)| ∧
    ε / 2 < |Real.exp (-dEst) - Real.exp (-dExact)| := by
  intro Nq Lf ε c c' ctilde ctilde' dExact dEst
  have hdE : dExact = 1 / 2 := by norm_num [dExact, Nq, c, c', Fin.sum_univ_four]
  have hdT : dEst = 25 / 18 := by norm_num [dEst, Nq, ctilde, ctilde', Fin.sum_univ_four]
  refine ⟨by norm_num [Nq, Lf, ε, c, ctilde, Fin.sum_univ_four],
    by norm_num [Nq, Lf, ε, c', ctilde', Fin.sum_univ_four],
    by rw [hdE, hdT]; norm_num [ε], ?_⟩
  rw [hdE, hdT]
  -- Lower bound exp(-1/2) > 1/2 and upper bound exp(-25/18) < 1/3, so diff > 1/6 > 1/8.
  have hlo : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      have hle := (abs_le.mp h).2
      norm_num at hle
      linarith
    rw [Real.exp_neg]
    exact (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).mpr (by linarith)
  have hhi : Real.exp (-(25 / 18 : ℝ)) < 1 / 3 := by
    have h1 : (3 : ℝ) < Real.exp (25 / 18 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 18) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 3)).mpr (by linarith)
  have hdiff : (1 / 6 : ℝ) < Real.exp (-(1 / 2 : ℝ)) - Real.exp (-(25 / 18 : ℝ)) := by linarith
  have habs : Real.exp (-(1 / 2 : ℝ)) - Real.exp (-(25 / 18 : ℝ)) ≤
      |Real.exp (-(25 / 18 : ℝ)) - Real.exp (-(1 / 2 : ℝ))| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  norm_num [ε]
  linarith

/-- **Confirmed Erratum `e003` (part 3 — Eq. (F11) misapplies Hoeffding to a positive-mean sum of
squares)**: for the maximally mixed state `ρ = I / N_q` (`n_q ≥ 1`) where each non-identity Pauli
is estimated from `N_shot ≥ 1` fair `±1` measurements (and `P̃_I = 1` is exact), the expected
squared Euclidean error `E[‖c̃ - c‖₂²]` equals `(N_q² - 1) / (N_q² N_shot) > 0`, NOT `0`. -/
theorem erratum_eqF11_nonzero_mean_sq (nq Nshot : ℕ) (hnq : 1 ≤ nq) (hN : 0 < Nshot) :
    let Nq : ℕ := 2 ^ nq
    let K : ℕ := Nq ^ 2 - 1
    (∑ _j : Fin K, radAvg (fun x : Fin Nshot → Bool => (radSum x / ((Nshot : ℝ) * (Nq : ℝ))) ^ 2)) =
      ((Nq ^ 2 - 1 : ℕ) : ℝ) / ((Nq : ℝ) ^ 2 * (Nshot : ℝ)) ∧
    0 < ((Nq ^ 2 - 1 : ℕ) : ℝ) / ((Nq : ℝ) ^ 2 * (Nshot : ℝ)) := by
  intro Nq K
  have hNpos : (0 : ℝ) < (Nshot : ℝ) := by exact_mod_cast hN
  have hNq_ge2 : 2 ≤ Nq := by
    have : 2 ^ 1 ≤ 2 ^ nq := Nat.pow_le_pow_right (by decide) hnq
    simpa [Nq] using this
  have hNqpos : (0 : ℝ) < (Nq : ℝ) := by exact_mod_cast (by omega : 0 < Nq)
  have hKpos : 0 < Nq ^ 2 - 1 := by
    have h4 : 4 ≤ Nq ^ 2 := by nlinarith
    omega
  have hterm : radAvg (fun x : Fin Nshot → Bool => (radSum x / ((Nshot : ℝ) * (Nq : ℝ))) ^ 2) =
      1 / ((Nq : ℝ) ^ 2 * (Nshot : ℝ)) := by
    have hfun : (fun x : Fin Nshot → Bool => (radSum x / ((Nshot : ℝ) * (Nq : ℝ))) ^ 2) =
        (fun x : Fin Nshot → Bool => (1 / ((Nshot : ℝ) * (Nq : ℝ)) ^ 2) * (radSum x) ^ 2) := by
      ext x; ring
    rw [hfun, radAvg_smul, radAvg_sq]
    field_simp [hNpos.ne', hNqpos.ne']
  constructor
  · simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]
    ring
  · have hKreal : (0 : ℝ) < ((Nq ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hKpos
    positivity

/-! ### Repaired Two-Experiment Theorem 3 (repairing Eqs. (36)–(38) & (F6)–(F20)) -/

/-- **Repaired perturbation inequality replacing Eq. (F8)**:
if `‖c̃(x) - c(x)‖₂ ≤ η` and `‖c̃(x') - c(x')‖₂ ≤ η` (with `0 ≤ η`), then the error in the
squared Hilbert–Schmidt distance `(N_q / 4) ‖c̃(x) - c̃(x')‖₂²` satisfies
`|d̃_HS² - d_HS²| ≤ √(2 N_q) η + N_q η²`. -/
theorem rdmDistanceSq_perturbation_bound {n : ℕ} (q : Finset (Fin n))
    (Φ : MState (Reg n) → MState (Reg n)) (ρ σ : MState (Reg n))
    (ctildeρ ctildeσ : (Fin q.card → Fin 4) → ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hρ : ∑ a : Fin q.card → Fin 4, (ctildeρ a - pauliCoord q Φ ρ a) ^ 2 ≤ η ^ 2)
    (hσ : ∑ a : Fin q.card → Fin 4, (ctildeσ a - pauliCoord q Φ σ a) ^ 2 ≤ η ^ 2) :
    |((subsystemDim q : ℝ) / 4) * (∑ a, (ctildeρ a - ctildeσ a) ^ 2) -
        rdmDistanceSq q Φ ρ σ| ≤
      Real.sqrt (2 * (subsystemDim q : ℝ)) * η + (subsystemDim q : ℝ) * η ^ 2 := by
  have hNpos : (0 : ℝ) < (subsystemDim q : ℝ) := subsystemDim_real_pos q
  rw [rdmDistanceSq_eq_pauliCoord]
  let u : (Fin q.card → Fin 4) → ℝ := fun a => pauliCoord q Φ ρ a - pauliCoord q Φ σ a
  let δ : (Fin q.card → Fin 4) → ℝ :=
    fun a => (ctildeρ a - pauliCoord q Φ ρ a) - (ctildeσ a - pauliCoord q Φ σ a)
  have hu_sq : ∑ a, (u a) ^ 2 ≤ 2 / (subsystemDim q : ℝ) := by
    have hd := (rdmDistanceSq_bounds q Φ ρ σ).2
    rw [rdmDistanceSq_eq_pauliCoord] at hd
    have hmul := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 4 / (subsystemDim q : ℝ))
    have hl : (4 / (subsystemDim q : ℝ)) * (((subsystemDim q : ℝ) / 4) * ∑ a, (u a) ^ 2) =
        ∑ a, (u a) ^ 2 := by field_simp [hNpos.ne']
    have hr : (4 / (subsystemDim q : ℝ)) * (1 / 2 : ℝ) = 2 / (subsystemDim q : ℝ) := by ring
    linarith
  have hδ_sq : ∑ a, (δ a) ^ 2 ≤ 4 * η ^ 2 := by
    have h2 : ∑ a, (δ a) ^ 2 ≤
        2 * (∑ a, (ctildeρ a - pauliCoord q Φ ρ a) ^ 2 +
              ∑ a, (ctildeσ a - pauliCoord q Φ σ a) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      simp only [δ]
      nlinarith [sq_nonneg ((ctildeρ a - pauliCoord q Φ ρ a) + (ctildeσ a - pauliCoord q Φ σ a))]
    linarith
  have hCS : |∑ a, u a * δ a| ≤ Real.sqrt (2 / (subsystemDim q : ℝ)) * (2 * η) := by
    have hsqCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q.card → Fin 4)) u δ
    have hrhs_sq : (∑ a, (u a) ^ 2) * (∑ a, (δ a) ^ 2) ≤
        (Real.sqrt (2 / (subsystemDim q : ℝ)) * (2 * η)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (subsystemDim q : ℝ))]
      have h1 : (∑ a, (u a) ^ 2) * (∑ a, (δ a) ^ 2) ≤
          (2 / (subsystemDim q : ℝ)) * (4 * η ^ 2) :=
        mul_le_mul hu_sq hδ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      linarith
    have hcomb : (∑ a, u a * δ a) ^ 2 ≤ (Real.sqrt (2 / (subsystemDim q : ℝ)) * (2 * η)) ^ 2 :=
      hsqCS.trans hrhs_sq
    rw [← sq_abs] at hcomb
    exact le_of_sq_le_sq hcomb (by positivity)
  have hdiff_eq :
      ((subsystemDim q : ℝ) / 4) * (∑ a, (ctildeρ a - ctildeσ a) ^ 2) -
        ((subsystemDim q : ℝ) / 4) * (∑ a, (u a) ^ 2) =
      ((subsystemDim q : ℝ) / 4) * (2 * (∑ a, u a * δ a) + ∑ a, (δ a) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [u, δ]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (subsystemDim q : ℝ) / 4)]
  calc
    ((subsystemDim q : ℝ) / 4) * |2 * (∑ a, u a * δ a) + ∑ a, (δ a) ^ 2|
        ≤ ((subsystemDim q : ℝ) / 4) * (2 * |∑ a, u a * δ a| + ∑ a, (δ a) ^ 2) := by
          gcongr
          have h1 := abs_add_le (2 * ∑ a, u a * δ a) (∑ a, (δ a) ^ 2)
          have h2 : |∑ a, (δ a) ^ 2| = ∑ a, (δ a) ^ 2 :=
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h2] at h1
          exact h1
    _ ≤ ((subsystemDim q : ℝ) / 4) *
          (2 * (Real.sqrt (2 / (subsystemDim q : ℝ)) * (2 * η)) + 4 * η ^ 2) := by
          gcongr
    _ = Real.sqrt (2 * (subsystemDim q : ℝ)) * η + (subsystemDim q : ℝ) * η ^ 2 := by
          have hsqrt : (subsystemDim q : ℝ) * Real.sqrt (2 / (subsystemDim q : ℝ)) =
              Real.sqrt (2 * (subsystemDim q : ℝ)) := by
            rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hspos : Real.sqrt (subsystemDim q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
            field_simp [hspos]
            exact (Real.sq_sqrt hNpos.le).symm
          calc
            ((subsystemDim q : ℝ) / 4) *
                (2 * (Real.sqrt (2 / (subsystemDim q : ℝ)) * (2 * η)) + 4 * η ^ 2)
                = ((subsystemDim q : ℝ) * Real.sqrt (2 / (subsystemDim q : ℝ))) * η +
                    (subsystemDim q : ℝ) * η ^ 2 := by ring
            _ = Real.sqrt (2 * (subsystemDim q : ℝ)) * η + (subsystemDim q : ℝ) * η ^ 2 := by
                  rw [hsqrt]

/-- **Repaired Experiment 1 (quantum shot-noise bound for RQF, replacing Eqs. (F8)–(F17))**:
if `f` is `L_f`-Lipschitz (`L_f > 0`) and `0 < ε ≤ L_f`, then estimating each of the `M · N_q²`
Pauli expectations from `N_shot` independent `[-1, 1]` shots gives
`ℙ_shot(∃ i j, ε/2 ≤ |Q̃(x_i, x_j) - Q(x_i, x_j)|) ≤ 2 M N_q² exp(-N_shot ε² / (72 N_q L_f²))`,
which is `≤ δ/2` whenever `N_shot ≥ (72 N_q L_f² / ε²) log(4 M N_q² / δ)`. -/
theorem rqf_shot_error_bound_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M Nshot : ℕ} (hNshot : 0 < Nshot)
    (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : Fin M → MState (Reg n))
    (f : ℝ → ℝ) {Lf : ℝ} (hLf : 0 < Lf) (hLip : ∀ u v, |f u - f v| ≤ Lf * |u - v|)
    (X : Fin M → (Fin q.card → Fin 4) → Fin Nshot → Ω → ℝ)
    (hIndep : ∀ i a, iIndepFun (X i a) μ)
    (hMeas : ∀ i a r, AEMeasurable (X i a r) μ)
    (hBound : ∀ i a r, ∀ᵐ ω ∂μ, X i a r ω ∈ Set.Icc (-1 : ℝ) 1)
    (hMean : ∀ i a r, ∫ ω, X i a r ω ∂μ = liftedPauliExpectation q Φ (ρ i) a)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεLf : ε ≤ Lf) (hδ : 0 < δ) :
    let ctilde : Fin M → Ω → (Fin q.card → Fin 4) → ℝ :=
      fun i ω a => ((1 / (Nshot : ℝ)) * ∑ r : Fin Nshot, X i a r ω) / (subsystemDim q : ℝ)
    let Qtilde : Fin M → Fin M → Ω → ℝ :=
      fun i j ω => f (((subsystemDim q : ℝ) / 4) * ∑ a, (ctilde i ω a - ctilde j ω a) ^ 2)
    μ.real {ω | ∃ i j : Fin M, ε / 2 ≤ |Qtilde i j ω - f (rdmDistanceSq q Φ (ρ i) (ρ j))|} ≤
      2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
        Real.exp (-(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) ∧
    (((72 * (subsystemDim q : ℝ) * Lf ^ 2 / ε ^ 2) *
        Real.log (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) ≤ (Nshot : ℝ)) →
      μ.real {ω | ∃ i j : Fin M, ε / 2 ≤ |Qtilde i j ω - f (rdmDistanceSq q Φ (ρ i) (ρ j))|} ≤
        δ / 2) := by
  intro ctilde Qtilde
  have hNpos : (0 : ℝ) < (subsystemDim q : ℝ) := subsystemDim_real_pos q
  let η : ℝ := ε / (6 * Lf * Real.sqrt (subsystemDim q : ℝ))
  have hη_pos : 0 < η := by positivity
  let Bad : Fin M × (Fin q.card → Fin 4) → Set Ω :=
    fun p => {ω | η ≤ |(1 / (Nshot : ℝ)) * (∑ r : Fin Nshot, X p.1 p.2 r ω) -
        liftedPauliExpectation q Φ (ρ p.1) p.2|}
  have hSub :
      {ω | ∃ i j : Fin M, ε / 2 ≤ |Qtilde i j ω - f (rdmDistanceSq q Φ (ρ i) (ρ j))|} ⊆
        ⋃ p : Fin M × (Fin q.card → Fin 4), Bad p := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Bad, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    rcases hω with ⟨i, j, hij⟩
    have hvec : ∀ k : Fin M, ∑ a : Fin q.card → Fin 4,
        (ctilde k ω a - pauliCoord q Φ (ρ k) a) ^ 2 ≤ η ^ 2 := by
      intro k
      have hcard : (Fintype.card (Fin q.card → Fin 4) : ℝ) = (subsystemDim q : ℝ) ^ 2 := by
        simp only [Fintype.card_fun, Fintype.card_fin, subsystemDim]
        have h4 : (4 : ℕ) ^ q.card = (2 ^ q.card) ^ 2 := by
          calc (4 : ℕ) ^ q.card = (2 ^ 2) ^ q.card := by norm_num
            _ = 2 ^ (2 * q.card) := by rw [← pow_mul]
            _ = 2 ^ (q.card * 2) := by rw [mul_comm]
            _ = (2 ^ q.card) ^ 2 := by rw [pow_mul]
        exact_mod_cast h4
      calc
        ∑ a : Fin q.card → Fin 4, (ctilde k ω a - pauliCoord q Φ (ρ k) a) ^ 2
            = ∑ a : Fin q.card → Fin 4,
                (((1 / (Nshot : ℝ)) * ∑ r : Fin Nshot, X k a r ω) -
                  liftedPauliExpectation q Φ (ρ k) a) ^ 2 / (subsystemDim q : ℝ) ^ 2 := by
              apply Finset.sum_congr rfl; intro a _
              simp only [ctilde, pauliCoord]
              rw [← sub_div, div_pow]
        _ ≤ ∑ _a : Fin q.card → Fin 4, (η ^ 2 / (subsystemDim q : ℝ) ^ 2) := by
              apply Finset.sum_le_sum; intro a _
              apply div_le_div_of_nonneg_right _ (by positivity)
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (((1 / (Nshot : ℝ)) * ∑ r, X k a r ω) -
                liftedPauliExpectation q Φ (ρ k) a)]) (hnot (k, a)).le
        _ = (Fintype.card (Fin q.card → Fin 4) : ℝ) * (η ^ 2 / (subsystemDim q : ℝ) ^ 2) := by simp
        _ = η ^ 2 := by rw [hcard]; field_simp [hNpos.ne']
    have hpert := rdmDistanceSq_perturbation_bound q Φ (ρ i) (ρ j) (ctilde i ω) (ctilde j ω)
      hη_pos.le (hvec i) (hvec j)
    have hLip_ij := hLip (((subsystemDim q : ℝ) / 4) * ∑ a, (ctilde i ω a - ctilde j ω a) ^ 2)
      (rdmDistanceSq q Φ (ρ i) (ρ j))
    have hbound : |Qtilde i j ω - f (rdmDistanceSq q Φ (ρ i) (ρ j))| ≤
        Lf * (Real.sqrt (2 * (subsystemDim q : ℝ)) * η + (subsystemDim q : ℝ) * η ^ 2) :=
      hLip_ij.trans (mul_le_mul_of_nonneg_left hpert hLf.le)
    have hsqrt2 : Real.sqrt (2 * (subsystemDim q : ℝ)) =
        Real.sqrt 2 * Real.sqrt (subsystemDim q : ℝ) :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (subsystemDim q : ℝ)
    have hspos : Real.sqrt (subsystemDim q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsimpl :
        Lf * (Real.sqrt (2 * (subsystemDim q : ℝ)) * η + (subsystemDim q : ℝ) * η ^ 2) =
        (Real.sqrt 2 / 6) * ε + (ε / (36 * Lf)) * ε := by
      rw [hsqrt2]
      simp only [η]
      have hsq : Real.sqrt (subsystemDim q : ℝ) ^ 2 = (subsystemDim q : ℝ) := Real.sq_sqrt hNpos.le
      field_simp [hLf.ne', hspos]
      rw [hsq]
      ring
    have hlt : (Real.sqrt 2 / 6) * ε + (ε / (36 * Lf)) * ε < ε / 2 := by
      have hs2 : Real.sqrt 2 < 3 / 2 := by
        have h : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
        exact (Real.sqrt_lt' (by norm_num)).mpr h
      have hratio : ε / (36 * Lf) ≤ 1 / 36 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    exact not_lt_of_ge hij (lt_of_le_of_lt (hbound.trans_eq hsimpl) hlt)
  have hEach : ∀ p : Fin M × (Fin q.card → Fin 4),
      μ.real (Bad p) ≤
        2 * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) := by
    intro p
    have h := hoeffding_two_sided_avg_Icc hNshot (X p.1 p.2) (hIndep p.1 p.2)
      (hMeas p.1 p.2) (hBound p.1 p.2) (hMean p.1 p.2) hη_pos.le
    refine h.trans_eq ?_
    congr 2
    simp only [η]
    have hsq : Real.sqrt (subsystemDim q : ℝ) ^ 2 = (subsystemDim q : ℝ) := Real.sq_sqrt hNpos.le
    have hspos : Real.sqrt (subsystemDim q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hLf.ne', hspos, hNpos.ne']
    rw [hsq]
    ring
  have hcard : (Fintype.card (Fin M × (Fin q.card → Fin 4)) : ℝ) =
      (M : ℝ) * (subsystemDim q : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, subsystemDim]
    congr 1
    have h4 : (4 : ℕ) ^ q.card = (2 ^ q.card) ^ 2 := by
      calc (4 : ℕ) ^ q.card = (2 ^ 2) ^ q.card := by norm_num
        _ = 2 ^ (2 * q.card) := by rw [← pow_mul]
        _ = 2 ^ (q.card * 2) := by rw [mul_comm]
        _ = (2 ^ q.card) ^ 2 := by rw [pow_mul]
    exact_mod_cast h4
  have hTail :
      μ.real {ω | ∃ i j : Fin M, ε / 2 ≤ |Qtilde i j ω - f (rdmDistanceSq q Φ (ρ i) (ρ j))|} ≤
      2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
        Real.exp (-(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) := by
    calc
      _ ≤ μ.real (⋃ p ∈ (Finset.univ : Finset (Fin M × (Fin q.card → Fin 4))), Bad p) := by
            refine measureReal_mono (fun ω hω => ?_) (measure_ne_top μ _)
            rcases Set.mem_iUnion.mp (hSub hω) with ⟨p, hp⟩
            exact Set.mem_biUnion (Finset.mem_univ p) hp
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin M × (Fin q.card → Fin 4))), μ.real (Bad p) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M × (Fin q.card → Fin 4))),
            (2 * Real.exp (-(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2))) :=
            Finset.sum_le_sum fun p _ => hEach p
      _ = 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
            Real.exp (-(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            ring
  refine ⟨hTail, ?_⟩
  intro hShot
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · refine hTail.trans ?_
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    linarith
  · refine hTail.trans ?_
    have hCpos : (0 : ℝ) < 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 := by positivity
    have hRatioPos : (0 : ℝ) < 4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ := by positivity
    have hexp :
        -(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2) ≤
          -Real.log (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) := by
      have hmul := mul_le_mul_of_nonneg_left hShot
        (by positivity : (0 : ℝ) ≤ ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2))
      have hcancel :
          (ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) *
            ((72 * (subsystemDim q : ℝ) * Lf ^ 2 / ε ^ 2) *
              Real.log (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ)) =
          Real.log (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) := by
        field_simp [hNpos.ne', hLf.ne', hε0.ne']
      rw [hcancel] at hmul
      have hr : (ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) * (Nshot : ℝ) =
          (Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2) := by ring
      have hneg : -(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2) =
          -((Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2)) := by ring
      rw [hneg]
      linarith
    calc
      2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
          Real.exp (-(Nshot : ℝ) * ε ^ 2 / (72 * (subsystemDim q : ℝ) * Lf ^ 2))
          ≤ 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
              Real.exp (-Real.log (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ)) := by
            gcongr
      _ = 2 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 *
            (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hRatioPos]
      _ = δ / 2 := by field_simp [hCpos.ne', hδ.ne']; ring

/-- **Repaired Experiment 2 (finite-dataset RQF frequency-sampling bound)**:
for ANY fixed coordinate vectors `cs : Fin M → (Fin k → Fin 4) → ℝ` and `K ≥ 1` (`D = 2K`)
independent frequency draws `ω_1, ..., ω_K` whose cosine expectation equals `F(b)`,
`ℙ_freq(∃ i j, ε/2 ≤ |rqfKernel ωs (cs i) (cs j) - F(cs i - cs j)|) ≤ 2 M² exp(-K ε² / 8)`,
which is `≤ δ/2` whenever `D = 2K ≥ (16 / ε²) log(4 M² / δ)`. -/
theorem rqf_freq_error_bound_finite {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {k M K : ℕ} (hK : 0 < K)
    (F : ((Fin k → Fin 4) → ℝ) → ℝ)
    (ωs : Fin K → Ω → ((Fin k → Fin 4) → ℝ))
    (hIndep : iIndepFun ωs ν)
    (hMeas : ∀ r, AEMeasurable (ωs r) ν)
    (hBochner : ∀ r b, ∫ ω, Real.cos (pauliDot (ωs r ω) b) ∂ν = F b)
    (cs : Fin M → (Fin k → Fin 4) → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ : 0 < δ) :
    ν.real {ω | ∃ i j : Fin M,
        ε / 2 ≤ |rqfKernel (fun r => ωs r ω) (cs i) (cs j) -
                  F (fun a => cs i a - cs j a)|} ≤
      2 * (M : ℝ) ^ 2 * Real.exp (-((2 * K : ℕ) : ℝ) * ε ^ 2 / 16) ∧
    (((16 / ε ^ 2) * Real.log (4 * (M : ℝ) ^ 2 / δ) ≤ ((2 * K : ℕ) : ℝ)) →
      ν.real {ω | ∃ i j : Fin M,
        ε / 2 ≤ |rqfKernel (fun r => ωs r ω) (cs i) (cs j) -
                  F (fun a => cs i a - cs j a)|} ≤ δ / 2) := by
  let Bad : Fin M × Fin M → Set Ω :=
    fun p => {ω | ε / 2 ≤ |rqfKernel (fun r => ωs r ω) (cs p.1) (cs p.2) -
        F (fun a => cs p.1 a - cs p.2 a)|}
  have hEach : ∀ p : Fin M × Fin M,
      ν.real (Bad p) ≤ 2 * Real.exp (-((2 * K : ℕ) : ℝ) * ε ^ 2 / 16) := by
    intro p
    let b : (Fin k → Fin 4) → ℝ := fun a => cs p.1 a - cs p.2 a
    let Y : Fin K → Ω → ℝ := fun r ω => Real.cos (pauliDot (ωs r ω) b)
    have hφ : Measurable (fun v : (Fin k → Fin 4) → ℝ => Real.cos (pauliDot v b)) := by
      have hdot : Measurable (fun v : (Fin k → Fin 4) → ℝ => pauliDot v b) := by
        unfold pauliDot
        exact Finset.measurable_sum _ fun a _ =>
          (measurable_pi_apply (X := fun _ : Fin k → Fin 4 => ℝ) a).mul_const (b a)
      exact Real.continuous_cos.measurable.comp hdot
    have hYindep : iIndepFun Y ν := hIndep.comp (fun _ v => Real.cos (pauliDot v b)) (fun _ => hφ)
    have hYmeas : ∀ r, AEMeasurable (Y r) ν := fun r => hφ.comp_aemeasurable (hMeas r)
    have hYbnd : ∀ r, ∀ᵐ ω ∂ν, Y r ω ∈ Set.Icc (-1 : ℝ) 1 := fun r =>
      ae_of_all _ fun ω => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hYmean : ∀ r, ∫ ω, Y r ω ∂ν = F b := fun r => hBochner r b
    have h := hoeffding_two_sided_avg_Icc hK Y hYindep hYmeas hYbnd hYmean (by positivity : 0 ≤ ε / 2)
    have hset : Bad p = {ω | ε / 2 ≤ |(1 / (K : ℝ)) * (∑ r : Fin K, Y r ω) - F b|} := by
      ext ω
      simp only [Bad, Y, b, Set.mem_ofPred_eq, rqfKernel_eq_avg_cos_diff]
    rw [hset]
    refine h.trans_eq ?_
    congr 2
    push_cast
    ring
  have hTail :
      ν.real {ω | ∃ i j : Fin M,
        ε / 2 ≤ |rqfKernel (fun r => ωs r ω) (cs i) (cs j) -
                  F (fun a => cs i a - cs j a)|} ≤
      2 * (M : ℝ) ^ 2 * Real.exp (-((2 * K : ℕ) : ℝ) * ε ^ 2 / 16) := by
    calc
      _ ≤ ν.real (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), Bad p) := by
            refine measureReal_mono (fun ω ⟨i, j, hij⟩ => ?_) (measure_ne_top ν _)
            exact Set.mem_biUnion (Finset.mem_univ (i, j)) hij
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)), ν.real (Bad p) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M × Fin M)),
            (2 * Real.exp (-((2 * K : ℕ) : ℝ) * ε ^ 2 / 16)) :=
            Finset.sum_le_sum fun p _ => hEach p
      _ = 2 * (M : ℝ) ^ 2 * Real.exp (-((2 * K : ℕ) : ℝ) * ε ^ 2 / 16) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]
            ring
  refine ⟨hTail, ?_⟩
  intro hD
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · refine hTail.trans ?_
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    linarith
  · refine hTail.trans ?_
    have hM2pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    have hRatioPos : (0 : ℝ) < 4 * (M : ℝ) ^ 2 / δ := by positivity
    have hexp :
        -((2 * K : ℕ) : ℝ) * ε ^ 2 / 16 ≤ -Real.log (4 * (M : ℝ) ^ 2 / δ) := by
      have hmul := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ ε ^ 2 / 16)
      have hcancel : (ε ^ 2 / 16) * ((16 / ε ^ 2) * Real.log (4 * (M : ℝ) ^ 2 / δ)) =
          Real.log (4 * (M : ℝ) ^ 2 / δ) := by field_simp [hε0.ne']
      rw [hcancel] at hmul
      have hr : (ε ^ 2 / 16) * ((2 * K : ℕ) : ℝ) = ((2 * K : ℕ) : ℝ) * ε ^ 2 / 16 := by ring
      have hneg : -((2 * K : ℕ) : ℝ) * ε ^ 2 / 16 = -(((2 * K : ℕ) : ℝ) * ε ^ 2 / 16) := by ring
      rw [hneg]
      linarith
    calc
      2 * (M : ℝ) ^ 2 * Real.exp (-((2 * K : ℕ) : ℝ) * ε ^ 2 / 16)
          ≤ 2 * (M : ℝ) ^ 2 * Real.exp (-Real.log (4 * (M : ℝ) ^ 2 / δ)) := by gcongr
      _ = 2 * (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hRatioPos]
      _ = δ / 2 := by field_simp [hM2pos.ne', hδ.ne']; ring

/-- **Appendix F.2, Eq. (F15) → Eq. (F19) / Theorem 3 Eq. (38) algebraic implication**:
under Sutherland–Schneider's uniform RFF tail bound on `diam(X_c) ≤ 2` with the corrected
second-moment parameter `σ_p² = E[ωᵀ ω] > 0` (note Theorem 3 prints `σ_p` without the square),
choosing `D ≥ 32(N_q² + 2)/ε² · log(2112 σ_p² / (ε² δ))` makes the uniform tail bound `≤ δ / 2`. -/
theorem rqf_uniform_dim_algebra (Nq : ℕ) {σpSq ε δ D : ℝ}
    (hσ : 0 < σpSq) (hε : 0 < ε) (hδ : 0 < δ)
    (hD : (32 * ((Nq : ℝ) ^ 2 + 2) / ε ^ 2) * Real.log (2112 * σpSq / (ε ^ 2 * δ)) ≤ D) :
    1056 * (σpSq / ε ^ 2) * Real.exp (-D * ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2))) ≤ δ / 2 := by
  have hden : (0 : ℝ) < 32 * ((Nq : ℝ) ^ 2 + 2) := by positivity
  have hRatio : (0 : ℝ) < 2112 * σpSq / (ε ^ 2 * δ) := by positivity
  have hexp : -D * ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2)) ≤
      -Real.log (2112 * σpSq / (ε ^ 2 * δ)) := by
    have hmul := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2)))
    have hcancel : (ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2))) *
        ((32 * ((Nq : ℝ) ^ 2 + 2) / ε ^ 2) * Real.log (2112 * σpSq / (ε ^ 2 * δ))) =
        Real.log (2112 * σpSq / (ε ^ 2 * δ)) := by
      field_simp [hden.ne', hε.ne']
    rw [hcancel] at hmul
    have hr : (ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2))) * D = D * ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2)) := by
      ring
    have hneg : -D * ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2)) =
        -(D * ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2))) := by ring
    rw [hneg]
    linarith
  calc
    1056 * (σpSq / ε ^ 2) * Real.exp (-D * ε ^ 2 / (32 * ((Nq : ℝ) ^ 2 + 2)))
        ≤ 1056 * (σpSq / ε ^ 2) * Real.exp (-Real.log (2112 * σpSq / (ε ^ 2 * δ))) := by
          gcongr
    _ = 1056 * (σpSq / ε ^ 2) * (2112 * σpSq / (ε ^ 2 * δ))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hRatio]
    _ = δ / 2 := by
          field_simp [hσ.ne', hε.ne', hδ.ne']
          ring

/-- **Repaired Two-Experiment Theorem 3 (arXiv:2209.01958v1, Eq. (36) & Appendix F.2)**:
on the product probability space `ν_shot.prod ν_freq` combining independent quantum shot sampling
(Experiment 1) and independent RQF frequency sampling (Experiment 2), the triangle inequality
Eq. (F6) and Fubini conditioning yield
`ℙ_{shot × freq}(∃ i j, ε ≤ |z(x_i)ᵀ z(x_j) - f(d_HS²(ρ^(q)(x_i), ρ^(q)(x_j)))|) ≤ δ`
whenever `N_shot ≥ (72 N_q L_f² / ε²) log(4 M N_q² / δ)` and `D = 2K ≥ (16 / ε²) log(4 M² / δ)`. -/
theorem thm3_two_experiment_repaired {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {n M Nshot K : ℕ} (hNshot : 0 < Nshot) (hK : 0 < K)
    (q : Finset (Fin n)) (Φ : MState (Reg n) → MState (Reg n))
    (ρ : Fin M → MState (Reg n))
    (f : ℝ → ℝ) {Lf : ℝ} (hLf : 0 < Lf) (hLip : ∀ u v, |f u - f v| ≤ Lf * |u - v|)
    (X : Fin M → (Fin q.card → Fin 4) → Fin Nshot → Ω₁ → ℝ)
    (hXIndep : ∀ i a, iIndepFun (X i a) μ₁)
    (hXMeas : ∀ i a r, Measurable (X i a r))
    (hXBound : ∀ i a r, ∀ᵐ ω₁ ∂μ₁, X i a r ω₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hXMean : ∀ i a r, ∫ ω₁, X i a r ω₁ ∂μ₁ = liftedPauliExpectation q Φ (ρ i) a)
    (ωs : Fin K → Ω₂ → ((Fin q.card → Fin 4) → ℝ))
    (hωIndep : iIndepFun ωs μ₂)
    (hωMeas : ∀ r, Measurable (ωs r))
    (hBochner : ∀ r b,
      ∫ ω₂, Real.cos (pauliDot (ωs r ω₂) b) ∂μ₂ =
        f (((subsystemDim q : ℝ) / 4) * ∑ a, (b a) ^ 2))
    {ε δ : ℝ} (hε0 : 0 < ε) (hεLf : ε ≤ Lf) (hδ : 0 < δ)
    (hShot : (72 * (subsystemDim q : ℝ) * Lf ^ 2 / ε ^ 2) *
        Real.log (4 * (M : ℝ) * (subsystemDim q : ℝ) ^ 2 / δ) ≤ (Nshot : ℝ))
    (hDim : (16 / ε ^ 2) * Real.log (4 * (M : ℝ) ^ 2 / δ) ≤ ((2 * K : ℕ) : ℝ)) :
    let ctilde : Fin M → Ω₁ → (Fin q.card → Fin 4) → ℝ :=
      fun i ω₁ a => ((1 / (Nshot : ℝ)) * ∑ r : Fin Nshot, X i a r ω₁) / (subsystemDim q : ℝ)
    (μ₁.prod μ₂).real
      {p : Ω₁ × Ω₂ | ∃ i j : Fin M,
        ε ≤ |rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1) -
              f (rdmDistanceSq q Φ (ρ i) (ρ j))|} ≤ δ := by
  intro ctilde
  let F : ((Fin q.card → Fin 4) → ℝ) → ℝ :=
    fun b => f (((subsystemDim q : ℝ) / 4) * ∑ a, (b a) ^ 2)
  let E1 : Set Ω₁ :=
    {ω₁ | ∃ i j : Fin M,
      ε / 2 ≤ |F (fun a => ctilde i ω₁ a - ctilde j ω₁ a) - f (rdmDistanceSq q Φ (ρ i) (ρ j))|}
  let E2 : Set (Ω₁ × Ω₂) :=
    {p | ∃ i j : Fin M,
      ε / 2 ≤ |rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1) -
                F (fun a => ctilde i p.1 a - ctilde j p.1 a)|}
  have hSub :
      {p : Ω₁ × Ω₂ | ∃ i j : Fin M,
        ε ≤ |rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1) -
              f (rdmDistanceSq q Φ (ρ i) (ρ j))|} ⊆
        (E1 ×ˢ Set.univ) ∪ E2 := by
    intro p ⟨i, j, hij⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, E1, E2, Set.mem_ofPred_eq,
      not_or, not_exists, not_le] at hnot
    have h1 := hnot.1 i j
    have h2 := hnot.2 i j
    have htri := abs_sub_le
      (rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1))
      (F (fun a => ctilde i p.1 a - ctilde j p.1 a))
      (f (rdmDistanceSq q Φ (ρ i) (ρ j)))
    linarith
  have hE1 : (μ₁.prod μ₂).real (E1 ×ˢ Set.univ) ≤ δ / 2 := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    exact (rqf_shot_error_bound_repaired hNshot q Φ ρ f hLf hLip X hXIndep
      (fun i a r => (hXMeas i a r).aemeasurable) hXBound hXMean hε0 hεLf hδ).2 hShot
  have hE2_meas : MeasurableSet E2 := by
    have hctilde_meas : ∀ i a, Measurable (fun ω₁ : Ω₁ => ctilde i ω₁ a) := by
      intro i a
      unfold ctilde
      exact ((Finset.measurable_sum _ fun r _ => hXMeas i a r).const_mul _).div_const _
    have hf_cont : Continuous f := by
      refine Metric.continuous_iff.mpr fun x η hη => ⟨η / Lf, by positivity, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc |f y - f x| ≤ Lf * |y - x| := hLip y x
        _ < Lf * (η / Lf) := mul_lt_mul_of_pos_left hy hLf
        _ = η := by field_simp [hLf.ne']
    have hE2_eq : E2 = ⋃ i : Fin M, ⋃ j : Fin M,
        {p : Ω₁ × Ω₂ | ε / 2 ≤ |rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1) -
          F (fun a => ctilde i p.1 a - ctilde j p.1 a)|} := by
      ext p
      simp [E2]
    rw [hE2_eq]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    have hRQF_meas : Measurable (fun p : Ω₁ × Ω₂ =>
        rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1)) := by
      have hdot_meas : ∀ r : Fin K, Measurable (fun p : Ω₁ × Ω₂ =>
          pauliDot (ωs r p.2) (fun a => ctilde i p.1 a - ctilde j p.1 a)) := by
        intro r
        unfold pauliDot
        exact Finset.measurable_sum _ fun a _ =>
          ((measurable_pi_apply (X := fun _ : Fin q.card → Fin 4 => ℝ) a).comp
            ((hωMeas r).comp measurable_snd)).mul
            (((hctilde_meas i a).sub (hctilde_meas j a)).comp measurable_fst)
      have heq : (fun p : Ω₁ × Ω₂ => rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1)) =
          (fun p : Ω₁ × Ω₂ => (1 / (K : ℝ)) *
            ∑ r : Fin K, Real.cos (pauliDot (ωs r p.2) (fun a => ctilde i p.1 a - ctilde j p.1 a))) := by
        ext p
        exact rqfKernel_eq_avg_cos_diff _ _ _
      rw [heq]
      exact (Finset.measurable_sum _ fun r _ =>
        Real.continuous_cos.measurable.comp (hdot_meas r)).const_mul _
    have hF_meas : Measurable (fun p : Ω₁ × Ω₂ =>
        F (fun a => ctilde i p.1 a - ctilde j p.1 a)) := by
      unfold F
      exact hf_cont.measurable.comp
        ((Finset.measurable_sum _ fun a _ =>
          (((hctilde_meas i a).sub (hctilde_meas j a)).comp measurable_fst).pow_const 2).const_mul _)
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hRQF_meas.sub hF_meas))
  have hE2 : (μ₁.prod μ₂).real E2 ≤ δ / 2 := by
    rw [measureReal_def, Measure.prod_apply hE2_meas]
    have hslice : ∀ ω₁ : Ω₁,
        μ₂ (Prod.mk ω₁ ⁻¹' E2) ≤ ENNReal.ofReal (δ / 2) := by
      intro ω₁
      have h := (rqf_freq_error_bound_finite hK F ωs hωIndep
        (fun r => (hωMeas r).aemeasurable) hBochner (fun i => ctilde i ω₁) hε0 hδ).2 hDim
      rw [measureReal_def] at h
      have hfin : μ₂ (Prod.mk ω₁ ⁻¹' E2) ≠ ⊤ := measure_ne_top μ₂ _
      calc
        μ₂ (Prod.mk ω₁ ⁻¹' E2)
            = ENNReal.ofReal (μ₂ (Prod.mk ω₁ ⁻¹' E2)).toReal := (ENNReal.ofReal_toReal hfin).symm
        _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal h
    calc
      (∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E2) ∂μ₁).toReal
          ≤ (∫⁻ _ω₁, ENNReal.ofReal (δ / 2) ∂μ₁).toReal := by
            apply ENNReal.toReal_mono (by simp)
            exact lintegral_mono hslice
      _ = δ / 2 := by
            rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity)]
  calc
    (μ₁.prod μ₂).real
        {p : Ω₁ × Ω₂ | ∃ i j : Fin M,
          ε ≤ |rqfKernel (fun r => ωs r p.2) (ctilde i p.1) (ctilde j p.1) -
                f (rdmDistanceSq q Φ (ρ i) (ρ j))|}
        ≤ (μ₁.prod μ₂).real ((E1 ×ˢ Set.univ) ∪ E2) := measureReal_mono hSub
    _ ≤ (μ₁.prod μ₂).real (E1 ×ˢ Set.univ) + (μ₁.prod μ₂).real E2 := measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hE1 hE2
    _ = δ := by ring

/-- Asymptotic convergence of the combined two-experiment RQF failure bound as `N_shot, D → ∞`. -/
theorem thm3_combined_bound_tendsto_zero (M Nq : ℕ) (hNq : 0 < Nq) {Lf ε : ℝ}
    (hLf : 0 < Lf) (hε : 0 < ε) :
    Tendsto
      (fun k : ℕ =>
        2 * (M : ℝ) * (Nq : ℝ) ^ 2 *
            Real.exp (-(k : ℝ) * ε ^ 2 / (72 * (Nq : ℝ) * Lf ^ 2)) +
          2 * (M : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 16))
      atTop (𝓝 0) := by
  have hr1 : (0 : ℝ) < ε ^ 2 / (72 * (Nq : ℝ) * Lf ^ 2) := by positivity
  have hr2 : (0 : ℝ) < ε ^ 2 / 16 := by positivity
  have h1 : Tendsto
      (fun k : ℕ =>
        2 * (M : ℝ) * (Nq : ℝ) ^ 2 *
          Real.exp (-(k : ℝ) * ε ^ 2 / (72 * (Nq : ℝ) * Lf ^ 2)))
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.atTop_mul_const hr1 tendsto_natCast_atTop_atTop)
    have he' : Tendsto
        (fun k : ℕ => Real.exp (-(k : ℝ) * ε ^ 2 / (72 * (Nq : ℝ) * Lf ^ 2)))
        atTop (𝓝 0) := he.congr fun k => by
      change Real.exp (-((k : ℝ) * (ε ^ 2 / (72 * (Nq : ℝ) * Lf ^ 2)))) = _
      congr 1; ring
    simpa using (tendsto_const_nhds (x := 2 * (M : ℝ) * (Nq : ℝ) ^ 2)).mul he'
  have h2 : Tendsto
      (fun k : ℕ => 2 * (M : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 16))
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.atTop_mul_const hr2 tendsto_natCast_atTop_atTop)
    have he' : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) * ε ^ 2 / 16)) atTop (𝓝 0) :=
      he.congr fun k => by
        change Real.exp (-((k : ℝ) * (ε ^ 2 / 16))) = _
        congr 1; ring
    simpa using (tendsto_const_nhds (x := 2 * (M : ℝ) ^ 2)).mul he'
  simpa using h1.add h2

end

end QatlibQuantumMachineLearning.Papers.DetRandQKern22
