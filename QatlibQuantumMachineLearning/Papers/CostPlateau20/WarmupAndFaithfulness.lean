module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence

/-!
# Cost-function-dependent barren plateaus: warm-up landscape and autoencoder faithfulness

Formalizes the product state-preparation warm-up and quantum autoencoder faithfulness results of
Cerezo, Sone, Volkoff, Cincio, and Coles (arXiv:2001.00550v3, `CostPlateau20`):
- **Warm-up (Eqs. 1–3, c001)**: exact faithfulness `C_G(θ) = 0 ↔ C_L(θ) = 0`, exact calculus
  partial derivatives via `HasDerivAt`, exact uniform single-angle integrals over `[-π, π]` via
  the fundamental theorem of calculus, and exact gradient variances `(1/8)(3/8)^(n-1)` vs
  `1/(8n²)` for the global and local product cost functions;
- **Proposition 1 (Eqs. 4–5, 79–85, c002)**: Markov narrow-gorge upper bound
  `Pr(C_G ≤ δ) ≤ (1 - δ)⁻¹ 2⁻ⁿ`, self-contained proof of the strengthened Paley–Zygmund
  (Cantelli) inequality (Eq. 85) on finite probability laws, and its application to `C_L` (Eq. 5)
  including the `λ`-rescaled threshold `δ > 1 - 1/(2λ)` (Eq. 84);
- **Supplementary Note 9 Proposition 3 (Eqs. 191–197, c023)**: exact faithfulness inequalities
  `C'_L ≤ C'_G ≤ n_B C'_L` on any common computational-basis readout over `n_B > 0` trash qubits.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.CostPlateau20

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Warm-up product cost functions (Eqs. 1–3) -/

/-- Global product state-preparation cost `C_G(θ) = 1 - ∏_j cos²(θ_j / 2)` (Eq. 1). -/
noncomputable def globalProductCost {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  1 - ∏ j : Fin n, Real.cos (θ j / 2) ^ 2

/-- Local product state-preparation cost `C_L(θ) = 1 - (1/n) ∑_j cos²(θ_j / 2)` (Eq. 2). -/
noncomputable def localProductCost {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  1 - (1 / (n : ℝ)) * ∑ j : Fin n, Real.cos (θ j / 2) ^ 2

/-- Every factor `cos²(θ_j / 2)` lies in `[0, 1]`, so `0 ≤ C_G(θ) ≤ 1`. -/
theorem globalProductCost_mem_Icc {n : ℕ} (θ : Fin n → ℝ) :
    0 ≤ globalProductCost θ ∧ globalProductCost θ ≤ 1 := by
  unfold globalProductCost
  have h0 : 0 ≤ ∏ j : Fin n, Real.cos (θ j / 2) ^ 2 :=
    Finset.prod_nonneg fun j _ => sq_nonneg _
  have h1 : ∏ j : Fin n, Real.cos (θ j / 2) ^ 2 ≤ 1 := by
    have aux : ∀ (s : Finset (Fin n)), ∏ j ∈ s, Real.cos (θ j / 2) ^ 2 ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hpos : 0 ≤ ∏ j ∈ s, Real.cos (θ j / 2) ^ 2 :=
          Finset.prod_nonneg fun j _ => sq_nonneg _
        nlinarith [sq_nonneg (Real.cos (θ a / 2)), Real.cos_sq_le_one (θ a / 2)]
    exact aux Finset.univ
  exact ⟨by linarith, by linarith⟩

/-- For `n > 0`, `0 ≤ C_L(θ) ≤ 1`. -/
theorem localProductCost_mem_Icc {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    0 ≤ localProductCost θ ∧ localProductCost θ ≤ 1 := by
  unfold localProductCost
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ ∑ j : Fin n, Real.cos (θ j / 2) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∑ j : Fin n, Real.cos (θ j / 2) ^ 2 ≤ (n : ℝ) := by
    calc ∑ j : Fin n, Real.cos (θ j / 2) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.cos_sq_le_one _
      _ = (n : ℝ) := by simp
  constructor
  · have : (1 / (n : ℝ)) * ∑ j : Fin n, Real.cos (θ j / 2) ^ 2 ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hnR, mul_one]; exact h1
    linarith
  · have : 0 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, Real.cos (θ j / 2) ^ 2 := by positivity
    linarith

/-- Warm-up faithfulness: `C_G(θ) = 0 ↔ C_L(θ) = 0`, both holding iff `cos²(θ_j / 2) = 1`
for every qubit `j`. -/
theorem globalProductCost_eq_zero_iff_local {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    globalProductCost θ = 0 ↔ localProductCost θ = 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG : globalProductCost θ = 0 ↔ ∀ j : Fin n, Real.cos (θ j / 2) ^ 2 = 1 := by
    unfold globalProductCost
    rw [sub_eq_zero, eq_comm]
    constructor
    · intro hprod j
      by_contra hne
      have hlt : Real.cos (θ j / 2) ^ 2 < 1 :=
        lt_of_le_of_ne (Real.cos_sq_le_one _) hne
      have hrest : ∏ i ∈ Finset.univ.erase j, Real.cos (θ i / 2) ^ 2 ≤ 1 := by
        have aux : ∀ (s : Finset (Fin n)), ∏ i ∈ s, Real.cos (θ i / 2) ^ 2 ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have hpos : 0 ≤ ∏ i ∈ s, Real.cos (θ i / 2) ^ 2 :=
              Finset.prod_nonneg fun i _ => sq_nonneg _
            nlinarith [sq_nonneg (Real.cos (θ a / 2)), Real.cos_sq_le_one (θ a / 2)]
        exact aux _
      have hrest0 : 0 ≤ ∏ i ∈ Finset.univ.erase j, Real.cos (θ i / 2) ^ 2 :=
        Finset.prod_nonneg fun i _ => sq_nonneg _
      have hsplit : ∏ i : Fin n, Real.cos (θ i / 2) ^ 2 =
          Real.cos (θ j / 2) ^ 2 * ∏ i ∈ Finset.univ.erase j, Real.cos (θ i / 2) ^ 2 :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hsplit] at hprod
      nlinarith
    · intro hall
      simp [hall]
  have hL : localProductCost θ = 0 ↔ ∀ j : Fin n, Real.cos (θ j / 2) ^ 2 = 1 := by
    unfold localProductCost
    rw [sub_eq_zero, eq_comm, one_div, inv_mul_eq_one₀ (ne_of_gt hnR)]
    constructor
    · intro hsum j
      by_contra hne
      have hlt : Real.cos (θ j / 2) ^ 2 < 1 :=
        lt_of_le_of_ne (Real.cos_sq_le_one _) hne
      have hstrict : ∑ i : Fin n, Real.cos (θ i / 2) ^ 2 < ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => Real.cos_sq_le_one _) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at hstrict
      linarith
    · intro hall
      simp [hall]
  rw [hG, hL]

/-- Helper derivative: `d/dt (cos²(t / 2)) = -(1 / 2) sin(t)`. -/
theorem hasDerivAt_cos_half_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (s / 2) ^ 2) (-(1 / 2) * Real.sin t) t := by
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' t).div_const (2 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (t / 2)).comp t hhalf
  have hsq := hcos.mul hcos
  have hfun : (fun s : ℝ => Real.cos (s / 2) ^ 2) =
      (fun s : ℝ => Real.cos (s / 2) * Real.cos (s / 2)) := by
    funext s; ring
  rw [hfun]
  convert hsq using 1
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rwa [h2] at this
  rw [hsin]
  ring

/-- Exact partial derivative of the global product cost:
`∂_{θ_k} C_G(θ) = (1/2) sin(θ_k) ∏_{j ≠ k} cos²(θ_j / 2)`. -/
theorem hasDerivAt_globalProductCost {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun s : ℝ => globalProductCost (Function.update θ k s))
      ((1 / 2) * Real.sin (θ k) * ∏ j ∈ Finset.univ.erase k, Real.cos (θ j / 2) ^ 2) (θ k) := by
  have hsplit : (fun s : ℝ => globalProductCost (Function.update θ k s)) =
      (fun s : ℝ => 1 - Real.cos (s / 2) ^ 2 *
        ∏ j ∈ Finset.univ.erase k, Real.cos (θ j / 2) ^ 2) := by
    funext s
    unfold globalProductCost
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit]
  have hd := ((hasDerivAt_cos_half_sq (θ k)).mul_const
    (∏ j ∈ Finset.univ.erase k, Real.cos (θ j / 2) ^ 2)).const_sub 1
  convert hd using 1
  ring

/-- Exact partial derivative of the local product cost:
`∂_{θ_k} C_L(θ) = (1 / (2 n)) sin(θ_k)`. -/
theorem hasDerivAt_localProductCost {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun s : ℝ => localProductCost (Function.update θ k s))
      ((1 / (2 * (n : ℝ))) * Real.sin (θ k)) (θ k) := by
  have hsplit : (fun s : ℝ => localProductCost (Function.update θ k s)) =
      (fun s : ℝ => 1 - (1 / (n : ℝ)) *
        (Real.cos (s / 2) ^ 2 + ∑ j ∈ Finset.univ.erase k, Real.cos (θ j / 2) ^ 2)) := by
    funext s
    unfold localProductCost
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 3
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit]
  have hadd := (hasDerivAt_cos_half_sq (θ k)).add_const
    (∑ j ∈ Finset.univ.erase k, Real.cos (θ j / 2) ^ 2)
  have hd := (hadd.const_mul (1 / (n : ℝ))).const_sub 1
  convert hd using 1
  ring

/-! ## Exact uniform-angle moments on `[-π, π]` via FTC -/

/-- Uniform average of `sin θ` on `[-π, π]` is `0`. -/
theorem uniformAngle_mean_sin :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 := by
  have hftc : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ =
      (-Real.cos Real.pi) - (-Real.cos (-Real.pi)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -Real.cos x)
      (fun x _ => ?_) (Real.continuous_sin.intervalIntegrable (-Real.pi) Real.pi)
    have h := (Real.hasDerivAt_cos x).neg
    simpa [Pi.neg_def] using h
  rw [hftc, Real.cos_neg]
  ring

/-- Uniform average of `sin² θ` on `[-π, π]` is `1 / 2`. -/
theorem uniformAngle_mean_sin_sq :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 = 1 / 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hftc : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 =
      (Real.pi / 2 - Real.sin (2 * Real.pi) / 4) -
      ((-Real.pi) / 2 - Real.sin (2 * (-Real.pi)) / 4) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x / 2 - Real.sin (2 * x) / 4)
      (fun x _ => ?_)
      ((show Continuous (fun x : ℝ => Real.sin x ^ 2) by fun_prop).intervalIntegrable
        (-Real.pi) Real.pi)
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id' x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * s) / 4) (Real.cos (2 * x) / 2) x := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * x) * 2) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * x)).comp x ha
      convert hb.div_const (4 : ℝ) using 1; ring
    have hd := h1.sub h2
    convert hd using 1
    rw [Real.cos_two_mul', Real.sin_sq]
    ring
  rw [hftc]
  have hsin1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hsin2 : Real.sin (2 * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [hsin1, hsin2]
  field_simp [hpi]
  ring

/-- Uniform average of `cos²(θ / 2)` on `[-π, π]` is `1 / 2`. -/
theorem uniformAngle_mean_cos_half_sq :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ / 2) ^ 2 = 1 / 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hftc : ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ / 2) ^ 2 =
      (Real.pi / 2 + Real.sin Real.pi / 2) -
      ((-Real.pi) / 2 + Real.sin (-Real.pi) / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x / 2 + Real.sin x / 2)
      (fun x _ => ?_)
      ((show Continuous (fun x : ℝ => Real.cos (x / 2) ^ 2) by fun_prop).intervalIntegrable
        (-Real.pi) Real.pi)
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id' x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin s / 2) (Real.cos x / 2) x :=
      (Real.hasDerivAt_sin x).div_const (2 : ℝ)
    have hd := h1.add h2
    convert hd using 1
    have hcos : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rwa [h2] at this
    rw [hcos]; ring
  rw [hftc, Real.sin_neg, Real.sin_pi]
  field_simp [hpi]
  ring

/-- Uniform average of `cos⁴(θ / 2)` on `[-π, π]` is `3 / 8`. -/
theorem uniformAngle_mean_cos_half_fourth :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ / 2) ^ 4 = 3 / 8 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hftc : ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ / 2) ^ 4 =
      (3 / 8 * Real.pi + Real.sin Real.pi / 2 + Real.sin (2 * Real.pi) / 16) -
      (3 / 8 * (-Real.pi) + Real.sin (-Real.pi) / 2 + Real.sin (2 * (-Real.pi)) / 16) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => 3 / 8 * x + Real.sin x / 2 + Real.sin (2 * x) / 16)
      (fun x _ => ?_)
      ((show Continuous (fun x : ℝ => Real.cos (x / 2) ^ 4) by fun_prop).intervalIntegrable
        (-Real.pi) Real.pi)
    have h1 : HasDerivAt (fun s : ℝ => 3 / 8 * s) (3 / 8) x := by
      simpa using (hasDerivAt_id' x).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin s / 2) (Real.cos x / 2) x :=
      (Real.hasDerivAt_sin x).div_const (2 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ => Real.sin (2 * s) / 16) (Real.cos (2 * x) / 8) x := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * x) * 2) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * x)).comp x ha
      convert hb.div_const (16 : ℝ) using 1; ring
    have hd := (h1.add h2).add h3
    convert hd using 1
    have hcos1 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (x / 2)
      have h2' : 2 * (x / 2) = x := by ring
      rwa [h2'] at this
    have hcos2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
    rw [hcos2, hcos1]; ring
  rw [hftc]
  have hsin2neg : Real.sin (2 * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [Real.sin_neg, Real.sin_pi, Real.sin_two_pi, hsin2neg]
  field_simp [hpi]
  ring

/-- Warm-up gradient variance formulas (Eq. 3): under independent uniform `θ_j ∈ [-π, π]`,
the product-factorized second moments of `∂_{θ_k} C_G` and `∂_{θ_k} C_L` equal
`(1/8)(3/8)^(n - 1)` and `1/(8n²)` respectively (with zero mean since `E[sin θ_k] = 0`). -/
theorem warmup_gradient_variances_eq {n : ℕ} (hn : 0 < n) :
    ((1 / 2 : ℝ) ^ 2 * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2) *
      ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ / 2) ^ 4) ^ (n - 1) =
        (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1)) ∧
    ((1 / (2 * (n : ℝ))) ^ 2 *
      ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2) =
        1 / (8 * (n : ℝ) ^ 2)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [uniformAngle_mean_sin_sq, uniformAngle_mean_cos_half_fourth]
  constructor
  · ring
  · field_simp [hnR]; ring

/-! ## Proposition 1: Narrow gorge (Markov) and absence for `C_L` (Paley–Zygmund) -/

/-- **Proposition 1(a) (Eq. 4 / Eq. 79)**: Markov narrow-gorge upper bound.
For any probability distribution `μ` and cost `C_G ≤ 1` with `E[1 - C_G] = 2⁻ⁿ`,
for every `δ < 1`, `Pr(C_G ≤ δ) ≤ (1 - δ)⁻¹ 2⁻ⁿ`. -/
theorem proposition1_global_narrow_gorge {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (C_G : Ω → ℝ) (n : ℕ) {δ : ℝ} (hδ : δ < 1)
    (hCG1 : ∀ ω, C_G ω ≤ 1) (hmean : μ.expect (fun ω => 1 - C_G ω) = (1 / 2 : ℝ) ^ n) :
    eventProb μ (Finset.univ.filter fun ω => C_G ω ≤ δ) ≤ (1 - δ)⁻¹ * (1 / 2 : ℝ) ^ n := by
  have hpos : 0 < 1 - δ := by linarith
  have hset : (Finset.univ.filter fun ω => C_G ω ≤ δ) =
      (Finset.univ.filter fun ω => 1 - δ ≤ 1 - C_G ω) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hm := markov_finDist μ (fun ω => 1 - C_G ω) (fun ω => by linarith [hCG1 ω]) hpos
  rw [hmean, div_eq_inv_mul] at hm
  exact hm

/-- **Strengthened Paley–Zygmund / Cantelli inequality (Eq. 85)**:
for any finite probability distribution `μ`, real random variable `X`, and scalar `r ≤ 1` with
`0 ≤ μ.expect X`, letting `v = E[(X - E[X])²]`:
`((1 - r)² E[X]²) / (v + (1 - r)² E[X]²) ≤ Pr(X ≥ r E[X])`. -/
theorem strengthened_paley_zygmund {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (X : Ω → ℝ) {r : ℝ} (hr1 : r ≤ 1) (hmean0 : 0 ≤ μ.expect X) :
    let m := μ.expect X
    let v := μ.expect (fun ω => (X ω - m) ^ 2)
    ((1 - r) ^ 2 * m ^ 2) / (v + (1 - r) ^ 2 * m ^ 2) ≤
      eventProb μ (Finset.univ.filter fun ω => r * m ≤ X ω) := by
  intro m v
  set A : Finset Ω := Finset.univ.filter fun ω => r * m ≤ X ω
  set p : ℝ := eventProb μ A
  have hp0 : 0 ≤ p := eventProb_nonneg μ A
  have hp1 : p ≤ 1 := eventProb_le_one μ A
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (sq_nonneg _)
  set a : ℝ := (1 - r) * m
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) hmean0
  have hdenom : 0 ≤ v + a ^ 2 := by positivity
  by_cases hdz : v + a ^ 2 = 0
  · have ha_sq : a ^ 2 = 0 := by nlinarith
    have ha_eq : (1 - r) ^ 2 * m ^ 2 = 0 := by
      have : a ^ 2 = (1 - r) ^ 2 * m ^ 2 := by dsimp [a]; ring
      linarith
    rw [ha_eq, zero_div]
    exact hp0
  · have hdpos : 0 < v + a ^ 2 := lt_of_le_of_ne hdenom (Ne.symm hdz)
    have hnum_eq : (1 - r) ^ 2 * m ^ 2 = a ^ 2 := by dsimp [a]; ring
    rw [hnum_eq, div_le_iff₀ hdpos]
    -- Show a² (1 - p) ≤ p · v via Cauchy-Schwarz on A and Aᶜ
    set S : ℝ := ∑ ω ∈ A, μ.prob ω * (X ω - m)
    have hsum_zero : ∑ ω : Ω, μ.prob ω * (X ω - m) = 0 := by
      have h1 : ∑ ω : Ω, μ.prob ω * (X ω - m) =
          (∑ ω : Ω, μ.prob ω * X ω) - m * ∑ ω : Ω, μ.prob ω := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1, μ.sum_one, mul_one]
      change m - m = 0
      ring
    have hS_compl : ∑ ω ∈ Aᶜ, μ.prob ω * (X ω - m) = -S := by
      have htot := Finset.sum_add_sum_compl A (fun ω => μ.prob ω * (X ω - m))
      linarith
    have hS_lb : a * (1 - p) ≤ S := by
      have hcompl_ub : ∑ ω ∈ Aᶜ, μ.prob ω * (X ω - m) ≤ -(a * (1 - p)) := by
        have h1 : 1 - p = ∑ ω ∈ Aᶜ, μ.prob ω := by
          have htot := Finset.sum_add_sum_compl A μ.prob
          have : p = ∑ ω ∈ A, μ.prob ω := rfl
          linarith [μ.sum_one]
        rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun ω hω => ?_
        have hnot : ¬ (r * m ≤ X ω) := by
          simpa [A, Finset.mem_compl, Finset.mem_filter] using hω
        have hlt : X ω - m ≤ -a := by
          dsimp [a]; linarith
        have hmul := mul_le_mul_of_nonneg_left hlt (μ.nonneg ω)
        linarith
      linarith
    -- Cauchy-Schwarz on A: S² ≤ p · ∑_{A} μ(ω)(X(ω)-m)²
    have hcsA : S ^ 2 ≤ p * ∑ ω ∈ A, μ.prob ω * (X ω - m) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq A
        (fun ω => Real.sqrt (μ.prob ω))
        (fun ω => Real.sqrt (μ.prob ω) * (X ω - m))
      have hL : ∑ ω ∈ A, Real.sqrt (μ.prob ω) * (Real.sqrt (μ.prob ω) * (X ω - m)) = S := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg ω)]
      have hR1 : ∑ ω ∈ A, Real.sqrt (μ.prob ω) ^ 2 = p := by
        refine Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (μ.nonneg ω)
      have hR2 : ∑ ω ∈ A, (Real.sqrt (μ.prob ω) * (X ω - m)) ^ 2 =
          ∑ ω ∈ A, μ.prob ω * (X ω - m) ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_pow, Real.sq_sqrt (μ.nonneg ω)]
      rwa [hL, hR1, hR2] at h
    -- Cauchy-Schwarz on Aᶜ: S² ≤ (1 - p) · ∑_{Aᶜ} μ(ω)(X(ω)-m)²
    have hcsC : S ^ 2 ≤ (1 - p) * ∑ ω ∈ Aᶜ, μ.prob ω * (X ω - m) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Aᶜ
        (fun ω => Real.sqrt (μ.prob ω))
        (fun ω => Real.sqrt (μ.prob ω) * (X ω - m))
      have hL : ∑ ω ∈ Aᶜ, Real.sqrt (μ.prob ω) * (Real.sqrt (μ.prob ω) * (X ω - m)) = -S := by
        rw [← hS_compl]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg ω)]
      have hR1 : ∑ ω ∈ Aᶜ, Real.sqrt (μ.prob ω) ^ 2 = 1 - p := by
        have htot := Finset.sum_add_sum_compl A μ.prob
        have hsq : ∑ ω ∈ Aᶜ, Real.sqrt (μ.prob ω) ^ 2 = ∑ ω ∈ Aᶜ, μ.prob ω :=
          Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (μ.nonneg ω)
        have : p = ∑ ω ∈ A, μ.prob ω := rfl
        linarith [μ.sum_one]
      have hR2 : ∑ ω ∈ Aᶜ, (Real.sqrt (μ.prob ω) * (X ω - m)) ^ 2 =
          ∑ ω ∈ Aᶜ, μ.prob ω * (X ω - m) ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_pow, Real.sq_sqrt (μ.nonneg ω)]
      rw [hL, neg_sq, hR1, hR2] at h
      exact h
    have hv_split : v =
        (∑ ω ∈ A, μ.prob ω * (X ω - m) ^ 2) + (∑ ω ∈ Aᶜ, μ.prob ω * (X ω - m) ^ 2) :=
      (Finset.sum_add_sum_compl A (fun ω => μ.prob ω * (X ω - m) ^ 2)).symm
    have hS_sq : (a * (1 - p)) ^ 2 ≤ S ^ 2 := by
      nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - p by linarith)]
    -- Combine: S² = (1 - p) S² + p S² ≤ p (1 - p) v
    have hcomb : S ^ 2 ≤ p * (1 - p) * v := by
      have h1 := mul_le_mul_of_nonneg_left hcsA (show 0 ≤ 1 - p by linarith)
      have h2 := mul_le_mul_of_nonneg_left hcsC hp0
      rw [hv_split]
      nlinarith
    by_cases hp1_eq : p = 1
    · rw [hp1_eq, one_mul]; linarith
    · have h1mp : 0 < 1 - p := lt_of_le_of_ne (by linarith) (by intro h; exact hp1_eq (by linarith))
      have hdiv : a ^ 2 * (1 - p) ≤ p * v := by nlinarith
      nlinarith

/-- **Proposition 1(b) (Eqs. 5, 80, 84)**: absence of narrow gorge for `C_L` (including `λ`-rescaled
local cost `C_L^(λ) = 1 - (1/(nλ)) ∑ cos²(θ_j/2)`).
For any finite law `μ`, `n > 0`, rescaling `λ > 0`, and cost `C_L` with
`E[1 - C_L] = 1/(2λ)` and `Var(1 - C_L) = 1/(8 n λ²)`, for every `δ` with `1 - 1/(2λ) ≤ δ`:
`(1 - 2λ(1 - δ))² / (1/(2n) + (1 - 2λ(1 - δ))²) ≤ Pr(C_L ≤ δ)`. -/
theorem proposition1_local_no_narrow_gorge {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (C_L : Ω → ℝ) {n : ℕ} (hn : 0 < n) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ_lb : 1 - 1 / (2 * lam) ≤ δ)
    (hmean : μ.expect (fun ω => 1 - C_L ω) = 1 / (2 * lam))
    (hvar : μ.expect (fun ω => (1 - C_L ω - 1 / (2 * lam)) ^ 2) =
      1 / (8 * (n : ℝ) * lam ^ 2)) :
    (1 - 2 * lam * (1 - δ)) ^ 2 / (1 / (2 * (n : ℝ)) + (1 - 2 * lam * (1 - δ)) ^ 2) ≤
      eventProb μ (Finset.univ.filter fun ω => C_L ω ≤ δ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set X : Ω → ℝ := fun ω => 1 - C_L ω
  set r : ℝ := 2 * lam * (1 - δ)
  have hr1 : r ≤ 1 := by
    dsimp [r]
    have hmul := mul_le_mul_of_nonneg_left (show 1 - δ ≤ 1 / (2 * lam) by linarith)
      (show 0 ≤ 2 * lam by positivity)
    rw [mul_one_div_cancel (by positivity : (2 * lam : ℝ) ≠ 0)] at hmul
    exact hmul
  have hEX0 : 0 ≤ μ.expect X := by rw [hmean]; positivity
  have hpz := strengthened_paley_zygmund μ X hr1 hEX0
  have hset : (Finset.univ.filter fun ω => r * μ.expect X ≤ X ω) =
      (Finset.univ.filter fun ω => C_L ω ≤ δ) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmean, r, X]
    have hEq : 2 * lam * (1 - δ) * (1 / (2 * lam)) = 1 - δ := by
      field_simp [ne_of_gt hlam]
    rw [hEq]
    constructor <;> intro h <;> linarith
  dsimp only at hpz
  rw [hset, hmean, hvar] at hpz
  convert hpz using 1
  have hden1 : (1 / (2 * (n : ℝ)) + (1 - 2 * lam * (1 - δ)) ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : (1 / (8 * (n : ℝ) * lam ^ 2) + (1 - 2 * lam * (1 - δ)) ^ 2 * (1 / (2 * lam)) ^ 2 : ℝ) ≠ 0 := by
    positivity
  field_simp [ne_of_gt hnR, ne_of_gt hlam, hden1, hden2]
  ring

/-- Unit-scale specialization (`λ = 1`) of Proposition 1(b) (Eq. 5 / Eq. 80):
for `1/2 ≤ δ`, `(2δ - 1)² / (1/(2n) + (2δ - 1)²) ≤ Pr(C_L ≤ δ)`. -/
theorem proposition1_local_unit_scale {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (C_L : Ω → ℝ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hmean : μ.expect (fun ω => 1 - C_L ω) = 1 / 2)
    (hvar : μ.expect (fun ω => (1 - C_L ω - 1 / 2) ^ 2) = 1 / (8 * (n : ℝ))) :
    (2 * δ - 1) ^ 2 / (1 / (2 * (n : ℝ)) + (2 * δ - 1) ^ 2) ≤
      eventProb μ (Finset.univ.filter fun ω => C_L ω ≤ δ) := by
  have h := proposition1_local_no_narrow_gorge μ C_L hn (lam := 1) (δ := δ) (by norm_num)
    (by linarith) (by simpa using hmean) (by simpa using hvar)
  convert h using 2 <;> ring

/-! ## Supplementary Note 9 Proposition 3: Autoencoder faithfulness (Eqs. 191–197) -/

/-- Global trash-register failure probability `C'_G = Pr(x ≠ 0^n_B)` on a common
computational-basis readout distribution `p` over `n_B` trash bits (Eq. 191). -/
noncomputable def trashGlobalCost {nB : ℕ} (p : FinDist (Fin nB → Bool)) : ℝ :=
  eventProb p (Finset.univ.filter fun x => ∃ j : Fin nB, x j = true)

/-- Local average one-bit failure probability `C'_L = (1/n_B) ∑_j Pr(x_j = 1)` on the same
common computational-basis readout distribution `p` (Eq. 192). -/
noncomputable def trashLocalCost {nB : ℕ} (p : FinDist (Fin nB → Bool)) : ℝ :=
  (1 / (nB : ℝ)) * ∑ j : Fin nB, eventProb p (Finset.univ.filter fun x => x j = true)

/-- **Supplementary Note 9 Proposition 3 (Eqs. 191–197)**:
On any common computational-basis distribution over `n_B > 0` trash bits,
`C'_L ≤ C'_G ≤ n_B C'_L`. -/
theorem autoencoder_cost_faithfulness {nB : ℕ} (hnB : 0 < nB)
    (p : FinDist (Fin nB → Bool)) :
    trashLocalCost p ≤ trashGlobalCost p ∧
      trashGlobalCost p ≤ (nB : ℝ) * trashLocalCost p := by
  have hnR : (0 : ℝ) < (nB : ℝ) := Nat.cast_pos.mpr hnB
  unfold trashLocalCost trashGlobalCost
  have hsingle : ∀ j : Fin nB,
      eventProb p (Finset.univ.filter fun x => x j = true) ≤
        eventProb p (Finset.univ.filter fun x => ∃ i : Fin nB, x i = true) := by
    intro j
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => p.nonneg x)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨j, hx⟩
  constructor
  · rw [one_div, inv_mul_le_iff₀ hnR]
    calc ∑ j : Fin nB, eventProb p (Finset.univ.filter fun x => x j = true)
        ≤ ∑ _j : Fin nB, eventProb p (Finset.univ.filter fun x => ∃ i, x i = true) :=
            Finset.sum_le_sum fun j _ => hsingle j
      _ = (nB : ℝ) * eventProb p (Finset.univ.filter fun x => ∃ i, x i = true) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  · rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hnR), one_mul]
    -- Union bound: Pr(∃ j, x_j = true) ≤ ∑_j Pr(x_j = true)
    unfold eventProb
    rw [Finset.sum_filter]
    have hRHS : ∑ j : Fin nB, ∑ x ∈ Finset.univ.filter (fun x : Fin nB → Bool => x j = true),
        p.prob x =
        ∑ x : Fin nB → Bool, p.prob x *
          ((Finset.univ.filter fun j : Fin nB => x j = true).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finset.sum_ite, mul_comm]
    rw [hRHS]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hex : ∃ j : Fin nB, x j = true
    · simp only [hex, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := hex
      have hpos : (1 : ℝ) ≤ ((Finset.univ.filter fun j : Fin nB => x j = true).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
      exact le_mul_of_one_le_right (p.nonneg x) hpos
    · simp only [hex, ↓reduceIte]
      exact mul_nonneg (p.nonneg x) (Nat.cast_nonneg _)

/-- Corollary of Proposition 3: `C'_G` and `C'_L` have the exact same zero set. -/
theorem autoencoder_cost_zero_iff {nB : ℕ} (hnB : 0 < nB)
    (p : FinDist (Fin nB → Bool)) :
    trashGlobalCost p = 0 ↔ trashLocalCost p = 0 := by
  have hfaith := autoencoder_cost_faithfulness hnB p
  have hG0 : 0 ≤ trashGlobalCost p := eventProb_nonneg p _
  have hL0 : 0 ≤ trashLocalCost p := by
    unfold trashLocalCost
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => eventProb_nonneg p _)
  have hnR : (0 : ℝ) < (nB : ℝ) := Nat.cast_pos.mpr hnB
  constructor
  · intro hG; linarith
  · intro hL; nlinarith

end QatlibQuantumMachineLearning.Papers.CostPlateau20
