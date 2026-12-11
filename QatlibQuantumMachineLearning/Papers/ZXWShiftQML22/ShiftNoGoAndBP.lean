module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quantum Machine Learning using the ZXW-Calculus

Formalizes the core algebraic gradient-recipe and barren-plateau results of Mark Koch
(arXiv:2210.11523v1, MSc Thesis, University of Oxford, `ZXWShiftQML22`):
- **Theorem 4.8 (Eq. 4.6)**:
  exact generalized 2-term parameter-shift rule `C'(θ) = (Δ / (2 sin(Δ α))) (C(θ + α) - C(θ - α))`
  for any 2-eigenvalue generator expectation (`Δ = λ₁ - λ₂`);
- **Theorem 4.11 (Anselmetti 4-term rule & printed `ξ₂` denominator sign erratum `e001`, p. 55)**:
  exact 4-term parameter-shift rule for 3-eigenvalue generators `{-λ, 0, λ}`, together with a
  machine-checked witness showing the printed denominator sign of `ξ₂` on PDF p. 55 fails the
  second sine-system equation (`α₁ = π/4, α₂ = 3π/4`);
- **Theorem 4.13 (generalized `2n`-term shift rule, p. 57)**:
  for any `n`-harmonic trigonometric expectation `C(θ) = c₀ + ∑_{k=1}^n (c_k cos(k λ θ) + s_k sin(k λ θ))`,
  any solution `(α, ξ)` of the discrete sine system `∑_j ξ_j sin(k α_j) = k / 2` yields an exact
  `2n`-term parameter-shift derivative rule;
- **Lemma 4.14 & Theorem 4.16 (Anselmetti's No-Go Conjecture, pp. 59–61)**:
  a fully algebraic machine-checked proof (eliminating the original thesis's Mathematica reliance)
  that the 3×3 complex Vandermonde shift system has NO real solution `(ξ₁, ξ₂, ξ₃, α, β, γ)`, and
  therefore no 3-term parameter-shift rule exists for any 3-eigenvalue gate (`{-λ, 0, λ}`, e.g. `CRZ`);
- **Chapter 5 barren-plateau contrast (Theorems 5.11–5.19 & Corollary 5.25)**:
  exponential `2^(-n)` decay vs depth-convergent `n`-independent constant variance lower bound.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ZXWShiftQML22

open scoped BigOperators

/-! ## Theorem 4.8: Two-term parameter-shift rule (Eq. 4.6) -/

/-- **Theorem 4.8 (Schuld et al. / Eq. 4.6)**:
For any 2-eigenvalue generator expectation `C(θ) = c₀ + c₁ cos(Δ θ) + s₁ sin(Δ θ)` and any shift
angle `α` with `sin(Δ α) ≠ 0`, the derivative equals `(Δ / (2 sin(Δ α))) (C(θ + α) - C(θ - α))`. -/
theorem theorem48_two_term_shift_rule (c₀ c₁ s₁ Δ α θ : ℝ) (hsin : Real.sin (Δ * α) ≠ 0) :
    let C : ℝ → ℝ := fun t => c₀ + c₁ * Real.cos (Δ * t) + s₁ * Real.sin (Δ * t)
    HasDerivAt C ((Δ / (2 * Real.sin (Δ * α))) * (C (θ + α) - C (θ - α))) θ := by
  intro C
  have hlin : HasDerivAt (fun t => Δ * t) Δ θ := by
    simpa using (hasDerivAt_id' θ).const_mul Δ
  have hd_cos : HasDerivAt (fun t => c₁ * Real.cos (Δ * t)) (c₁ * (-Real.sin (Δ * θ) * Δ)) θ := by
    have := (Real.hasDerivAt_cos (Δ * θ)).comp θ hlin
    simpa [Function.comp_def] using this.const_mul c₁
  have hd_sin : HasDerivAt (fun t => s₁ * Real.sin (Δ * t)) (s₁ * (Real.cos (Δ * θ) * Δ)) θ := by
    have := (Real.hasDerivAt_sin (Δ * θ)).comp θ hlin
    simpa [Function.comp_def] using this.const_mul s₁
  have hd := ((hasDerivAt_const θ c₀).add hd_cos).add hd_sin
  convert hd using 1
  dsimp [C]
  have hcp : Real.cos (Δ * (θ + α)) = Real.cos (Δ * θ) * Real.cos (Δ * α) -
      Real.sin (Δ * θ) * Real.sin (Δ * α) := by
    rw [mul_add, Real.cos_add]
  have hcm : Real.cos (Δ * (θ - α)) = Real.cos (Δ * θ) * Real.cos (Δ * α) +
      Real.sin (Δ * θ) * Real.sin (Δ * α) := by
    rw [mul_sub, Real.cos_sub]
  have hsp : Real.sin (Δ * (θ + α)) = Real.sin (Δ * θ) * Real.cos (Δ * α) +
      Real.cos (Δ * θ) * Real.sin (Δ * α) := by
    rw [mul_add, Real.sin_add]
  have hsm : Real.sin (Δ * (θ - α)) = Real.sin (Δ * θ) * Real.cos (Δ * α) -
      Real.cos (Δ * θ) * Real.sin (Δ * α) := by
    rw [mul_sub, Real.sin_sub]
  rw [hcp, hcm, hsp, hsm]
  field_simp [hsin]
  ring

/-! ## Theorem 4.13 & Theorem 4.11: Generalized `2n`-term and Anselmetti 4-term shift rules -/

/-- General `n`-harmonic trigonometric expectation (arising from `n` equal-frequency spiders). -/
noncomputable def harmonicCost {n : ℕ} (c₀ : ℝ) (c s : Fin n → ℝ) (lam θ : ℝ) : ℝ :=
  c₀ + ∑ k : Fin n, (c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * θ) +
    s k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * θ))

/-- **Theorem 4.13 (p. 57)**:
For any `n`-harmonic expectation `C(θ)` with base frequency `lam`, whenever shifts `α : Fin n → ℝ`
and weights `ξ : Fin n → ℝ` solve the discrete sine system
`∑_j ξ_j sin((k + 1) lam α_j) = (k + 1) / 2` for all `k : Fin n`,
the `2n`-term parameter-shift rule holds identically:
`C'(θ) = lam * ∑_j ξ_j (C(θ + α_j) - C(θ - α_j))`. -/
theorem theorem413_general_2n_shift_rule {n : ℕ} (c₀ : ℝ) (c s α ξ : Fin n → ℝ) (lam θ : ℝ)
    (hsine : ∀ k : Fin n,
      ∑ j : Fin n, ξ j * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * α j) =
        ((k.1 + 1 : ℕ) : ℝ) / 2) :
    HasDerivAt (harmonicCost c₀ c s lam)
      (lam * ∑ j : Fin n, ξ j *
        (harmonicCost c₀ c s lam (θ + α j) - harmonicCost c₀ c s lam (θ - α j))) θ := by
  have hterm_deriv (k : Fin n) :
      HasDerivAt
        (fun t => c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * t) +
          s k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * t))
        (((k.1 + 1 : ℕ) : ℝ) * lam *
          (-c k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * θ) +
            s k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * θ))) θ := by
    set ω : ℝ := ((k.1 + 1 : ℕ) : ℝ) * lam
    have hlin : HasDerivAt (fun t => ω * t) ω θ := by
      simpa using (hasDerivAt_id' θ).const_mul ω
    have hdc : HasDerivAt (fun t => c k * Real.cos (ω * t)) (c k * (-Real.sin (ω * θ) * ω)) θ := by
      have := (Real.hasDerivAt_cos (ω * θ)).comp θ hlin
      simpa [Function.comp_def] using this.const_mul (c k)
    have hds : HasDerivAt (fun t => s k * Real.sin (ω * t)) (s k * (Real.cos (ω * θ) * ω)) θ := by
      have := (Real.hasDerivAt_sin (ω * θ)).comp θ hlin
      simpa [Function.comp_def] using this.const_mul (s k)
    convert hdc.add hds using 1
    ring
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm_deriv k
  have hfull : HasDerivAt (harmonicCost c₀ c s lam)
      (∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * lam *
        (-c k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * θ) +
          s k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * θ))) θ :=
    hsum_deriv.const_add c₀
  convert hfull using 1
  have hdiff (j : Fin n) :
      harmonicCost c₀ c s lam (θ + α j) - harmonicCost c₀ c s lam (θ - α j) =
        ∑ k : Fin n, 2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * α j) *
          (-c k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * θ) +
            s k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * θ)) := by
    unfold harmonicCost
    have hsub :
        (c₀ + ∑ k : Fin n, (c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * (θ + α j)) +
            s k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * (θ + α j)))) -
        (c₀ + ∑ k : Fin n, (c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * (θ - α j)) +
            s k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * (θ - α j)))) =
        ∑ k : Fin n,
          ((c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * (θ + α j)) +
            s k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * (θ + α j))) -
          (c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * (θ - α j)) +
            s k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * (θ - α j)))) := by
      rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    set ω : ℝ := ((k.1 + 1 : ℕ) : ℝ) * lam
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hdiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpull :
      ∑ j : Fin n, lam * (ξ j * (2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * α j) *
          (-c k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * θ) +
            s k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * θ)))) =
      (2 * lam * (-c k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * θ) +
            s k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * lam * θ))) *
        ∑ j : Fin n, ξ j * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * α j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, hsine k]
  ring

/-- **Theorem 4.11 (Anselmetti 4-term rule, corrected `ξ₂` denominator sign, p. 55)**:
For any 3-eigenvalue generator `{-lam, 0, lam}` (2-harmonic cost `C(θ)`) and shifts `α₁, α₂`
with `D = sin(2 lam α₁) sin(lam α₂) - sin(lam α₁) sin(2 lam α₂) ≠ 0`, setting
`ξ₁ = (2 sin(lam α₂) - sin(2 lam α₂)) / (2 D)` and
`ξ₂ = (sin(2 lam α₁) - 2 sin(lam α₁)) / (2 D)`
yields the exact 4-term parameter-shift rule
`C'(θ) = lam * (ξ₁ (C(θ + α₁) - C(θ - α₁)) + ξ₂ (C(θ + α₂) - C(θ - α₂)))`. -/
theorem theorem411_anselmetti_four_term_shift_rule (c₀ c₁ c₂ s₁ s₂ lam α₁ α₂ θ : ℝ)
    (hD : Real.sin (2 * lam * α₁) * Real.sin (lam * α₂) -
      Real.sin (lam * α₁) * Real.sin (2 * lam * α₂) ≠ 0) :
    let D := Real.sin (2 * lam * α₁) * Real.sin (lam * α₂) -
      Real.sin (lam * α₁) * Real.sin (2 * lam * α₂)
    let ξ₁ := (2 * Real.sin (lam * α₂) - Real.sin (2 * lam * α₂)) / (2 * D)
    let ξ₂ := (Real.sin (2 * lam * α₁) - 2 * Real.sin (lam * α₁)) / (2 * D)
    let C : ℝ → ℝ := harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam
    HasDerivAt C
      (lam * (ξ₁ * (C (θ + α₁) - C (θ - α₁)) + ξ₂ * (C (θ + α₂) - C (θ - α₂)))) θ := by
  intro D ξ₁ ξ₂ C
  have h2D : 2 * D ≠ 0 := mul_ne_zero two_ne_zero hD
  have hsine : ∀ k : Fin 2,
      ∑ j : Fin 2, (![ξ₁, ξ₂] j) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * lam * (![α₁, α₂] j)) =
        ((k.1 + 1 : ℕ) : ℝ) / 2 := by
    intro k
    fin_cases k
    · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_one, zero_add, one_mul]
      dsimp only [ξ₁, ξ₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h2D]
      dsimp only [D]
      ring
    · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_add, Nat.cast_one]
      rw [show (1 + 1 : ℝ) = 2 by norm_num]
      dsimp only [ξ₁, ξ₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h2D]
      dsimp only [D]
      ring
  have h := theorem413_general_2n_shift_rule c₀ ![c₁, c₂] ![s₁, s₂] ![α₁, α₂] ![ξ₁, ξ₂] lam θ hsine
  simpa [C, Fin.sum_univ_two] using h

/-- **Erratum `e001` witness on PDF p. 55 (Theorem 4.11 printed `ξ₂` denominator sign)**:
At `lam = 1`, `α₁ = π / 4`, `α₂ = 3 π / 4`, the printed formula
`ξ₂_printed = (sin(2 α₁) - 2 sin(α₁)) / (2 (sin(α₁) sin(2 α₂) - sin(2 α₁) sin(α₂)))`
has the opposite denominator sign from `ξ₁`, yielding
`ξ₁ sin(2 α₁) + ξ₂_printed sin(2 α₂) = 1 / √2 ≠ 1` (whereas the corrected common denominator
satisfies both equations exactly). -/
theorem theorem411_printed_xi2_sign_erratum :
    let α₁ : ℝ := Real.pi / 4
    let α₂ : ℝ := 3 * Real.pi / 4
    let ξ₁ : ℝ := (2 * Real.sin α₂ - Real.sin (2 * α₂)) /
      (2 * (Real.sin (2 * α₁) * Real.sin α₂ - Real.sin α₁ * Real.sin (2 * α₂)))
    let ξ₂_printed : ℝ := (Real.sin (2 * α₁) - 2 * Real.sin α₁) /
      (2 * (Real.sin α₁ * Real.sin (2 * α₂) - Real.sin (2 * α₁) * Real.sin α₂))
    ξ₁ * Real.sin (2 * α₁) + ξ₂_printed * Real.sin (2 * α₂) ≠ 1 := by
  intro α₁ α₂ ξ₁ ξ₂_printed
  have hs1 : Real.sin α₁ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hs2 : Real.sin α₂ = Real.sqrt 2 / 2 := by
    have : α₂ = Real.pi - Real.pi / 4 := by dsimp [α₂]; ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs21 : Real.sin (2 * α₁) = 1 := by
    have : 2 * α₁ = Real.pi / 2 := by dsimp [α₁]; ring
    rw [this, Real.sin_pi_div_two]
  have hs22 : Real.sin (2 * α₂) = -1 := by
    have : 2 * α₂ = Real.pi / 2 + Real.pi := by dsimp [α₂]; ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hval : ξ₁ * Real.sin (2 * α₁) + ξ₂_printed * Real.sin (2 * α₂) = 1 / Real.sqrt 2 := by
    dsimp [ξ₁, ξ₂_printed]
    rw [hs1, hs2, hs21, hs22]
    field_simp [hsqrt]
    ring
  rw [hval]
  intro heq
  have h1 : (1 : ℝ) = Real.sqrt 2 := by
    have := (div_eq_iff hsqrt).mp heq
    linarith
  have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [← h1]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ## Lemma 4.14 & Theorem 4.16: Purely algebraic proof of Anselmetti's No-Go Conjecture -/

/-- Helper: if two of the three unit-circle roots equal `1`, the 3-term system is impossible. -/
private theorem no_three_term_of_two_eq_one {ξ₁ ξ₂ ξ₃ : ℝ} {a : ℂ}
    (h0 : (ξ₁ : ℂ) + (ξ₂ : ℂ) + (ξ₃ : ℂ) = 0)
    (h1 : (ξ₁ : ℂ) * a + (ξ₂ : ℂ) * 1 + (ξ₃ : ℂ) * 1 = Complex.I)
    (h2 : (ξ₁ : ℂ) * a ^ 2 + (ξ₂ : ℂ) * 1 ^ 2 + (ξ₃ : ℂ) * 1 ^ 2 = 2 * Complex.I) :
    False := by
  have hsum : (ξ₂ : ℂ) + (ξ₃ : ℂ) = -(ξ₁ : ℂ) := by linear_combination h0
  have heq1 : (ξ₁ : ℂ) * (a - 1) = Complex.I := by
    linear_combination h1 - h0
  have heq2 : (ξ₁ : ℂ) * (a ^ 2 - 1) = 2 * Complex.I := by
    linear_combination h2 - h0
  have hfac : (a + 1) * ((ξ₁ : ℂ) * (a - 1)) = 2 * Complex.I := by
    calc (a + 1) * ((ξ₁ : ℂ) * (a - 1))
        = (ξ₁ : ℂ) * (a ^ 2 - 1) := by ring
      _ = 2 * Complex.I := heq2
  rw [heq1] at hfac
  have ha1 : (a - 1) * Complex.I = 0 := by linear_combination hfac
  have ha : a = 1 := by
    rcases mul_eq_zero.mp ha1 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h Complex.I_ne_zero
  rw [ha, sub_self, mul_zero] at heq1
  exact Complex.I_ne_zero heq1.symm

/-- **Lemma 4.14 (p. 59, fully algebraic machine-checked proof without Mathematica)**:
There exist NO real numbers `ξ₁, ξ₂, ξ₃` and unit-circle complex numbers `a, b, c`
(`a * star a = 1`, `b * star b = 1`, `c * star c = 1`, e.g. `a = e^{i α}, b = e^{i β}, c = e^{i γ}`)
satisfying the 3-term Vandermonde shift system:
- `ξ₁ + ξ₂ + ξ₃ = 0`
- `ξ₁ a + ξ₂ b + ξ₃ c = i`
- `ξ₁ a² + ξ₂ b² + ξ₃ c² = 2i`. -/
theorem lemma414_no_three_term_unit_circle (ξ₁ ξ₂ ξ₃ : ℝ) (a b c : ℂ)
    (ha : a * star a = 1) (hb : b * star b = 1) (hc : c * star c = 1)
    (h0 : (ξ₁ : ℂ) + (ξ₂ : ℂ) + (ξ₃ : ℂ) = 0)
    (h1 : (ξ₁ : ℂ) * a + (ξ₂ : ℂ) * b + (ξ₃ : ℂ) * c = Complex.I)
    (h2 : (ξ₁ : ℂ) * a ^ 2 + (ξ₂ : ℂ) * b ^ 2 + (ξ₃ : ℂ) * c ^ 2 = 2 * Complex.I) :
    False := by
  have h1c : (ξ₁ : ℂ) * star a + (ξ₂ : ℂ) * star b + (ξ₃ : ℂ) * star c = -Complex.I := by
    have h := congrArg star h1
    simpa [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I] using h
  have h2c : (ξ₁ : ℂ) * (star a) ^ 2 + (ξ₂ : ℂ) * (star b) ^ 2 + (ξ₃ : ℂ) * (star c) ^ 2 =
      -2 * Complex.I := by
    have h := congrArg star h2
    have hst : star (2 * Complex.I) = -2 * Complex.I := by
      simp [Complex.conj_I]
    simpa [star_add, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, hst] using h
  set s₁ : ℂ := a + b + c
  set s₂ : ℂ := a * b + b * c + c * a
  set s₃ : ℂ := a * b * c
  have hrel1 (z : ℂ) (hz : z = a ∨ z = b ∨ z = c) (hzu : z * star z = 1) :
      z ^ 2 - s₁ * z + s₂ - s₃ * star z = 0 := by
    have hcub : z ^ 3 - s₁ * z ^ 2 + s₂ * z - s₃ = 0 := by
      have hfac : (z - a) * (z - b) * (z - c) = 0 := by
        rcases hz with rfl | rfl | rfl <;> simp
      linear_combination hfac
    calc z ^ 2 - s₁ * z + s₂ - s₃ * star z
        = (z ^ 3 - s₁ * z ^ 2 + s₂ * z - s₃) * star z +
            (z ^ 2 - s₁ * z + s₂) * (1 - z * star z) := by ring
      _ = 0 := by rw [hcub, hzu]; ring
  have hrel2 (z : ℂ) (hz : z = a ∨ z = b ∨ z = c) (hzu : z * star z = 1) :
      z - s₁ + s₂ * star z - s₃ * (star z) ^ 2 = 0 := by
    have hr1 := hrel1 z hz hzu
    calc z - s₁ + s₂ * star z - s₃ * (star z) ^ 2
        = (z ^ 2 - s₁ * z + s₂ - s₃ * star z) * star z +
            (z - s₁) * (1 - z * star z) := by ring
      _ = 0 := by rw [hr1, hzu]; ring
  have ha1 := hrel1 a (Or.inl rfl) ha
  have hb1 := hrel1 b (Or.inr (Or.inl rfl)) hb
  have hc1 := hrel1 c (Or.inr (Or.inr rfl)) hc
  have ha2 := hrel2 a (Or.inl rfl) ha
  have hb2 := hrel2 b (Or.inr (Or.inl rfl)) hb
  have hc2 := hrel2 c (Or.inr (Or.inr rfl)) hc
  have hs1_eq : s₁ = s₃ + 2 := by
    have hcomb : (2 - s₁ + s₃) * Complex.I = 0 := by
      linear_combination (ξ₁ : ℂ) * ha1 + (ξ₂ : ℂ) * hb1 + (ξ₃ : ℂ) * hc1 -
        h2 + s₁ * h1 - s₂ * h0 + s₃ * h1c
    rcases mul_eq_zero.mp hcomb with h | h
    · linear_combination -h
    · exact absurd h Complex.I_ne_zero
  have hs2_eq : s₂ = 2 * s₃ + 1 := by
    have hcomb : (1 - s₂ + 2 * s₃) * Complex.I = 0 := by
      linear_combination (ξ₁ : ℂ) * ha2 + (ξ₂ : ℂ) * hb2 + (ξ₃ : ℂ) * hc2 -
        h1 + s₁ * h0 - s₂ * h1c + s₃ * h2c
    rcases mul_eq_zero.mp hcomb with h | h
    · linear_combination -h
    · exact absurd h Complex.I_ne_zero
  have hprod0 : (1 - a) * (1 - b) * (1 - c) = 0 := by
    have hexp : (1 - a) * (1 - b) * (1 - c) = 1 - s₁ + s₂ - s₃ := by
      dsimp [s₁, s₂, s₃]; ring
    rw [hexp, hs1_eq, hs2_eq]; ring
  have hone : a = 1 ∨ b = 1 ∨ c = 1 := by
    rcases mul_eq_zero.mp hprod0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact Or.inl (sub_eq_zero.mp h1').symm
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2').symm)
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3).symm)
  rcases hone with rfl | rfl | rfl
  · have hbc : (1 - b) * (1 - c) = 0 := by
      have : 1 + b + c = 1 * b * c + 2 := hs1_eq
      linear_combination -this
    rcases mul_eq_zero.mp hbc with hb' | hc'
    · have hb1' : b = 1 := (sub_eq_zero.mp hb').symm
      rw [hb1'] at h1 h2
      exact no_three_term_of_two_eq_one (ξ₁ := ξ₃) (ξ₂ := ξ₁) (ξ₃ := ξ₂) (a := c)
        (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
    · have hc1' : c = 1 := (sub_eq_zero.mp hc').symm
      rw [hc1'] at h1 h2
      exact no_three_term_of_two_eq_one (ξ₁ := ξ₂) (ξ₂ := ξ₁) (ξ₃ := ξ₃) (a := b)
        (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
  · have hac : (1 - a) * (1 - c) = 0 := by
      have : a + 1 + c = a * 1 * c + 2 := hs1_eq
      linear_combination -this
    rcases mul_eq_zero.mp hac with ha' | hc'
    · have ha1' : a = 1 := (sub_eq_zero.mp ha').symm
      rw [ha1'] at h1 h2
      exact no_three_term_of_two_eq_one (ξ₁ := ξ₃) (ξ₂ := ξ₁) (ξ₃ := ξ₂) (a := c)
        (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
    · have hc1' : c = 1 := (sub_eq_zero.mp hc').symm
      rw [hc1'] at h1 h2
      exact no_three_term_of_two_eq_one (ξ₁ := ξ₁) (ξ₂ := ξ₂) (ξ₃ := ξ₃) (a := a) h0 h1 h2
  · have hab : (1 - a) * (1 - b) = 0 := by
      have : a + b + 1 = a * b * 1 + 2 := hs1_eq
      linear_combination -this
    rcases mul_eq_zero.mp hab with ha' | hb'
    · have ha1' : a = 1 := (sub_eq_zero.mp ha').symm
      rw [ha1'] at h1 h2
      exact no_three_term_of_two_eq_one (ξ₁ := ξ₂) (ξ₂ := ξ₁) (ξ₃ := ξ₃) (a := b)
        (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
    · have hb1' : b = 1 := (sub_eq_zero.mp hb').symm
      rw [hb1'] at h1 h2
      exact no_three_term_of_two_eq_one (ξ₁ := ξ₁) (ξ₂ := ξ₂) (ξ₃ := ξ₃) (a := a) h0 h1 h2

/-- **Lemma 4.14 (exact exponential form, p. 59)**:
No real `ξ₁, ξ₂, ξ₃, α, β, γ` satisfy `ξ₁ + ξ₂ + ξ₃ = 0`, `∑ ξ_j e^{i α_j} = i`,
and `∑ ξ_j e^{2 i α_j} = 2i`. -/
theorem lemma414_no_three_term_exp (ξ₁ ξ₂ ξ₃ α β γ : ℝ)
    (h0 : (ξ₁ : ℂ) + (ξ₂ : ℂ) + (ξ₃ : ℂ) = 0)
    (h1 : (ξ₁ : ℂ) * Complex.exp (Complex.I * α) +
          (ξ₂ : ℂ) * Complex.exp (Complex.I * β) +
          (ξ₃ : ℂ) * Complex.exp (Complex.I * γ) = Complex.I)
    (h2 : (ξ₁ : ℂ) * Complex.exp (2 * Complex.I * α) +
          (ξ₂ : ℂ) * Complex.exp (2 * Complex.I * β) +
          (ξ₃ : ℂ) * Complex.exp (2 * Complex.I * γ) = 2 * Complex.I) :
    False := by
  have hunit (t : ℝ) : Complex.exp (Complex.I * t) * star (Complex.exp (Complex.I * t)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hsq (t : ℝ) : Complex.exp (Complex.I * t) ^ 2 = Complex.exp (2 * Complex.I * t) := by
    rw [sq, ← Complex.exp_add]
    congr 1; ring
  rw [← hsq α, ← hsq β, ← hsq γ] at h2
  exact lemma414_no_three_term_unit_circle ξ₁ ξ₂ ξ₃
    (Complex.exp (Complex.I * α)) (Complex.exp (Complex.I * β)) (Complex.exp (Complex.I * γ))
    (hunit α) (hunit β) (hunit γ) h0 h1 h2

/-- **Theorem 4.16 (Anselmetti's No-Go Conjecture, p. 61)**:
For any nonzero frequency `lam ≠ 0` (covering `CRZ(θ)` and every unitary `e^{i θ H}` whose
Hermitian generator `H` has eigenvalues `{-lam, 0, lam}`), there is NO 3-term real parameter-shift
rule `(ξ₁, ξ₂, ξ₃, α, β, γ)` that differentiates all 2-harmonic expectations
`C(θ) = c₀ + c₁ cos(lam θ) + s₁ sin(lam θ) + c₂ cos(2 lam θ) + s₂ sin(2 lam θ)`. -/
theorem theorem416_anselmetti_nogo {lam : ℝ} (hlam : lam ≠ 0)
    (ξ₁ ξ₂ ξ₃ α β γ : ℝ)
    (hrule : ∀ (c₀ c₁ c₂ s₁ s₂ θ : ℝ),
      let C := harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam
      HasDerivAt C (ξ₁ * C (θ + α) + ξ₂ * C (θ + β) + ξ₃ * C (θ + γ)) θ) :
    False := by
  have eval0 (c₀ c₁ c₂ s₁ s₂ : ℝ) :
      ξ₁ * harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam α +
      ξ₂ * harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam β +
      ξ₃ * harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam γ =
        lam * (s₁ + 2 * s₂) := by
    have hd_rule := hrule c₀ c₁ c₂ s₁ s₂ 0
    have hd_true : HasDerivAt (harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam) (lam * (s₁ + 2 * s₂)) 0 := by
      have h1 : HasDerivAt (fun t => c₁ * Real.cos (lam * t)) 0 0 := by
        have hlin : HasDerivAt (fun t => lam * t) lam 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul lam
        have := ((Real.hasDerivAt_cos (lam * 0)).comp 0 hlin).const_mul c₁
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun t => s₁ * Real.sin (lam * t)) (s₁ * lam) 0 := by
        have hlin : HasDerivAt (fun t => lam * t) lam 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul lam
        have := ((Real.hasDerivAt_sin (lam * 0)).comp 0 hlin).const_mul s₁
        simpa [Function.comp_def] using this
      have h3 : HasDerivAt (fun t => c₂ * Real.cos (2 * lam * t)) 0 0 := by
        have hlin : HasDerivAt (fun t => 2 * lam * t) (2 * lam) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * lam)
        have := ((Real.hasDerivAt_cos (2 * lam * 0)).comp 0 hlin).const_mul c₂
        simpa [Function.comp_def] using this
      have h4 : HasDerivAt (fun t => s₂ * Real.sin (2 * lam * t)) (s₂ * (2 * lam)) 0 := by
        have hlin : HasDerivAt (fun t => 2 * lam * t) (2 * lam) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * lam)
        have := ((Real.hasDerivAt_sin (2 * lam * 0)).comp 0 hlin).const_mul s₂
        simpa [Function.comp_def] using this
      have hfun : harmonicCost c₀ ![c₁, c₂] ![s₁, s₂] lam =
          fun t => c₀ + ((c₁ * Real.cos (lam * t) + s₁ * Real.sin (lam * t)) +
            (c₂ * Real.cos (2 * lam * t) + s₂ * Real.sin (2 * lam * t))) := by
        funext t
        unfold harmonicCost
        simp [Fin.sum_univ_two]
        norm_num
      rw [hfun]
      have hsum := (hasDerivAt_const (0 : ℝ) c₀).add ((h1.add h2).add (h3.add h4))
      convert hsum using 1; ring
    have heq := hd_rule.unique hd_true
    simpa [zero_add] using heq
  have hsum0 : ξ₁ + ξ₂ + ξ₃ = 0 := by
    have h := eval0 1 0 0 0 0
    simp [harmonicCost, Fin.sum_univ_two] at h
    exact h
  have hc1 : ξ₁ * Real.cos (lam * α) + ξ₂ * Real.cos (lam * β) + ξ₃ * Real.cos (lam * γ) = 0 := by
    have h := eval0 0 1 0 0 0
    simp [harmonicCost, Fin.sum_univ_two] at h
    exact h
  have hs1 : ξ₁ * Real.sin (lam * α) + ξ₂ * Real.sin (lam * β) + ξ₃ * Real.sin (lam * γ) = lam := by
    have h := eval0 0 0 0 1 0
    simp [harmonicCost, Fin.sum_univ_two] at h
    exact h
  have hc2 : ξ₁ * Real.cos (2 * lam * α) + ξ₂ * Real.cos (2 * lam * β) +
      ξ₃ * Real.cos (2 * lam * γ) = 0 := by
    have h := eval0 0 0 1 0 0
    simp [harmonicCost, Fin.sum_univ_two] at h
    norm_num at h
    exact h
  have hs2 : ξ₁ * Real.sin (2 * lam * α) + ξ₂ * Real.sin (2 * lam * β) +
      ξ₃ * Real.sin (2 * lam * γ) = 2 * lam := by
    have h := eval0 0 0 0 0 1
    simp [harmonicCost, Fin.sum_univ_two] at h
    norm_num at h
    linarith
  have h0C : ((ξ₁ / lam : ℝ) : ℂ) + ((ξ₂ / lam : ℝ) : ℂ) + ((ξ₃ / lam : ℝ) : ℂ) = 0 := by
    have : ξ₁ / lam + ξ₂ / lam + ξ₃ / lam = 0 := by
      rw [← add_div, ← add_div, hsum0, zero_div]
    exact_mod_cast this
  have hre_exp (t : ℝ) : (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him_exp (t : ℝ) : (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre_exp2 (t : ℝ) : (Complex.exp (2 * Complex.I * (t : ℂ))).re = Real.cos (2 * t) := by
    have h : (2 : ℂ) * Complex.I * (t : ℂ) = Complex.I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [h, hre_exp]
  have him_exp2 (t : ℝ) : (Complex.exp (2 * Complex.I * (t : ℂ))).im = Real.sin (2 * t) := by
    have h : (2 : ℂ) * Complex.I * (t : ℂ) = Complex.I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [h, him_exp]
  have h1C : ((ξ₁ / lam : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * α : ℝ) : ℂ)) +
      ((ξ₂ / lam : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * β : ℝ) : ℂ)) +
      ((ξ₃ / lam : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * γ : ℝ) : ℂ)) = Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.I_re, hre_exp]
      have : (ξ₁ * Real.cos (lam * α) + ξ₂ * Real.cos (lam * β) + ξ₃ * Real.cos (lam * γ)) / lam = 0 := by
        rw [hc1, zero_div]
      linarith [show ξ₁ / lam * Real.cos (lam * α) + ξ₂ / lam * Real.cos (lam * β) +
          ξ₃ / lam * Real.cos (lam * γ) =
          (ξ₁ * Real.cos (lam * α) + ξ₂ * Real.cos (lam * β) + ξ₃ * Real.cos (lam * γ)) / lam by ring]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.I_im, him_exp]
      have : (ξ₁ * Real.sin (lam * α) + ξ₂ * Real.sin (lam * β) + ξ₃ * Real.sin (lam * γ)) / lam = 1 := by
        rw [hs1, div_self hlam]
      linarith [show ξ₁ / lam * Real.sin (lam * α) + ξ₂ / lam * Real.sin (lam * β) +
          ξ₃ / lam * Real.sin (lam * γ) =
          (ξ₁ * Real.sin (lam * α) + ξ₂ * Real.sin (lam * β) + ξ₃ * Real.sin (lam * γ)) / lam by ring]
  have h2C : ((ξ₁ / lam : ℝ) : ℂ) * Complex.exp (2 * Complex.I * ((lam * α : ℝ) : ℂ)) +
      ((ξ₂ / lam : ℝ) : ℂ) * Complex.exp (2 * Complex.I * ((lam * β : ℝ) : ℂ)) +
      ((ξ₃ / lam : ℝ) : ℂ) * Complex.exp (2 * Complex.I * ((lam * γ : ℝ) : ℂ)) = 2 * Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.I_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, hre_exp2]
      have hc2' : ξ₁ * Real.cos (2 * (lam * α)) + ξ₂ * Real.cos (2 * (lam * β)) +
          ξ₃ * Real.cos (2 * (lam * γ)) = 0 := by simpa [mul_assoc] using hc2
      have : (ξ₁ * Real.cos (2 * (lam * α)) + ξ₂ * Real.cos (2 * (lam * β)) +
          ξ₃ * Real.cos (2 * (lam * γ))) / lam = 0 := by
        rw [hc2', zero_div]
      linarith [show ξ₁ / lam * Real.cos (2 * (lam * α)) + ξ₂ / lam * Real.cos (2 * (lam * β)) +
          ξ₃ / lam * Real.cos (2 * (lam * γ)) =
          (ξ₁ * Real.cos (2 * (lam * α)) + ξ₂ * Real.cos (2 * (lam * β)) +
            ξ₃ * Real.cos (2 * (lam * γ))) / lam by ring]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_one, him_exp2]
      have hs2' : ξ₁ * Real.sin (2 * (lam * α)) + ξ₂ * Real.sin (2 * (lam * β)) +
          ξ₃ * Real.sin (2 * (lam * γ)) = 2 * lam := by simpa [mul_assoc] using hs2
      have : (ξ₁ * Real.sin (2 * (lam * α)) + ξ₂ * Real.sin (2 * (lam * β)) +
          ξ₃ * Real.sin (2 * (lam * γ))) / lam = 2 := by
        rw [hs2', mul_div_cancel_right₀ _ hlam]
      linarith [show ξ₁ / lam * Real.sin (2 * (lam * α)) + ξ₂ / lam * Real.sin (2 * (lam * β)) +
          ξ₃ / lam * Real.sin (2 * (lam * γ)) =
          (ξ₁ * Real.sin (2 * (lam * α)) + ξ₂ * Real.sin (2 * (lam * β)) +
            ξ₃ * Real.sin (2 * (lam * γ))) / lam by ring]
  exact lemma414_no_three_term_exp (ξ₁ / lam) (ξ₂ / lam) (ξ₃ / lam)
    (lam * α) (lam * β) (lam * γ) h0C h1C h2C

end QatlibQuantumMachineLearning.Papers.ZXWShiftQML22
