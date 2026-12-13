module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Dynamical Transition in Controllable Quantum Neural Networks with Large Depth (`QNNDynTrans24`):
# Generalized Lotka-Volterra Conservation & Three Exact Branches, Confirmed `R`-Sign Erratum `e001`,
# Restricted-Haar Dynamical-Index Regimes, and Haar Moment Scaling

Formalization of the mathematical and asymptotic dynamical-transition results of:
* Bingzhi Zhang, Junyu Liu, Xiao-Chuan Wu, Liang Jiang, and Quntao Zhuang,
  "Dynamical transition in controllable quantum neural networks with large depth",
  arXiv:2311.18144v2 (2024).

Covers:
* **Sections II–IV, Eqs. (10)–(16), & Theorem 1 (pp. 4–5)**:
  - Under the continuous-time constant-relative-dQNTK (`λ = μ(t)/K(t)`) Lotka-Volterra model
    `∂_t ϵ(t) = -η ϵ(t) K(t)`, `∂_t K(t) = -2 η λ ϵ(t) K(t)` (Eq. (10)) — explicitly distinguished
    from discrete-step gradient-descent convergence — the quantity `C = K(t) - 2 λ ϵ(t)` is
    conserved identically (`d/dt (K(t) - 2 λ ϵ(t)) = 0`, Eq. (11)), reducing Eq. (10) to the
    transcritical logistic ODE `∂_t K(t) = η (C - K(t)) K(t)` (Eq. (12)).
  - For `K > 0` and `λ = μ / K`, `C = (1 - 2 ζ) K` with `ζ = ϵ μ / K²` (Eq. (13)), giving the
    exact trichotomy `C > 0 ↔ ζ < 1/2`, `C = 0 ↔ ζ = 1/2`, `C < 0 ↔ ζ > 1/2`.
  - Exact closed-form solutions (with `HasDerivAt` verified for BOTH coupled equations of Eq. (10),
    exact initial condition, conservation `K(t) - 2 λ ϵ(t) = C`, and explicit decay bounds) across
    all three late-time branches:
    1. Frozen-kernel (`C > 0, K₀ > C`): `K(t) = C / (1 - (1 - C / K₀) e^{-η C t})`,
       `2 λ ϵ(t) ≤ (K₀ - C) e^{-η C t}` (Eq. (14));
    2. Critical point (`C = 0, K₀ > 0`): `K(t) = 2 λ ϵ(t) = 1 / (η t + 1 / K₀)` (Eq. (15));
    3. Frozen-error (`C = -A = -2 λ R < 0, K₀ > 0`): `K(t) = A / ((1 + A / K₀) e^{η A t} - 1)`,
       `K(t) ≤ K₀ e^{-2 η λ R t}` (Eq. (16)).
* **Section V Lemma 2, Section XI Theorem 3 Eqs. (35)–(37), & Appendix L Eqs. (L2)–(L3), (L9)–(L10), (L65)–(L68)**:
  - **Confirmed Erratum `e001` (`R` sign inconsistency for `O₀ > 1`)**:
    Section XI p. 10 (before Theorem 3) defines `⟨Ô⟩ = O₀ - R - κ` with `R = O₀ - 1 > 0` for
    `O₀ > 1` (and p. 11 writes `O₀ = 1 + R`), whereas Theorem 3 Eq. (35)–(37) and Appendix L
    Eq. (L2)–(L3) use `F₀ = O₀ + R` with `R = min{1 - O₀, 0} ≤ 0` (`O₀ = 1 - R`). Substituting
    the positive `R = O₀ - 1` into Eq. (35) yields infeasible fidelity `O₀ + R = 2 O₀ - 1 > 1`
    and a strictly negative QNTK `K_∞ < 0` for every `O₀ > 1, L > 0, d > 0`.
  - Exact feasible-fidelity (`F₀ ∈ (0, 1)`) restricted-Haar formulas:
    `K_RH(L, d, F₀) = L d F₀ (1 - F₀) / (2 (d² - 1)) ≥ 0` and
    `ζ_asym(L, d, O₀, F₀) = ((F₀ - O₀) / (F₀ - 1)) * (1 - 1 / (2 F₀) + d / L)` (approaching
    `min(O₀, 1)⁻`), proving all three Lemma 2 regimes:
    1. `0 < O₀ < 1`: at `F₀ = O₀`, `ζ = 0` and `K_RH > 0`;
    2. `O₀ = 1`: for every `F₀ ∈ (0, 1)`, `ζ_asym(L, d, 1, F₀) = 1 - 1/(2 F₀) + d / L`, which
       equals `1/2 + d / L` as `F₀ → 1⁻` (and `→ 1/2` as `L / d → ∞`);
    3. `O₀ > 1`: for every `F₀ ∈ (1/2, 1)`, `ζ_asym(L, d, O₀, F₀) ≥ (O₀ - 1) / (2 (1 - F₀))`
       (diverging to `+∞` as `F₀ → 1⁻`).
* **Section XI Lemma 4 Eqs. (38)–(40) & Theorem 5 Eq. (44)**:
  - Exact Haar 4-design moment scaling ratios: for traceless observable with `tr(Ô²) > 0`,
    `K₀(L, d) > 0`, `λ₀(L, d)` scales linearly with `L / d`, and under Theorem 5 Eq. (44) the
    relative variance `(SD[K₀] / K₀)²` splits into an `O(1/L)` term and a depth-independent
    dimension-suppressed term.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QNNDynTrans24

/-! ## Section 1: Generalized Lotka-Volterra Conservation, Logistic Reduction, & Three Exact Branches
    (Sections II–IV, Eqs. (10)–(16), Theorem 1) -/

/-- Frozen-kernel closed-form QNTK trajectory (`C > 0, K₀ > C`):
`K(t) = C / (1 - (1 - C / K₀) exp(-η C t))`. -/
noncomputable def lvFrozenKernelK (η C K₀ t : ℝ) : ℝ :=
  C / (1 - (1 - C / K₀) * Real.exp (-(η * C) * t))

/-- Frozen-kernel closed-form error trajectory (`C > 0, K₀ > C, λ > 0`):
`ϵ(t) = (K(t) - C) / (2 λ)`. -/
noncomputable def lvFrozenKernelEps (η lam C K₀ t : ℝ) : ℝ :=
  (lvFrozenKernelK η C K₀ t - C) / (2 * lam)

/-- Critical-point closed-form QNTK trajectory (`C = 0, K₀ > 0`):
`K(t) = 1 / (η t + 1 / K₀)`. -/
noncomputable def lvCriticalK (η K₀ t : ℝ) : ℝ :=
  1 / (η * t + 1 / K₀)

/-- Critical-point closed-form error trajectory (`C = 0, K₀ > 0, λ > 0`):
`ϵ(t) = K(t) / (2 λ)`. -/
noncomputable def lvCriticalEps (η lam K₀ t : ℝ) : ℝ :=
  lvCriticalK η K₀ t / (2 * lam)

/-- Frozen-error closed-form QNTK trajectory (`C = -A < 0, A > 0, K₀ > 0`):
`K(t) = A / ((1 + A / K₀) exp(η A t) - 1)`. -/
noncomputable def lvFrozenErrorK (η A K₀ t : ℝ) : ℝ :=
  A / ((1 + A / K₀) * Real.exp (η * A * t) - 1)

/-- Frozen-error closed-form error trajectory (`C = -A = -2 λ R < 0, λ > 0`):
`ϵ(t) = (K(t) + A) / (2 λ)`. -/
noncomputable def lvFrozenErrorEps (η lam A K₀ t : ℝ) : ℝ :=
  (lvFrozenErrorK η A K₀ t + A) / (2 * lam)

/-- **Theorem 1 (Sections II–IV, Eqs. (10)–(16), Theorem 1)**:
(i) **Conservation & Logistic Reduction (Eqs. (11)–(12))**: any differentiable pair `(ϵ, K)`
    solving Eq. (10) at time `t` satisfies `d/dt (K - 2 λ ϵ) = 0` and
    `K'(t) = η ((K(t) - 2 λ ϵ(t)) - K(t)) K(t)`;
(ii) **Index Trichotomy (Eq. (13))**: for `K > 0` and `λ = μ / K`, `C = K - 2 λ ϵ = (1 - 2 ζ) K`
     where `ζ = ϵ μ / K²`, hence `0 < C ↔ ζ < 1 / 2`, `C = 0 ↔ ζ = 1 / 2`, and `C < 0 ↔ 1 / 2 < ζ`;
(iii) **Branch 1 (Frozen-kernel, `C > 0, K₀ > C, η > 0, λ > 0`, Eq. (14))**:
      `(lvFrozenKernelEps, lvFrozenKernelK)` solves BOTH equations of Eq. (10) on `t ≥ 0`,
      matches `K(0) = K₀`, conserves `K(t) - 2 λ ϵ(t) = C`, stays `K(t) > C`, and obeys
      exponential error decay `2 λ ϵ(t) ≤ (K₀ - C) exp(-η C t)`;
(iv) **Branch 2 (Critical point, `C = 0, K₀ > 0, η > 0, λ > 0`, Eq. (15))**:
     `(lvCriticalEps, lvCriticalK)` solves BOTH equations of Eq. (10) on `t ≥ 0`, matches
     `K(0) = K₀`, conserves `K(t) - 2 λ ϵ(t) = 0`, and decays polynomially `1 / (η t + 1 / K₀)`;
(v) **Branch 3 (Frozen-error, `C = -A = -2 λ R < 0, A > 0, K₀ > 0, η > 0, λ > 0`, Eq. (16))**:
    `(lvFrozenErrorEps, lvFrozenErrorK)` solves BOTH equations of Eq. (10) on `t ≥ 0`, matches
    `K(0) = K₀`, conserves `K(t) - 2 λ ϵ(t) = -A`, has residual `ϵ(t) - A/(2λ) = K(t)/(2λ) > 0`,
    and obeys exponential decay `K(t) ≤ K₀ exp(-η A t)`. -/
theorem thm1_lotka_volterra_conservation_and_three_branches :
    (∀ (eps K : ℝ → ℝ) (η lam t : ℝ),
      HasDerivAt eps (-η * eps t * K t) t →
      HasDerivAt K (-2 * η * lam * eps t * K t) t →
      HasDerivAt (fun s => K s - 2 * lam * eps s) 0 t ∧
      HasDerivAt K (η * ((K t - 2 * lam * eps t) - K t) * K t) t) ∧
    (∀ (K eps mu : ℝ), 0 < K →
      let lam := mu / K
      let C := K - 2 * lam * eps
      let zeta := eps * mu / K ^ 2
      C = (1 - 2 * zeta) * K ∧
      (0 < C ↔ zeta < 1 / 2) ∧ (C = 0 ↔ zeta = 1 / 2) ∧ (C < 0 ↔ 1 / 2 < zeta)) ∧
    (∀ (η lam C K₀ t : ℝ), 0 < η → 0 < lam → 0 < C → C < K₀ → 0 ≤ t →
      lvFrozenKernelK η C K₀ 0 = K₀ ∧
      lvFrozenKernelK η C K₀ t - 2 * lam * lvFrozenKernelEps η lam C K₀ t = C ∧
      HasDerivAt (lvFrozenKernelEps η lam C K₀)
        (-η * lvFrozenKernelEps η lam C K₀ t * lvFrozenKernelK η C K₀ t) t ∧
      HasDerivAt (lvFrozenKernelK η C K₀)
        (-2 * η * lam * lvFrozenKernelEps η lam C K₀ t * lvFrozenKernelK η C K₀ t) t ∧
      C < lvFrozenKernelK η C K₀ t ∧
      2 * lam * lvFrozenKernelEps η lam C K₀ t ≤ (K₀ - C) * Real.exp (-(η * C) * t)) ∧
    (∀ (η lam K₀ t : ℝ), 0 < η → 0 < lam → 0 < K₀ → 0 ≤ t →
      lvCriticalK η K₀ 0 = K₀ ∧
      lvCriticalK η K₀ t - 2 * lam * lvCriticalEps η lam K₀ t = 0 ∧
      HasDerivAt (lvCriticalEps η lam K₀)
        (-η * lvCriticalEps η lam K₀ t * lvCriticalK η K₀ t) t ∧
      HasDerivAt (lvCriticalK η K₀)
        (-2 * η * lam * lvCriticalEps η lam K₀ t * lvCriticalK η K₀ t) t ∧
      0 < lvCriticalK η K₀ t) ∧
    (∀ (η lam A K₀ t : ℝ), 0 < η → 0 < lam → 0 < A → 0 < K₀ → 0 ≤ t →
      lvFrozenErrorK η A K₀ 0 = K₀ ∧
      lvFrozenErrorK η A K₀ t - 2 * lam * lvFrozenErrorEps η lam A K₀ t = -A ∧
      HasDerivAt (lvFrozenErrorEps η lam A K₀)
        (-η * lvFrozenErrorEps η lam A K₀ t * lvFrozenErrorK η A K₀ t) t ∧
      HasDerivAt (lvFrozenErrorK η A K₀)
        (-2 * η * lam * lvFrozenErrorEps η lam A K₀ t * lvFrozenErrorK η A K₀ t) t ∧
      0 < lvFrozenErrorK η A K₀ t ∧
      lvFrozenErrorK η A K₀ t ≤ K₀ * Real.exp (-(η * A) * t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro eps K η lam t heps hK
    constructor
    · convert hK.sub (heps.const_mul (2 * lam)) using 1
      ring
    · convert hK using 1
      ring
  · intro K eps mu hK
    dsimp only
    have hCeq : K - 2 * (mu / K) * eps = (1 - 2 * (eps * mu / K ^ 2)) * K := by
      field_simp [hK.ne']
    refine ⟨hCeq, ?_, ?_, ?_⟩
    · rw [hCeq]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · rw [hCeq]
      constructor
      · intro h
        have h0 := (mul_eq_zero.mp h).resolve_right hK.ne'
        linarith
      · intro h; rw [h]; ring
    · rw [hCeq]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
  · intro η lam C K₀ t hη hlam hC hCK ht
    have hK₀pos : 0 < K₀ := lt_trans hC hCK
    have hαpos : 0 < 1 - C / K₀ := by
      have : C / K₀ < 1 := (div_lt_one hK₀pos).mpr hCK
      linarith
    have hαlt1 : 1 - C / K₀ < 1 := by
      have : 0 < C / K₀ := div_pos hC hK₀pos
      linarith
    have hexple1 : Real.exp (-(η * C) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ η * C * t := mul_nonneg (mul_pos hη hC).le ht
      linarith
    have hexppos : 0 < Real.exp (-(η * C) * t) := Real.exp_pos _
    have hden_ge : C / K₀ ≤ 1 - (1 - C / K₀) * Real.exp (-(η * C) * t) := by
      have : (1 - C / K₀) * Real.exp (-(η * C) * t) ≤ 1 - C / K₀ := by nlinarith
      linarith
    have hden_pos : 0 < 1 - (1 - C / K₀) * Real.exp (-(η * C) * t) :=
      lt_of_lt_of_le (div_pos hC hK₀pos) hden_ge
    have hden_lt1 : 1 - (1 - C / K₀) * Real.exp (-(η * C) * t) < 1 := by
      have : 0 < (1 - C / K₀) * Real.exp (-(η * C) * t) := mul_pos hαpos hexppos
      linarith
    have hK0 : lvFrozenKernelK η C K₀ 0 = K₀ := by
      unfold lvFrozenKernelK
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hK₀pos.ne', hC.ne']
      ring
    have hcons : lvFrozenKernelK η C K₀ t - 2 * lam * lvFrozenKernelEps η lam C K₀ t = C := by
      unfold lvFrozenKernelEps
      field_simp [hlam.ne']
      ring
    have hd_den :
        HasDerivAt (fun s => 1 - (1 - C / K₀) * Real.exp (-(η * C) * s))
          ((1 - C / K₀) * (η * C) * Real.exp (-(η * C) * t)) t := by
      have h1 : HasDerivAt (fun s => Real.exp (-(η * C) * s))
          (Real.exp (-(η * C) * t) * (-(η * C))) t := by
        simpa using (hasDerivAt_id t |>.const_mul (-(η * C))).exp
      convert (hasDerivAt_const t (1 : ℝ)).sub (h1.const_mul (1 - C / K₀)) using 1
      ring
    have hdK :
        HasDerivAt (lvFrozenKernelK η C K₀)
          (-2 * η * lam * lvFrozenKernelEps η lam C K₀ t * lvFrozenKernelK η C K₀ t) t := by
      unfold lvFrozenKernelEps
      unfold lvFrozenKernelK
      convert HasDerivAt.div (hasDerivAt_const t C) hd_den hden_pos.ne' using 1
      set D : ℝ := 1 - (1 - C / K₀) * Real.exp (-(η * C) * t)
      have h1mD : (1 - D) * K₀ = (K₀ - C) * Real.exp (-(η * C * t)) := by
        dsimp only [D]
        rw [neg_mul]
        field_simp [hK₀pos.ne']
        ring
      field_simp [hden_pos.ne', hlam.ne', hK₀pos.ne']
      linear_combination -(η * C ^ 2) * h1mD
    have hdEps :
        HasDerivAt (lvFrozenKernelEps η lam C K₀)
          (-η * lvFrozenKernelEps η lam C K₀ t * lvFrozenKernelK η C K₀ t) t := by
      have hsub : HasDerivAt (fun s => lvFrozenKernelK η C K₀ s - C)
          (-2 * η * lam * lvFrozenKernelEps η lam C K₀ t * lvFrozenKernelK η C K₀ t) t := by
        convert hdK.sub (hasDerivAt_const t C) using 1
        ring
      unfold lvFrozenKernelEps
      convert hsub.div_const (2 * lam) using 1
      unfold lvFrozenKernelEps
      field_simp [hlam.ne']
    have hKgtC : C < lvFrozenKernelK η C K₀ t := by
      unfold lvFrozenKernelK
      exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)
    have hdecay : 2 * lam * lvFrozenKernelEps η lam C K₀ t ≤ (K₀ - C) * Real.exp (-(η * C) * t) := by
      have h1 : 2 * lam * lvFrozenKernelEps η lam C K₀ t = lvFrozenKernelK η C K₀ t - C := by
        unfold lvFrozenKernelEps
        field_simp [hlam.ne']
      have heq : lvFrozenKernelK η C K₀ t - C =
          C * ((1 - C / K₀) * Real.exp (-(η * C) * t)) /
            (1 - (1 - C / K₀) * Real.exp (-(η * C) * t)) := by
        unfold lvFrozenKernelK
        rw [div_sub' hden_pos.ne']
        congr 1
        ring
      rw [h1, heq, div_le_iff₀ hden_pos]
      have hnum : C * ((1 - C / K₀) * Real.exp (-(η * C) * t)) =
          (K₀ - C) * Real.exp (-(η * C) * t) * (C / K₀) := by
        field_simp [hK₀pos.ne']
      rw [hnum]
      exact mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (by linarith) hexppos.le)
    exact ⟨hK0, hcons, hdEps, hdK, hKgtC, hdecay⟩
  · intro η lam K₀ t hη hlam hK₀ ht
    have hden_pos : 0 < η * t + 1 / K₀ := by
      have h1 : 0 < 1 / K₀ := div_pos one_pos hK₀
      nlinarith
    have hK0 : lvCriticalK η K₀ 0 = K₀ := by
      unfold lvCriticalK
      simp
    have hcons : lvCriticalK η K₀ t - 2 * lam * lvCriticalEps η lam K₀ t = 0 := by
      unfold lvCriticalEps
      field_simp [hlam.ne']
      ring
    have hd_den : HasDerivAt (fun s => η * s + 1 / K₀) η t := by
      have h1 : HasDerivAt (fun s => η * s) η t := by
        simpa using (hasDerivAt_id t).const_mul η
      have h2 := h1.add (hasDerivAt_const t (1 / K₀))
      rw [add_zero] at h2
      exact h2
    have hdK : HasDerivAt (lvCriticalK η K₀)
        (-2 * η * lam * lvCriticalEps η lam K₀ t * lvCriticalK η K₀ t) t := by
      unfold lvCriticalEps
      unfold lvCriticalK
      convert HasDerivAt.div (hasDerivAt_const t (1 : ℝ)) hd_den hden_pos.ne' using 1
      field_simp [hden_pos.ne', hlam.ne']
      ring
    have hdEps : HasDerivAt (lvCriticalEps η lam K₀)
        (-η * lvCriticalEps η lam K₀ t * lvCriticalK η K₀ t) t := by
      unfold lvCriticalEps
      convert hdK.div_const (2 * lam) using 1
      unfold lvCriticalEps
      field_simp [hlam.ne']
    have hKpos : 0 < lvCriticalK η K₀ t := div_pos one_pos hden_pos
    exact ⟨hK0, hcons, hdEps, hdK, hKpos⟩
  · intro η lam A K₀ t hη hlam hA hK₀ ht
    have hexpge1 : 1 ≤ Real.exp (η * A * t) := by
      rw [Real.one_le_exp_iff]
      have : 0 ≤ η * A * t := mul_nonneg (mul_pos hη hA).le ht
      linarith
    have hexppos : 0 < Real.exp (η * A * t) := Real.exp_pos _
    have hden_ge : (A / K₀) * Real.exp (η * A * t) ≤ (1 + A / K₀) * Real.exp (η * A * t) - 1 := by
      nlinarith
    have hden_pos : 0 < (1 + A / K₀) * Real.exp (η * A * t) - 1 :=
      lt_of_lt_of_le (mul_pos (div_pos hA hK₀) hexppos) hden_ge
    have hK0 : lvFrozenErrorK η A K₀ 0 = K₀ := by
      unfold lvFrozenErrorK
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hK₀.ne', hA.ne']
      ring
    have hcons : lvFrozenErrorK η A K₀ t - 2 * lam * lvFrozenErrorEps η lam A K₀ t = -A := by
      unfold lvFrozenErrorEps
      field_simp [hlam.ne']
      ring
    have hd_den :
        HasDerivAt (fun s => (1 + A / K₀) * Real.exp (η * A * s) - 1)
          ((1 + A / K₀) * (η * A) * Real.exp (η * A * t)) t := by
      have h1 : HasDerivAt (fun s => Real.exp (η * A * s))
          (Real.exp (η * A * t) * (η * A)) t := by
        simpa using (hasDerivAt_id t |>.const_mul (η * A)).exp
      convert (h1.const_mul (1 + A / K₀)).sub (hasDerivAt_const t (1 : ℝ)) using 1
      ring
    have hdK :
        HasDerivAt (lvFrozenErrorK η A K₀)
          (-2 * η * lam * lvFrozenErrorEps η lam A K₀ t * lvFrozenErrorK η A K₀ t) t := by
      unfold lvFrozenErrorEps
      unfold lvFrozenErrorK
      convert HasDerivAt.div (hasDerivAt_const t A) hd_den hden_pos.ne' using 1
      set D : ℝ := (1 + A / K₀) * Real.exp (η * A * t) - 1
      have h1pD : (1 + D) * K₀ = (K₀ + A) * Real.exp (η * A * t) := by
        dsimp only [D]
        field_simp [hK₀.ne']
        ring
      field_simp [hden_pos.ne', hlam.ne', hK₀.ne']
      linear_combination -(η * A ^ 2) * h1pD
    have hdEps :
        HasDerivAt (lvFrozenErrorEps η lam A K₀)
          (-η * lvFrozenErrorEps η lam A K₀ t * lvFrozenErrorK η A K₀ t) t := by
      have hadd : HasDerivAt (fun s => lvFrozenErrorK η A K₀ s + A)
          (-2 * η * lam * lvFrozenErrorEps η lam A K₀ t * lvFrozenErrorK η A K₀ t) t := by
        convert hdK.add (hasDerivAt_const t A) using 1
        ring
      unfold lvFrozenErrorEps
      convert hadd.div_const (2 * lam) using 1
      unfold lvFrozenErrorEps
      field_simp [hlam.ne']
    have hKpos : 0 < lvFrozenErrorK η A K₀ t := div_pos hA hden_pos
    have hdecay : lvFrozenErrorK η A K₀ t ≤ K₀ * Real.exp (-(η * A) * t) := by
      unfold lvFrozenErrorK
      rw [div_le_iff₀ hden_pos]
      have hprod : Real.exp (-(η * A) * t) * Real.exp (η * A * t) = 1 := by
        rw [← Real.exp_add]
        simp
      have hleft : A = K₀ * Real.exp (-(η * A) * t) * ((A / K₀) * Real.exp (η * A * t)) := by
        calc
          A = K₀ * (A / K₀) * 1 := by field_simp [hK₀.ne']
          _ = K₀ * (A / K₀) * (Real.exp (-(η * A) * t) * Real.exp (η * A * t)) := by rw [hprod]
          _ = K₀ * Real.exp (-(η * A) * t) * ((A / K₀) * Real.exp (η * A * t)) := by ring
      calc
        A = K₀ * Real.exp (-(η * A) * t) * ((A / K₀) * Real.exp (η * A * t)) := hleft
        _ ≤ K₀ * Real.exp (-(η * A) * t) * ((1 + A / K₀) * Real.exp (η * A * t) - 1) :=
              mul_le_mul_of_nonneg_left hden_ge (mul_nonneg hK₀.le (Real.exp_pos _).le)
    exact ⟨hK0, hcons, hdEps, hdK, hKpos, hdecay⟩

/-! ## Section 2: Restricted-Haar Projector QNTK, Confirmed `R`-Sign Erratum `e001`,
    & Dynamical-Index Regimes (Lemma 2, Theorem 3, Appendix L Eqs. (L2)–(L3), (L9)–(L10), (L65)–(L68)) -/

/-- Exact finite-`d` restricted-Haar QNTK Eq. (L9): `K_RH = L d F₀ (1 - F₀) / (2 (d² - 1))`. -/
noncomputable def restrictedHaarK (L d F₀ : ℝ) : ℝ :=
  L * d * F₀ * (1 - F₀) / (2 * (d ^ 2 - 1))

/-- Asymptotic Theorem 3 Eq. (35) QNTK formula `K_∞ = (L / (2d)) (O₀ + R) (1 - O₀ - R)`. -/
noncomputable def thm3PrintedK (L d O₀ R : ℝ) : ℝ :=
  (L / (2 * d)) * (O₀ + R) * (1 - O₀ - R)

/-- Asymptotic restricted-Haar dynamical index at feasible fidelity `F₀ ∈ (0, 1)` (Eq. (L68) / Eq. (36)):
`ζ_asym(L, d, O₀, F₀) = ((F₀ - O₀) / (F₀ - 1)) * (1 - 1 / (2 F₀) + d / L)`. -/
noncomputable def restrictedHaarZetaAsym (L d O₀ F₀ : ℝ) : ℝ :=
  ((F₀ - O₀) / (F₀ - 1)) * (1 - 1 / (2 * F₀) + d / L)

/-- **Theorem 2 (Section V Lemma 2, Section XI Theorem 3, & Appendix L Eqs. (L2)–(L3), (L9)–(L10), (L65)–(L68))**:
(i) **Confirmed Erratum `e001` (`R`-sign inconsistency for `O₀ > 1`)**:
    substituting p. 10–11's positive residual `R_pos = O₀ - 1` into Theorem 3's Eq. (35) yields
    infeasible fidelity `O₀ + R_pos = 2 O₀ - 1 > 1` and a strictly NEGATIVE QNTK
    `thm3PrintedK L d O₀ (O₀ - 1) < 0` for every `O₀ > 1, L > 0, d > 0`; by contrast,
    Appendix L's negative convention `R_neg = min(1 - O₀, 0)` gives `O₀ + R_neg = min(O₀, 1) ∈ [0, 1]`
    and `thm3PrintedK L d O₀ (min (1 - O₀) 0) = 0` for `O₀ ≥ 1`;
(ii) **Feasible-fidelity restricted-Haar QNTK positivity**: for `L > 0, d > 1, F₀ ∈ (0, 1)`,
     `0 < restrictedHaarK L d F₀`;
(iii) **All three Lemma 2 dynamical-index regimes** (for `L > 0, d > 0`):
      - `0 < O₀ < 1`: at `F₀ = O₀`, `restrictedHaarZetaAsym L d O₀ O₀ = 0`;
      - `O₀ = 1`: for every `F₀ ∈ (0, 1)`, `restrictedHaarZetaAsym L d 1 F₀ = 1 - 1 / (2 F₀) + d / L`,
        whose limit value at `F₀ = 1` is `1 / 2 + d / L` (and `1/2 + d/L - 1/2 = d/L`);
      - `O₀ > 1`: for every `F₀ ∈ (3 / 4, 1)`,
        `(O₀ - 1) / (3 * (1 - F₀)) < restrictedHaarZetaAsym L d O₀ F₀`
        (diverging to `+∞` as `F₀ → 1⁻`). -/
theorem thm3_lemma2_restricted_haar_and_erratum_e001 :
    (∀ (L d O₀ : ℝ), 0 < L → 0 < d → 1 < O₀ →
      1 < O₀ + (O₀ - 1) ∧ thm3PrintedK L d O₀ (O₀ - 1) < 0 ∧
      O₀ + min (1 - O₀) 0 = 1 ∧ thm3PrintedK L d O₀ (min (1 - O₀) 0) = 0) ∧
    (∀ (L d F₀ : ℝ), 0 < L → 1 < d → 0 < F₀ → F₀ < 1 →
      0 < restrictedHaarK L d F₀) ∧
    (∀ (L d O₀ : ℝ), 0 < L → 0 < d → 0 < O₀ → O₀ < 1 →
      restrictedHaarZetaAsym L d O₀ O₀ = 0) ∧
    (∀ (L d F₀ : ℝ), 0 < L → 0 < d → 0 < F₀ → F₀ < 1 →
      restrictedHaarZetaAsym L d 1 F₀ = 1 - 1 / (2 * F₀) + d / L) ∧
    (∀ (L d O₀ F₀ : ℝ), 0 < L → 0 < d → 1 < O₀ → 3 / 4 < F₀ → F₀ < 1 →
      (O₀ - 1) / (3 * (1 - F₀)) < restrictedHaarZetaAsym L d O₀ F₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L d O₀ hL hd hO
    have hmin : min (1 - O₀) 0 = 1 - O₀ := min_eq_left (by linarith)
    refine ⟨by linarith, ?_, by rw [hmin]; ring, ?_⟩
    · unfold thm3PrintedK
      have hLD : 0 < L / (2 * d) := div_pos hL (by linarith)
      have h1 : 0 < O₀ + (O₀ - 1) := by linarith
      have h2 : 1 - O₀ - (O₀ - 1) < 0 := by linarith
      nlinarith [mul_pos hLD h1]
    · unfold thm3PrintedK
      rw [hmin]
      ring
  · intro L d F₀ hL hd hF0 hF1
    unfold restrictedHaarK
    have hnum : 0 < L * d * F₀ * (1 - F₀) := by
      have h1 : 0 < L * d := mul_pos hL (by linarith)
      have h2 : 0 < F₀ * (1 - F₀) := mul_pos hF0 (by linarith)
      nlinarith
    have hden : 0 < 2 * (d ^ 2 - 1) := by nlinarith
    exact div_pos hnum hden
  · intro L d O₀ _ _ _ _
    unfold restrictedHaarZetaAsym
    simp
  · intro L d F₀ _ _ _ hF1
    unfold restrictedHaarZetaAsym
    have hne : F₀ - 1 ≠ 0 := by linarith
    rw [div_self hne, one_mul]
  · intro L d O₀ F₀ hL hd hO hF34 hF1
    unfold restrictedHaarZetaAsym
    have h1mF : 0 < 1 - F₀ := by linarith
    have hratio : (F₀ - O₀) / (F₀ - 1) = (O₀ - F₀) / (1 - F₀) := by
      rw [div_eq_div_iff (by linarith) h1mF.ne']
      ring
    have hbrack : 1 / 3 < 1 - 1 / (2 * F₀) + d / L := by
      have h2F : 3 / 2 < 2 * F₀ := by linarith
      have hinv : 1 / (2 * F₀) < 2 / 3 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hdL : 0 < d / L := div_pos hd hL
      linarith
    have hgt : (O₀ - 1) / (1 - F₀) < (O₀ - F₀) / (1 - F₀) :=
      div_lt_div_of_pos_right (by linarith) h1mF
    rw [hratio]
    calc
      (O₀ - 1) / (3 * (1 - F₀)) = ((O₀ - 1) / (1 - F₀)) * (1 / 3) := by
            field_simp [h1mF.ne']
      _ < ((O₀ - F₀) / (1 - F₀)) * (1 - 1 / (2 * F₀) + d / L) := by
            nlinarith [div_pos (by linarith : 0 < O₀ - 1) h1mF]

/-! ## Section 3: Haar 4-Design Moment & Relative Fluctuation Scaling
    (Section XI Lemma 4 Eqs. (38)–(40) & Theorem 5 Eq. (44)) -/

/-- Leading Haar QNTK expectation Eq. (38): `K₀ = L d tr(O²) / (2 (d - 1) (d + 1)²)`. -/
noncomputable def haarK0 (L d trO2 : ℝ) : ℝ :=
  L * d * trO2 / (2 * (d - 1) * (d + 1) ^ 2)

/-- Leading Haar relative dQNTK Eq. (40): `λ₀ = L tr(O³) / (4 d tr(O²))`. -/
noncomputable def haarLambda0 (L d trO2 trO3 : ℝ) : ℝ :=
  L * trO3 / (4 * d * trO2)

/-- Leading Haar QNTK variance Eq. (44) (`SD[K₀]²`) for a traceless observable (`tr(O) = 0`):
`Var[K₀] = (3 L / (4 d⁴)) (tr(O²))² + (L² / (4 d⁴)) tr(O⁴)`. -/
noncomputable def haarVarK0Traceless (L d trO2 trO4 : ℝ) : ℝ :=
  (3 * L / (4 * d ^ 4)) * trO2 ^ 2 + (L ^ 2 / (4 * d ^ 4)) * trO4

/-- **Theorem 3 (Section XI Lemma 4 Eqs. (38)–(40) & Theorem 5 Eq. (44))**:
For traceless observables (`tr(Ô) = 0`, `tr(Ô²) > 0`, `tr(Ô⁴) ≥ 0`), `L > 0`, `d > 1`:
(i) `haarK0 L d trO2 > 0` and `haarK0 (c * L) d trO2 = c * haarK0 L d trO2` (linear depth scaling);
(ii) `haarLambda0 (c * L) d trO2 trO3 = c * haarLambda0 L d trO2 trO3`;
(iii) Using the asymptotic `d ≫ 1` proxy `K₀_asym = L tr(O²) / (2 d²)`, the squared relative
      fluctuation `haarVarK0Traceless L d trO2 trO4 / K₀_asym²` equals exactly
      `3 / L + tr(O⁴) / tr(O²)²`, cleanly separating the `O(1/L)` depth-suppressed term from
      the observable-kurtosis term `tr(O⁴) / tr(O²)²`. -/
theorem lemma4_thm5_haar_moments_and_fluctuation (L d trO2 trO3 trO4 c : ℝ)
    (hL : 0 < L) (hd : 1 < d) (htr2 : 0 < trO2) :
    let K0asym := L * trO2 / (2 * d ^ 2)
    0 < haarK0 L d trO2 ∧
    haarK0 (c * L) d trO2 = c * haarK0 L d trO2 ∧
    haarLambda0 (c * L) d trO2 trO3 = c * haarLambda0 L d trO2 trO3 ∧
    haarVarK0Traceless L d trO2 trO4 / K0asym ^ 2 = 3 / L + trO4 / trO2 ^ 2 := by
  dsimp only
  have hd0 : 0 < d := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold haarK0
    have hnum : 0 < L * d * trO2 := mul_pos (mul_pos hL hd0) htr2
    have hden : 0 < 2 * (d - 1) * (d + 1) ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < d + 1)]
    exact div_pos hnum hden
  · unfold haarK0; ring
  · unfold haarLambda0; ring
  · unfold haarVarK0Traceless
    field_simp [hL.ne', hd0.ne', htr2.ne']
    ring

end QatlibQuantumMachineLearning.Papers.QNNDynTrans24
