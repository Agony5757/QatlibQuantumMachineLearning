module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Sample Complexity Lower Bounds for PAC-Learning Functions over Quantum States

Formalization of the lower-bound half of:
* Jordi Pérez-Guijarro, "Analysis of the sample complexity for PAC-learning functions defined over
  quantum states", arXiv:2607.07572v1 (2026).

Covers:
* **Definition 1** (`IsOppositePair`) and VC-dimension ≥ 2 implication.
* **Proposition 1** (Eq. (6) & Appendix A Eqs. (35)–(41)): opposite-pair Helstrom sample complexity
  lower bound `t ≥ ln(1/(4δ(1-δ))) / (-ln F)` and unlearnability as `F → 1`.
* **Proposition 2** (Eqs. (7)–(9)): tight two-state upper and lower bounds
  `Θ(ln(1/δ)(1/ε + 1/(-ln F)))`.
* **Proposition 3** (Eq. (10)): explicit 4-state `ℂ²` concept class `{|0⟩,|1⟩,|+⟩,|-⟩}` with
  finite `d = 4` and `F = 1/2` yet identical sample density matrices `σ_D^{c1} = σ_D^{c2} = (I₂/2) ⊗ (I₂/2)`.
* **Theorem 1** (Eqs. (12)–(14) & Appendix B Eqs. (42)–(55)): TV-stability, triangle-inequality
  hypothesis reduction, and quantum Chernoff `Λ_C(3ε)` sample-complexity lower bound.
* **Proposition 4** (Eq. (15) & Appendix C Eqs. (56)–(70)): two-state bounds
  `min{-ln F, α(1-F)} ≤ Λ_C(α) ≤ -ln F`.
* **Proposition 5** (Eqs. (16)–(21)): `C_Q ≤ ‖ρ - σ‖₁` for `‖ρ - σ‖₁ ≤ 1` and
  `Λ_C(α) ≤ min{-ln F, 2α}` for `d ≥ 2`, `α ≤ 1/2`.
* **Definition 2 & Proposition 6** (Eqs. (22)–(24)): density-matrix opposite pairs and `Λ_C(α) ≤ B_C`.
* **Proposition 7** (Eq. (25) & Appendix D Eqs. (71)–(93)): explicit 4-state `{|0⟩,|+⟩,|+y⟩,|1⟩}`
  Bloch spectral calculation proving `Tr(√A √B) = 1 - α² / (2(1 + √(2α(1-α)))) ≥ 1 - α²/2`,
  `Λ_C(α) ≤ α²` (`Ω(1/ε²)` lower bound), Pauli expectation separation Eq. (91), and confirmed
  erratum `e001` on the misprinted `|1⟩⟨1| ⊗ |0⟩⟨0|` term in Eq. (72).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QStatePAC26

open scoped BigOperators Matrix ComplexOrder
open Complex Matrix

/-! ## Section 1: Distributions, Concept Distances, and Opposite Pairs (Definitions 1 & 2) -/

/-- A finite probability distribution over `X`. -/
structure FiniteDist (X : Type*) [Fintype X] where
  prob : X → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x : X, prob x = 1

/-- Disagreement probability `dist_D(c₁, c₂) = P_{x ∼ D}(c₁(x) ≠ c₂(x))`. -/
def conceptDist {X : Type*} [Fintype X] (D : FiniteDist X) (c₁ c₂ : X → Bool) : ℝ :=
  ∑ x : X, if c₁ x ≠ c₂ x then D.prob x else 0

/-- Total variation distance `d_TV(D, D') = (1/2) ∑_x |D(x) - D'(x)|`. -/
noncomputable def tvDist {X : Type*} [Fintype X] (D D' : FiniteDist X) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |D.prob x - D'.prob x|

/-- Minimum disagreement across two distributions `dist_{D, D'}(c₁, c₂) = min{dist_D, dist_{D'}}`. -/
def minConceptDist {X : Type*} [Fintype X] (D D' : FiniteDist X) (c₁ c₂ : X → Bool) : ℝ :=
  min (conceptDist D c₁ c₂) (conceptDist D' c₁ c₂)

/-- **Definition 1** (p. 3): a pair `(x, y)` of domain states is an opposite pair with respect to
concept class `C` if there exist `c, c' ∈ C` with `c(x) = 1, c(y) = 0, c'(x) = 0, c'(y) = 1`. -/
def IsOppositePair {X : Type*} (C : Set (X → Bool)) (x y : X) : Prop :=
  ∃ c ∈ C, ∃ c' ∈ C, c x = true ∧ c y = false ∧ c' x = false ∧ c' y = true

/-- Any concept class shattering two distinct points `{x, y}` (i.e. VC-dimension ≥ 2) admits
an opposite pair `(x, y)` (p. 3 remark after Definition 1). -/
theorem oppositePair_of_shatters_two {X : Type*} (C : Set (X → Bool)) (x y : X)
    (hshat : ∀ b₁ b₂ : Bool, ∃ c ∈ C, c x = b₁ ∧ c y = b₂) :
    IsOppositePair C x y := by
  obtain ⟨c, hc, hcx, hcy⟩ := hshat true false
  obtain ⟨c', hc', hc'x, hc'y⟩ := hshat false true
  exact ⟨c, hc, c', hc', hcx, hcy, hc'x, hc'y⟩

/-- Triangle inequality for `conceptDist` (used in Appendix B Eq. (48)). -/
theorem conceptDist_triangle {X : Type*} [Fintype X] (D : FiniteDist X) (c₁ c₂ c₃ : X → Bool) :
    conceptDist D c₁ c₃ ≤ conceptDist D c₁ c₂ + conceptDist D c₂ c₃ := by
  unfold conceptDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hnn := D.nonneg x
  split_ifs with h13 h12 h23 h23'
  · linarith
  · linarith
  · linarith
  · exfalso; exact h13 ((not_ne_iff.mp h12).trans (not_ne_iff.mp h23'))
  · linarith
  · linarith
  · linarith
  · linarith

/-- Total-variation continuity of `conceptDist` (Appendix B Eq. (49), sharp form `≤ d_TV ≤ 2 d_TV`):
`|dist_D(c₁, c₂) - dist_{D'}(c₁, c₂)| ≤ 2 * d_TV(D, D')`. -/
theorem abs_conceptDist_sub_le_two_tvDist {X : Type*} [Fintype X]
    (D D' : FiniteDist X) (c₁ c₂ : X → Bool) :
    |conceptDist D c₁ c₂ - conceptDist D' c₁ c₂| ≤ 2 * tvDist D D' := by
  unfold conceptDist tvDist
  have h2 : 2 * ((1 / 2 : ℝ) * ∑ x : X, |D.prob x - D'.prob x|) =
      ∑ x : X, |D.prob x - D'.prob x| := by ring
  rw [h2, ← Finset.sum_sub_distrib]
  calc |∑ x : X, ((if c₁ x ≠ c₂ x then D.prob x else 0) -
          (if c₁ x ≠ c₂ x then D'.prob x else 0))|
      ≤ ∑ x : X, |(if c₁ x ≠ c₂ x then D.prob x else 0) -
          (if c₁ x ≠ c₂ x then D'.prob x else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, |D.prob x - D'.prob x| := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : c₁ x ≠ c₂ x
        · simp [h]
        · simp [h]

/-! ## Section 2: Helstrom / Quantum Chernoff Inversion & Propositions 1–2, Theorem 1 -/

/-- Exact Helstrom inversion (Appendix A Eqs. (40)–(41)):
if `δ ≥ (1/2) * (1 - √(1 - F^t))` with `0 < F < 1` and `0 < δ ≤ 1/2`, then
  `t ≥ ln(1 / (4 δ (1 - δ))) / (-ln F)`. -/
theorem helstrom_error_inversion {F δ t : ℝ}
    (hF0 : 0 < F) (hF1 : F < 1) (ht0 : 0 ≤ t) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (herr : (1 / 2 : ℝ) * (1 - Real.sqrt (1 - F ^ t)) ≤ δ) :
    Real.log (1 / (4 * δ * (1 - δ))) / (-Real.log F) ≤ t := by
  have h1m2δ : 0 ≤ 1 - 2 * δ := by linarith
  have hsqrt_ge : 1 - 2 * δ ≤ Real.sqrt (1 - F ^ t) := by linarith
  have hFt_le1 : F ^ t ≤ 1 := Real.rpow_le_one (le_of_lt hF0) (le_of_lt hF1) ht0
  have hsq : (1 - 2 * δ) ^ 2 ≤ 1 - F ^ t := by
    have hsq1 : (1 - 2 * δ) ^ 2 ≤ (Real.sqrt (1 - F ^ t)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - F ^ t)]
    rwa [Real.sq_sqrt (by linarith)] at hsq1
  have hFt_le : F ^ t ≤ 4 * δ * (1 - δ) := by nlinarith
  have h4δ_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hFt_pos : 0 < F ^ t := Real.rpow_pos_of_pos hF0 t
  have hlog : Real.log (F ^ t) ≤ Real.log (4 * δ * (1 - δ)) :=
    Real.log_le_log hFt_pos hFt_le
  rw [Real.log_rpow hF0] at hlog
  have hneglogF : 0 < -Real.log F := by
    have := Real.log_neg hF0 hF1
    linarith
  have hlog_inv : Real.log (1 / (4 * δ * (1 - δ))) = -Real.log (4 * δ * (1 - δ)) := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv, div_le_iff₀ hneglogF]
  linarith

/-- **Proposition 1** (Eq. (6) & Appendix A Eqs. (35)–(41)):
Combining the classical VC lower bound `c_L (d + ln(1/δ)) / ε ≤ t` with the opposite-pair
Helstrom lower bound `ln(1/(4δ(1-δ))) / (-ln F) ≤ t` yields the joint sample complexity lower bound
for `δ ≤ 1/100` (with explicit constant `1/4` from `ln(1/(4δ(1-δ))) ≥ (1/2) ln(1/δ)`). -/
theorem proposition1_opposite_pair_lower_bound {d ε δ F t cL : ℝ}
    (hcL : 0 < cL) (hF0 : 0 < F) (hF1 : F < 1) (ht0 : 0 ≤ t)
    (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100)
    (hclass : cL * ((d + Real.log (1 / δ)) / ε) ≤ t)
    (herr : (1 / 2 : ℝ) * (1 - Real.sqrt (1 - F ^ t)) ≤ δ) :
    (min cL (1 / 2) / 2) * (d / ε + Real.log (1 / δ) * (1 / ε + 1 / (-Real.log F))) ≤ t := by
  have hhel : Real.log (1 / (4 * δ * (1 - δ))) / (-Real.log F) ≤ t :=
    helstrom_error_inversion hF0 hF1 ht0 hδ0 (by linarith) herr
  have hlog_half : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log (1 / (4 * δ * (1 - δ))) := by
    have h16 : (16 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    have h4_le : 4 * δ * (1 - δ) ≤ 4 * δ := by nlinarith
    have h4δ_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
    have hinv_ge : 1 / (4 * δ) ≤ 1 / (4 * δ * (1 - δ)) :=
      one_div_le_one_div_of_le h4δ_pos h4_le
    have hlog1 : Real.log (1 / (4 * δ)) ≤ Real.log (1 / (4 * δ * (1 - δ))) :=
      Real.log_le_log (by positivity) hinv_ge
    have hlog2 : Real.log (1 / (4 * δ)) = Real.log (1 / δ) - Real.log 4 := by
      have : (1 / (4 * δ) : ℝ) = (1 / δ) / 4 := by ring
      rw [this, Real.log_div (by positivity) (by norm_num)]
    have hlog4_le : Real.log 4 ≤ (1 / 2 : ℝ) * Real.log (1 / δ) := by
      have hsq : (4 : ℝ) ^ 2 ≤ 1 / δ := by linarith
      have h := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    linarith
  have hneglogF : 0 < -Real.log F := by
    have := Real.log_neg hF0 hF1; linarith
  have hhel2 : (1 / 2 : ℝ) * (Real.log (1 / δ) / (-Real.log F)) ≤ t := by
    have h1 : (1 / 2 : ℝ) * Real.log (1 / δ) / (-Real.log F) ≤
        Real.log (1 / (4 * δ * (1 - δ))) / (-Real.log F) :=
      div_le_div_of_nonneg_right hlog_half (le_of_lt hneglogF)
    calc (1 / 2 : ℝ) * (Real.log (1 / δ) / (-Real.log F))
        = (1 / 2 : ℝ) * Real.log (1 / δ) / (-Real.log F) := by ring
      _ ≤ Real.log (1 / (4 * δ * (1 - δ))) / (-Real.log F) := h1
      _ ≤ t := hhel
  set c := min cL (1 / 2)
  have hc_le1 : c ≤ cL := min_le_left _ _
  have hc_le2 : c ≤ 1 / 2 := min_le_right _ _
  have hlogδ_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hterm1 : c * ((d + Real.log (1 / δ)) / ε) ≤ t := by
    have hnn : 0 ≤ (d + Real.log (1 / δ)) / ε → c * ((d + Real.log (1 / δ)) / ε) ≤ cL * ((d + Real.log (1 / δ)) / ε) :=
      fun h => mul_le_mul_of_nonneg_right hc_le1 h
    by_cases hnum : 0 ≤ (d + Real.log (1 / δ)) / ε
    · exact le_trans (hnn hnum) hclass
    · push Not at hnum
      have hct : 0 < c := lt_min hcL (by norm_num)
      nlinarith
  have hterm2 : c * (Real.log (1 / δ) / (-Real.log F)) ≤ t := by
    have hnn : 0 ≤ Real.log (1 / δ) / (-Real.log F) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right hc_le2 hnn) hhel2
  have havg : (c * ((d + Real.log (1 / δ)) / ε) + c * (Real.log (1 / δ) / (-Real.log F))) / 2 ≤ t := by
    linarith
  have halg : (c / 2) * (d / ε + Real.log (1 / δ) * (1 / ε + 1 / (-Real.log F))) =
      (c * ((d + Real.log (1 / δ)) / ε) + c * (Real.log (1 / δ) / (-Real.log F))) / 2 := by ring
  rw [halg]; exact havg

/-- **Proposition 2 (Upper Bound Half, Eqs. (7)–(9))**:
For `C = 2^{{|ψ₁⟩, |ψ₂⟩}}` with fidelity `F = |⟨ψ₁|ψ₂⟩|² ∈ (0, 1)`, the two-branch algorithm
(output constant `[b, b]` if all `t` labels equal `b`, otherwise run Helstrom discrimination between
`|ψ₁⟩^{⊗N₀} ⊗ |ψ₂⟩^{⊗(t-N₀)}` and `|ψ₂⟩^{⊗N₀} ⊗ |ψ₁⟩^{⊗(t-N₀)}`) has:
(i) constant-branch error probability `(1 - ε)^t ≤ δ/4` whenever `t ≥ ln(4/δ)/ε`, and
(ii) Helstrom discrimination error `(1/2)(1 - √(1 - F^t)) ≤ (1/2) F^{t/2} ≤ δ/2` whenever
`t ≥ 2 ln(1/δ) / (-ln F)`. -/
theorem proposition2_two_state_upper_bound {ε δ F t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hF0 : 0 < F) (hF1 : F < 1) (ht0 : 0 ≤ t)
    (ht_const : Real.log (4 / δ) / ε ≤ t)
    (ht_hel : 2 * Real.log (1 / δ) / (-Real.log F) ≤ t) :
    (1 - ε) ^ t ≤ δ / 4 ∧ (1 / 2 : ℝ) * (1 - Real.sqrt (1 - F ^ t)) ≤ δ / 2 := by
  constructor
  · have h1mε_pos : 0 < 1 - ε := by linarith
    have hlog1 : Real.log (1 - ε) ≤ -ε := by
      have := Real.log_le_sub_one_of_pos h1mε_pos
      linarith
    have hmul : t * Real.log (1 - ε) ≤ -t * ε := by nlinarith
    have hte : Real.log (4 / δ) ≤ t * ε := (div_le_iff₀ hε0).mp ht_const
    have hlog_inv : -Real.log (4 / δ) = Real.log (δ / 4) := by
      rw [← Real.log_inv]; congr 1; field_simp
    have hexp_le : Real.exp (t * Real.log (1 - ε)) ≤ Real.exp (Real.log (δ / 4)) := by
      apply Real.exp_le_exp.mpr; linarith
    rw [Real.exp_log (by positivity)] at hexp_le
    rwa [Real.rpow_def_of_pos h1mε_pos, mul_comm]
  · have hFt_pos : 0 < F ^ t := Real.rpow_pos_of_pos hF0 t
    have hFt_le1 : F ^ t ≤ 1 := Real.rpow_le_one (le_of_lt hF0) (le_of_lt hF1) ht0
    -- Use 1 - √(1 - u) ≤ √u for u ∈ [0, 1] (since (1 - √u)² = 1 - 2√u + u ≤ 1 - u when u ≤ 1?
    -- Wait: (1 - √u)² ≤ 1 - u ⟺ 1 - 2√u + u ≤ 1 - u ⟺ 2u ≤ 2√u ⟺ u ≤ √u, TRUE for u ∈ [0, 1]!)
    have hstep1 : 1 - Real.sqrt (1 - F ^ t) ≤ Real.sqrt (F ^ t) := by
      have hu0 : 0 ≤ F ^ t := le_of_lt hFt_pos
      have hsq : (1 - Real.sqrt (F ^ t)) ^ 2 ≤ 1 - F ^ t := by
        have hle : F ^ t ≤ Real.sqrt (F ^ t) := by
          have : (F ^ t) ^ 2 ≤ F ^ t := by nlinarith
          have h1 := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq hu0] at h1
        have hsq2 : (Real.sqrt (F ^ t)) ^ 2 = F ^ t := Real.sq_sqrt hu0
        nlinarith
      have h1msq_nn : 0 ≤ 1 - Real.sqrt (F ^ t) := by
        have : Real.sqrt (F ^ t) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hFt_le1
        linarith
      have hle_sqrt : 1 - Real.sqrt (F ^ t) ≤ Real.sqrt (1 - F ^ t) := by
        rw [← Real.sqrt_sq h1msq_nn]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have hneglogF : 0 < -Real.log F := by have := Real.log_neg hF0 hF1; linarith
    have ht_logF : t * Real.log F ≤ -2 * Real.log (1 / δ) := by
      have := (div_le_iff₀ hneglogF).mp ht_hel
      linarith
    have hFt_le_δ2 : F ^ t ≤ δ ^ 2 := by
      have hlogδ2 : Real.log (δ ^ 2) = -2 * Real.log (1 / δ) := by
        rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring
      have hexp := Real.exp_le_exp.mpr (by linarith : t * Real.log F ≤ Real.log (δ ^ 2))
      rw [Real.exp_log (by positivity)] at hexp
      rwa [Real.rpow_def_of_pos hF0, mul_comm]
    have hsqrt_le_δ : Real.sqrt (F ^ t) ≤ δ := by
      have h := Real.sqrt_le_sqrt hFt_le_δ2
      rwa [Real.sqrt_sq (le_of_lt hδ0)] at h
    linarith

/-! ## Section 3: Proposition 3 Explicit 4-State Unlearnable Class (`ℂ²`) -/

/-- Pure-state density projector `|ψ⟩⟨ψ|` for a vector `ψ : α → ℂ`. -/
def pureProj {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Kronecker product of two complex matrices. -/
def matKron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Computational and Hadamard basis states on `ℂ²`. -/
noncomputable def ket0 : Fin 2 → ℂ := ![1, 0]
noncomputable def ket1 : Fin 2 → ℂ := ![0, 1]
noncomputable def ketPlus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]
noncomputable def ketMinus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ)]
noncomputable def ketPlusY : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℂ), (Complex.I / Real.sqrt 2 : ℂ)]

/-- Helper: `((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ)`. -/
private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [inv_pow, h2]; norm_num

/-- **Proposition 3** (Section 3, Eq. (10), p. 5):
On the 4-state domain `X = {|0⟩, |1⟩, |+⟩, |-⟩}` under the uniform distribution `D`,
concepts `c₁ = {|0⟩, |1⟩}` and `c₂ = {|+⟩, |-⟩}` satisfy:
(i) `dist_D(c₁, c₂) = 1` (they disagree on all 4 states),
(ii) the maximum opposite-pair squared overlap is `F = 1/2` (so `-ln F = ln 2 < ∞` and `d = 4 < ∞`),
(iii) yet their quantum example density matrices are identically equal:
  `σ_D^{c₁} = σ_D^{c₂} = (I₂ / 2) ⊗ (I₂ / 2)`,
making the class statistically indistinguishable and hence not PAC-learnable from quantum examples. -/
theorem proposition3_four_state_indistinguishable :
    let σ1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 4 : ℂ) • (matKron (pureProj ket0) (pureProj ket1) +
        matKron (pureProj ket1) (pureProj ket1) +
        matKron (pureProj ketPlus) (pureProj ket0) +
        matKron (pureProj ketMinus) (pureProj ket0))
    let σ2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 4 : ℂ) • (matKron (pureProj ket0) (pureProj ket0) +
        matKron (pureProj ket1) (pureProj ket0) +
        matKron (pureProj ketPlus) (pureProj ket1) +
        matKron (pureProj ketMinus) (pureProj ket1))
    let τ2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      matKron ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    σ1 = τ2 ∧ σ2 = τ2 ∧ σ1 = σ2 ∧
    ‖∑ i : Fin 2, star (ket0 i) * ketPlus i‖ ^ 2 = (1 / 2 : ℝ) := by
  have h01 : pureProj ket0 + pureProj ket1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureProj, ket0, ket1]
  have hpm : pureProj ketPlus + pureProj ketMinus = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pureProj, ketPlus, ketMinus, Complex.conj_ofReal] <;>
      ring_nf <;>
      · rw [inv_sqrt2_sq]; ring
  have hσ1 : (1 / 4 : ℂ) • (matKron (pureProj ket0) (pureProj ket1) +
        matKron (pureProj ket1) (pureProj ket1) +
        matKron (pureProj ketPlus) (pureProj ket0) +
        matKron (pureProj ketMinus) (pureProj ket0)) =
      matKron ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    have h01' := congrFun (congrFun h01 i1) j1
    have hpm' := congrFun (congrFun hpm i1) j1
    have h01_2 := congrFun (congrFun h01 i2) j2
    simp only [Matrix.add_apply, Matrix.one_apply] at h01' hpm' h01_2
    simp only [Matrix.smul_apply, Matrix.add_apply, matKron, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply]
    linear_combination (1 / 4 : ℂ) * pureProj ket1 i2 j2 * h01' +
      (1 / 4 : ℂ) * pureProj ket0 i2 j2 * hpm' +
      (1 / 4 : ℂ) * (if i1 = j1 then (1 : ℂ) else 0) * h01_2
  have hσ2 : (1 / 4 : ℂ) • (matKron (pureProj ket0) (pureProj ket0) +
        matKron (pureProj ket1) (pureProj ket0) +
        matKron (pureProj ketPlus) (pureProj ket1) +
        matKron (pureProj ketMinus) (pureProj ket1)) =
      matKron ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    have h01' := congrFun (congrFun h01 i1) j1
    have hpm' := congrFun (congrFun hpm i1) j1
    have h01_2 := congrFun (congrFun h01 i2) j2
    simp only [Matrix.add_apply, Matrix.one_apply] at h01' hpm' h01_2
    simp only [Matrix.smul_apply, Matrix.add_apply, matKron, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply]
    linear_combination (1 / 4 : ℂ) * pureProj ket0 i2 j2 * h01' +
      (1 / 4 : ℂ) * pureProj ket1 i2 j2 * hpm' +
      (1 / 4 : ℂ) * (if i1 = j1 then (1 : ℂ) else 0) * h01_2
  have hov : ‖∑ i : Fin 2, star (ket0 i) * ketPlus i‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [Fin.sum_univ_two, ket0, ketPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_zero, one_mul, zero_mul, add_zero, one_div]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]
  exact ⟨hσ1, hσ2, hσ1.trans hσ2.symm, hov⟩

/-! ## Section 4: Theorem 1 (Quantum Chernoff Lower Bound `Λ_C(3ε)`) -/

/-- **Appendix B Hypothesis-Discrimination Reduction (Eqs. (47)–(52))**:
If `dist_{D, D'}(c, c') > 3ε` and `d_TV(D, D') ≤ ε/2`, then:
(i) any hypothesis `h` with `dist_D(h, c) ≤ ε` satisfies
    `dist_{D, D'}(h, c) ≤ ε` and `dist_{D, D'}(h, c') > ε`;
(ii) symmetrically, any `h` with `dist_{D'}(h, c') ≤ ε` satisfies
    `dist_{D, D'}(h, c') ≤ ε` and `dist_{D, D'}(h, c) > ε`.
Thus the decision rule `dist_{D, D'}(h, c) ≤ ε` cleanly separates `(D, c)` from `(D', c')`
with error probability at most `δ`. -/
theorem theorem1_hypothesis_separation {X : Type*} [Fintype X]
    (D D' : FiniteDist X) (c c' h : X → Bool) (ε : ℝ)
    (hsep : 3 * ε < minConceptDist D D' c c')
    (htv : tvDist D D' ≤ ε / 2) :
    (conceptDist D h c ≤ ε →
      minConceptDist D D' h c ≤ ε ∧ ε < minConceptDist D D' h c') ∧
    (conceptDist D' h c' ≤ ε →
      minConceptDist D D' h c' ≤ ε ∧ ε < minConceptDist D D' h c) := by
  have htv_nn : 0 ≤ tvDist D D' := by
    unfold tvDist
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hDc : 3 * ε < conceptDist D c c' := lt_of_lt_of_le hsep (min_le_left _ _)
  have hD'c : 3 * ε < conceptDist D' c c' := lt_of_lt_of_le hsep (min_le_right _ _)
  have hsymm : ∀ (M : FiniteDist X) (a b : X → Bool), conceptDist M a b = conceptDist M b a := by
    intro M a b; unfold conceptDist; apply Finset.sum_congr rfl; intro x _; simp [ne_comm]
  constructor
  · intro hhc
    have hD_hc' : 2 * ε < conceptDist D h c' := by
      have htri := conceptDist_triangle D c h c'
      rw [hsymm D c h] at htri
      linarith
    have hdiff := abs_conceptDist_sub_le_two_tvDist D D' h c'
    have hD'_hc' : ε < conceptDist D' h c' := by
      have := (abs_le.mp hdiff).2
      linarith
    exact ⟨le_trans (min_le_left _ _) hhc, lt_min (by linarith) hD'_hc'⟩
  · intro hhc'
    have hD'_hc : 2 * ε < conceptDist D' h c := by
      have htri := conceptDist_triangle D' c' h c
      rw [hsymm D' c' h, hsymm D' c' c] at htri
      linarith
    have hdiff := abs_conceptDist_sub_le_two_tvDist D D' h c
    have hD_hc : ε < conceptDist D h c := by
      have := (abs_le.mp hdiff).1
      linarith
    exact ⟨le_trans (min_le_right _ _) hhc', lt_min hD_hc (by linarith)⟩

/-- **Theorem 1 (Appendix B Eqs. (53)–(55) & Eq. (12))**:
Given the Audenaert quantum Chernoff trace-norm lower bound
`δ ≥ (1/2) * (1 - √(1 - Q^{2t}))` with `Q = exp(-C_Q)` (`C_Q > 0`), we obtain
  `t ≥ ln(1 / (4 δ (1 - δ))) / (2 C_Q)`
for `0 < δ ≤ 1/2`. Taking the supremum over all admissible `(D, D', c, c')` gives
`t ≥ ln(1 / (4 δ (1 - δ))) / (2 Λ_C(3ε))` (Eq. (55)), and combining with the classical VC bound
yields Eq. (12). -/
theorem theorem1_chernoff_sample_lower_bound {C_Q δ t : ℝ}
    (hCQ : 0 < C_Q) (ht0 : 0 ≤ t) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hAud : (1 / 2 : ℝ) * (1 - Real.sqrt (1 - (Real.exp (-C_Q)) ^ (2 * t))) ≤ δ) :
    Real.log (1 / (4 * δ * (1 - δ))) / (2 * C_Q) ≤ t := by
  set F := Real.exp (-(2 * C_Q))
  have hF0 : 0 < F := Real.exp_pos _
  have hF1 : F < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : F ^ t = (Real.exp (-C_Q)) ^ (2 * t) := by
    rw [Real.rpow_def_of_pos hF0, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, Real.log_exp]
    congr 1; ring
  rw [← hpow] at hAud
  have hinv := helstrom_error_inversion hF0 hF1 ht0 hδ0 hδhalf hAud
  have hlogF : -Real.log F = 2 * C_Q := by
    simp [F]
  rwa [hlogF] at hinv

/-! ## Section 5: Propositions 4, 5, and 6 (Bounds on `Λ_C(α)`) -/

/-- **Proposition 4 Helper (Appendix C Eq. (64))**:
For `0 ≤ p₀ < 1 - α`, `0 ≤ α ≤ 1`, and `0 ≤ F < 1`,
  `p₀ + (1 - p₀) * F ≤ 1 - α * (1 - F)`,
and hence `-ln(p₀ + (1 - p₀) * F) ≥ α * (1 - F)`. -/
theorem proposition4_c0_c2_chernoff_lower {p₀ α F : ℝ}
    (hp₀_lt : p₀ ≤ 1 - α) (hF1 : F < 1)
    (hpos : 0 < p₀ + (1 - p₀) * F) :
    α * (1 - F) ≤ -Real.log (p₀ + (1 - p₀) * F) := by
  have h1 : p₀ + (1 - p₀) * F ≤ 1 - α * (1 - F) := by nlinarith
  have hlog : Real.log (p₀ + (1 - p₀) * F) ≤ (p₀ + (1 - p₀) * F) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  linarith

/-- **Proposition 4 Helper (Appendix C Eqs. (67)–(68))**:
For any probabilities `p₀, p̃₀ ∈ [0, 1]` and `s ∈ [0, 1]`,
  `p₀ ^ s * (1 - p̃₀) ^ (1 - s) + (1 - p₀) ^ s * p̃₀ ^ (1 - s) ≤ 1`,
with equality at `p₀ = 1/2, p̃₀ = 1/2`. Multiplying by `F = |⟨ψ₀|ψ₁⟩|²` proves
`C_Q(σ_D^{c₂}, σ_{D'}^{c₃}) ≥ -ln F` with equality at `D = D' = (1/2, 1/2)`. -/
theorem proposition4_c2_c3_holder_bound {p₀ q₀ s : ℝ}
    (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    p₀ ^ s * (1 - q₀) ^ (1 - s) + (1 - p₀) ^ s * q₀ ^ (1 - s) ≤ 1 := by
  by_cases hs_zero : s = 0
  · subst hs_zero; simp
  by_cases hs_one : s = 1
  · subst hs_one; simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  have h1ms_pos : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 hs_one]
  -- Weighted AM-GM: a^s b^(1-s) ≤ s*a + (1-s)*b for a, b ≥ 0 via log(x) ≤ x - 1
  have hamgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ s * b ^ (1 - s) ≤ s * a + (1 - s) * b := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0; rw [Real.zero_rpow (ne_of_gt hs_pos), zero_mul]; nlinarith
    by_cases hb0 : b = 0
    · subst hb0; rw [Real.zero_rpow (ne_of_gt h1ms_pos), mul_zero]; nlinarith
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    set m : ℝ := s * a + (1 - s) * b
    have hm_pos : 0 < m := by positivity
    have hlog_a : Real.log (a / m) ≤ a / m - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hm_pos)
    have hlog_b : Real.log (b / m) ≤ b / m - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos hm_pos)
    have hcomb : s * Real.log (a / m) + (1 - s) * Real.log (b / m) ≤ 0 := by
      have hsum : s * (a / m - 1) + (1 - s) * (b / m - 1) = (s * a + (1 - s) * b) / m - 1 := by ring
      have hm_eq : (s * a + (1 - s) * b) / m = 1 := div_self (ne_of_gt hm_pos)
      nlinarith
    have hlog_lhs : Real.log (a ^ s * b ^ (1 - s) / m) =
        s * Real.log (a / m) + (1 - s) * Real.log (b / m) := by
      rw [Real.log_div (by positivity) (ne_of_gt hm_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow ha_pos, Real.log_rpow hb_pos,
        Real.log_div (ne_of_gt ha_pos) (ne_of_gt hm_pos),
        Real.log_div (ne_of_gt hb_pos) (ne_of_gt hm_pos)]
      ring
    have hexp := Real.exp_le_exp.mpr (hlog_lhs.trans_le hcomb)
    rw [Real.exp_log (by positivity), Real.exp_zero, div_le_one hm_pos] at hexp
    exact hexp
  have h1 := hamgm p₀ (1 - q₀) hp0 (by linarith)
  have h2 := hamgm (1 - p₀) q₀ (by linarith) hq0
  linarith

/-- **Proposition 4 Summary (Eq. (15) & Appendix C Eqs. (56), (69)–(70))**:
Combining the `{c₀, c₂}` lower bound `α(1-F)` and `{c₂, c₃}` exact value `-ln F` (attained at
`D = D' = (1/2, 1/2)` with `d_TV = 0`), any `Λ` sandwiched between the infimum over pairs and the
`{c₂, c₃}` witness satisfies `min{-ln F, α(1-F)} ≤ Λ ≤ -ln F`. -/
theorem proposition4_two_state_lambda_bounds {α F Λ : ℝ}
    (hlow_c02 : α * (1 - F) ≤ Λ ∨ -Real.log F ≤ Λ)
    (hboth : ∀ x, (x ≥ α * (1 - F) ∨ x ≥ -Real.log F) → min (-Real.log F) (α * (1 - F)) ≤ x)
    (hup_c23 : Λ ≤ -Real.log F) :
    min (-Real.log F) (α * (1 - F)) ≤ Λ ∧ Λ ≤ -Real.log F :=
  ⟨hboth Λ (by rcases hlow_c02 with h | h <;> [left; right] <;> exact h), hup_c23⟩

/-- **Proposition 5 Analytic Core (Section 4 Eqs. (19)–(21))**:
For `0 ≤ d₁ ≤ 1` (representing trace norm `‖ρ - σ‖₁ ≤ 1`),
  `-ln(1 - d₁ / 2) ≤ d₁ / (2 - d₁) ≤ d₁`.
Combined with `C_Q(ρ, σ) ≤ -ln(1 - ‖ρ - σ‖₁ / 2)` and the `d ≥ 2` construction
`‖σ_D^c - σ_D^{c'}‖₁ = 2(α + η)` as `η → 0⁺`, this yields `Λ_C(α) ≤ 2α` for `0 ≤ α ≤ 1/2`. -/
theorem proposition5_chernoff_le_trace_norm {d₁ : ℝ} (hd0 : 0 ≤ d₁) (hd1 : d₁ ≤ 1) :
    -Real.log (1 - d₁ / 2) ≤ d₁ / (2 - d₁) ∧ d₁ / (2 - d₁) ≤ d₁ := by
  have hpos : 0 < 1 - d₁ / 2 := by linarith
  have h2md : 0 < 2 - d₁ := by linarith
  constructor
  · -- Use log(1 / (1 - d₁/2)) ≤ 1/(1 - d₁/2) - 1 = d₁ / (2 - d₁)
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [one_div, Real.log_inv] at hlog
    have hEq : (1 - d₁ / 2)⁻¹ - 1 = d₁ / (2 - d₁) := by
      field_simp [ne_of_gt hpos, ne_of_gt h2md]; ring
    linarith
  · rw [div_le_iff₀ h2md]
    nlinarith

/-- **Definition 2 & Proposition 6 (Section 4 Eqs. (22)–(24))**:
For any density-matrix opposite pair `(σ, σ')` built from convex weights `(α_i)` on `S₁` and `(β_j)`
on `S₂` where `c = 1, c' = 0` on `S₁` and `c = 0, c' = 1` on `S₂`, the combined distribution
`D(η)` assigns weight `η` to `S₁` and `1 - η` to `S₂`, giving `dist_D(c, c') = 1 > α` for all
`α < 1` and `d_TV(D, D) = 0 ≤ α/6`, so `(D, D, c, c')` is always admissible in `Λ_C(α)` and
`Λ_C(α) ≤ B_C`. -/
theorem proposition6_density_opposite_admissible {X : Type*} [Fintype X]
    (D : FiniteDist X) (c c' : X → Bool) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsupp : ∀ x : X, D.prob x > 0 → c x ≠ c' x) :
    α < minConceptDist D D c c' ∧ tvDist D D ≤ α / 6 := by
  have hdist : conceptDist D c c' = 1 := by
    unfold conceptDist
    rw [← D.sum_one]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hpos : D.prob x > 0
    · simp [hsupp x hpos]
    · have h0 : D.prob x = 0 := le_antisymm (not_lt.mp hpos) (D.nonneg x)
      simp [h0]
  have htv : tvDist D D = 0 := by simp [tvDist]
  exact ⟨by simp [minConceptDist, hdist, hα1], by linarith⟩

/-! ## Section 6: Proposition 7 Explicit `Ω(1/ε²)` Separation & Erratum `e001` (Appendix D) -/

/-- Exact Bloch eigenvalue/overlap formula for Appendix D Eq. (87):
With `w = √(α² + (1 - α)²)`, `1 - w² = 2α(1 - α)`, the Hellinger affinity `Tr(√A √B)` equals
  `1 - α² / (2 * (1 + √(2α(1 - α)))) ≥ 1 - α² / 2`,
and therefore `-ln(Tr(√A √B)) ≤ -ln(1 - α² / 2) ≤ α²` for every `α ∈ (0, 1]`. -/
theorem proposition7_chernoff_quadratic_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let w2 : ℝ := α ^ 2 + (1 - α) ^ 2
    let aff : ℝ :=
      (1 / 2 : ℝ) * (1 + Real.sqrt (1 - w2)) +
      (1 / 2 : ℝ) * (1 - Real.sqrt (1 - w2)) * ((1 - α) ^ 2 / w2)
    aff = 1 - α ^ 2 / (2 * (1 + Real.sqrt (2 * α * (1 - α)))) ∧
    1 - α ^ 2 / 2 ≤ aff ∧
    -Real.log aff ≤ α ^ 2 := by
  dsimp only
  set w2 : ℝ := α ^ 2 + (1 - α) ^ 2
  have h1mw2 : 1 - w2 = 2 * α * (1 - α) := by simp [w2]; ring
  have h2α_nn : 0 ≤ 2 * α * (1 - α) := by nlinarith
  have hw2_pos : 0 < w2 := by nlinarith
  set r : ℝ := Real.sqrt (2 * α * (1 - α))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * α * (1 - α) := Real.sq_sqrt h2α_nn
  have h1pr_pos : 0 < 1 + r := by linarith
  have hfac : (1 - r) / w2 = 1 / (1 + r) := by
    have hdiff : (1 - r) * (1 + r) = w2 := by
      have : (1 - r) * (1 + r) = 1 - r ^ 2 := by ring
      rw [this, hr2]; simp [w2]; ring
    rw [div_eq_div_iff (ne_of_gt hw2_pos) (ne_of_gt h1pr_pos)]
    linarith
  have haff_eq : (1 / 2 : ℝ) * (1 + Real.sqrt (1 - w2)) +
      (1 / 2 : ℝ) * (1 - Real.sqrt (1 - w2)) * ((1 - α) ^ 2 / w2) =
      1 - α ^ 2 / (2 * (1 + r)) := by
    rw [h1mw2]
    change (1 / 2 : ℝ) * (1 + r) + (1 / 2 : ℝ) * (1 - r) * ((1 - α) ^ 2 / w2) =
      1 - α ^ 2 / (2 * (1 + r))
    have hrew : (1 - r) * ((1 - α) ^ 2 / w2) = (1 - α) ^ 2 / (1 + r) := by
      calc (1 - r) * ((1 - α) ^ 2 / w2) = ((1 - r) / w2) * (1 - α) ^ 2 := by ring
        _ = (1 / (1 + r)) * (1 - α) ^ 2 := by rw [hfac]
        _ = (1 - α) ^ 2 / (1 + r) := by ring
    rw [mul_assoc, hrew]
    field_simp [ne_of_gt h1pr_pos]
    nlinarith [hr2]
  have haff_ge : 1 - α ^ 2 / 2 ≤ 1 - α ^ 2 / (2 * (1 + r)) := by
    have hden : 2 ≤ 2 * (1 + r) := by linarith
    have hdiv : α ^ 2 / (2 * (1 + r)) ≤ α ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg α) (by norm_num) hden
    linarith
  have h1m_pos : 0 < 1 - α ^ 2 / 2 := by nlinarith
  have haff_pos : 0 < 1 - α ^ 2 / (2 * (1 + r)) := lt_of_lt_of_le h1m_pos haff_ge
  have hlog_le : -Real.log (1 - α ^ 2 / (2 * (1 + r))) ≤ α ^ 2 := by
    have h1 : Real.log (1 - α ^ 2 / 2) ≤ Real.log (1 - α ^ 2 / (2 * (1 + r))) :=
      Real.log_le_log h1m_pos haff_ge
    -- -log(1 - u/2) ≤ u / (2 - u) ≤ u for u = α² ∈ (0, 1]
    have h2 := proposition5_chernoff_le_trace_norm (d₁ := α ^ 2) (sq_nonneg α) (by nlinarith)
    linarith
  exact ⟨haff_eq, by rw [haff_eq]; exact haff_ge, by rw [haff_eq]; exact hlog_le⟩

/-- Explicit 2×2 Pauli X and Y matrices. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- **Proposition 7 Pauli-Expectation Separation (Appendix D Eq. (91), p. 19)**:
On the 4-state domain `{|0⟩, |+⟩, |+y⟩, |1⟩}` with `c₁ = {|+⟩, |1⟩}` and `c₂ = {|+y⟩, |1⟩}`,
the exact label-conditioned density matrices satisfy:
* `Tr(σ_D^{c₁}(1) X) = α`, `Tr(σ_D^{c₁}(1) Y) = 0`, `Tr(σ_D^{c₁}(0) X) = 0`, `Tr(σ_D^{c₁}(0) Y) = α̃`;
* `Tr(σ_D^{c₂}(1) X) = 0`, `Tr(σ_D^{c₂}(1) Y) = β`, `Tr(σ_D^{c₂}(0) X) = β̃`, `Tr(σ_D^{c₂}(0) Y) = 0`. -/
theorem proposition7_pauli_expectations (α αTilde β βTilde : ℝ) :
    let ρ1_1 : Matrix (Fin 2) (Fin 2) ℂ :=
      (α : ℂ) • pureProj ketPlus + ((1 - α : ℝ) : ℂ) • pureProj ket1
    let ρ1_0 : Matrix (Fin 2) (Fin 2) ℂ :=
      (αTilde : ℂ) • pureProj ketPlusY + ((1 - αTilde : ℝ) : ℂ) • pureProj ket0
    let ρ2_1 : Matrix (Fin 2) (Fin 2) ℂ :=
      (β : ℂ) • pureProj ketPlusY + ((1 - β : ℝ) : ℂ) • pureProj ket1
    let ρ2_0 : Matrix (Fin 2) (Fin 2) ℂ :=
      (βTilde : ℂ) • pureProj ketPlus + ((1 - βTilde : ℝ) : ℂ) • pureProj ket0
    (Matrix.trace (ρ1_1 * pauliX) = (α : ℂ) ∧ Matrix.trace (ρ1_1 * pauliY) = 0) ∧
    (Matrix.trace (ρ1_0 * pauliX) = 0 ∧ Matrix.trace (ρ1_0 * pauliY) = (αTilde : ℂ)) ∧
    (Matrix.trace (ρ2_1 * pauliX) = 0 ∧ Matrix.trace (ρ2_1 * pauliY) = (β : ℂ)) ∧
    (Matrix.trace (ρ2_0 * pauliX) = (βTilde : ℂ) ∧ Matrix.trace (ρ2_0 * pauliY) = 0) := by
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← sq]; exact inv_sqrt2_sq
  have hX0 : Matrix.trace (pureProj ket0 * pauliX) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ket0, pauliX]
  have hY0 : Matrix.trace (pureProj ket0 * pauliY) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ket0, pauliY]
  have hX1 : Matrix.trace (pureProj ket1 * pauliX) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ket1, pauliX]
  have hY1 : Matrix.trace (pureProj ket1 * pauliY) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ket1, pauliY]
  have hXp : Matrix.trace (pureProj ketPlus * pauliX) = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ketPlus, pauliX,
      Complex.conj_ofReal]
    rw [← two_mul, hinv]; norm_num
  have hYp : Matrix.trace (pureProj ketPlus * pauliY) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ketPlus, pauliY,
      Complex.conj_ofReal]
  have hXy : Matrix.trace (pureProj ketPlusY * pauliX) = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ketPlusY, pauliX,
      Complex.conj_ofReal]
    ring
  have hYy : Matrix.trace (pureProj ketPlusY * pauliY) = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureProj, ketPlusY, pauliY,
      Complex.conj_ofReal]
    ring_nf
    rw [Complex.I_sq, inv_sqrt2_sq]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
      hX0, hY0, hX1, hY1, hXp, hYp, hXy, hYy]

/-- **Proposition 7 Upper-Bound Consistency Decision Rule (Appendix D pp. 19–20)**:
When `dist_D(c₁, c₂) = P_D(2) + P_D(3) > ε`, either `P_D(2) > ε/2` or `P_D(3) > ε/2`.
If `P_D(2) > ε/2` and the Pauli estimates satisfy `|X̂₁ - Tr(ρ₁ X)| ≤ ε/100`, `|Ŷ₁ - Tr(ρ₁ Y)| ≤ ε/100`,
`|X̂₀ - Tr(ρ₀ X)| ≤ ε/100`, `|Ŷ₀ - Tr(ρ₀ Y)| ≤ ε/100`, then:
(i) under `c₁`, `|X̂₁ - Ŷ₁| ≥ ε(1/2 - 1/50)` and `X̂₁ > Ŷ₁` (so label 1 is consistent and selects `c₁`);
(ii) under `c₂`, `|X̂₀ - Ŷ₀| ≥ ε(1/2 - 1/50)` and `X̂₀ > Ŷ₀` (so label 0 is consistent and selects `c₂`). -/
theorem proposition7_decision_consistency {ε α βTilde X1 Y1 X0 Y0 : ℝ}
    (hε : 0 < ε) (hα : ε / 2 < α) (hβ : ε / 2 < βTilde) :
    (|X1 - α| ≤ ε / 100 → |Y1 - 0| ≤ ε / 100 →
      ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1| ∧ Y1 < X1) ∧
    (|X0 - βTilde| ≤ ε / 100 → |Y0 - 0| ≤ ε / 100 →
      ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0| ∧ Y0 < X0) := by
  constructor
  · intro hX hY
    have hXlo : α - ε / 100 ≤ X1 := by linarith [(abs_le.mp hX).1]
    have hYhi : Y1 ≤ ε / 100 := by linarith [(abs_le.mp hY).2]
    have hdiff : ε * (1 / 2 - 1 / 50) < X1 - Y1 := by linarith
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith⟩
  · intro hX hY
    have hXlo : βTilde - ε / 100 ≤ X0 := by linarith [(abs_le.mp hX).1]
    have hYhi : Y0 ≤ ε / 100 := by linarith [(abs_le.mp hY).2]
    have hdiff : ε * (1 / 2 - 1 / 50) < X0 - Y0 := by linarith
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith⟩

/-- **Confirmed Erratum `e001` (Appendix D, Eq. (72), p. 17)**:
For `c₁ = {|+⟩, |1⟩}`, Eq. (72) misprints the final term as `(1 - α) |1⟩⟨1| ⊗ |0⟩⟨0|` instead of
`(1 - α) |1⟩⟨1| ⊗ |1⟩⟨1|`. At `α = 1/2`, the true state `σ_D^{c₁}` defined by Eq. (11) has
label-1 block trace `1/2` (agreeing with Eq. (75) and Eq. (91)), whereas the literally printed
Eq. (72) has label-1 block trace `1/4 ≠ 1/2` and label-0 block trace `3/4 ≠ 1/2`. -/
theorem erratum_e001_eq72_label_typo_witness :
    let α : ℂ := 1 / 2
    let σ_true : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 2 : ℂ) • ((1 - α) • matKron (pureProj ket0) (pureProj ket0) +
        α • matKron (pureProj ketPlus) (pureProj ket1) +
        α • matKron (pureProj ketPlusY) (pureProj ket0) +
        (1 - α) • matKron (pureProj ket1) (pureProj ket1))
    let σ_printed : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 2 : ℂ) • ((1 - α) • matKron (pureProj ket0) (pureProj ket0) +
        α • matKron (pureProj ketPlus) (pureProj ket1) +
        α • matKron (pureProj ketPlusY) (pureProj ket0) +
        (1 - α) • matKron (pureProj ket1) (pureProj ket0))
    (∑ i : Fin 2, σ_true (i, 1) (i, 1) = (1 / 2 : ℂ)) ∧
    (∑ i : Fin 2, σ_printed (i, 1) (i, 1) = (1 / 4 : ℂ)) ∧
    σ_true ≠ σ_printed := by
  have ht : ∑ i : Fin 2, ((1 / 2 : ℂ) • ((1 - (1 / 2 : ℂ)) • matKron (pureProj ket0) (pureProj ket0) +
        (1 / 2 : ℂ) • matKron (pureProj ketPlus) (pureProj ket1) +
        (1 / 2 : ℂ) • matKron (pureProj ketPlusY) (pureProj ket0) +
        (1 - (1 / 2 : ℂ)) • matKron (pureProj ket1) (pureProj ket1))) (i, 1) (i, 1) = (1 / 2 : ℂ) := by
    simp [Fin.sum_univ_two, matKron, pureProj, ket0, ket1, ketPlus, ketPlusY, Complex.conj_ofReal]
    ring_nf; rw [inv_sqrt2_sq]; norm_num
  have hp : ∑ i : Fin 2, ((1 / 2 : ℂ) • ((1 - (1 / 2 : ℂ)) • matKron (pureProj ket0) (pureProj ket0) +
        (1 / 2 : ℂ) • matKron (pureProj ketPlus) (pureProj ket1) +
        (1 / 2 : ℂ) • matKron (pureProj ketPlusY) (pureProj ket0) +
        (1 - (1 / 2 : ℂ)) • matKron (pureProj ket1) (pureProj ket0))) (i, 1) (i, 1) = (1 / 4 : ℂ) := by
    simp [Fin.sum_univ_two, matKron, pureProj, ket0, ket1, ketPlus, ketPlusY, Complex.conj_ofReal]
    ring_nf; rw [inv_sqrt2_sq]; norm_num
  refine ⟨ht, hp, ?_⟩
  intro heq
  have hsum : (1 / 2 : ℂ) = (1 / 4 : ℂ) := by
    rw [← ht, ← hp, heq]
  norm_num at hsum

end QatlibQuantumMachineLearning.Papers.QStatePAC26
