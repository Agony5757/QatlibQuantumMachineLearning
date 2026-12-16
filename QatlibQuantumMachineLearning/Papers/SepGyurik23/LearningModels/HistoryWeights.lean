/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Tactic

/-!
# Normalizations in the history-state argument

[SepGyurik23], Appendix G pp. 43–44, (47), (51), (55), (56).
Distinct clock labels are orthogonal, so their probabilities add. The
identities below retain the data-register amplitudes of each slice.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.SepGyurik23

open Matrix

/-- The printed good and bad coefficients cannot be normalized on two
orthogonal unit branches for a nontrivial error parameter. -/
theorem printed_branch_norm (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    (1-a)^2 + a^2 < 1 ∧ Real.sqrt (1-a)^2 + Real.sqrt a^2 = 1 := by
  refine ⟨?_, ?_⟩
  · nlinarith [mul_pos ha (sub_pos.mpr hb)]
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt ha.le]
    ring

/-- The unconditioned zero projector of (51) gives the proposed data input
energy one on a single work qubit, and gives the opposite input energy zero. -/
theorem initial_projector :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    P.mulVec ![1,0] = ![1,0] ∧ P.mulVec ![0,1] = ![0,0] := by
  dsimp only
  constructor <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Amplitude on one of the three groups of T legal clock states, each
with its normalized data-register slice. The displayed (55) keeps group zero. -/
noncomputable def historyAmp {T : ℕ} {I : Type*} (keep : Fin 3 → Bool)
    (slice : Fin 3 → Fin T → I → ℂ) (group : Fin 3) (t : Fin T) (i : I) : ℂ :=
  if keep group then ((Real.sqrt (3*T : ℝ))⁻¹ : ℝ) * slice group t i else 0

/-- Each retained group contributes exactly one third of the total weight.
Taking only the T pre-padding slices gives weight 1/3, while retaining
all 3T slices gives normalized weight one. -/
theorem retained_history_mass {I : Type*} [Fintype I] (T : ℕ) (hT : 0 < T)
    (slice : Fin 3 → Fin T → I → ℂ)
    (hn : ∀ g t, ∑ i, Complex.normSq (slice g t i) = 1) (keep : Fin 3 → Bool) :
    (∑ g, ∑ t, ∑ i, Complex.normSq (historyAmp keep slice g t i)) =
      ((Finset.univ.filter fun g => keep g).card : ℝ)/3 := by
  have he : ∀ g t, (∑ i, Complex.normSq (historyAmp keep slice g t i)) =
      if keep g then (3*(T:ℝ))⁻¹ else 0 := by
    intro g t
    by_cases hg : keep g
    · simp only [historyAmp, hg, ite_true, Complex.normSq_mul, ← Finset.mul_sum,
        hn, mul_one, Complex.normSq_ofReal]
      rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
    · simp [historyAmp, hg]
  simp_rw [he]
  have hT' : (T:ℝ) ≠ 0 := by positivity
  have hc g : (∑ _ : Fin T, if keep g then (3*(T:ℝ))⁻¹ else 0) =
      if keep g then (1/3 : ℝ) else 0 := by
    split_ifs <;> simp [hT']
  simp_rw [hc]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- In the padded history, restricting to the final 2T slices and projecting
onto output zero gives (2/3)p₀. If the output is certainly one the printed
zero projector has zero mass even though (2/3)p₁ = 2/3. -/
theorem output_projector_mass (T : ℕ) (hT : 0 < T) (p₀ p₁ : ℝ)
    (hn : p₀+p₁=1) :
    ((2*T:ℕ):ℝ)/(3*T:ℝ)*p₀ = (2/3:ℝ)*(1-p₁) ∧
    (p₁=1 → ((2*T:ℕ):ℝ)/(3*T:ℝ)*p₀ = 0 ∧ (2/3:ℝ)*p₁ = 2/3) := by
  have h : (((2*T:ℕ):ℝ)/(3*T:ℝ)) = 2/3 := by push_cast; field_simp
  rw [h]
  constructor
  · linarith
  · intro h1
    constructor <;> linarith

end Qatlib.Papers.SepGyurik23
