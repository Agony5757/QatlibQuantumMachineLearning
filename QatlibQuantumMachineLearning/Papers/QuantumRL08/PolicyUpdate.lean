/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A temporal-difference and Grover policy update

[DongEtAl2008], §III.C–D of [arXiv:0810.3828v1](https://arxiv.org/pdf/0810.3828v1).
A sampled transition gives the data for the classical TD(0) update. The action update
acts in the plane spanned by the marked action and the normalized unmarked direction.
The iterate count is supplied by the caller. Environment access and learning convergence
are outside this model.
-/

@[expose] public section

namespace Qatlib.Papers.QuantumRL08

/-- The classical data supplied by one execution of an action. -/
structure Transition (S A : Type*) where
  /-- State where the action is taken. -/
  current : S
  /-- Sampled action. -/
  action : A
  /-- Observed reward. -/
  reward : ℝ
  /-- Observed next state. -/
  next : S

/-- TD(0) on the value table using equation (27). -/
noncomputable def tdUpdate {S A : Type*} [DecidableEq S] (α γ : ℝ)
    (transition : Transition S A) (value : S → ℝ) : S → ℝ :=
  Function.update value transition.current
    (value transition.current + α * (transition.reward + γ * value transition.next -
      value transition.current))

/-- The TD(0) residual at the visited state is scaled by one minus the learning rate. -/
theorem tdUpdate_residual {S A : Type*} [DecidableEq S] (α γ : ℝ)
    (t : Transition S A) (value : S → ℝ) :
    tdUpdate α γ t value t.current - (t.reward + γ * value t.next) =
      (1 - α) * (value t.current - (t.reward + γ * value t.next)) := by
  simp only [tdUpdate, Function.update_self]
  ring

/-- A sampled transition leaves the values at all other states unchanged. -/
theorem tdUpdate_of_ne {S A : Type*} [DecidableEq S] (α γ : ℝ)
    (t : Transition S A) (value : S → ℝ) (s : S) (hs : s ≠ t.current) :
    tdUpdate α γ t value s = value s := by
  exact Function.update_of_ne hs _ _

/-- Real amplitudes along the marked and normalized unmarked directions. -/
noncomputable def angleAmplitudes (θ : ℝ) : ℝ × ℝ := (Real.sin θ, Real.cos θ)

/-- Equation (35): flip the marked amplitude and reflect about the initial direction. -/
noncomputable def groverStep (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let dot := -v.1 * Real.sin θ + v.2 * Real.cos θ
  (2 * dot * Real.sin θ + v.1, 2 * dot * Real.cos θ - v.2)

/-- One two-reflection step advances the angle by twice the preparation angle. -/
theorem groverStep_angle (θ φ : ℝ) :
    groverStep θ (angleAmplitudes φ) = angleAmplitudes (φ + 2 * θ) := by
  apply Prod.ext
  · simp only [groverStep, angleAmplitudes, Real.sin_add, Real.sin_two_mul,
      Real.cos_two_mul_eq_one_sub]
    ring
  · simp only [groverStep, angleAmplitudes, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring

/-- Apply the action update for a supplied nonnegative number of iterations. -/
noncomputable def iterateGrover (θ : ℝ) : ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0, v => v
  | k + 1, v => groverStep θ (iterateGrover θ k v)

/-- Iteration advances the current action angle by twice the preparation angle per step. -/
theorem iterateGrover_angle (θ φ : ℝ) (k : ℕ) :
    iterateGrover θ k (angleAmplitudes φ) = angleAmplitudes (φ + 2 * k * θ) := by
  induction k with
  | zero => simp [iterateGrover]
  | succ k ih =>
    rw [iterateGrover, ih, groverStep_angle, Nat.cast_succ]
    congr 1
    ring

/-- Born probability of observing the marked action after the source's uniform initialization. -/
noncomputable def markedProbability (θ : ℝ) (k : ℕ) : ℝ :=
  (iterateGrover θ k (angleAmplitudes θ)).1 ^ 2

/-- Equation (40) gives the marked action probability after any number of steps. -/
theorem markedProbability_eq (θ : ℝ) (k : ℕ) :
    markedProbability θ k = Real.sin ((2 * k + 1) * θ) ^ 2 := by
  rw [markedProbability, iterateGrover_angle]
  unfold angleAmplitudes
  congr 2
  ring

/-- The marked probability and the total unmarked probability sum to one. -/
theorem action_probabilities_add (θ : ℝ) (k : ℕ) :
    markedProbability θ k + (iterateGrover θ k (angleAmplitudes θ)).2 ^ 2 = 1 := by
  rw [markedProbability, iterateGrover_angle]
  exact Real.sin_sq_add_cos_sq _

/-- The chosen iteration count amplifies the marked probability on the first rising arc. -/
theorem markedProbability_mono_of_angle_le (θ : ℝ) (j k : ℕ) (hθ : 0 ≤ θ) (hjk : j ≤ k)
    (hcap : (2 * (k : ℝ) + 1) * θ ≤ Real.pi / 2) :
    markedProbability θ j ≤ markedProbability θ k := by
  rw [markedProbability_eq, markedProbability_eq]
  have hjk' : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
  have hangle : (2 * (j : ℝ) + 1) * θ ≤ (2 * (k : ℝ) + 1) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) hθ
  have hnonneg : 0 ≤ (2 * (j : ℝ) + 1) * θ := by positivity
  have hlow : -(Real.pi / 2) ≤ (2 * (j : ℝ) + 1) * θ := by
    linarith [Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hlow hcap hangle
  exact pow_le_pow_left₀
    (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (by linarith [hangle.trans hcap, Real.pi_pos]))
    hsin 2

end Qatlib.Papers.QuantumRL08
