module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A half-success witness for the sweep in arXiv:2309.00561v1

Definition 3.2 uses the minimum of an absolute angle error. The result below
works for either minimizer in a tie. The formula for a concrete minimizer
also applies to Eq. (95) with the corresponding positive angle.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Real

/-- The original absolute error minimization in Eq. (12), at a given initial angle. -/
def IsAngleCap (θ : ℝ) (M : ℕ) : Prop :=
  ∀ m : ℕ, |(2 * M + 1) * θ - π / 2| ≤ |(2 * m + 1) * θ - π / 2|

/-- A concrete minimizer, choosing the larger index in a tie. -/
noncomputable def angleCap (θ : ℝ) : ℕ := ⌊π / (4 * θ)⌋₊

/-- The formula for the scan cap really minimizes the distance among all natural indices. -/
theorem angleCap_minimizes {θ : ℝ} (hθ : 0 < θ) : IsAngleCap θ (angleCap θ) := by
  let M := angleCap θ
  have hlo : (M : ℝ) * (4 * θ) ≤ π := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ π / (4 * θ)))
  have hhi : π < ((M : ℝ) + 1) * (4 * θ) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  intro m
  change |(2 * (M : ℝ) + 1) * θ - π / 2| ≤ _
  rcases lt_trichotomy m M with h | rfl | h
  · have hp : (m : ℝ) + 1 ≤ M := by exact_mod_cast h
    have ht := mul_le_mul_of_nonneg_right hp hθ.le
    refine le_trans ?_ (neg_le_abs _)
    rw [abs_le]
    constructor <;> linarith
  · exact le_rfl
  · have hp : (M : ℝ) + 1 ≤ m := by exact_mod_cast h
    have ht := mul_le_mul_of_nonneg_right hp hθ.le
    refine le_trans ?_ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith

/-- Any minimizer has already reached the half-success threshold. -/
theorem angleCap_reaches_quarter {θ : ℝ} {M : ℕ} (hθ : 0 < θ) (hM : IsAngleCap θ M) :
    π / 4 ≤ (2 * M + 1) * θ := by
  by_contra! h
  have hθle : θ ≤ (2 * (M : ℝ) + 1) * θ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hθ.le]
  have hs := hM (M + 1)
  push_cast at hs
  rw [abs_of_neg (by linarith : (2 * (M : ℝ) + 1) * θ - π / 2 < 0)] at hs
  have hu' : |(2 * ((M : ℝ) + 1) + 1) * θ - π / 2| <
      -((2 * (M : ℝ) + 1) * θ - π / 2) := by
    rw [abs_lt]
    constructor <;> linarith
  exact (not_lt_of_ge hs) hu'

/-- An angle no smaller than the one defining the cap has a round in the
interval from π/4 to 3π/4. This is the crossing argument of Eqs. (15)–(17). -/
theorem angleCap_crossing {θ₀ θ : ℝ} {M : ℕ} (h₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (hu : θ ≤ π / 2) (hM : IsAngleCap θ₀ M) :
    ∃ m ≤ M, π / 4 ≤ (2 * m + 1) * θ ∧ (2 * m + 1) * θ ≤ 3 * π / 4 := by
  have hex : ∃ m : ℕ, π / 4 ≤ (2 * m + 1) * θ :=
    ⟨M, (angleCap_reaches_quarter h₀ hM).trans (mul_le_mul_of_nonneg_left hθ (by positivity))⟩
  have hbound : π / 4 ≤ (2 * (M : ℝ) + 1) * θ :=
    (angleCap_reaches_quarter h₀ hM).trans (mul_le_mul_of_nonneg_left hθ (by positivity))
  refine ⟨Nat.find hex, Nat.find_min' hex hbound, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; linarith [Real.pi_pos]
  | succ j =>
    have hprev : (2 * (j : ℝ) + 1) * θ < π / 4 :=
      lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
    have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (h₀.le.trans hθ)
    push_cast
    linarith

/-- All angles in the crossing interval have squared sine at least one half. -/
theorem half_le_sin_sq {x : ℝ} (hl : π / 4 ≤ x) (hu : x ≤ 3 * π / 4) :
    1 / 2 ≤ Real.sin x ^ 2 := by
  have hwin : |π / 2 - x| ≤ π / 4 := by rw [abs_le]; constructor <;> linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : π / 4 ≤ π) hwin
  rw [Real.cos_abs, Real.cos_pi_div_two_sub, Real.cos_pi_div_four] at hcos
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]

end QatlibQuantumMachineLearning.Papers.ExactTNN23
