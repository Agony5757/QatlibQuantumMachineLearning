module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.HalfWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The dyadic schedule and its distinct cost units

In arXiv:2309.00561v1 the k-junta experiments use m₀ = 2 and 2^k shots at
each scheduled amplification depth. The shot count in Proposition 4.4 follows
from the actual angle cap. Replaying each circuit from a fresh state charges a
separate reflection for every iteration of Eq. (99).
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Real Finset

/-- Eqs. (55), (64) for the refinement parameter m₀ = 2. -/
noncomputable def refineAngle (n : ℕ) : ℝ :=
  Real.arcsin (Real.sin (π / 10) / Real.sqrt ((2 : ℝ) ^ n))

/-- Choose the larger minimizer when Eq. (65) has a tie. -/
noncomputable def refineCap (n : ℕ) : ℕ := angleCap (refineAngle n)

/-- The argument under arcsine is positive for every problem size. -/
theorem refineAngle_pos (n : ℕ) : 0 < refineAngle n := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / 10) (by linarith [Real.pi_pos])
  exact Real.arcsin_pos.mpr (div_pos hs (by positivity))

/-- The chosen integer is an admissible endpoint for the refined algorithm. -/
theorem refineCap_minimizes (n : ℕ) : IsAngleCap (refineAngle n) (refineCap n) :=
  angleCap_minimizes (refineAngle_pos n)

/-- The unrounded cap lies between one and five times the square root of the domain size. -/
private theorem refine_ratio (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) ≤ π / (4 * refineAngle n) ∧
      π / (4 * refineAngle n) ≤ 5 * Real.sqrt ((2 : ℝ) ^ n) := by
  let D := Real.sqrt ((2 : ℝ) ^ n)
  have hD : 0 < D := by unfold D; positivity
  have hD1 : 1 ≤ D := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)))
  have hl : 1 / 5 ≤ Real.sin (π / 10) := by
    have h := Real.mul_le_sin (by positivity : 0 ≤ π / 10) (by linarith [Real.pi_pos])
    rwa [show 2 / π * (π / 10) = 1 / 5 by field_simp; ring] at h
  have hu : Real.sin (π / 10) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le
  have hθ := refineAngle_pos n
  have hsin : Real.sin (refineAngle n) = Real.sin (π / 10) / D :=
    Real.sin_arcsin ((by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg (by linarith) hD.le))
      ((div_le_iff₀ hD).mpr (by linarith))
  have hhigh := Real.mul_le_sin hθ.le
    (show refineAngle n ≤ π / 2 from Real.arcsin_le_pi_div_two _)
  have hlow := Real.sin_le hθ.le
  rw [hsin, le_div_iff₀ hD, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ Real.pi_pos] at hhigh
  rw [hsin, div_le_iff₀ hD] at hlow
  change D ≤ π / (4 * refineAngle n) ∧ π / (4 * refineAngle n) ≤ 5 * D
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hu Real.pi_pos.le]
  · linarith [Real.pi_le_four]

/-- Crude powers of two suffice to count the scheduled depths. -/
theorem refineCap_bounds (n : ℕ) :
    2 ^ (n / 2) ≤ refineCap n ∧ refineCap n ≤ 2 ^ (n + 3) := by
  obtain ⟨hl, hu⟩ := refine_ratio n
  have hs : (2 : ℝ) ^ (n / 2) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : Real.sqrt ((2 : ℝ) ^ n) ≤ (2 : ℝ) ^ n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)]⟩
  constructor
  · apply Nat.le_floor
    push_cast
    exact hs.trans hl
  · have hθ := refineAngle_pos n
    have hf : (refineCap n : ℝ) ≤ π / (4 * refineAngle n) := Nat.floor_le (by positivity)
    have h : (refineCap n : ℝ) ≤ (2 : ℝ) ^ (n + 3) := by
      rw [pow_add]; linarith [show 0 ≤ (2 : ℝ) ^ n by positivity]
    exact_mod_cast h

/-- The dyadic schedule starts at 2, includes powers of two below M, and ends at M.
An endpoint which is already a power of two occurs only once. -/
def dyadicRounds (M : ℕ) : Finset ℕ :=
  insert M ((range (Nat.clog 2 M - 1)).image fun j => 2 ^ (j + 1))

/-- Identify the scheduled depths intrinsically, without a logarithmic cutoff. -/
theorem mem_dyadicRounds (m M : ℕ) :
    m ∈ dyadicRounds M ↔ m = M ∨ (m < M ∧ ∃ j : ℕ, m = 2 ^ (j + 1)) := by
  rw [dyadicRounds, mem_insert]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [mem_range] at hj
    exact ⟨(Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega), j, rfl⟩
  · rintro ⟨hm,j,rfl⟩
    have hj := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hm
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩

/-- For M ≥ 2, the number of scheduled depths is exactly the ceiling binary logarithm. -/
theorem card_dyadicRounds {M : ℕ} (hM : 1 < M) :
    (dyadicRounds M).card = Nat.clog 2 M := by
  have hd : M ∉ (range (Nat.clog 2 M - 1)).image (fun j => 2 ^ (j + 1)) := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    rw [mem_range] at hj
    have hlt : 2 ^ (j + 1) < M :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    exact hlt.ne he
  have hinj : Function.Injective (fun j : ℕ => (2 : ℕ) ^ (j + 1)) := by
    intro x y he
    exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective he)
  rw [dyadicRounds, card_insert_of_notMem hd, card_image_of_injective _ hinj, card_range]
  exact Nat.sub_add_cancel (Nat.clog_pos (by decide) hM)

/-- Proposition 4.4 for measurement shots. This explicit two-sided bound is
uniform in k and gives order n·2^k for n ≥ 2. -/
theorem junta_scan_shots {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    let shots := ∑ _ ∈ dyadicRounds (refineCap n), 2 ^ k
    n / 2 * 2 ^ k ≤ shots ∧ shots ≤ (n + 3) * 2 ^ k := by
  intro shots
  obtain ⟨hl,hu⟩ := refineCap_bounds n
  have hc : 1 < refineCap n :=
    lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by decide)) hl
  have hcount : shots = Nat.clog 2 (refineCap n) * 2 ^ k := by
    unfold shots
    rw [sum_const, card_dyadicRounds hc, smul_eq_mul]
  rw [hcount]
  have hlo := Nat.clog_mono_right 2 hl
  rw [Nat.clog_pow _ _ (by decide)] at hlo
  exact ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow hu)⟩

/-- Even the last batch alone uses at least 2^⌊n/2⌋·2^k iterations of Eq. (99)
when every measurement replays its circuit. This counts the literal unoptimized schedule. -/
theorem junta_scan_reflections (n k : ℕ) :
    2 ^ (n / 2) * 2 ^ k ≤ ∑ m ∈ dyadicRounds (refineCap n), m * 2 ^ k := by
  have hm : refineCap n ∈ dyadicRounds (refineCap n) := (mem_dyadicRounds _ _).mpr (.inl rfl)
  exact (Nat.mul_le_mul_right _ (refineCap_bounds n).1).trans
    (single_le_sum (f := fun m => m * 2 ^ k) (fun _ _ => Nat.zero_le _) hm)

end QatlibQuantumMachineLearning.Papers.ExactTNN23
