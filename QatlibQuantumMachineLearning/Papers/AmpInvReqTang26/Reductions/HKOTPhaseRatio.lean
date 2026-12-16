/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTMedian
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnPhase
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Ratio and unit phase estimates from the two runs

Proposition 2.3 of [Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
forms each row's ratio to the anchor column and takes coordinatewise
medians. A joint squared-error bound for the two entries keeps the
printed final constant even after the unit-circle normalization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The quotient of two entries after dividing each by its known Fourier entry.
Complex division supplies a total zero-denominator branch for unused rows. -/
def hkotPhaseRatio (A F : Mat) (k i j : Fin D) : ℂ :=
  (A i j / F i j) / (A i k / F i k)

/-- Separate real and imaginary medians of the actual row ratios. -/
def hkotPhaseMedian (A F : Mat) (k j : Fin D) : ℂ :=
  ⟨hkotRealMedian k (fun i => (hkotPhaseRatio A F k i j).re),
    hkotRealMedian k (fun i => (hkotPhaseRatio A F k i j).im)⟩

/-- On a jointly good row, the ratio to the anchor column has a sharper error bound
from the sum of the two squared entry errors. -/
theorem hkot_good_phase_ratio (p q p₀ q₀ : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 12) (hp₀ : ‖p₀‖ = 1) (hq₀ : ‖q₀‖ = 1)
    (hgood : ‖p - p₀‖ ^ 2 + ‖q - q₀‖ ^ 2 ≤ 16 * ε ^ 2) :
    q ≠ 0 ∧ ‖p / q - p₀ / q₀‖ ≤ 6 * Real.sqrt 2 * ε := by
  let a := ‖p - p₀‖
  let b := ‖q - q₀‖
  let s := Real.sqrt 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hm : a ^ 2 + b ^ 2 ≤ 16 * ε ^ 2 := hgood
  have hb' : b ≤ 4 * ε := by
    apply (sq_le_sq₀ hb (by positivity)).mp
    nlinarith only [hm, sq_nonneg a]
  have hsum : a + b ≤ 4 * s * ε := by
    apply (sq_le_sq₀ (add_nonneg ha hb) (by positivity)).mp
    rw [show (4 * s * ε) ^ 2 = 32 * ε ^ 2 by rw [mul_pow, mul_pow, hs2]; ring]
    nlinarith only [hm, sq_nonneg (a - b)]
  have hq : 2 / 3 ≤ ‖q‖ := by
    have h := abs_norm_sub_norm_le q q₀
    rw [hq₀] at h
    have h' := (abs_le.mp h).1
    change -(b) ≤ ‖q‖ - 1 at h'
    linarith only [h', hb', hsmall]
  have hqne : q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hq)
  have hq₀ne : q₀ ≠ 0 := norm_pos_iff.mp (by rw [hq₀]; norm_num)
  have hr : ‖p₀ / q₀‖ = 1 := by rw [norm_div, hp₀, hq₀, div_one]
  refine ⟨hqne, ?_⟩
  rw [show p / q - p₀ / q₀ = ((p - p₀) - (p₀ / q₀) * (q - q₀)) / q by
    field_simp [hqne, hq₀ne]; ring, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hqne)).mpr
  calc
    _ ≤ a + b := by
      have h := norm_sub_le (p - p₀) ((p₀ / q₀) * (q - q₀))
      simpa only [norm_mul, hr, one_mul, a, b] using h
    _ ≤ 4 * s * ε := hsum
    _ = (6 * s * ε) * (2 / 3) := by ring
    _ ≤ (6 * s * ε) * ‖q‖ := mul_le_mul_of_nonneg_left hq (by positivity)

/-- Coordinate medians take an error of (6sqrt{2}epsilon) on a strict majority of
the rows to a complex error of at most (12epsilon). -/
theorem hkot_phase_median_error (k : Fin D) (A F : Mat) (j : Fin D) (u : ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (G : Finset (Fin D)) (hG : D < 2 * G.card)
    (hgood : ∀ i ∈ G, ‖hkotPhaseRatio A F k i j - u‖ ≤ 6 * Real.sqrt 2 * ε) :
    ‖hkotPhaseMedian A F k j - u‖ ≤ 12 * ε := by
  let r := 6 * Real.sqrt 2 * ε
  have hre (i : Fin D) (hi : i ∈ G) : u.re - r ≤ (hkotPhaseRatio A F k i j).re ∧
      (hkotPhaseRatio A F k i j).re ≤ u.re + r := by
    have h := abs_le.mp ((Complex.abs_re_le_norm (hkotPhaseRatio A F k i j - u)).trans (hgood i hi))
    simp only [Complex.sub_re] at h
    constructor <;> linarith only [h.1, h.2]
  have him (i : Fin D) (hi : i ∈ G) : u.im - r ≤ (hkotPhaseRatio A F k i j).im ∧
      (hkotPhaseRatio A F k i j).im ≤ u.im + r := by
    have h := abs_le.mp ((Complex.abs_im_le_norm (hkotPhaseRatio A F k i j - u)).trans (hgood i hi))
    simp only [Complex.sub_im] at h
    constructor <;> linarith only [h.1, h.2]
  have hmr := hkot_real_median_in_interval k (fun i => (hkotPhaseRatio A F k i j).re) G hG _ _ hre
  have hmi := hkot_real_median_in_interval k (fun i => (hkotPhaseRatio A F k i j).im) G hG _ _ him
  let z := hkotPhaseMedian A F k j - u
  have hbr : |z.re| ≤ r := by
    change |(hkotRealMedian k (fun i => (hkotPhaseRatio A F k i j).re)) - u.re| ≤ r
    exact abs_le.mpr ⟨by linarith only [hmr.1], by linarith only [hmr.2]⟩
  have hbi : |z.im| ≤ r := by
    change |(hkotRealMedian k (fun i => (hkotPhaseRatio A F k i j).im)) - u.im| ≤ r
    exact abs_le.mpr ⟨by linarith only [hmi.1], by linarith only [hmi.2]⟩
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hsqre : z.re ^ 2 ≤ r ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbr 2
  have hsqim : z.im ^ 2 ≤ r ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbi 2
  change ‖z‖ ≤ 12 * ε
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hr2 : r ^ 2 = 72 * ε ^ 2 := by
    dsimp only [r]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  nlinarith only [hsqre, hsqim, hr2]

/-- The scalar premise in the printed Eq. (38) alone cannot keep the same radius after
unit-circle normalization, as the paragraph before Eq. (39) would require. -/
theorem hkot_unit_phase_can_increase_printed_radius :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∃ z : ℂ, ‖z - 1‖ ≤ 24 * ε ∧ 24 * ε < ‖hkotUnitPhase z - 1‖ := by
  refine ⟨1 / 20, by norm_num, by norm_num, ((-1 / 10 : ℝ) : ℂ), ?_, ?_⟩
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · have hz : (((-1 / 10 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by norm_num : (-1 / 10 : ℝ) ≠ 0)
    rw [hkotUnitPhase, ite_eq_right hz, Complex.norm_real, Real.norm_eq_abs]
    have hc : (((-1 / 10 : ℝ) : ℂ) / (↑|(-1 / 10 : ℝ)| : ℂ)) = (-1 : ℂ) := by
      rw [← Complex.ofReal_div]
      exact_mod_cast (by norm_num : (-1 / 10 : ℝ) / |(-1 / 10 : ℝ)| = -1)
    have hn : ‖(-1 : ℂ) - 1‖ = 2 := by
      have he : (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) := by push_cast; ring
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hc, hn]
    norm_num

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
