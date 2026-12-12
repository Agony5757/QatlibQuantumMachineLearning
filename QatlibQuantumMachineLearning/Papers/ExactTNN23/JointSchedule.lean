module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.JointReflection
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.QuerySchedule

/-!
# The repaired two-ancilla sweep at sparse depths

The angular lower bound in Eq. (72) of arXiv:2309.00561v1 holds for the
joint-state repair. With the paper's choice m₀ = 2, one of the actually
scheduled dyadic depths then achieves at least half success probability.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Real
open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

/-- Eq. (72) for the joint-reflection repair. The lower inequality is strict
because the lower endpoint of the angle interval in Eq. (67) is excluded. -/
theorem joint_eq72_repaired (c h : Reg n → Bool) (θ α : ℝ) (m : ℕ)
    (ha : 0 < α) (hu : α < π / 2)
    (hp : Real.sin θ ^ 2 * (((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n) = Real.sin α ^ 2)
    (hl : π / (2 * (2 * m + 3)) < α)
    (hr : α ≤ π / (2 * (2 * m + 1))) :
    Real.sin ((2 * m + 1) * π / (2 * (2 * m + 3))) ^ 2 <
      MeasureProb (jointRound c h θ m) (jointFlags n) := by
  rw [jointRound_born c h θ α m ha hu hp]
  have hlow : (2 * m + 1) * π / (2 * (2 * m + 3)) < (2 * m + 1) * α := by
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left hl (by positivity)
  have hhigh : (2 * m + 1) * α ≤ π / 2 := by
    rw [le_div_iff₀ (by positivity)] at hr
    linarith
  have hpos : 0 < (2 * m + 1) * π / (2 * (2 * m + 3)) := by positivity
  exact pow_lt_pow_left₀ (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
    hhigh hlow) (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).le (by decide)

/-- A power of two in the schedule or its final cap lies between j+1 and 2j. -/
private theorem dyadic_next {M j : ℕ} (hj : 0 < j) (hM : j < M) :
    ∃ m ∈ dyadicRounds M, j < m ∧ m ≤ 2 * j := by
  let a := Nat.clog 2 (j + 1)
  have ha : 0 < a := Nat.clog_pos (by decide) (by omega)
  have hpow : 2 ^ (a - 1) < j + 1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hle : 2 ^ a ≤ 2 * j := by
    rw [← Nat.succ_pred_eq_of_pos ha, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hpow)
  have hgt : j < 2 ^ a := Nat.le_pow_clog (by decide) _
  by_cases h : 2 ^ a < M
  · refine ⟨2 ^ a, (mem_dyadicRounds _ _).mpr (Or.inr ⟨h,a-1,?_⟩), hgt, hle⟩
    rw [Nat.sub_add_cancel ha]
  · exact ⟨M, (mem_dyadicRounds _ _).mpr (.inl rfl), hM, by omega⟩

/-- For angles at most π/10, rounding the first crossing to a scheduled depth
cannot overshoot π/2. This covers powers of two and the final irregular step. -/
theorem dyadic_crossing {α : ℝ} {M : ℕ} (ha : 0 < α) (hu : α ≤ π / 10)
    (hM : π / 4 ≤ (2 * M + 1) * α) :
    ∃ m ∈ dyadicRounds M, π / 4 ≤ (2 * m + 1) * α ∧ (2 * m + 1) * α ≤ π / 2 := by
  by_cases hsmall : π / 4 ≤ 5 * α
  · by_cases hM' : 2 < M
    · refine ⟨2, (mem_dyadicRounds _ _).mpr (.inr ⟨hM',0,rfl⟩), ?_, ?_⟩ <;>
        push_cast <;> linarith
    · refine ⟨M, (mem_dyadicRounds _ _).mpr (.inl rfl), hM, ?_⟩
      have hle : (M : ℝ) ≤ 2 := by exact_mod_cast le_of_not_gt hM'
      nlinarith
  have hex : ∃ i : ℕ, π / 4 ≤ (2 * i + 1) * α := ⟨M,hM⟩
  have hmin := Nat.find_spec hex
  have hcap := Nat.find_min' hex hM
  have hgt : 2 < Nat.find hex := by
    by_contra! h
    have hle : (Nat.find hex : ℝ) ≤ 2 := by exact_mod_cast h
    nlinarith
  let j := Nat.find hex - 1
  have hj : j + 1 = Nat.find hex := by unfold j; omega
  have hprev : (2 * (j : ℝ) + 1) * α < π / 4 :=
    lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
  obtain ⟨m, hm, hlow, hhigh⟩ := dyadic_next (j := j) (M := M) (by omega) (by omega)
  have h1 : (Nat.find hex : ℝ) ≤ m := by exact_mod_cast (show Nat.find hex ≤ m by omega)
  have h2 : (m : ℝ) ≤ 2 * j := by exact_mod_cast hhigh
  exact ⟨m,hm,by nlinarith,by nlinarith⟩

/-- The true error amplitude of the fixed-parameter controlled rotation. -/
noncomputable def refinedSignal (c h : Reg n → Bool) : ℝ :=
  Real.sin (π / 10) * Real.sqrt (((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n)

/-- A nonempty error set gives exactly the advertised interval for the initial angle. -/
theorem refinedSignal_bounds (c h : Reg n → Bool) (hne : h ≠ c) :
    refineAngle n ≤ Real.arcsin (refinedSignal c h) ∧
      Real.arcsin (refinedSignal c h) ≤ π / 10 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / 10)
    (by linarith [Real.pi_pos])
  have herrors : (tnnErrors c h).Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hcard : ((tnnErrors c h).card : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show (tnnErrors c h).card ≤ 2 ^ n by
      rw [← card_reg]; exact card_le_univ _)
  constructor
  · apply Real.arcsin_le_arcsin
    rw [refinedSignal, Real.sqrt_div (by positivity), ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hlow : (1 : ℝ) ≤ (tnnErrors c h).card := by exact_mod_cast herrors.card_pos
    exact le_mul_of_one_le_right hsin.le (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlow)
  · have hle : ((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
      (div_le_one (by positivity)).mpr hcard
    have hroot := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_one] at hroot
    have hs : refinedSignal c h ≤ Real.sin (π / 10) := mul_le_of_le_one_right hsin.le hroot
    exact (Real.arcsin_le_arcsin hs).trans_eq
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

/-- Every incorrect hypothesis has a half-success round in the actual sparse
schedule, for the joint-state repair with no low-weight preamplification. -/
theorem joint_dyadic_half (c h : Reg n → Bool) (hne : h ≠ c) :
    ∃ m ∈ dyadicRounds (refineCap n),
      1 / 2 ≤ MeasureProb (jointRound c h (π / 10) m) (jointFlags n) := by
  let α := Real.arcsin (refinedSignal c h)
  obtain ⟨hl,hu⟩ := refinedSignal_bounds c h hne
  have ha : 0 < α := (refineAngle_pos n).trans_le hl
  have hu' : α < π / 2 := hu.trans_lt (by linarith [Real.pi_pos])
  have hcap : π / 4 ≤ (2 * refineCap n + 1) * α :=
    (angleCap_reaches_quarter (refineAngle_pos n) (refineCap_minimizes n)).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))
  obtain ⟨m,hm,h1,h2⟩ := dyadic_crossing ha hu hcap
  have hs : Real.sin α = refinedSignal c h :=
    Real.sin_arcsin (by linarith [Real.arcsin_pos.mp ha]) (Real.arcsin_lt_pi_div_two.mp hu').le
  refine ⟨m,hm,?_⟩
  rw [jointRound_born c h (π / 10) α m ha hu' (by
    rw [hs, refinedSignal, mul_pow, Real.sq_sqrt (by positivity)])]
  exact half_le_sin_sq h1 (by linarith [Real.pi_pos])

end QatlibQuantumMachineLearning.Papers.ExactTNN23
