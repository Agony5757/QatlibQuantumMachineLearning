module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteOutputDistinguishability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The concept class in §4.3 has at most d negative coupon indices. A learner
records observed negative indices and returns positive on every other index. -/

@[expose] public section
namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24
open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators
noncomputable section

variable {X I : Type} [Fintype X] [DecidableEq I]

/-- The learner stores negative labelled training indices. -/
def observedNegatives {t : ℕ} (index : X → I) (data : Fin t → X × Bool) : Finset I :=
  ((univ : Finset (Fin t)).filter (fun i => (data i).2 = false)).image (fun i => index (data i).1)

/-- The improper hypothesis predicts positive until a negative example has been seen. -/
def memorizingHypothesis {t : ℕ} (index : X → I) (data : Fin t → X × Bool) (x : X) : Bool :=
  decide (index x ∉ observedNegatives index data)

/-- Total input probability carried by a set of coupon indices. -/
def couponMass (D : FinDist X) (index : X → I) (U : Finset I) : ℝ :=
  ∑ x, if index x ∈ U then D.prob x else 0

private theorem mass_nonneg (D : FinDist X) (index : X → I) (U : Finset I) : 0 ≤ couponMass D index U :=
  sum_nonneg fun x _ => by split_ifs <;> simp [D.nonneg]

private theorem mass_le_one (D : FinDist X) (index : X → I) (U : Finset I) : couponMass D index U ≤ 1 := by
  rw [← D.sum_one]
  apply sum_le_sum
  intro x _
  split_ifs <;> simp [D.nonneg]

private theorem avoid_one (D : FinDist X) (index : X → I) (U : Finset I) :
    (∑ x, if index x ∉ U then D.prob x else 0) = 1 - couponMass D index U := by
  rw [eq_sub_iff_add_eq, couponMass, ← sum_add_distrib, ← D.sum_one]
  apply sum_congr rfl
  intro x _
  by_cases hx : index x ∈ U <;> simp [hx]

private theorem avoid_all (D : FinDist X) (index : X → I) (U : Finset I) (t : ℕ) :
    (∑ w : Fin t → X, ∏ i, if index (w i) ∉ U then D.prob (w i) else 0) =
      (1 - couponMass D index U) ^ t := by
  rw [← Fintype.prod_sum (fun (_ : Fin t) (x : X) => if index x ∉ U then D.prob x else 0)]
  simp only [avoid_one D index U, prod_const, card_univ, Fintype.card_fin]

/-- Under realizable labels the missed mass equals the probability of misclassification. -/
theorem memorizingHypothesis_error {t : ℕ} (D : FinDist X) (index : X → I) (T : Finset I) (w : Fin t → X) :
    let data := fun i => (w i, decide (index (w i) ∉ T))
    (∑ x, if memorizingHypothesis index data x ≠ decide (index x ∉ T) then D.prob x else 0) =
      couponMass D index (T \ univ.image (fun i => index (w i))) := by
  classical
  dsimp only
  unfold couponMass memorizingHypothesis
  apply sum_congr rfl
  intro x _
  congr 1
  by_cases hx : index x ∈ T
  · simp [observedNegatives, hx, mem_image]
    grind
  · simp [observedNegatives, hx, mem_image]
    grind

/-- Failure on a realizable sample is bounded by a union over subsets of the d negative indices. -/
theorem missedCoupon_failure_le {t : ℕ} (D : FinDist X) (index : X → I) (T : Finset I)
    {ε : ℝ} (hε : ε ≤ 1) :
    (∑ w : Fin t → X, if ε < couponMass D index (T \ univ.image (fun i => index (w i)))
      then ∏ i, D.prob (w i) else 0) ≤ 2^T.card * (1-ε)^t := by
  classical
  let term := fun (w : Fin t → X) (U : Finset I) =>
    if ε < couponMass D index U then ∏ i, (if index (w i) ∉ U then D.prob (w i) else 0) else 0
  have hterm (w : Fin t → X) (U : Finset I) : 0 ≤ term w U := by
    dsimp [term]
    split_ifs
    · apply prod_nonneg
      intro i _
      split_ifs <;> simp [D.nonneg]
    · rfl
  calc
    _ ≤ ∑ w : Fin t → X, ∑ U ∈ T.powerset, term w U := by
      apply sum_le_sum
      intro w _
      let missing := T \ univ.image (fun i => index (w i))
      have hmem : missing ∈ T.powerset := mem_powerset.mpr sdiff_subset
      by_cases hbad : ε < couponMass D index missing
      · have hmiss (i : Fin t) : index (w i) ∉ missing := by
          simp only [missing, mem_sdiff]
          exact fun h => h.2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
        rw [ite_eq_left hbad]
        calc
          _ = term w missing := by simp [term, hbad, hmiss]
          _ ≤ _ := single_le_sum (fun U _ => hterm w U) hmem
      · exact (ite_eq_right hbad).le.trans (sum_nonneg fun U _ => hterm w U)
    _ = ∑ U ∈ T.powerset, ∑ w : Fin t → X, term w U := sum_comm
    _ ≤ ∑ _U ∈ T.powerset, (1-ε)^t := by
      apply sum_le_sum
      intro U _
      by_cases h : ε < couponMass D index U
      · simp only [term, ite_eq_left h, avoid_all]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (mass_le_one D index U)) (by linarith) _
      · simp only [term, ite_eq_right h, sum_const_zero]
        exact pow_nonneg (sub_nonneg.mpr hε) _
    _ = _ := by simp [nsmul_eq_mul]

/-- The explicit improper PAC sample bound for a target with at most d negative indices. -/
theorem memorizingPAC_failure_le {t d : ℕ} (D : FinDist X) (index : X → I) (T : Finset I)
    (hd : T.card ≤ d) {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (hsize : (d : ℝ) * Real.log 2 - Real.log δ ≤ ε * t) :
    (∑ w : Fin t → X,
      if ε < ∑ x, (if memorizingHypothesis index (fun i => (w i, decide (index (w i) ∉ T))) x
                       ≠ decide (index x ∉ T) then D.prob x else 0)
      then ∏ i, D.prob (w i) else 0) ≤ δ := by
  simp_rw [memorizingHypothesis_error D index T]
  apply (missedCoupon_failure_le D index T hε).trans
  have hpow : (1-ε)^t ≤ (Real.exp (-ε))^t :=
    pow_le_pow_left₀ (sub_nonneg.mpr hε) (by linarith [Real.add_one_le_exp (-ε)]) t
  have hd' : (T.card : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ (2:ℝ)^T.card * (Real.exp (-ε))^t :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp ((T.card:ℝ)*Real.log 2 + (t:ℝ)*(-ε)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith [mul_comm ε (t:ℝ)])
    _ = δ := Real.exp_log hδ

end
end QatlibQuantumMachineLearning.Papers.ProperQPAC24
