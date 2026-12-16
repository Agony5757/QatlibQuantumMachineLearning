module

public import QatlibQuantumMachineLearning.Papers.NoisyLearn26.MainResults.LearningTree
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import QatlibQuantumMachineLearning.Concepts.Probability.PositiveDeficit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Likelihood bounds for the hidden-sign Pauli alternatives

Appendix D.3 of arXiv:2112.00778v1 compares a null learning-tree transcript
with the equal mixture of the two signed perturbations. The bound is proved
here for finite transcript laws satisfying the pointwise factorization in
(D18). It does not divide by a null path weight. The squared-overlap estimate
at the learning-tree nodes is a separate input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.ExpLearnHuang21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.NoisyLearn26.MainResults (LayerTree tvDist)
open Qatlib.Papers.NoisyLearn26.MainResults.LearningTree (pathProb_nonneg pathProb_sum_one)
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The deficit of a product of numbers in the unit interval is bounded by the sum of
their individual deficits. -/
private theorem product_deficit_le_sum {ι : Type*} (S : Finset ι) (v : ι → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ S, v i ≤ ∑ i ∈ S, (1 - v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hsum : 0 ≤ ∑ j ∈ S, (1 - v j) := Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (hv j).2)
    calc
      _ = (1 - v i) + v i * (1 - ∏ j ∈ S, v j) := by ring
      _ ≤ (1 - v i) + v i * ∑ j ∈ S, (1 - v j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (hv i).1)
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hsum (hv i).2)

/-- The likelihood after masking a sign is at least one minus the cumulative squared
overlap. The same sign is used for every factor of the transcript. -/
theorem masked_likelihood_lower {t : ℕ} (u : Fin t → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) :
    1 - (∑ i, u i ^ 2) ≤ ((∏ i, (1 + u i)) + ∏ i, (1 - u i)) / 2 := by
  let p := ∏ i, (1 + u i)
  let q := ∏ i, (1 - u i)
  let a := ∏ i, (1 - (u i) ^ 2)
  have hp : 0 ≤ p := Finset.prod_nonneg (fun i _ => by linarith [(hu i).1])
  have hq : 0 ≤ q := Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hu i).2)
  have haPoint (i : Fin t) : 1 - (u i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hi := pow_le_pow_left₀ (abs_nonneg (u i)) (abs_le.mpr (hu i)) 2
    rw [sq_abs, one_pow] at hi
    exact ⟨sub_nonneg.mpr hi, by linarith [sq_nonneg (u i)]⟩
  have ha : 0 ≤ a := Finset.prod_nonneg (fun i _ => (haPoint i).1)
  have ha₁ : a ≤ 1 := Finset.prod_le_one₀ (fun i _ => (haPoint i).1) (fun i _ => (haPoint i).2)
  have hpq : p * q = a := by
    dsimp [p, q, a]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  have hmean : a ≤ (p + q) / 2 := by
    apply (sq_le_sq₀ ha (by positivity)).mp
    nlinarith [mul_le_of_le_one_left ha ha₁, sq_nonneg (p - q)]
  have hprod := product_deficit_le_sum Finset.univ (fun i => 1 - (u i) ^ 2) haPoint
  have hlower : 1 - (∑ i, u i ^ 2) ≤ a := by
    have hsum : (∑ i, (1 - (1 - (u i) ^ 2))) = ∑ i, u i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum] at hprod
    change 1 - a ≤ _ at hprod
    linarith
  exact hlower.trans hmean

/-- For normalized laws, total variation is the sum of positive components of their
difference (D16). -/
theorem tvDist_eq_positive_deficit {X : Type*} [Fintype X] (p q : FinDist X) :
    tvDist p.prob q.prob = ∑ x, max 0 (p.prob x - q.prob x) := by
  exact QatlibQuantumMachineLearning.Concepts.Probability.half_abs_mass_sub_eq_positive_deficit p q

/-- The D.3 transcript variation bound for arbitrary finite normalized leaf laws
satisfying the common-sign likelihood factorization (D18). -/
theorem masked_likelihood_tv_le {X : Type*} [Fintype X] {t : ℕ} (p q : FinDist X)
    (u : X → Fin t → ℝ) (hu : ∀ leaf i, u leaf i ∈ Set.Icc (-1 : ℝ) 1)
    (hfactor : ∀ leaf, q.prob leaf = p.prob leaf *
      (((∏ i, (1 + u leaf i)) + ∏ i, (1 - u leaf i)) / 2)) :
    tvDist p.prob q.prob ≤ ∑ leaf, p.prob leaf * ∑ i, u leaf i ^ 2 := by
  rw [tvDist_eq_positive_deficit]
  refine Finset.sum_le_sum fun leaf _ => ?_
  rw [hfactor, ← mul_one_sub]
  apply max_le (mul_nonneg (p.nonneg leaf) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (by linarith [masked_likelihood_lower (u leaf) (hu leaf)]) (p.nonneg leaf)

/-- A classical-memory learning tree gives a normalized finite law on entire answer paths. -/
def layerTreeLaw {A : Type*} [Fintype A] {t : ℕ} (tree : LayerTree A t) : FinDist (Fin t → A) where
  prob := tree.pathProb
  nonneg := pathProb_nonneg tree
  sum_one := pathProb_sum_one tree

/-- The signed alternative chooses the sign once before the entire transcript. -/
def hiddenSignLaw {X : Type*} [Fintype X] (positive negative : FinDist X) : FinDist X where
  prob x := (positive.prob x + negative.prob x) / 2
  nonneg x := div_nonneg (add_nonneg (positive.nonneg x) (negative.nonneg x)) (by norm_num)
  sum_one := by rw [← Finset.sum_div, Finset.sum_add_distrib, positive.sum_one, negative.sum_one]; norm_num

/-- The transcript bound applies to adaptive trees whose local positive and negative
outcome probabilities have the signed perturbation form of (D17). -/
theorem masked_layerTree_tv_le {A : Type*} [Fintype A] {t : ℕ}
    (null plus minus : LayerTree A t) (tilt : (i : Fin t) → (Fin i.val → A) → A → ℝ)
    (htilt : ∀ i history outcome, tilt i history outcome ∈ Set.Icc (-1 : ℝ) 1)
    (hplus : ∀ i history outcome,
      plus.kernel i history outcome = null.kernel i history outcome * (1 + tilt i history outcome))
    (hminus : ∀ i history outcome,
      minus.kernel i history outcome = null.kernel i history outcome * (1 - tilt i history outcome)) :
    tvDist (layerTreeLaw null).prob (hiddenSignLaw (layerTreeLaw plus) (layerTreeLaw minus)).prob ≤
      ∑ leaf, null.pathProb leaf * ∑ i, (tilt i (LayerTree.pathPrefix leaf i) (leaf i)) ^ 2 := by
  apply masked_likelihood_tv_le (layerTreeLaw null)
    (hiddenSignLaw (layerTreeLaw plus) (layerTreeLaw minus))
    (fun leaf i => tilt i (LayerTree.pathPrefix leaf i) (leaf i)) (fun _ _ => htilt _ _ _)
  intro leaf
  simp only [hiddenSignLaw, layerTreeLaw, LayerTree.pathProb, hplus, hminus, Finset.prod_mul_distrib]
  rw [← mul_add, mul_div_assoc]

/-- If the mean squared tilt over a finite label family is at most `κ` at every tree node
and outcome, then its mean transcript variation is at most `t * κ`, including for adaptive
trees. In Appendix D.3 the labels are the nonidentity Pauli words. -/
theorem masked_layerTree_average_tv_le {A J : Type*} [Fintype A] [Fintype J] [Nonempty J] {t : ℕ}
    (null : LayerTree A t) (plus minus : J → LayerTree A t)
    (tilt : J → (i : Fin t) → (Fin i.val → A) → A → ℝ) (κ : ℝ)
    (htilt : ∀ j i history outcome, tilt j i history outcome ∈ Set.Icc (-1 : ℝ) 1)
    (hplus : ∀ j i history outcome,
      (plus j).kernel i history outcome = null.kernel i history outcome * (1 + tilt j i history outcome))
    (hminus : ∀ j i history outcome,
      (minus j).kernel i history outcome = null.kernel i history outcome * (1 - tilt j i history outcome))
    (hmoment : ∀ i history outcome, (∑ j, (tilt j i history outcome) ^ 2) ≤ κ * Fintype.card J) :
    (∑ j, tvDist (layerTreeLaw null).prob
        (hiddenSignLaw (layerTreeLaw (plus j)) (layerTreeLaw (minus j))).prob) /
      Fintype.card J ≤ (t : ℝ) * κ := by
  have hj : 0 < (Fintype.card J : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  apply (div_le_iff₀ hj).mpr
  calc
    _ ≤ ∑ j, ∑ leaf, null.pathProb leaf *
        ∑ i, (tilt j i (LayerTree.pathPrefix leaf i) (leaf i)) ^ 2 :=
      Finset.sum_le_sum (fun j _ => masked_layerTree_tv_le null (plus j) (minus j)
        (tilt j) (htilt j) (hplus j) (hminus j))
    _ = ∑ leaf, null.pathProb leaf *
        ∑ i, ∑ j, (tilt j i (LayerTree.pathPrefix leaf i) (leaf i)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun leaf _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ∑ leaf, null.pathProb leaf * ((t : ℝ) * κ * Fintype.card J) := by
      refine Finset.sum_le_sum fun leaf _ => mul_le_mul_of_nonneg_left ?_ (pathProb_nonneg null leaf)
      calc
        _ ≤ ∑ _ : Fin t, κ * Fintype.card J := Finset.sum_le_sum (fun i _ => hmoment i _ _)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, pathProb_sum_one, one_mul]

end
end
end QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
