/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.HaarMixedLabel
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.HaarFactorialBound
import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Haar likelihoods for single-copy label assignments

In [PurifyLearn24], Appendix C.2.a, each factor along the fixed leaf
uses one of the two hidden Haar vectors. Partition the factors by their
labels, use the genuine moment bound on each group, then take the
convex combination over label assignments. This gives a pointwise
likelihood comparison to the maximally mixed reference.
-/

set_option autoImplicit false

open MeasureTheory
open Qatlib.Papers.AmpInvReqTang26.Reductions
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem haar_label_floor {d : ℕ} {R : Type} [Fintype R] (k : Fin d) (c : R → Fin d → ℂ) :
    ((d - 1).factorial : ℝ) / ((d - 1 + Fintype.card R).factorial : ℝ) *
        (∏ j, ∑ i, ‖c j i‖ ^ 2) ≤ ∫ z, ∏ j, linearWeight (c j) z ∂gkktHaarVectorLaw k := by
  let e := (Fintype.equivFin R).symm
  have h := haar_product_moment k (c ∘ e)
  have hc : (∏ j, ∑ i, ‖(c ∘ e) j i‖ ^ 2) = ∏ j : R, ∑ i, ‖c j i‖ ^ 2 :=
    e.prod_comp (fun j => ∑ i, ‖c j i‖ ^ 2)
  have hi (z : Fin d → ℂ) : (∏ j, linearWeight ((c ∘ e) j) z) = ∏ j : R, linearWeight (c j) z :=
    e.prod_comp (fun j => linearWeight (c j) z)
  change _ * (∏ j, ∑ i, ‖(c ∘ e) j i‖ ^ 2) ≤
    (∫ z, ∏ j, linearWeight ((c ∘ e) j) z ∂gkktHaarVectorLaw k) at h
  simpa only [hc, hi] using h

private theorem split_label_prod {R : Type} [Fintype R] (σ : R → Bool) (x y : R → ℝ) :
    (∏ j : {j // σ j = true}, x j) * (∏ j : {j // ¬ σ j = true}, y j) =
      ∏ j, if σ j = true then x j else y j := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => σ j = true)]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => (ite_eq_left j.property).symm
  · exact Finset.prod_congr rfl fun j _ => (ite_eq_right j.property).symm

private theorem haar_coef_mul {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (1 - ((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) / (2 * d)) / (d : ℝ) ^ (a + b) ≤
      (((d - 1).factorial : ℝ) / (d - 1 + a).factorial) *
        (((d - 1).factorial : ℝ) / (d - 1 + b).factorial) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := haar_normalizer_bounds hd a
  have ht := haar_normalizer_bounds hd b
  have hst : (1 - haarNormalizer d a) * (1 - haarNormalizer d b) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)
  have he : ((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) ≥
      (a : ℝ) * ((a : ℝ) - 1) + (b : ℝ) * ((b : ℝ) - 1) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]
  have hh := div_le_div_of_nonneg_right he (by positivity : 0 ≤ (2 : ℝ) * d)
  rw [add_div] at hh
  apply (div_le_iff₀ (pow_pos hD _)).mpr
  have hdistr :
      (((d - 1).factorial : ℝ) / (d - 1 + a).factorial) *
        (((d - 1).factorial : ℝ) / (d - 1 + b).factorial) * (d : ℝ) ^ (a + b) =
      haarNormalizer d a * haarNormalizer d b := by
    rw [pow_add]
    simp only [haarNormalizer, mul_div_assoc']
    ring
  rw [hdistr]
  nlinarith only [hs.1, ht.1, hst, hh]

private theorem haar_assigned {d : ℕ} {R : Type} [Fintype R] (k : Fin d)
    (σ : R → Bool) (c : R → Fin d → ℂ) :
    (1 - (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1) / (2 * d)) *
        ((∏ j, ∑ i, ‖c j i‖ ^ 2) / (d : ℝ) ^ Fintype.card R) ≤
      ∫ xy : (Fin d → ℂ) × (Fin d → ℂ),
        (∏ j, if σ j = true then linearWeight (c j) xy.1 else linearWeight (c j) xy.2)
          ∂((gkktHaarVectorLaw k).prod (gkktHaarVectorLaw k)) := by
  let A := {j // σ j = true}
  let B := {j // ¬ σ j = true}
  let μ := gkktHaarVectorLaw k
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_vector_univ k⟩
  let f (z : Fin d → ℂ) := ∏ j : A, linearWeight (c j) z
  let g (z : Fin d → ℂ) := ∏ j : B, linearWeight (c j) z
  have hins (xy : (Fin d → ℂ) × (Fin d → ℂ)) :
      (∏ j, if σ j = true then linearWeight (c j) xy.1 else linearWeight (c j) xy.2) = f xy.1 * g xy.2 :=
    (split_label_prod σ _ _).symm
  simp_rw [hins]
  rw [integral_prod_mul]
  let U := ∏ j : A, ∑ i, ‖c j i‖ ^ 2
  let V := ∏ j : B, ∑ i, ‖c j i‖ ^ 2
  have hnorm : U * V = ∏ j, ∑ i, ‖c j i‖ ^ 2 := by
    calc
      _ = ∏ j, if σ j = true then ∑ i, ‖c j i‖ ^ 2 else ∑ i, ‖c j i‖ ^ 2 :=
        split_label_prod σ (fun j => ∑ i, ‖c j i‖ ^ 2) (fun j => ∑ i, ‖c j i‖ ^ 2)
      _ = _ := Finset.prod_congr rfl fun j _ => by split <;> rfl
  have hcard : Fintype.card A + Fintype.card B = Fintype.card R := by
    dsimp only [A, B]
    rw [Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hU := haar_label_floor k (fun j : A => c j)
  have hV := haar_label_floor k (fun j : B => c j)
  have hC := haar_coef_mul (Fin.pos k) (Fintype.card A) (Fintype.card B)
  rw [hcard] at hC
  have hUV : 0 ≤ U * V := mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hnorm, ← mul_div_assoc, mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right hC hUV).trans ?_
  convert mul_le_mul hU hV (by positivity) (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) using 1
  ring

/-- The complete single-copy mixture likelihood along any fixed leaf
dominates the maximally mixed product up to the explicit Haar loss.
The weights can be any fixed convex mixture of the two true hidden vectors. -/
theorem haar_mixture_leaf {d t : ℕ} (k : Fin d) (c : Fin t → Fin d → ℂ)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    (1 - (t : ℝ) * ((t : ℝ) - 1) / (2 * d)) *
      ((∏ j, ∑ i, ‖c j i‖ ^ 2) / (d : ℝ) ^ t) ≤
    ∫ xy : (Fin d → ℂ) × (Fin d → ℂ), (∏ j, (w * linearWeight (c j) xy.1 +
      (1 - w) * linearWeight (c j) xy.2)) ∂((gkktHaarVectorLaw k).prod (gkktHaarVectorLaw k)) := by
  let μ := gkktHaarVectorLaw k
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_vector_univ k⟩
  let a (b : Bool) : ℝ := if b = true then w else 1 - w
  let weight (σ : Fin t → Bool) := ∏ j, a (σ j)
  let f (σ : Fin t → Bool) (xy : (Fin d → ℂ) × (Fin d → ℂ)) :=
    ∏ j, if σ j = true then linearWeight (c j) xy.1 else linearWeight (c j) xy.2
  have hforall (σ : Fin t → Bool) : Integrable (f σ) (μ.prod μ) := by
    simp_rw [f, ← split_label_prod σ]
    exact (haar_linear_int k (fun j : {j // σ j = true} => c j)).mul_prod
      (haar_linear_int k (fun j : {j // ¬ σ j = true} => c j))
  have he (xy : (Fin d → ℂ) × (Fin d → ℂ)) :
      (∏ j, (w * linearWeight (c j) xy.1 + (1 - w) * linearWeight (c j) xy.2)) =
        ∑ σ, weight σ * f σ xy := by
    rw [show (fun j => w * linearWeight (c j) xy.1 + (1 - w) * linearWeight (c j) xy.2) =
      fun j => ∑ b : Bool, a b * (if b = true then linearWeight (c j) xy.1 else linearWeight (c j) xy.2) by
        funext j
        simp [a], Fintype.prod_sum]
    simp only [weight, f, Finset.prod_mul_distrib]
  have hsum : (∑ σ, weight σ) = 1 := by
    change (∑ σ : Fin t → Bool, ∏ j, a (σ j)) = 1
    rw [← Fintype.prod_sum]
    simp [a]
  let L := (1 - (t : ℝ) * ((t : ℝ) - 1) / (2 * d)) *
    ((∏ j, ∑ i, ‖c j i‖ ^ 2) / (d : ℝ) ^ t)
  simp_rw [he]
  rw [integral_finsetSum _ (fun σ _ => (hforall σ).const_mul (weight σ))]
  simp_rw [integral_const_mul]
  calc
    L = ∑ σ, weight σ * L := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (by simpa only [L, f, μ, Fintype.card_fin] using haar_assigned k σ c) (Finset.prod_nonneg fun j _ => by
        unfold a
        split
        · exact hw₀
        · exact sub_nonneg.mpr hw₁)

end Qatlib.Papers.PurifyLearn24.MainResults
