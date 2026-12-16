/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Cross-ensemble moments by conditioning

In the mixed-label part of [PurifyLearn24], Appendix C.2.b, the two hidden
vectors are independent but each is shared across its labeled copies.
Instead of replacing a permutation in a trace, condition on one vector.
A one-vector product-moment lower bound extends to the product of the
bipartite rank-one effects, including entangled effects, by expanding
the conditional squared norms in a basis.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B R : Type} [Fintype A] [Fintype B] [Fintype R]

/-- Squared response of a linear functional to one hidden vector. -/
noncomputable def linearWeight {I : Type} [Fintype I] (f x : I → ℂ) : ℝ :=
  ‖∑ i, f i * x i‖ ^ 2

/-- A reusable pure-product moment lower bound on the shared hidden vector,
with the norm of each nonnormalized coefficient vector included. -/
def ProductMomentFloor {I : Type} [Fintype I] (R : Type) [Fintype R]
    (μ : Measure (I → ℂ)) (c : ℝ) : Prop :=
  ∀ f : R → I → ℂ,
    c * (∏ r, ∑ i, ‖f r i‖ ^ 2) ≤ ∫ x, ∏ r, linearWeight (f r) x ∂μ

/-- Bilinear response after applying a rank-one effect to a pair labeled
by different hidden vectors. The coefficients include any conjugation
associated with the effect vector. -/
noncomputable def crossWeight (F : A → B → ℂ) (x : A → ℂ) (y : B → ℂ) : ℝ :=
  linearWeight (fun j => ∑ i, F i j * x i) y

/-- Two one-vector product-moment lower bounds imply the needed mixed-label
bound by Fubini and a finite sum over slices. This retains the same hidden
vector for all the coordinates with its label, and each effect may have
arbitrary bipartite coefficients. -/
theorem cross_moment (μ : Measure (A → ℂ)) (ν : Measure (B → ℂ))
    [SFinite μ] [SFinite ν] (F : R → A → B → ℂ) {a b : ℝ} (hb : 0 ≤ b)
    (hμ : ProductMomentFloor R μ a) (hν : ProductMomentFloor R ν b)
    (hInt : ∀ f : R → A → ℂ, Integrable (fun x => ∏ r, linearWeight (f r) x) μ)
    (hI : Integrable (fun xy : (A → ℂ) × (B → ℂ) => ∏ r, crossWeight (F r) xy.1 xy.2) (μ.prod ν)) :
    a * b * (∏ r, ∑ j : B, ∑ i : A, ‖F r i j‖ ^ 2) ≤
      ∫ xy : (A → ℂ) × (B → ℂ), ∏ r, crossWeight (F r) xy.1 xy.2 ∂(μ.prod ν) := by
  classical
  let W (x : A → ℂ) (g : R → B) := ∏ r, linearWeight (fun i => F r i (g r)) x
  have hW (g : R → B) : Integrable (fun x => W x g) μ := hInt _
  have hpoint (x : A → ℂ) : b * (∑ g, W x g) ≤ ∫ y, ∏ r, crossWeight (F r) x y ∂ν := by
    have h := hν (fun r j => ∑ i, F r i j * x i)
    simpa only [crossWeight, W, linearWeight, Fintype.prod_sum] using h
  have hIntW : Integrable (fun x => b * ∑ g, W x g) μ :=
    (integrable_finsetSum _ fun g _ => hW g).const_mul b
  rw [integral_prod _ hI]
  apply le_trans _ (integral_mono hIntW hI.integral_prod_left hpoint)
  rw [integral_const_mul, integral_finsetSum _ (fun g _ => hW g)]
  calc
    _ = b * ∑ g : R → B, a * (∏ r, ∑ i : A, ‖F r i (g r)‖ ^ 2) := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (r : R) (j : B) => ∑ i : A, ‖F r i j‖ ^ 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hμ (fun r i => F r i (g r))) hb

end Qatlib.Papers.PurifyLearn24.MainResults
