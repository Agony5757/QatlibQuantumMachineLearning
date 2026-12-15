module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator

/-!
# A finite boundary case for the coupon formula

Theorem 3.1 of arXiv:2309.00561v1 states a literal equality in Eq. (26).
On a one-element alphabet there is a unique infinite stream and it covers
the alphabet for the first time after precisely one draw.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

/-- The unique coupon is always seen in the first draw. -/
theorem one_coupon_covered (r : ℕ → Fin 1) :
    ∃ t : ℕ, (range t).image r = univ := by
  refine ⟨1, ?_⟩
  ext i
  exact iff_of_true (mem_image.mpr ⟨0, by decide, Subsingleton.elim _ _⟩) (mem_univ i)

/-- The first covering time for a stream of a single possible coupon. -/
noncomputable def singletonCover (r : ℕ → Fin 1) : ℕ := Nat.find (one_coupon_covered r)

/-- The unique coupon is not seen at time zero and is always seen at time one. -/
theorem singletonCover_eq_one (r : ℕ → Fin 1) : singletonCover r = 1 := by
  have hu : singletonCover r ≤ 1 := by
    apply Nat.find_min' (one_coupon_covered r)
    ext i
    exact iff_of_true (mem_image.mpr ⟨0, by decide, Subsingleton.elim _ _⟩) (mem_univ i)
  have hne : singletonCover r ≠ 0 := by
    intro hz
    have he : (range (singletonCover r)).image r = univ := Nat.find_spec (one_coupon_covered r)
    rw [hz] at he
    simp at he
  omega

/-- Eq. (26) fails as an exact finite expectation even for a uniform one-coupon
process. The result holds for every finite realization of its sample space. -/
theorem coupon_eq26_counterexample {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (draw : Ω → ℕ → Fin 1) :
    p.expect (fun ω => (singletonCover (draw ω) : ℝ)) = 1 ∧
      p.expect (fun ω => (singletonCover (draw ω) : ℝ)) ≠
        Fintype.card (Fin 1) * Real.log (Fintype.card (Fin 1)) := by
  simp [FinDist.expect, singletonCover_eq_one, p.sum_one]

end QatlibQuantumMachineLearning.Papers.ExactTNN23
