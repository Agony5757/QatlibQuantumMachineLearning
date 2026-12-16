/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces

@[expose] public section

/-!
# Confidence amplification by central estimates

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1),
Proposition 2.4, repeats a base algorithm and selects one output with
sufficiently many other outputs at distance at most twice the base error.
This is the finite-record estimator and its one-sided Hoeffding bound.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- The outputs within the given distance of a candidate. -/
noncomputable def hkotNeighbors {M : Type*} [PseudoMetricSpace M] {N : ℕ}
    (v : Fin N → M) (r : ℝ) (candidate : M) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => dist (v i) candidate ≤ r)

/-- Candidate indices with at least 50.5% of the records within distance 2ε. -/
noncomputable def hkotCentral {M : Type*} [PseudoMetricSpace M] {N : ℕ}
    (v : Fin N → M) (eps : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => 101 * N ≤ 200 * (hkotNeighbors v (2 * eps) (v i)).card)

/-- Select a central output when available, with a specified fallback on failure. -/
noncomputable def hkotCenter {M : Type*} [PseudoMetricSpace M] {N : ℕ}
    (v : Fin N → M) (eps : ℝ) (fallback : Fin N) : M :=
  if h : (hkotCentral v eps).Nonempty then v ((hkotCentral v eps).min' h) else v fallback

/-- If at least 50.5% of the estimates are good, the selected estimate has at most triple
the error. A central candidate and the target have a good record in their common neighborhood. -/
theorem hkot_center_error {M : Type*} [PseudoMetricSpace M] {N : ℕ}
    (v : Fin N → M) (target : M) (eps : ℝ) (fallback : Fin N)
    (hgood : 101 * N ≤ 200 * (hkotNeighbors v eps target).card) :
    dist (hkotCenter v eps fallback) target ≤ 3 * eps := by
  classical
  let G := hkotNeighbors v eps target
  change 101 * N ≤ 200 * G.card at hgood
  have hN : 0 < N := Nat.zero_lt_of_lt fallback.isLt
  have hgsub (i : Fin N) (hi : i ∈ G) : G ⊆ hkotNeighbors v (2 * eps) (v i) := by
    intro j hj
    simp only [G, hkotNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
    have hd := dist_triangle (v j) target (v i)
    rw [dist_comm target (v i)] at hd
    linarith
  have hnonempty : (hkotCentral v eps).Nonempty := by
    have hG : G.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hG
    have hc := Finset.card_le_card (hgsub i hi)
    refine ⟨i, ?_⟩
    simp only [hkotCentral, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  let i := (hkotCentral v eps).min' hnonempty
  have hi : i ∈ hkotCentral v eps := Finset.min'_mem _ _
  have hcent : 101 * N ≤ 200 * (hkotNeighbors v (2 * eps) (v i)).card :=
    (Finset.mem_filter.mp hi).2
  have hinter : ((hkotNeighbors v (2 * eps) (v i)) ∩ G).Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card (s := Finset.univ)
      (Finset.subset_univ _) (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := hinter
  obtain ⟨hnear, htarget⟩ := Finset.mem_inter.mp hj
  simp only [G, hkotNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hnear htarget
  rw [hkotCenter, dite_eq_left hnonempty]
  change dist (v i) target ≤ 3 * eps
  have hd := dist_triangle (v i) (v j) target
  rw [dist_comm (v i) (v j)] at hd
  linarith

/-- Independent runs with good mass at least 0.51 give at most exp(−N/20000) failure
probability for the selected central estimate under the source threshold. -/
theorem hkot_confidence_tail {M X : Type*} [PseudoMetricSpace M] [Fintype X] [DecidableEq X]
    (p : FinDist X) (estimate : X → M) (target : M) (eps : ℝ) {N : ℕ} (fallback : Fin N)
    (hp : (51 / 100 : ℝ) ≤ eventMass p (fun x => dist (estimate x) target ≤ eps)) :
    eventMass (independent (fun _ : Fin N => p)) (fun record =>
      3 * eps < dist (hkotCenter (fun i => estimate (record i)) eps fallback) target)
      ≤ Real.exp (-(N : ℝ) / 20000) := by
  classical
  let pg := eventMass p (fun x => dist (estimate x) target ≤ eps)
  let f (_ : Fin N) (x : X) : ℝ := if dist (estimate x) target ≤ eps then 1 else 0
  let w (_ : Fin N) : ℝ := 1
  let μ := (independent (fun _ : Fin N => p)).expect (weightedSum w f)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt fallback.isLt)
  have hmarg (i : Fin N) : p.expect (f i) = pg := by
    unfold FinDist.expect pg eventMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : dist (estimate x) target ≤ eps <;> simp [f, hx]
  have hmean : μ = (N : ℝ) * pg := by
    unfold μ
    rw [ProbabilityInterfaces.independent_weighted_expectation]
    simp [hmarg, w, nsmul_eq_mul]
  have hcard (record : Fin N → X) : weightedSum w f record =
      ((hkotNeighbors (fun i => estimate (record i)) eps target).card : ℝ) := by
    simp only [weightedSum, w, f, one_mul, hkotNeighbors, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hbound (i : Fin N) (x : X) : f i x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hx : dist (estimate x) target ≤ eps <;> simp [f, hx]
  have hwidth : (∑ i : Fin N, (w i) ^ 2 * ((1 : ℝ) - 0) ^ 2) = (N : ℝ) := by
    simp [w]
  have htail := independent_weighted_hoeffding_signed (fun _ : Fin N => p) w f
    (fun _ => 0) (fun _ => 1) ((N : ℝ) / 200) (-1)
    (fun _ => by norm_num) hbound (by positivity) (by norm_num) (by rwa [hwidth])
  change eventMass (independent (fun _ : Fin N => p)) (fun record =>
    (N : ℝ) / 200 ≤ (-1) * (weightedSum w f record - μ)) ≤
      Real.exp (-2 * ((N : ℝ) / 200) ^ 2 / (∑ i : Fin N, (w i) ^ 2 * ((1 : ℝ) - 0) ^ 2))
    at htail
  have hexp : -2 * ((N : ℝ) / 200) ^ 2 / (N : ℝ) = -(N : ℝ) / 20000 := by
    field_simp; norm_num
  rw [hwidth, hexp] at htail
  refine (eventMass_mono _ _ _ ?_).trans htail
  intro record hbad
  have hcount : 200 * (hkotNeighbors (fun i => estimate (record i)) eps target).card < 101 * N := by
    by_contra! h
    exact (not_lt_of_ge (hkot_center_error _ target eps fallback h)) hbad
  have hcount' : 200 * ((hkotNeighbors (fun i => estimate (record i)) eps target).card : ℝ) <
      101 * (N : ℝ) := by exact_mod_cast hcount
  rw [hcard, hmean]
  linarith only [hcount', mul_le_mul_of_nonneg_left hp hpos.le]

/-- The explicit repetition count is logarithmic in the inverse requested failure probability. -/
theorem hkot_confidence_repetitions (η : ℝ) (hη : 0 < η) :
    Real.exp (-(⌈-20000 * Real.log η⌉₊ : ℝ) / 20000) ≤ η := by
  have hround : -20000 * Real.log η ≤ (⌈-20000 * Real.log η⌉₊ : ℝ) :=
    Nat.le_ceil _
  calc
    _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr (by linarith)
    _ = η := Real.exp_log hη

end Qatlib.Papers.AmpInvReqTang26.Reductions
