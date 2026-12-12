module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.ImproperPAC
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACReduction

/-! # Computational-basis realization of the improper learner -/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Foundations.PureStateMath

/-- Reading every label and input register in the computational basis recovers the i.i.d. labeled law. -/
theorem bornProb_paddedPACCopies {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (D : FinDist (Fin n × ZMod p)) (a : PACBasis n p t) :
    BornProb (paddedPACCopies S D) a = (paddedPACExampleLaw S D).probOf a := by
  rw [BornProb, paddedPACCopies, FinDist.probOf, norm_prod, ← Finset.prod_pow]
  apply prod_congr rfl
  intro r _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ((paddedPACExampleLaw S D).nonneg _)]

/-- The classical postprocessing can test any property of the measured labeled word. -/
theorem measureProb_paddedPAC_event {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (D : FinDist (Fin n × ZMod p)) (bad : PACBasis n p t → Prop) [DecidablePred bad] :
    MeasureProb (paddedPACCopies S D) (univ.filter bad) =
      ∑ w : Fin t → Fin n × ZMod p, if bad (fun i => (w i, paddedPACConcept S (w i)))
        then D.probOf w else 0 := by
  classical
  let emb : (Fin t → Fin n × ZMod p) ↪ PACBasis n p t :=
    ⟨fun w i => (w i, paddedPACConcept S (w i)), fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i)⟩
  let wt := fun a : PACBasis n p t => if bad a then (paddedPACExampleLaw S D).probOf a else 0
  have hzero (a : PACBasis n p t) (ha : a ∉ univ.map emb) : wt a = 0 := by
    have hm : ¬ ∀ i, (a i).2 = paddedPACConcept S (a i).1 := by
      intro hall
      apply ha
      apply mem_map.mpr
      refine ⟨fun i => (a i).1, mem_univ _, ?_⟩
      exact funext fun i => Prod.ext rfl (hall i).symm
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hm
    have hp : (paddedPACExampleLaw S D).probOf a = 0 :=
      prod_eq_zero (mem_univ i) (by simp [paddedPACExampleLaw, hi])
    simp [wt, hp]
  calc
    _ = ∑ a, wt a := by
      unfold MeasureProb wt
      rw [sum_filter]
      simp only [bornProb_paddedPACCopies]
    _ = ∑ a ∈ univ.map emb, wt a := (sum_subset (subset_univ _) (fun a _ ha => hzero a ha)).symm
    _ = _ := by
      rw [sum_map]
      change (∑ w : Fin t → Fin n × ZMod p, if bad (fun i => (w i, paddedPACConcept S (w i)))
        then ∏ i, (if paddedPACConcept S (w i) = paddedPACConcept S (w i) then D.prob (w i) else 0) else 0) = _
      simp only [ite_true, FinDist.probOf]

/-- A fixed computational-basis measurement and the memorizing rule realize the improper PAC bound
on the same quantum example state as the proper-learner lower bound. -/
theorem improperQuantumPAC_failure_le {n p t d : ℕ} [NeZero p] (S : Finset (Fin n))
    (D : FinDist (Fin n × ZMod p)) (hd : Sᶜ.card ≤ d) {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (hsize : (d : ℝ) * Real.log 2 - Real.log δ ≤ ε * t) :
    MeasureProb (paddedPACCopies S D) (univ.filter (fun a : PACBasis n p t =>
      ε < ∑ x, if memorizingHypothesis Prod.fst a x ≠ paddedPACConcept S x then D.prob x else 0)) ≤ δ := by
  rw [measureProb_paddedPAC_event]
  have bound := memorizingPAC_failure_le (t := t) D Prod.fst Sᶜ hd hε hδ hsize
  simp only [Finset.mem_compl, not_not, FinDist.probOf, paddedPACConcept] at bound ⊢
  convert! bound using 1

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
