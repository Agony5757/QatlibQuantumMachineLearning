module

import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponLowerBound
import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedFourierEnsemble

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.ProperQPAC24
open Matrix

#check @lemmaB1_telescoping_product
#check @lemmaB1_mgf_bound
#check @lemmaB1_strict_below_threshold
#check @lemmaB2_hypergeometric_hoeffding_bound
#check @lemmaB3_classical_failure_lower_bound
#check @lemma42_proper_pac_to_qpcc_reduction
#check @theorem14_qpcc_sample_lower_bound
#check @corollary43_proper_pac_explicit_omega

example : Qatlib.Foundations.PureStateMath.Normalized
    (paddedCopies (n := 2) (p := 2) (t := 1) Finset.univ (fun i => i.val)) :=
  normalized_paddedCopies _ Finset.univ_nonempty _

example :
    let a : PadBasis 2 2 1 := (fun _ => 0, fun _ => 1)
    let b : PadBasis 2 2 1 := (fun _ => 0, fun _ => 0)
    modularSignature a = modularSignature (b.1, a.2) ∧
      (paddingFourier (n := 2) (p := 2) (t := 1) * paddedEnsemble Finset.univ * paddingFourierᴴ :
        Matrix (PadBasis 2 2 1) (PadBasis 2 2 1) ℂ) a b = 0 := by
  intro a b
  refine ⟨rfl, ?_⟩
  rw [padded_fourier_entry, ite_eq_right]
  intro h
  have hs := congrFun h.2.2 (0 : Fin 2)
  simp [a, b, modularSignature] at hs

example :
    let a : PadBasis 1 2 2 := (fun _ => 0, fun _ => 0)
    let b : PadBasis 1 2 2 := (fun _ => 0, fun _ => 1)
    (paddingFourier (n := 1) (p := 2) (t := 2) * paddedEnsemble Finset.univ * paddingFourierᴴ :
      Matrix (PadBasis 1 2 2) (PadBasis 1 2 2) ℂ) a b = 1 / 4 := by
  intro a b
  have hs : modularSignature a = modularSignature b := by
    funext q
    have hq : q = 0 := Subsingleton.elim _ _
    subst q
    decide
  rw [padded_fourier_entry, ite_eq_left ⟨fun _ => Finset.mem_univ _,
    fun _ => Finset.mem_univ _, hs⟩]
  norm_num
