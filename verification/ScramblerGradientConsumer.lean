module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.Information.Channels.ChannelTheory.TwirlChannel
import QatlibQuantumMachineLearning.Papers.ScramblerGrad.MeanGradient

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped BigOperators

private noncomputable def pauliTarget (j : Fin 4) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliFourFamily j, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    fin_cases j <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [pauliFourFamily, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.I_mul_I]⟩

private theorem pauli_first_moment : MatchesFirstMoment (fun _ : Fin 4 => 1 / 4) pauliTarget := by
  intro H
  simp only [pauliTarget, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    ← Finset.smul_sum, pauli_family_conj_sum, Fintype.card_fin, Nat.cast_ofNat, smul_smul]
  congr 1
  ring

-- The mean identity can be consumed with a concrete qubit target distribution.
example (H ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1)
    (U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (θ : ℝ) (g : Fin 4 → ℝ)
    (hg : ∀ j, HasDerivAt (fun t => learningCost H ρ (U t) (pauliTarget j)) (g j) θ) :
    ∑ j, (1 / 4 : ℝ) * g j = 0 :=
  mean_cost_deriv_zero _ _ pauli_first_moment H ρ hρ U θ g hg
