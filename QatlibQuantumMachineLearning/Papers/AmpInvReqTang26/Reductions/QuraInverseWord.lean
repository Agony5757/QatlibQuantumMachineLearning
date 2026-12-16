/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraFinalAngle
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraPhysicalRounds

@[expose] public section

/-!
# The all-dimensional forward unitary reversal word

Algorithm 1 of [QURA](https://arxiv.org/abs/2403.04704v1)
first encodes the data, then makes the fixed advances of
Equation (S44), and uses one corrected adjustable round of
Equation (S62). The actual instructions access only the ordinary
forward oracle. The final vector has every auxiliary register
in its initial basis state.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The source's total number of ordinary forward data queries. -/
def quraQueryBudget (D : ℕ) : ℕ :=
  D * ⌈Real.pi / (2 * quraAdvance D)⌉₊ - 1

/-- Appending the last copy of a repeated word gives the same list. -/
private theorem qura_repeat_succ_right {I : Type} (C : Circuit I) (k : ℕ) :
    RepeatCircuit C (k + 1) = RepeatCircuit C k ++ C := by
  induction k with
  | zero => simp [RepeatCircuit]
  | succ k ih =>
    change C ++ RepeatCircuit C (k + 1) = (C ++ RepeatCircuit C k) ++ C
    rw [ih, List.append_assoc]

/-- Algorithm 1 in the flag-first workspace. Its fixed forward
word works for every special unitary and every input state. -/
theorem qura_inverse_work_word (n : ℕ) :
    let D := n + 2
    let A := Fin n → Fin D
    let anc : QState A := Ket (fun _ => 0)
    ∃ C : Circuit (A × QuraRegister D),
      IsUnitaryCircuit C ∧ QueryCount C = quraQueryBudget D ∧
      ∀ (U : Matrix (ZMod D) (ZMod D) ℂ), U ∈ Matrix.specialUnitaryGroup _ ℂ →
        ∀ v : QState (ZMod D),
          Run (quraOracle A U) C (TensorState anc (quraInput v)) =
            TensorState anc (quraInput (Uᴴ *ᵥ v)) := by
  let D := n + 2
  let A := Fin n → Fin D
  let anc : QState A := Ket (fun _ => 0)
  let Δ := quraAdvance D
  let c := ⌈Real.pi / (2 * Δ)⌉₊
  let m := c - 1
  let θ := (m : ℝ) * Δ
  let δ := Real.cos Δ / Real.sin θ
  have hD : 2 ≤ D := by dsimp [D]; omega
  obtain ⟨hΔ, hm, _, hθhi, hδpos, hδle, hRotate⟩ := qura_final_angle D hD
  change 0 < Δ at hΔ
  change 0 < m at hm
  change θ < Real.pi / 2 at hθhi
  change 0 < δ at hδpos
  change δ ≤ 1 at hδle
  change Real.arcsin (δ * Real.sin θ) + Δ = Real.pi / 2 at hRotate
  obtain ⟨E, hEu, hEq, hEr⟩ := qura_encoder_work_word n
  obtain ⟨F, hFu, hFs⟩ := qura_other_label_gate D hD
  obtain ⟨Fδ, hFδu, hFδs⟩ := qura_mixed_label_gate D hD δ hδpos.le hδle
  let fixed := quraRoundWord E F F 0 1
  let tuned := quraRoundWord E Fδ F (Real.sqrt (1 - δ ^ 2) * Real.sin θ) (Real.cos θ)
  have hF := qura_round_word_cost E hEu F F hFu hFu 0 1
  have hT := qura_round_word_cost E hEu Fδ F hFδu hFu
    (Real.sqrt (1 - δ ^ 2) * Real.sin θ) (Real.cos θ)
  have hFq : QueryCount fixed = D := hF.2.trans (by rw [hEq]; dsimp [D]; omega)
  have hTq : QueryCount tuned = D := hT.2.trans (by rw [hEq]; dsimp [D]; omega)
  refine ⟨E ++ (RepeatCircuit fixed (m - 1) ++ tuned), ?_, ?_, ?_⟩
  · exact (isUnitaryCircuit_append _ _).mpr
      ⟨hEu, (isUnitaryCircuit_append _ _).mpr ⟨hF.1.repeatCircuit _, hT.1⟩⟩
  · rw [queryCount_append, queryCount_append, queryCount_repeatCircuit, hEq, hFq, hTq]
    change n + 1 + ((m - 1) * D + D) = D * c - 1
    have hm₁ : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hc₁ : m + 1 = c := by
      dsimp only [m] at *
      omega
    have hmul : (m - 1) * D + D = m * D := by calc
      _ = (m - 1 + 1) * D := by ring
      _ = _ := by rw [hm₁]
    have hexp : D * c = m * D + D := by
      calc
        _ = D * (m + 1) := congrArg (D * ·) hc₁.symm
        _ = _ := by ring
    rw [hmul, hexp]
    dsimp [D]
    omega
  · intro U hU v
    have hu := (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
    have hE := hEr U hU
    have hstart : Run (quraOracle A U) E (TensorState anc (quraInput v)) =
        TensorState anc (quraAtAngle U v Δ) := by
      rw [hE, qura_initial_mix hD U v]
      rfl
    have hstep (t : ℝ) (ht : 0 ≤ t) (ht' : t < Real.pi / 2) :
        Run (quraOracle A U) fixed (TensorState anc (quraAtAngle U v t)) =
          TensorState anc (quraAtAngle U v (t + Δ)) := by
      dsimp only [fixed]
      rw [qura_round_word_run E anc U hE, qura_fixed_rotation hD U hu v F hFu hFs t ht ht']
    have hLoop (k : ℕ) (hk : k + 1 ≤ m) :
        Run (quraOracle A U) (RepeatCircuit fixed k) (TensorState anc (quraAtAngle U v Δ)) =
          TensorState anc (quraAtAngle U v (((k + 1 : ℕ) : ℝ) * Δ)) := by
      induction k with
      | zero => simp [RepeatCircuit]
      | succ k ih =>
        have hk' : k + 1 ≤ m := by omega
        have hc : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk'
        have hlt : ((k + 1 : ℕ) : ℝ) * Δ < Real.pi / 2 :=
          (mul_le_mul_of_nonneg_right hc hΔ.le).trans_lt hθhi
        rw [qura_repeat_succ_right, run_append, ih hk', hstep _ (by positivity) hlt]
        push_cast
        congr 2
        ring
    have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hLast :
        Run (quraOracle A U) tuned (TensorState anc (quraAtAngle U v θ)) =
          TensorState anc (quraInput (Uᴴ *ᵥ v)) := by
      dsimp only [tuned]
      rw [qura_round_word_run E anc U hE,
        qura_adjustable_rotation hD U hu v Fδ F hFu hFs θ δ hδpos.le hδle hFδs,
        hRotate, qura_angle_target]
    rw [run_append, run_append, hstart, hLoop (m - 1) (by omega), hm', hLast]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
