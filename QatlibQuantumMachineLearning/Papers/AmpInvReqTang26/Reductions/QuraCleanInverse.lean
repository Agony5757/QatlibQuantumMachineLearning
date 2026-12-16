/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversePhaseTransport
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InverseSubstitution
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraInverseWord

@[expose] public section

/-!
# Exact reversal with a clean auxiliary register

The forward word of [QURA](https://arxiv.org/abs/2403.04704v1)
implements the inverse on a data-first register, with a restored
auxiliary tensor. Special unitaries give the exact vector identity;
general unitaries give the same inverse channel and a common
scalar phase in the vector semantics.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
  (relabelCircuit relabelCircuit_legality_resources run_relabelCircuit_readout)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- The private work, flag and two labels of the clean reverse word. -/
abbrev QuraAux (n : ℕ) := (Fin n → Fin (n + 2)) × (Bool × (ZMod (n + 2) × ZMod (n + 2)))

/-- All auxiliary registers start and finish in their zero basis state. -/
def quraCleanAncilla (n : ℕ) : QState (QuraAux n) :=
  TensorState (Ket (fun _ : Fin n => (0 : Fin (n + 2))))
    (TensorState (Ket false) (Ket ((0, 0) : ZMod (n + 2) × ZMod (n + 2))))

/-- The clean auxiliary state is normalized. -/
theorem qura_clean_ancilla_normalized (n : ℕ) : Normalized (quraCleanAncilla n) :=
  normalized_tensorState (normalized_ket _) (normalized_tensorState (normalized_ket _) (normalized_ket _))

/-- Move the data in front of all fixed auxiliary coordinates. -/
def quraDataFirst (n : ℕ) : (Fin n → Fin (n + 2)) × QuraRegister (n + 2) ≃
    ZMod (n + 2) × QuraAux n where
  toFun p := (p.2.2.2, p.1, p.2.1, p.2.2.1)
  invFun p := (p.2.1, p.2.2.1, p.2.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabeled source word obeys the clean inverse interface for all
special unitaries, with exactly the original number of ordinary queries. -/
theorem qura_clean_special_word (n : ℕ) :
    let I := ZMod (n + 2)
    ∃ C : Circuit (I × QuraAux n), IsUnitaryCircuit C ∧ QueryCount C = quraQueryBudget (n + 2) ∧
      ∀ (U : Matrix I I ℂ), U ∈ Matrix.specialUnitaryGroup _ ℂ → ∀ v : QState I,
        Run (U ⊗ₖ (1 : Matrix (QuraAux n) (QuraAux n) ℂ)) C (TensorState v (quraCleanAncilla n)) =
          TensorState (Uᴴ *ᵥ v) (quraCleanAncilla n) := by
  let I := ZMod (n + 2)
  let A := Fin n → Fin (n + 2)
  let anc : QState A := Ket (fun _ => 0)
  obtain ⟨C, hC, hq, hRun⟩ := qura_inverse_work_word n
  let e := quraDataFirst n
  have hc := relabelCircuit_legality_resources e C
  refine ⟨relabelCircuit e C, hc.1.mpr hC, hc.2.1.trans hq, ?_⟩
  intro U hU v
  have hOracle : relabelGate e (quraOracle A U) = U ⊗ₖ (1 : Matrix (QuraAux n) (QuraAux n) ℂ) := by
    ext ⟨i, a, b, p⟩ ⟨j, a', b', p'⟩
    change (1 : Matrix A A ℂ) a a' *
      ((1 : Matrix Bool Bool ℂ) b b' * ((1 : Matrix (I × I) (I × I) ℂ) p p' * U i j)) =
        U i j * (1 : Matrix (QuraAux n) (QuraAux n) ℂ) (a, b, p) (a', b', p')
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hp : p = p' <;>
      simp [Matrix.one_apply, Prod.ext_iff, ha, hb, hp]
  have hInit (w : QState I) : relabelState e (TensorState anc (quraInput w)) =
      TensorState w (quraCleanAncilla n) := by
    funext ⟨i, a, b, p⟩
    change anc a * (Ket false b * (Ket ((0, 0) : I × I) p * w i)) =
      w i * (anc a * (Ket false b * Ket ((0, 0) : I × I) p))
    ring
  have hr := (run_relabelCircuit_readout e (quraOracle A U) C (TensorState anc (quraInput v)) ∅).1
  rwa [hOracle, hInit, hRun U hU, hInit] at hr

/-- For any unitary, the same fixed forward word implements the adjoint
with restored auxiliary registers and a phase shared by all data inputs. -/
theorem qura_clean_forward_inverse (n : ℕ) :
    let I := ZMod (n + 2)
    ∃ C : Circuit (I × QuraAux n), IsUnitaryCircuit C ∧ QueryCount C = quraQueryBudget (n + 2) ∧
      ∀ (X : Matrix I I ℂ), X ∈ Matrix.unitaryGroup _ ℂ → ∃ φ : ℂ, ‖φ‖ = 1 ∧
        ∀ v : QState I,
          Run (X ⊗ₖ (1 : Matrix (QuraAux n) (QuraAux n) ℂ)) C (TensorState v (quraCleanAncilla n)) =
            φ • TensorState (Xᴴ *ᵥ v) (quraCleanAncilla n) := by
  obtain ⟨C, hC, hq, hRun⟩ := qura_clean_special_word n
  exact ⟨C, hC, hq, special_unitary_inverse_transport (by simp [ZMod.card]) C (quraCleanAncilla n) hRun⟩

/-- The verified executable count is bounded by three times the squared dimension. -/
theorem qura_query_budget_quadratic (D : ℕ) (hD : 0 < D) :
    quraQueryBudget D ≤ 3 * D ^ 2 :=
  reversal_query_formula_le D hD

/-- Replacing the ordinary inverse slots of an actual legal bidirectional
word by QURA preserves the full output density. Each inverse slot pays
the exact reversal budget, and all original forward slots still cost one. -/
theorem qura_simulate_adjoint_word (n : ℕ)
    (cs : List (AdjointStep (ZMod (n + 2)))) (hcs : WellFormedAdjointCircuit cs) :
    let I := ZMod (n + 2)
    ∃ C : Circuit (I × QuraAux n), IsUnitaryCircuit C ∧
      QueryCount C + inverseCallCount cs =
        adjointQueryCount cs + inverseCallCount cs * quraQueryBudget (n + 2) ∧
      QueryCount C ≤ (3 * (n + 2) ^ 2) * adjointQueryCount cs ∧
      ∀ (X : Matrix I I ℂ), X ∈ Matrix.unitaryGroup _ ℂ → ∀ v : QState I,
        let out := Run (X ⊗ₖ (1 : Matrix (QuraAux n) (QuraAux n) ℂ)) C
          (TensorState v (quraCleanAncilla n))
        let expect := TensorState (evaluate X cs *ᵥ v) (quraCleanAncilla n)
        vecMulVec out (star out) = vecMulVec expect (star expect) := by
  obtain ⟨C, hC, hq, hRun⟩ := qura_clean_forward_inverse n
  refine ⟨substituteInverseWord C cs, substitute_inverse_word_unitary C hC cs hcs, ?_, ?_, ?_⟩
  · rw [substitute_inverse_query_count C cs, hq]
  · apply substitute_inverse_query_budget C cs
    · have h : 0 < 3 * (n + 2) ^ 2 := by positivity
      omega
    · rw [hq]
      exact qura_query_budget_quadratic _ (by omega)
  · intro X hX v
    obtain ⟨φ, hφ, hφRun⟩ := hRun X hX
    exact substitute_inverse_density X (quraCleanAncilla n) C φ hφ hφRun cs v

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
