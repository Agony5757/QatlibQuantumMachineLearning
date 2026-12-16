/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.OrdinaryEstimationWord
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraReferenced

@[expose] public section

/-!
# Ordinary forward simulation of the counted amplitude-estimation word

The actual [BHMT] word already uses ordinary forward and backward
preparation on the data, with the counter and a flag as spectators.
The forward simulation replaces each backward slot by the clean
QURA word of the data dimension. The entire counter, flag and data
density is preserved.

[BHMT]: https://arxiv.org/abs/quant-ph/0005055
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs (preparedMark prepared_aa_reflection_and_access)
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle_unitary)
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct_reflection_unitary)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- Inverse occurrences add under concatenation of ordinary oracle words. -/
theorem inverse_call_count_append {I : Type} (C E : List (AdjointStep I)) :
    inverseCallCount (C ++ E) = inverseCallCount C + inverseCallCount E := by
  induction C with
  | nil => simp [inverseCallCount]
  | cons c C ih => cases c <;> simp [inverseCallCount, ih, Nat.add_right_comm]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The inverse ledger of the expanded access list counts precisely its
marked backward instructions, including after reversing execution order. -/
private theorem ordinary_ae_inverse_accesses (M : ℕ) (j : I) (S : Finset I)
    (cs : List (AEAccessStep (Fin M × (Bool × I)))) :
    inverseCallCount ((cs.map (ordinaryAEAccess M j S)).reverse) = aeBackwardAccesses cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [ordinaryAEAccess, inverseCallCount, inverse_call_count_append, aeBackwardAccesses, ih]
    exact Nat.add_comm _ _

/-- The actual ordinary amplitude-estimation word has exactly M−1 backward slots. -/
theorem ordinary_ae_word_inverse_count (M : ℕ) (hM : 0 < M) (j : I) (S : Finset I) :
    inverseCallCount (ordinaryAEWord M j S) = M - 1 := by
  have h := (prepared_ae_separate_access_counts (I := I) M hM).2.1
  rw [ordinaryAEWord, ordinary_ae_inverse_accesses, h]

/-- The ordinary estimation word contains only unitary fixed gates. -/
theorem ordinary_ae_word_well_formed (M : ℕ) (hM : 0 < M) (j : I) (S : Finset I) :
    WellFormedAdjointCircuit (ordinaryAEWord M j S) := by
  have hC : IsUnitaryCircuit (countedPhaseCircuit (I := I) M) :=
    (counted_offgrid_qpe_clean_flag M hM (1 : Matrix I I ℂ) (Ket j)).2.2.2
  have hR := tensorGate_unitary (Submonoid.one_mem (Matrix.unitaryGroup (Fin M) ℂ))
    (controlOracle_unitary (outerProduct_reflection_unitary (normalized_ket j)))
  have hM' := tensorGate_unitary (Submonoid.one_mem (Matrix.unitaryGroup (Fin M) ℂ))
    (controlOracle_unitary (prepared_aa_reflection_and_access (1 : Matrix I I ℂ) j S (by simp)).1)
  have hexpand (C : Circuit (Fin M × (Bool × I))) (h : IsUnitaryCircuit C) :
      WellFormedAdjointCircuit
        ((((C.flatMap expandAEAccess).map (ordinaryAEAccess M j S)).reverse)) := by
    induction C with
    | nil => simp
    | cons c C ih =>
      cases c with
      | gate U =>
        obtain ⟨hU, hTail⟩ := (isUnitaryCircuit_gate U C).mp h
        simp [expandAEAccess, ordinaryAEAccess, hU, ih hTail]
      | query =>
        have hTail := (isUnitaryCircuit_query C).mp h
        simp [expandAEAccess, ordinaryAEAccess, hR, hM', ih hTail, aeControlledGate]
  simpa [ordinaryAEWord, aeAccessWord, ordinaryAEAccess] using
    hexpand (countedPhaseCircuit (I := I) M) hC

/-- The complete ordinary amplitude-estimation word can use forward
queries alone. Its exact number of calls is M original forward slots
plus M−1 active-data inversion words. Its full output density agrees
with the counted estimation circuit on every initial vector. -/
theorem qura_ordinary_ae_word (n M : ℕ) (hM : 0 < M)
    (j : ZMod (n + 2)) (S : Finset (ZMod (n + 2))) :
    let I := ZMod (n + 2)
    let H := Fin M × (Bool × I)
    ∃ C : Circuit (H × QuraAux n), IsUnitaryCircuit C ∧
      QueryCount C = M + (M - 1) * quraQueryBudget (n + 2) ∧
      QueryCount C ≤ M + (M - 1) * (3 * (n + 2) ^ 2) ∧
      ∀ (X : Matrix I I ℂ), X ∈ Matrix.unitaryGroup _ ℂ → ∀ v : QState H,
        let out := Run (ordinaryAEOracle M X ⊗ₖ (1 : Matrix (QuraAux n) _ ℂ)) C
          (TensorState v (quraCleanAncilla n))
        let expect := TensorState
          (Run (aeControlledGate M (preparedMark S)) (countedAECircuit M X j) v)
          (quraCleanAncilla n)
        vecMulVec out (star out) = vecMulVec expect (star expect) := by
  let I := ZMod (n + 2)
  let e := Equiv.prodAssoc (Fin M) Bool I
  let cs := ordinaryAEWord M j S
  have hcs := ordinary_ae_word_well_formed M hM j S
  obtain ⟨C, hC, hq, hRun⟩ := qura_simulate_referenced_word n e cs hcs
  have hInv : inverseCallCount cs = M - 1 := ordinary_ae_word_inverse_count M hM j S
  have hBoth : adjointQueryCount cs = M + (M - 1) := ordinary_ae_word_query_count M hM j S
  rw [hInv, hBoth] at hq
  have hCount : QueryCount C = M + (M - 1) * quraQueryBudget (n + 2) := by omega
  refine ⟨C, hC, hCount, ?_, ?_⟩
  · rw [hCount]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (qura_query_budget_quadratic _ (by omega))) _
  · intro X hX v
    have hOracle : relabelGate e (TensorGate (1 : Matrix (Fin M × Bool) _ ℂ) X) = ordinaryAEOracle M X := by
      ext ⟨m, b, i⟩ ⟨m', b', i'⟩
      change (1 : Matrix (Fin M × Bool) _ ℂ) (m,b) (m',b') * X i i' =
        (1 : Matrix (Fin M) _ ℂ) m m' * ((1 : Matrix Bool _ ℂ) b b' * X i i')
      by_cases hm : m = m' <;> by_cases hb : b = b' <;>
        simp [Matrix.one_apply, Prod.ext_iff, hm, hb]
    have hh := hRun X hX v
    dsimp only at hh
    rw [hOracle, ordinary_ae_word_run M X (Matrix.mem_unitaryGroup_iff.mp hX) j S] at hh
    exact hh

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
