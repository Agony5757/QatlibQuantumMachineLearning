/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Forward queries in a unitary tomography stage

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1), Theorem 1.1
and Algorithm 1, use a single register and repeated applications of the unknown
unitary interspersed with known gates. This module compiles a query to the
powered effective oracle into ordinary forward queries and gives the weighted
query sum used in Equation (59). A choice of known gates may depend on earlier
classical records. The estimation and probability guarantees of the tomography
algorithm require the base tomography and the update analysis separately.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Run `p` blocks, each consisting of the known gate `V` and one ordinary forward query. -/
def hkotPowerWord (V : Matrix I I ℂ) (p : ℕ) : Circuit I :=
  RepeatCircuit [.gate V, .query] p

/-- A call to the effective oracle has the same action as `(Z * V)^p`. -/
theorem hkot_power_run (Z V : Matrix I I ℂ) (p : ℕ) (ψ : QState I) :
    Run Z (hkotPowerWord V p) ψ = ApplyGate ((Z * V) ^ p) ψ := by
  induction p generalizing ψ with
  | zero => simp [hkotPowerWord, RepeatCircuit]
  | succ p ih =>
    rw [show hkotPowerWord V (p + 1) = [.gate V, .query] ++ hkotPowerWord V p from rfl,
      run_append, run_gate, run_query, run_nil, ih, pow_succ, applyGate_mul, applyGate_mul]

/-- A call to the effective oracle costs exactly `p` queries to `Z`. -/
theorem hkot_power_count (V : Matrix I I ℂ) (p : ℕ) :
    QueryCount (hkotPowerWord V p) = p := by
  simp [hkotPowerWord, queryCount_repeatCircuit]

/-- The expanded oracle word uses only unitary known gates. -/
theorem hkot_power_unitary {V : Matrix I I ℂ} (hV : V ∈ Matrix.unitaryGroup I ℂ) (p : ℕ) :
    IsUnitaryCircuit (hkotPowerWord V p) :=
  IsUnitaryCircuit.repeatCircuit (by simpa using hV) p

/-- Compile every effective query in a fixed stage word into the same powered word. -/
def hkotCompile (V : Matrix I I ℂ) (p : ℕ) : Circuit I → Circuit I
  | [] => []
  | .gate U :: rest => .gate U :: hkotCompile V p rest
  | .query :: rest => hkotPowerWord V p ++ hkotCompile V p rest

/-- Compilation preserves the actual state for any input to the stage. -/
theorem hkot_compile_run (Z V : Matrix I I ℂ) (p : ℕ) (C : Circuit I) (ψ : QState I) :
    Run Z (hkotCompile V p C) ψ = Run ((Z * V) ^ p) C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons instruction rest ih =>
    cases instruction with
    | gate U => simpa only [hkotCompile, run_gate] using ih (ApplyGate U ψ)
    | query =>
      rw [hkotCompile, run_append, hkot_power_run, run_query, ih]

/-- Each effective query is replaced by exactly `p` ordinary forward queries. -/
theorem hkot_compile_count (V : Matrix I I ℂ) (p : ℕ) (C : Circuit I) :
    QueryCount (hkotCompile V p C) = p * QueryCount C := by
  induction C with
  | nil => simp [hkotCompile]
  | cons instruction rest ih =>
    cases instruction with
    | gate U => simp only [hkotCompile, queryCount_gate, ih]
    | query =>
      simp only [hkotCompile, queryCount_append, hkot_power_count, queryCount_query, ih]
      rw [Nat.mul_succ, Nat.add_comm]

/-- The expanded stage retains unitarity of the known gates. -/
theorem hkot_compile_unitary {V : Matrix I I ℂ} (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (p : ℕ) {C : Circuit I} (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (hkotCompile V p C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons instruction rest ih =>
    cases instruction with
    | gate U =>
      obtain ⟨hU, hrest⟩ := (isUnitaryCircuit_gate U rest).mp hC
      exact (isUnitaryCircuit_gate U _).mpr ⟨hU, ih hrest⟩
    | query =>
      exact (isUnitaryCircuit_append _ _).mpr ⟨hkot_power_unitary hV p,
        ih ((isUnitaryCircuit_query rest).mp hC)⟩

/-- The actual computational-basis measurement has the probability specified in Theorem 1.1. -/
theorem hkot_shot_born (Z V₀ V₁ V₂ : Matrix I I ℂ) (p : ℕ) (start result : I) :
    BornProb (Run Z ([.gate V₀] ++ hkotPowerWord V₁ p ++ [.gate V₂]) (Ket start)) result =
      ‖(ApplyGate V₂ (ApplyGate ((Z * V₁) ^ p) (ApplyGate V₀ (Ket start)))) result‖ ^ 2 := by
  simp only [run_append, run_gate, run_nil, hkot_power_run, BornProb]

/-- The sum for Equation (59), where `m` is the rounded contribution of the common
confidence parameter and `T-j+1` accounts for the confidence of stage `j`. -/
theorem hkot_weighted_queries (T m : ℕ) :
    (∑ j ∈ Finset.range (T + 1), 2 ^ j * (T - j + 1 + m)) ≤ (m + 2) * 2 ^ (T + 1) := by
  induction T with
  | zero => simp; omega
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hweights :
        (∑ j ∈ Finset.range (T + 1), 2 ^ j * (T + 1 - j + 1 + m)) =
          (∑ j ∈ Finset.range (T + 1), 2 ^ j * (T - j + 1 + m)) +
            ∑ j ∈ Finset.range (T + 1), 2 ^ j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjT : j ≤ T := by simpa using Finset.mem_range.mp hj
      rw [show T + 1 - j + 1 + m = (T - j + 1 + m) + 1 by omega, Nat.mul_succ]
    have hgeom (N : ℕ) : (∑ j ∈ Finset.range N, 2 ^ j) ≤ 2 ^ N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    rw [hweights, Nat.sub_self, zero_add, pow_succ]
    calc
      _ ≤ (m + 2) * 2 ^ (T + 1) + 2 ^ (T + 1) + 2 ^ (T + 1) * (1 + m) :=
        Nat.add_le_add_right (Nat.add_le_add ih (hgeom (T + 1))) _
      _ = _ := by ring

/-- Each measurement shot in Theorem 1.1 uses exactly its power in ordinary forward queries. -/
theorem hkot_shot_count (V₀ V₁ V₂ : Matrix I I ℂ) (p : ℕ) :
    QueryCount ([.gate V₀] ++ hkotPowerWord V₁ p ++ [.gate V₂]) = p := by
  simp [queryCount_append, hkot_power_count]

/-- The worst-case stage budgets give the Equation (59) bound for any particular
classical record of the choices of known gates and base-tomography words. -/
theorem hkot_stage_budget (T m Q : ℕ) (V : ℕ → Matrix I I ℂ) (C : ℕ → Circuit I)
    (hC : ∀ j ≤ T, QueryCount (C j) ≤ Q * (T - j + 1 + m)) :
    (∑ j ∈ Finset.range (T + 1), QueryCount (hkotCompile (V j)ᴴ (2 ^ j) (C j))) ≤
      Q * ((m + 2) * 2 ^ (T + 1)) := by
  calc
    _ = ∑ j ∈ Finset.range (T + 1), 2 ^ j * QueryCount (C j) := by
      simp only [hkot_compile_count]
    _ ≤ ∑ j ∈ Finset.range (T + 1), 2 ^ j * (Q * (T - j + 1 + m)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (hC j (by simpa using Finset.mem_range.mp hj))
    _ = Q * (∑ j ∈ Finset.range (T + 1), 2 ^ j * (T - j + 1 + m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left Q (hkot_weighted_queries T m)

end Qatlib.Papers.AmpInvReqTang26.Reductions
