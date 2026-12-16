/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledDecontrol
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledPhaseOrder
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledRouting

@[expose] public section

/-!
# Compiling controlled forward words to a shared phase average

The forward case of
[Are controlled unitaries helpful?, Theorem 1.1](https://arxiv.org/abs/2508.00055v1)
replaces each controlled query by a routed ordinary query and a counter
increment. The counter records the number of active calls and the spare
receives the complementary number. Discarding the counter and spare
gives the average over a phase that is constant across all controlled
queries of the original word.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel

section QueryCounts

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {q : ℕ} [NeZero q]

/-- The conventional controlled oracle acts on the data only at control one. -/
theorem controlled_preparation_query_apply (X : Matrix I I ℂ)
    (v : QState (I × (Bool × A))) (i : I) (b : Bool) (a : A) :
    ApplyGate (controlledPreparationQuery X) v (i, b, a) =
      if b then (X *ᵥ fun j => v (j, true, a)) i else v (i, false, a) := by
  cases b <;> simp [ApplyGate, controlledPreparationQuery, controlledPreparationLayout,
    relabelGate, Matrix.reindex_apply, ControlledGate, BlockDiag, preparationQuery,
    Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_and]

/-- Advance the count-indexed data amplitudes across one controlled slot.
Control zero stays in the same count sector. Control one comes from the
preceding count sector and receives the oracle matrix. -/
def countedControlledQuery (X : Matrix I I ℂ) (v : ZMod q → QState (I × (Bool × A)))
    (k : ZMod q) : QState (I × (Bool × A)) :=
  fun y => if y.2.1 then (X *ᵥ fun i => v (k - 1) (i, true, y.2.2)) y.1 else v k y

/-- The coefficient of a given active-query count includes all its
contributing paths and the subsequent known interleaving gate. -/
def countedControlledState (Alg : PreparationAlgorithm I (Bool × A)) (X : Matrix I I ℂ) :
    ℕ → ZMod q → QState (I × (Bool × A))
  | 0, k => if k = 0 then ApplyGate (Alg.step 0) Alg.init else 0
  | t + 1, k => ApplyGate (Alg.step (t + 1))
      (countedControlledQuery X (countedControlledState Alg X t) k)

/-- A positive modular counter value has its ordinary natural predecessor. -/
private theorem counter_previous_val (k : ZMod q) (hq : 1 < q) (hk : 0 < k.val) :
    (k - 1).val = k.val - 1 := by
  have ho : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_sub (by rw [ho]; omega), ho]

/-- A count strictly greater than the number of executed slots has
zero amplitude. -/
theorem counted_controlled_state_zero (Alg : PreparationAlgorithm I (Bool × A))
    (X : Matrix I I ℂ) (t : ℕ) (k : ZMod q) (hk : t < k.val) :
    countedControlledState Alg X t k = 0 := by
  induction t generalizing k with
  | zero =>
    have hne : k ≠ 0 := fun h => by subst k; simp at hk
    simp [countedControlledState, hne]
  | succ t ih =>
    have hq : 1 < q := by have h := ZMod.val_lt k; omega
    have hp := counter_previous_val k hq (by omega)
    have hprev : countedControlledState Alg X t (k - 1) = 0 := ih _ (by omega)
    have hself : countedControlledState Alg X t k = 0 := ih _ (by omega)
    have hz : countedControlledQuery X (countedControlledState Alg X t) k = 0 := by
      funext ⟨i, b, a⟩
      cases b <;> simp [countedControlledQuery, hprev, hself, Matrix.mulVec, dotProduct]
    rw [countedControlledState, hz]
    simp [ApplyGate]

omit [NeZero q] in
/-- A root-of-unity power depends only on the exponent modulo the phase order. -/
private theorem phase_pow_modulo (hq : 0 < q) (r : Fin q) (m : ℕ) :
    phase q r ^ (m % q) = phase q r ^ m := by
  calc
    _ = phase q r ^ (m % q) * (phase q r ^ q) ^ (m / q) := by
      rw [phase_pow_its_order hq, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Incrementing the count multiplies the corresponding phase character by that phase. -/
private theorem phase_character_succ (hq : 0 < q) (r : Fin q) (k : ZMod q) :
    phase q r ^ (k + 1).val = phase q r * phase q r ^ k.val := by
  have he : ((k.val + 1 : ℕ) : ZMod q) = k + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [← he, ZMod.val_natCast, phase_pow_modulo hq, pow_succ']

/-- Weight count sectors by one phase character to recover a controlled
call with that phase on the entire oracle. -/
theorem counted_query_phase (X : Matrix I I ℂ) (r : Fin q)
    (v : ZMod q → QState (I × (Bool × A))) :
    ApplyGate (controlledPreparationQuery (phase q r • X)) (∑ k, (phase q r ^ k.val) • v k) =
      ∑ k, (phase q r ^ k.val) • countedControlledQuery X v k := by
  funext ⟨i, b, a⟩
  rw [controlled_preparation_query_apply]
  cases b with
  | false => simp [countedControlledQuery, Finset.sum_apply, Pi.smul_apply]
  | true =>
    simp only [↓reduceIte, countedControlledQuery, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let e : ZMod q ≃ ZMod q := Equiv.addRight 1
    let f (k : ZMod q) := phase q r ^ k.val * (X *ᵥ fun j => v (k - 1) (j, true, a)) i
    have hdim := NeZero.pos q
    change ((phase q r • X) *ᵥ fun j => ∑ k : ZMod q, phase q r ^ k.val * v k (j, true, a)) i =
      ∑ k : ZMod q, f k
    rw [← e.sum_comp f]
    have he (k : ZMod q) : f (e k) =
        phase q r * (phase q r ^ k.val * (X *ᵥ fun j => v k (j, true, a)) i) := by
      change phase q r ^ (k + 1).val * (X *ᵥ fun j => v (k + 1 - 1) (j, true, a)) i = _
      rw [add_sub_cancel_right, phase_character_succ hdim r k, mul_assoc]
    simp only [he, ← Finset.mul_sum]
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have hs : (fun j : I => ∑ k : ZMod q, phase q r ^ k.val * v k (j, true, a)) =
        ∑ k : ZMod q, (phase q r ^ k.val) • fun j => v k (j, true, a) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A controlled forward word evaluated at one fixed phase is the coherent
sum of its active-count sectors weighted by that same phase. -/
theorem controlled_run_phase_coefficients (Alg : PreparationAlgorithm I (Bool × A))
    (X : Matrix I I ℂ) (r : Fin q) (t : ℕ) :
    controlledPreparationRun Alg (phase q r • X) t =
      ∑ k : ZMod q, (phase q r ^ k.val) • countedControlledState Alg X t k := by
  classical
  induction t with
  | zero =>
    simp [controlledPreparationRun, controlledPreparationCircuit, countedControlledState,
      smul_ite, Finset.sum_ite_eq', ZMod.val_zero]
  | succ t ih =>
    have hRun : controlledPreparationRun Alg (phase q r • X) (t + 1) =
        ApplyGate (Alg.step (t + 1)) (ApplyGate (controlledPreparationQuery (phase q r • X))
          (controlledPreparationRun Alg (phase q r • X) t)) := by
      simp [controlledPreparationRun, controlledPreparationCircuit, run_append]
    rw [hRun, ih, counted_query_phase]
    simp only [countedControlledState, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]

end QueryCounts

section PhysicalWord

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {q : ℕ} [NeZero q]

/-- Rearrange the original controlled word's registers and its added
counter and spare into the physical layout of the forward oracle slot. -/
def counterRoutingLayout (I A : Type) (q : ℕ) :
    ((I × (Bool × A)) × (ZMod q × I)) ≃ CounterRoutingRegister I A q where
  toFun x := (x.1.1, x.1.2.2, (x.1.2.1, x.2.1), x.2.2)
  invFun x := ((x.1, x.2.2.1.1, x.2.1), x.2.2.1.2, x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- An original interleaving acts on the original registers and leaves
the modular counter and spare untouched. -/
def counterRoutingLift (U : Matrix (I × (Bool × A)) (I × (Bool × A)) ℂ) :
    Matrix (CounterRoutingRegister I A q) (CounterRoutingRegister I A q) ℂ :=
  relabelGate (counterRoutingLayout I A q) (preparationQuery (A := ZMod q × I) U)

/-- The lifted interleaving is unitary whenever the original one is. -/
theorem counter_routing_lift_unitary {U : Matrix (I × (Bool × A)) (I × (Bool × A)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    counterRoutingLift (q := q) U ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.submatrix_equiv_mem_unitary.mpr
  exact tensorGate_unitary hU (Submonoid.one_mem _)

omit [DecidableEq A] in
/-- A lifted interleaving acts on each fixed pair of counter and spare coordinates. -/
theorem counter_routing_lift_apply (U : Matrix (I × (Bool × A)) (I × (Bool × A)) ℂ)
    (v : QState (CounterRoutingRegister I A q))
    (i : I) (a : A) (b : Bool) (k : ZMod q) (s : I) :
    ApplyGate (counterRoutingLift U) v (i, a, (b, k), s) =
      ApplyGate U (fun x => v (x.1, x.2.2, (x.2.1, k), s)) (i, b, a) := by
  let e := counterRoutingLayout I A q
  let v' := relabelState e.symm v
  have he : relabelState e v' = v := by
    simpa only [v', Equiv.symm_symm] using (relabelState_relabelState e.symm v)
  have hh := congrFun (applyGate_relabelGate e (preparationQuery (A := ZMod q × I) U) v')
    (i, a, (b, k), s)
  rw [he] at hh
  change ApplyGate (counterRoutingLift U) v (i, a, (b, k), s) =
    ApplyGate (preparationQuery (A := ZMod q × I) U) v' ((i, b, a), k, s) at hh
  rw [preparation_query_slice] at hh
  exact hh

/-- Replace each controlled query by the source forward slot and lift
every original interleaving to the larger register. -/
def compiledControlledCircuit (Alg : PreparationAlgorithm I (Bool × A)) :
    ℕ → Circuit (CounterRoutingRegister I A q)
  | 0 => [.gate (counterRoutingLift (Alg.step 0))]
  | t + 1 => compiledControlledCircuit Alg t ++
      (forwardDecontrolSlot ++ [.gate (counterRoutingLift (Alg.step (t + 1)))])

/-- Decontrol uses exactly the original number of ordinary forward
queries, with unitary lifted interleavings and routing gates. -/
theorem compiled_controlled_circuit_cost (Alg : PreparationAlgorithm I (Bool × A)) (t : ℕ) :
    IsUnitaryCircuit (compiledControlledCircuit (q := q) Alg t) ∧
      QueryCount (compiledControlledCircuit (q := q) Alg t) = t := by
  have hStep (j : ℕ) : Alg.step j ∈ Matrix.unitaryGroup _ ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by
      simpa only [Matrix.star_eq_conjTranspose] using Alg.hstep j)
  obtain ⟨hSlot, hCount, _⟩ :=
    forward_decontrol_slot_cost (I := I) (A := A) (q := q)
  induction t with
  | zero => simp [compiledControlledCircuit, counter_routing_lift_unitary (hStep 0)]
  | succ t ih =>
    simp [compiledControlledCircuit, queryCount_append, ih.1, ih.2, hSlot, hCount,
      counter_routing_lift_unitary (hStep (t + 1))]

/-- Initialize the modular counter at zero and place a fixed spare state
beside the original controlled word's input. -/
def controlledCompilationInput (ψ : QState (I × (Bool × A))) (spare : QState I) :
    QState (CounterRoutingRegister I A q) :=
  fun x => if x.2.2.1.2 = 0 then spare x.2.2.2 * ψ (x.1, x.2.2.1.1, x.2.1) else 0

omit [DecidableEq I] [DecidableEq A] in
/-- A normalized original input and normalized spare give a normalized
compiled input. -/
theorem controlled_compilation_input_normalized (ψ : QState (I × (Bool × A)))
    (spare : QState I) (hψ : Normalized ψ) (hSpare : Normalized spare) :
    Normalized (controlledCompilationInput (q := q) ψ spare) := by
  have h := normalized_relabelState (counterRoutingLayout I A q)
    (normalized_tensorState hψ (normalized_tensorState (normalized_ket (0 : ZMod q)) hSpare))
  convert h using 1
  funext ⟨i, a, ⟨b, k⟩, s⟩
  by_cases hk : k = 0
  · simp [controlledCompilationInput, relabelState, counterRoutingLayout, TensorState,
      Qatlib.Foundations.PureStateMath.Ket, hk, mul_comm]
  · simp [controlledCompilationInput, relabelState, counterRoutingLayout, TensorState,
      Qatlib.Foundations.PureStateMath.Ket, hk]

/-- At a given counter sector, the spare has received the complementary
number of forward calls. -/
def compiledCountState (Alg : PreparationAlgorithm I (Bool × A)) (X : Matrix I I ℂ)
    (t : ℕ) (spare : QState I) : QState (CounterRoutingRegister I A q) :=
  fun x => (X ^ (t - x.2.2.1.2.val) *ᵥ spare) x.2.2.2 *
    countedControlledState Alg X t x.2.2.1.2 (x.1, x.2.2.1.1, x.2.1)

/-- The predecessor of counter zero is the last modular label. -/
private theorem counter_zero_previous_val {r : ℕ} [NeZero r] :
    ((0 : ZMod r) - 1).val = r - 1 := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => simpa only [zero_sub, Nat.succ_sub_one] using ZMod.val_neg_one r

/-- The routed slot's output at each counter label factors as the
count-indexed data amplitudes and the updated spare. -/
theorem run_compiled_count_slot (Alg : PreparationAlgorithm I (Bool × A))
    (X : Matrix I I ℂ) (t : ℕ) (ht : t + 1 < q) (spare : QState I)
    (i : I) (a : A) (b : Bool) (k : ZMod q) (s : I) :
    Run (preparationQuery X) forwardDecontrolSlot (compiledCountState Alg X t spare)
      (i, a, (b, k), s) =
      (X ^ (t + 1 - k.val) *ᵥ spare) s *
        countedControlledQuery X (countedControlledState Alg X t) k (i, b, a) := by
  rw [run_forward_decontrol_slot]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, compiledCountState, countedControlledQuery]
    by_cases hk : k.val ≤ t
    · rw [show t + 1 - k.val = t - k.val + 1 by omega, pow_succ',
        ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
    · have hz := counted_controlled_state_zero Alg X t k (by omega)
      simp [hz, Matrix.mulVec, dotProduct]
  | true =>
    simp only [↓reduceIte, compiledCountState, countedControlledQuery]
    by_cases hk : k.val = 0
    · have hk0 := (ZMod.val_eq_zero k).1 hk
      subst k
      have hz := counted_controlled_state_zero Alg X t ((0 : ZMod q) - 1) (by
        rw [counter_zero_previous_val]
        omega)
      simp only [hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Matrix.mulVec, dotProduct]
    · have hp := counter_previous_val k (by omega) (Nat.pos_of_ne_zero hk)
      rw [show t - (k - 1).val = t + 1 - k.val by rw [hp]; omega]
      exact congrFun (Matrix.mulVec_smul X ((X ^ (t + 1 - k.val) *ᵥ spare) s)
        (fun j => countedControlledState Alg X t (k - 1) (j, true, a))) i

/-- The compiled word realizes the count-sector state after every
prefix with fewer slots than the modular order. -/
theorem run_compiled_controlled_circuit (Alg : PreparationAlgorithm I (Bool × A))
    (X : Matrix I I ℂ) (t : ℕ) (ht : t < q) (spare : QState I) :
    Run (preparationQuery X) (compiledControlledCircuit (q := q) Alg t)
        (controlledCompilationInput Alg.init spare) =
      compiledCountState Alg X t spare := by
  induction t with
  | zero =>
    funext ⟨i, a, ⟨b, k⟩, s⟩
    rw [compiledControlledCircuit, run_gate, run_nil, counter_routing_lift_apply]
    by_cases hk : k = 0
    · simp only [controlledCompilationInput, compiledCountState, countedControlledState,
        hk, ↓reduceIte, ZMod.val_zero, Nat.sub_zero, pow_zero, Matrix.one_mulVec]
      exact congrFun (Matrix.mulVec_smul (Alg.step 0) (spare s) Alg.init) (i, b, a)
    · simp [controlledCompilationInput, compiledCountState, countedControlledState, hk,
        ApplyGate, Matrix.mulVec, dotProduct]
  | succ t ih =>
    rw [compiledControlledCircuit, run_append, ih (by omega), run_append, run_gate, run_nil]
    funext ⟨i, a, ⟨b, k⟩, s⟩
    rw [counter_routing_lift_apply]
    have he : (fun x : I × (Bool × A) =>
        Run (preparationQuery X) forwardDecontrolSlot (compiledCountState Alg X t spare)
          (x.1, x.2.2, (x.2.1, k), s)) =
        (X ^ (t + 1 - k.val) *ᵥ spare) s •
          countedControlledQuery X (countedControlledState Alg X t) k := by
      funext ⟨j, c, w⟩
      exact run_compiled_count_slot Alg X t ht spare j w c k s
    rw [he]
    exact congrFun (Matrix.mulVec_smul (Alg.step (t + 1))
      ((X ^ (t + 1 - k.val) *ᵥ spare) s)
      (countedControlledQuery X (countedControlledState Alg X t) k)) (i, b, a)

end PhysicalWord

section Density

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {q : ℕ} [NeZero q]

/-- The same phase is assigned to a pair of count characters. Averaging
over the phase group kills precisely the distinct modular counts. -/
theorem modular_count_phase_moment (j k : ZMod q) :
    (∑ r : Fin q, ((mu0 q (NeZero.pos q)).prob r : ℂ) *
      (phase q r ^ j.val * star (phase q r ^ k.val))) = if j = k then 1 else 0 := by
  have hj : j.val ≤ q - 1 := by have h := ZMod.val_lt j; omega
  have hk : k.val ≤ q - 1 := by have h := ZMod.val_lt k; omega
  have hq : q - 1 < q := by have h := NeZero.pos q; omega
  simpa only [(ZMod.val_injective q).eq_iff] using forward_count_phase_moment hq hj hk

/-- Averaging the entire original controlled word over one shared phase
retains the sum of the rank-one count-sector contributions. -/
theorem shared_phase_count_density (Alg : PreparationAlgorithm I (Bool × A))
    (X : Matrix I I ℂ) (t : ℕ) (u v : I × (Bool × A)) :
    (∑ r : Fin q, ((mu0 q (NeZero.pos q)).prob r : ℂ) *
      (controlledPreparationRun Alg (phase q r • X) t u *
        star (controlledPreparationRun Alg (phase q r • X) t v))) =
      ∑ k : ZMod q, countedControlledState Alg X t k u *
        star (countedControlledState Alg X t k v) := by
  classical
  let c := countedControlledState (q := q) Alg X t
  let w (r : Fin q) : ℂ := (mu0 q (NeZero.pos q)).prob r
  let χ (r : Fin q) (k : ZMod q) := phase q r ^ k.val
  let entry (r : Fin q) (j k : ZMod q) :=
    w r * (χ r j * star (χ r k)) * (c j u * star (c k v))
  have hpiece (r : Fin q) :
      w r * (controlledPreparationRun Alg (phase q r • X) t u *
        star (controlledPreparationRun Alg (phase q r • X) t v)) =
        ∑ j : ZMod q, ∑ k : ZMod q, entry r j k := by
    rw [controlled_run_phase_coefficients]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [entry, χ, c]
    ring
  change (∑ r : Fin q, w r * _) = _
  simp only [hpiece]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have hsum (k : ZMod q) : (∑ r : Fin q, entry r j k) =
      (if j = k then 1 else 0) * (c j u * star (c k v)) := by
    dsimp only [entry]
    rw [← Finset.sum_mul]
    congr 1
    exact modular_count_phase_moment j k
  simp only [hsum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- The ordinary forward word has the same reduced density as the
original controlled word averaged over a single phase on the input
oracle. The query order must exceed the original number of calls. -/
theorem compiled_controlled_density_average (Alg : PreparationAlgorithm I (Bool × A))
    (X : Matrix I I ℂ) (hX : X ∈ Matrix.unitaryGroup I ℂ)
    (t : ℕ) (ht : t < q) (spare : QState I) (hs : Normalized spare)
    (u v : I × (Bool × A)) :
    let ψ := Run (preparationQuery X) (compiledControlledCircuit (q := q) Alg t)
      (controlledCompilationInput Alg.init spare)
    (∑ k : ZMod q, ∑ s : I, ψ (u.1, u.2.2, (u.2.1, k), s) *
        star (ψ (v.1, v.2.2, (v.2.1, k), s))) =
      ∑ r : Fin q, ((mu0 q (NeZero.pos q)).prob r : ℂ) *
        (controlledPreparationRun Alg (phase q r • X) t u *
          star (controlledPreparationRun Alg (phase q r • X) t v)) := by
  dsimp only
  rw [run_compiled_controlled_circuit Alg X t ht spare, shared_phase_count_density]
  let c := countedControlledState (q := q) Alg X t
  let p (k : ZMod q) := X ^ (t - k.val) *ᵥ spare
  have hspare (k : ZMod q) : Normalized (p k) := normalized_applyGate (pow_mem hX _) hs
  have h := history_spare_trace (fun x : (I × (Bool × A)) × ZMod q => c x.2 x.1)
    p hspare u v
  simpa only [compiledCountState, p, c, mul_comm (c _ _) (p _ _)] using h

end Density

section Witness

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Changing the classical labels attached to the final outcomes leaves
all amplitudes of a preparation word unchanged. -/
private theorem preparation_run_change_value (Alg : PreparationAlgorithm I A)
    (value : I × A → ℝ) (X : Matrix I I ℂ) (t : ℕ) :
    preparationRun { Alg with value := value } X t = preparationRun Alg X t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [preparationRun, ih]

/-- Repack the original workspace, control, extra counter and spare
without changing the data index. -/
def counterRoutingWorkspaceEquiv (I A : Type) (q : ℕ) :
    ((Bool × A) × (ZMod q × I)) ≃ (A × (Bool × ZMod q) × I) where
  toFun x := (x.1.2, (x.1.1, x.2.1), x.2.2)
  invFun x := ((x.2.1.1, x.1), x.2.1.2, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end Witness

/-- The forward-only specialization of the cited finite phase decontrol
contract follows from the actual routed word. The same number of ordinary
forward queries suffices, and the entire old output density equals its
shared phase average on the controlled inputs. -/
theorem finite_phase_forward_decontrol : FinitePhaseForwardDecontrol := by
  intro I A _ _ _ _ Alg n q hnq
  classical
  have hq : 0 < q := Nat.zero_lt_of_lt hnq
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let spare : QState I := Qatlib.Foundations.PureStateMath.Ket Alg.start
  have hs : Normalized spare := normalized_ket Alg.start
  let C := compiledControlledCircuit (q := q) Alg n
  have hC : IsUnitaryCircuit C := (compiled_controlled_circuit_cost (q := q) Alg n).1
  have hCount : QueryCount C = n := (compiled_controlled_circuit_cost (q := q) Alg n).2
  let init := controlledCompilationInput (q := q) Alg.init spare
  have hInit : Normalized init := controlled_compilation_input_normalized Alg.init spare Alg.hinit hs
  let raw := forwardPreparationOfWord C hC init hInit Alg.start Alg.goodData
  let remap := counterRoutingWorkspaceEquiv I A q
  let anc := Fintype.equivFin (A × (Bool × ZMod q) × I)
  let extra := Fintype.equivFin (ZMod q × I)
  let layout := (Equiv.prodCongr (Equiv.refl (Bool × A)) extra.symm).trans (remap.trans anc)
  let value : I × (A × (Bool × ZMod q) × I) → ℝ :=
    fun x => Alg.value (x.1, (remap.symm x.2).1)
  let forward := reindexPreparationWorkspace anc { raw with value := value }
  refine ⟨{ anc := Fintype.card (A × (Bool × ZMod q) × I)
            extra := Fintype.card (ZMod q × I)
            workspace := layout
            forward := forward
            start_eq := rfl
            good_eq := rfl
            value_eq := ?_
            output_eq := ?_ }⟩
  · intro y t
    change Alg.value (y.1, (remap.symm (anc.symm (layout (y.2, t)))).1) = Alg.value y
    simp [layout]
  · intro X hX u v
    have hPhase : X ∈ Matrix.unitaryGroup I ℂ := Matrix.mem_unitaryGroup_iff'.mpr
      (by simpa only [Matrix.star_eq_conjTranspose] using hX)
    have hRaw : preparationRun raw X n = Run (preparationQuery X) C init :=
      (congrArg (preparationRun raw X) hCount.symm).trans
        (forward_preparation_of_word_run C hC init hInit Alg.start Alg.goodData X)
    have hForward : preparationRun forward X n =
        relabelState (Equiv.prodCongr (Equiv.refl I) anc) (Run (preparationQuery X) C init) := by
      rw [reindex_preparation_workspace_run, preparation_run_change_value, hRaw]
    let ψ := Run (preparationQuery X) C init
    have he (y : I × (Bool × A)) (t : Fin (Fintype.card (ZMod q × I))) :
        preparationRun forward X n (y.1, layout (y.2, t)) =
          ψ (y.1, remap (y.2, extra.symm t)) := by
      rw [hForward]
      change ψ (y.1, anc.symm (layout (y.2, t))) = _
      simp [layout]
    simp only [he]
    let f (z : ZMod q × I) :=
      ψ (u.1, remap (u.2, z)) * star (ψ (v.1, remap (v.2, z)))
    change (∑ t : Fin (Fintype.card (ZMod q × I)), f (extra.symm t)) = _
    rw [extra.symm.sum_comp, Fintype.sum_prod_type]
    exact compiled_controlled_density_average Alg X hPhase n hnq spare hs u v

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
