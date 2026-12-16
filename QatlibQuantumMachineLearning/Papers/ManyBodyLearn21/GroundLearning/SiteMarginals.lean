/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PartialTraceCovariance

/-!
# Exact Born marginal of a prescribed set of qubit sites

[ManyBodyLearn21], Appendix A, Eqs. (A9a)–(A9c), specializes the full
randomized Pauli measurement record to a retained physical subsystem.
A site equivalence specifies the order of its computational basis and
the complement. Both the Born law and the inverse-channel snapshot
reduce to their corresponding physical objects on the retained sites.
The product law and the exact event transfer hold for any finite tape.

[Fixed source](https://arxiv.org/pdf/2106.12627v4#page=13)
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped Classical Kronecker ComplexOrder

variable {n r s : ℕ}

/-- Place records in the original site order using a labeling of the two disjoint subsystems. -/
def splitSiteRecord {α : Type*} (e : Fin r ⊕ Fin s ≃ Fin n) (x : Fin r → α)
    (y : Fin s → α) : Fin n → α := fun i => (e.symm i).elim x y

/-- Relabel the ambient computational basis by the two ordered subsystem bases. -/
def siteSplitBasis (e : Fin r ⊕ Fin s ≃ Fin n) : Fin (2^n) ≃ Fin (2^r) × Fin (2^s) where
  toFun x := (bitVecEquiv r (fun i => (bitVecEquiv n).symm x (e (Sum.inl i))),
    bitVecEquiv s (fun i => (bitVecEquiv n).symm x (e (Sum.inr i))))
  invFun xy := bitVecEquiv n (splitSiteRecord e ((bitVecEquiv r).symm xy.1)
    ((bitVecEquiv s).symm xy.2))
  left_inv x := by
    apply (bitVecEquiv n).symm.injective
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp [splitSiteRecord]
  right_inv xy := by
    apply Prod.ext
    · apply (bitVecEquiv r).symm.injective
      funext i
      simp [splitSiteRecord]
    · apply (bitVecEquiv s).symm.injective
      funext j
      simp [splitSiteRecord]

/-- A product of local matrices factors as a Kronecker product under the physical site relabeling. -/
theorem tensor_pauli_split_sites (e : Fin r ⊕ Fin s ≃ Fin n)
    (A : Fin r → Operator 2) (B : Fin s → Operator 2) :
    relabelGate (siteSplitBasis e) (tensorPauliProduct n (splitSiteRecord e A B)) =
      tensorPauliProduct r A ⊗ₖ tensorPauliProduct s B := by
  ext p q
  change (∏ i : Fin n, splitSiteRecord e A B i
      (boolEquivFin2 ((bitVecEquiv n).symm ((siteSplitBasis e).symm p) i))
      (boolEquivFin2 ((bitVecEquiv n).symm ((siteSplitBasis e).symm q) i))) =
    (∏ i : Fin r, A i (boolEquivFin2 ((bitVecEquiv r).symm p.1 i))
      (boolEquivFin2 ((bitVecEquiv r).symm q.1 i))) *
    (∏ i : Fin s, B i (boolEquivFin2 ((bitVecEquiv s).symm p.2 i))
      (boolEquivFin2 ((bitVecEquiv s).symm q.2 i)))
  rw [← e.prod_comp]
  rw [Fintype.prod_sum_type]
  simp only [siteSplitBasis, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, splitSiteRecord,
    Sum.elim_inl, Sum.elim_inr]

/-- The reduced state on the retained sites in the prescribed order. -/
def reducedPauliDensity (e : Fin r ⊕ Fin s ≃ Fin n) (ρ : Operator (2^n)) : Operator (2^r) :=
  PartialTrace (relabelGate (siteSplitBasis e) ρ)

/-- Site relabeling and partial trace preserve the physical input conditions. -/
theorem reduced_pauli_density (e : Fin r ⊕ Fin s ≃ Fin n) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) : IsDensityOperator (reducedPauliDensity e ρ) := by
  unfold reducedPauliDensity relabelGate
  exact isDensityOperator_partialTrace
    ((Matrix.posSemidef_submatrix_equiv (siteSplitBasis e).symm).2 hρ.1)
    ((tensorPauliTrace_submatrix (siteSplitBasis e).symm ρ).trans hρ.2)

/-- The probability of every retained record is the physical marginal of all discarded records. -/
theorem tensor_born_site_marginal (e : Fin r ⊕ Fin s ≃ Fin n) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (a : Fin r → Fin 3 × Bool) :
    (∑ b : Fin s → Fin 3 × Bool, (tensorPauliLaw n ρ hρ).prob (splitSiteRecord e a b)) =
      (tensorPauliLaw r (reducedPauliDensity e ρ) (reduced_pauli_density e ρ hρ)).prob a := by
  let R := relabelGate (siteSplitBasis e) ρ
  let E := (tensorPauliKraus r a)ᴴ * tensorPauliKraus r a
  let F (b : Fin s → Fin 3 × Bool) := (tensorPauliKraus s b)ᴴ * tensorPauliKraus s b
  have single (b : Fin s → Fin 3 × Bool) :
      ((tensorPauliLaw n ρ hρ).prob (splitSiteRecord e a b) : ℂ) =
        Matrix.trace ((E ⊗ₖ F b) * R) := by
    dsimp only [R, E, F]
    rw [tensorPauliLaw_complex_mass, tensorPauliKraus_effect,
      tensorPauliKraus_effect, tensorPauliKraus_effect]
    have shape :
        (fun i => (1/3 : ℂ) • PauliProjector (splitSiteRecord e a b i).1
          (splitSiteRecord e a b i).2) =
        splitSiteRecord e (fun j => (1/3 : ℂ) • PauliProjector (a j).1 (a j).2)
          (fun j => (1/3 : ℂ) • PauliProjector (b j).1 (b j).2) := by
      funext i
      unfold splitSiteRecord
      cases e.symm i <;> rfl
    rw [shape, ← tensor_pauli_split_sites e, tensorPauliTrace_relabel_mul]
    congr 2
    ext i j
    simp [relabelGate]
  have collapse : (∑ b : Fin s → Fin 3 × Bool, E ⊗ₖ F b) = E ⊗ₖ (1 : Operator (2^s)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [← Finset.mul_sum, ← Matrix.sum_apply, show ∑ b, F b = 1 from tensorPauliKraus_complete s]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, tensorPauliLaw_complex_mass]
  simp_rw [single]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, collapse]
  change Matrix.trace (TensorGate E (1 : Operator (2^s)) * R) =
    Matrix.trace (E * PartialTrace R)
  rw [← partialTrace_mul_tensorLeft, trace_partialTrace]

/-- The normalized inverse-channel snapshot has trace one for every tensor Pauli record. -/
private theorem tensor_pauli_snapshot_trace (m : ℕ) (record : Fin m → Fin 3 × Bool) :
    Matrix.trace (tensorPauliSnapshot m record) = 1 := by
  rw [tensorPauliSnapshot, tensorPauliProduct_trace]
  have h (i : Fin m) : Matrix.trace (PauliShadow (record i).2 (record i).1) = 1 := by
    simpa [tensorPauliWordFactor, tensorPauliLocalValue] using
      tensorPauliLocalValue_trace none (record i)
  simp [h]

/-- Tracing an actual snapshot over discarded sites gives the snapshot of the retained record. -/
theorem tensor_pauli_site_snapshot (e : Fin r ⊕ Fin s ≃ Fin n)
    (a : Fin r → Fin 3 × Bool) (b : Fin s → Fin 3 × Bool) :
    reducedPauliDensity e (tensorPauliSnapshot n (splitSiteRecord e a b)) =
      tensorPauliSnapshot r a := by
  unfold reducedPauliDensity tensorPauliSnapshot
  have shape :
      (fun i => PauliShadow (splitSiteRecord e a b i).2 (splitSiteRecord e a b i).1) =
      splitSiteRecord e (fun j => PauliShadow (a j).2 (a j).1)
        (fun j => PauliShadow (b j).2 (b j).1) := by
    funext i
    unfold splitSiteRecord
    cases e.symm i <;> rfl
  rw [shape, tensor_pauli_split_sites]
  change PartialTrace (TensorGate (tensorPauliSnapshot r a) (tensorPauliSnapshot s b)) =
    tensorPauliSnapshot r a
  rw [partialTrace_tensorGate, tensor_pauli_snapshot_trace, one_smul]

/-- Marginalizing each physical sample in an independent tape gives the product law
of samples from the reduced state. No independence across different site sets is required. -/
theorem independent_tape_site_marginal (e : Fin r ⊕ Fin s ≃ Fin n) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (T : ℕ) (a : Fin T → (Fin r → Fin 3 × Bool)) :
    (∑ b : Fin T → (Fin s → Fin 3 × Bool),
      (tensorPauliLaw n ρ hρ).probOf (fun t => splitSiteRecord e (a t) (b t))) =
      (tensorPauliLaw r (reducedPauliDensity e ρ) (reduced_pauli_density e ρ hρ)).probOf a := by
  simp only [FinDist.probOf]
  rw [← Fintype.prod_sum (fun (t : Fin T) (b : Fin s → Fin 3 × Bool) =>
    (tensorPauliLaw n ρ hρ).prob (splitSiteRecord e (a t) b))]
  simp only [tensor_born_site_marginal]


/-- Convert a pair of independent record tapes into one tape in ambient site coordinates. -/
private def siteTapeEquiv {α : Type*} (e : Fin r ⊕ Fin s ≃ Fin n) (T : ℕ) :
    (Fin T → Fin r → α) × (Fin T → Fin s → α) ≃ (Fin T → Fin n → α) where
  toFun ab t := splitSiteRecord e (ab.1 t) (ab.2 t)
  invFun z := (fun t i => z t (e (Sum.inl i)), fun t j => z t (e (Sum.inr j)))
  left_inv ab := by apply Prod.ext <;> funext t i <;> simp [splitSiteRecord]
  right_inv z := by
    funext t i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [splitSiteRecord]

/-- Every finite test of the retained outcomes has the same probability under the actual
ambient tape and under the independent tape from the partial-trace state. -/
theorem tensor_born_site_test (e : Fin r ⊕ Fin s ≃ Fin n) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (T : ℕ) (test : (Fin T → Fin r → Fin 3 × Bool) → Prop) :
    (tensorPauliLaw n ρ hρ).probEvent (fun z => test (fun t i => z t (e (Sum.inl i)))) =
      (tensorPauliLaw r (reducedPauliDensity e ρ) (reduced_pauli_density e ρ hρ)).probEvent test := by
  simp only [FinDist.probEvent, Finset.sum_filter]
  rw [← (siteTapeEquiv e T).sum_comp
    (fun z => if test (fun t i => z t (e (Sum.inl i))) then (tensorPauliLaw n ρ hρ).probOf z else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have select (b : Fin T → Fin s → Fin 3 × Bool) :
      (fun t i => siteTapeEquiv e T (a,b) t (e (Sum.inl i))) = a := by
    funext t i
    simp [siteTapeEquiv, splitSiteRecord]
  simp_rw [select]
  by_cases h : test a
  · simp only [h, ite_true]
    exact independent_tape_site_marginal e ρ hρ T a
  · simp [h]

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
