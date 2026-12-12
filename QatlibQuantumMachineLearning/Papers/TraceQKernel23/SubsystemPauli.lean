module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.TraceForm
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Prod

/-!
# Pauli features of a selected subsystem

In arXiv:2311.13552v1, Appendix C.2, a Pauli observable on a retained subsystem acts by
identity on the discarded sites. An explicit coordinate equivalence lets every such
observable and every partial trace use the same global register and Pauli labels.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)

noncomputable section

/-- Split a global basis string into the selected sites in increasing order and the
assignments on the discarded sites. -/
def subsystemRegisterEquiv {n : ℕ} (s : Finset (Fin n)) :
    Reg n ≃ Reg s.card × ({i : Fin n // i ∉ s} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (s.orderIsoOfFin rfl).symm.toEquiv (Equiv.refl Bool))
      (Equiv.refl _))

/-- Reindex the original state by the selected sites and their complement. -/
def subsystemSplitState {n : ℕ} (s : Finset (Fin n)) (ρ : MState (Reg n)) :
    MState (Reg s.card × ({i : Fin n // i ∉ s} → Bool)) where
  M := ρ.M.reindex (subsystemRegisterEquiv s)
  nonneg := HermitianMat.zero_le_iff.mpr (ρ.psd.submatrix (subsystemRegisterEquiv s).symm)
  tr := by rw [HermitianMat.trace_reindex, ρ.tr]

/-- The reduced state of the selected sites of a common global state. -/
def subsystemReducedState {n : ℕ} (s : Finset (Fin n)) (ρ : MState (Reg n)) :
    MState (Reg s.card) :=
  (subsystemSplitState s ρ).traceRight

/-- Each reduced matrix entry sums the global entries with matching discarded coordinates. -/
theorem subsystemReducedState_mat_apply {n : ℕ} (s : Finset (Fin n))
    (ρ : MState (Reg n)) (x y : Reg s.card) :
    (subsystemReducedState s ρ).M.mat x y =
      ∑ z : {i : Fin n // i ∉ s} → Bool,
        ρ.M.mat ((subsystemRegisterEquiv s).symm (x, z))
          ((subsystemRegisterEquiv s).symm (y, z)) := rfl

/-- Extend the selected Pauli letters to global coordinates using identity at each
discarded site. -/
def subsystemWordExtension {n : ℕ} (s : Finset (Fin n)) (a : Fin s.card → Fin 4) :
    Fin n → Fin 4 :=
  fun i => if hi : i ∈ s then a ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

private theorem subsystemWordExtension_at_site {n : ℕ} (s : Finset (Fin n))
    (a : Fin s.card → Fin 4) (j : Fin s.card) :
    subsystemWordExtension s a (s.orderIsoOfFin rfl j) = a j := by
  rw [subsystemWordExtension, dite_eq_left (s.orderIsoOfFin rfl j).property]
  exact congrArg a ((s.orderIsoOfFin rfl).symm_apply_apply j)

private theorem subsystemRegisterEquiv_symm_mem {n : ℕ} (s : Finset (Fin n))
    (x : Reg s.card × ({i : Fin n // i ∉ s} → Bool)) (i : s) :
    (subsystemRegisterEquiv s).symm x i = x.1 ((s.orderIsoOfFin rfl).symm i) := by
  simp [subsystemRegisterEquiv, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr, i.property]

private theorem subsystemRegisterEquiv_symm_not_mem {n : ℕ} (s : Finset (Fin n))
    (x : Reg s.card × ({i : Fin n // i ∉ s} → Bool)) (i : {i : Fin n // i ∉ s}) :
    (subsystemRegisterEquiv s).symm x i = x.2 i := by
  simp [subsystemRegisterEquiv, Equiv.piEquivPiSubtypeProd, i.property]

private theorem pauliObs_extension_reindex {n : ℕ} (s : Finset (Fin n))
    (a : Fin s.card → Fin 4) :
    (pauliObs (subsystemWordExtension s a)).reindex (subsystemRegisterEquiv s) =
      (pauliObs a).kronecker (1 : HermitianMat ({i : Fin n // i ∉ s} → Bool) ℂ) := by
  classical
  apply HermitianMat.ext
  ext x y
  let f (i : Fin n) : ℂ := pauliBool (subsystemWordExtension s a i)
    ((subsystemRegisterEquiv s).symm x i) ((subsystemRegisterEquiv s).symm y i)
  change (∏ i, f i) = pauliWord a x.1 y.1 *
    (1 : Matrix ({i : Fin n // i ∉ s} → Bool) ({i : Fin n // i ∉ s} → Bool) ℂ) x.2 y.2
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s) f]
  congr 1
  · let : Fintype {i : Fin n // i ∈ s} := Subtype.fintype (· ∈ s)
    exact Fintype.prod_equiv (s.orderIsoOfFin rfl).symm.toEquiv
      (fun (i : {i : Fin n // i ∈ s}) => f i) (fun j => pauliBool (a j) (x.1 j) (y.1 j))
      (fun i => by
        have hi : subsystemWordExtension s a i = a ((s.orderIsoOfFin rfl).symm i) :=
          dite_eq_left i.property
        simp only [f, hi, subsystemRegisterEquiv_symm_mem, OrderIso.coe_toEquiv])
  · have ho (i : {i : Fin n // i ∉ s}) : subsystemWordExtension s a i = 0 :=
      dite_eq_right i.property
    simp only [f, ho, subsystemRegisterEquiv_symm_not_mem, pauliBool, Fin.val_zero, ite_true,
      Matrix.one_apply, Fintype.prod_boole, funext_iff]

private theorem traceFeature_reindex {d e : Type*} [Fintype d] [Fintype e]
    (r : d ≃ e) (A B : HermitianMat d ℂ) :
    traceFeature (A.reindex r) (B.reindex r) = traceFeature A B := by
  simp only [traceFeature, HermitianMat.mat_reindex, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ r.symm r.symm r.symm, Matrix.trace_submatrix]

/-- Each reduced-state Pauli expectation is the corresponding global expectation with
identity factors at the discarded sites. -/
theorem subsystemTraceFeature_eq_global {n : ℕ} (s : Finset (Fin n))
    (ρ : MState (Reg n)) (a : Fin s.card → Fin 4) :
    traceFeature (pauliObs a) (subsystemReducedState s ρ).M =
      traceFeature (pauliObs (subsystemWordExtension s a)) ρ.M := by
  unfold subsystemReducedState
  rw [MState.traceRight_M, ← traceFeature_kronecker_one, ← pauliObs_extension_reindex]
  exact traceFeature_reindex _ _ _

private theorem support_subset_iff {n : ℕ} (s : Finset (Fin n)) (w : Fin n → Fin 4) :
    (Finset.univ.filter fun i => w i ≠ 0) ⊆ s ↔ ∀ i, i ∉ s → w i = 0 := by
  constructor
  · intro h i hi
    by_contra hwi
    exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩))
  · intro h i hi
    by_contra his
    exact (Finset.mem_filter.mp hi).2 (h i his)

private theorem sum_subsystemWordExtension {n : ℕ} (s : Finset (Fin n))
    (F : (Fin n → Fin 4) → ℝ) :
    (∑ a : Fin s.card → Fin 4, F (subsystemWordExtension s a)) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 4 =>
        (Finset.univ.filter fun i => w i ≠ 0) ⊆ s), F w := by
  classical
  refine Finset.sum_bij (fun a _ => subsystemWordExtension s a) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, support_subset_iff]
    exact fun i hi => dite_eq_right hi
  · intro a _ b _ hab
    funext j
    have he := congrFun hab (s.orderIsoOfFin rfl j : Fin n)
    simpa only [subsystemWordExtension_at_site] using he
  · intro w hw
    have hc := (support_subset_iff s w).mp (Finset.mem_filter.mp hw).2
    refine ⟨fun j => w (s.orderIsoOfFin rfl j), Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i ∈ s
    · simp only [subsystemWordExtension, dite_eq_left hi, OrderIso.apply_symm_apply]
    · rw [subsystemWordExtension, dite_eq_right hi, hc i hi]
  · exact fun _ _ => rfl

/-- The overlap of the selected reduced states is the sum of products of global Pauli
trace features supported in the selected sites, scaled by `2⁻|s|`. -/
theorem subsystemTraceKernel_eq_pauli {n : ℕ} (s : Finset (Fin n)) (ρ σ : MState (Reg n)) :
    traceFeature (subsystemReducedState s ρ).M (subsystemReducedState s σ).M =
      (1 / 2 : ℝ) ^ s.card *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 4 =>
          (Finset.univ.filter fun i => w i ≠ 0) ⊆ s),
          traceFeature (pauliObs w) ρ.M * traceFeature (pauliObs w) σ.M := by
  rw [traceFeature_eq_pauli, weightedTraceKernel]
  simp_rw [subsystemTraceFeature_eq_global s, mul_assoc]
  rw [← Finset.mul_sum, sum_subsystemWordExtension s
    (fun w => traceFeature (pauliObs w) ρ.M * traceFeature (pauliObs w) σ.M)]

end
end QatlibQuantumMachineLearning.Papers.TraceQKernel23
