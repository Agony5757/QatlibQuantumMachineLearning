/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMachineLearning.Papers.AnnealingDNN15.MainResults.CoefficientMap
public import QatlibQuantumMachineLearning.Papers.AnnealingDNN15.MainResults.EmbeddedIsing.SourceEmbeddedIsing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gibbs moments after strict chain selection

[AdachiHenderson2015], §3.2.2, Eqs. (19)–(22). A fully aligned physical
configuration has one logical bit per chain, even if the hardware has missing
ferromagnetic links. For admissible coefficient allocations the exact conditional
Gibbs law on these configurations pushes forward to the logical RBM Gibbs law.
This theorem concerns the target thermal law and the strictly accepted sector.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AnnealingDNN15.MainResults

open Qatlib.Papers.AnnealingDNN15.MainResults.RbmEnergy
open Qatlib.Papers.AnnealingDNN15.MainResults.EmbeddedIsing
open scoped BigOperators

/-- Each logical unit has a nonempty chain of physical bit readouts. -/
abbrev ChainSample (n m l : ℕ) :=
  (Fin n → Fin (l+1) → Bool) × (Fin m → Fin (l+1) → Bool)

variable {n m l : ℕ}

/-- Strict voting requires every replica to agree with its chain's first bit. -/
def ChainAligned (z : ChainSample n m l) : Prop :=
  (∀ i r, z.1 i r = z.1 i 0) ∧ ∀ j r, z.2 j r = z.2 j 0

/-- The physical readout of any aligned sample is its logical visible/hidden pair. -/
def chainReadout (z : ChainSample n m l) : RbmConfig n m :=
  (fun i => z.1 i 0,fun j => z.2 j 0)

/-- The strict sector is equivalent to the RBM's entire configuration set, with
one physical configuration per logical configuration. -/
def alignedEquiv (n m l : ℕ) : {z : ChainSample n m l // ChainAligned z} ≃ RbmConfig n m where
  toFun z := chainReadout z.val
  invFun x := ⟨(fun i _ => x.1 i, fun j _ => x.2 j),by constructor <;> intros <;> rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext (funext fun i => funext fun r => (z.property.1 i r).symm)
      (funext fun j => funext fun r => (z.property.2 j r).symm)
  right_inv _ := rfl

/-- The programmable fields, representative cross-chain couplers, and retained
ferromagnetic links of a physical embedding. -/
structure SpinLayout (n m l : ℕ) where
  visibleSite : Fin n → Fin (l+1) → ℝ
  hiddenSite : Fin m → Fin (l+1) → ℝ
  crossVisible : Fin n → Fin m → Fin (l+1)
  crossHidden : Fin n → Fin m → Fin (l+1)
  visibleLinks : Finset (Fin n × Fin (l+1) × Fin (l+1))
  hiddenLinks : Finset (Fin m × Fin (l+1) × Fin (l+1))

/-- The raw hardware energy: scale the RBM coefficients by inverse β and add
the ferromagnetic penalty on the listed links. -/
def embeddedEnergy (lay : SpinLayout n m l) (W : Fin n → Fin m → ℝ) (β J : ℝ)
    (z : ChainSample n m l) : ℝ :=
  (-(∑ i, ∑ r, lay.visibleSite i r * rbmSpin (z.1 i r)) -
    (∑ j, ∑ r, lay.hiddenSite j r * rbmSpin (z.2 j r)) -
    ∑ i, ∑ j, W i j/4 * rbmSpin (z.1 i (lay.crossVisible i j)) *
      rbmSpin (z.2 j (lay.crossHidden i j))) / β -
  J * ((∑ p ∈ lay.visibleLinks, rbmSpin (z.1 p.1 p.2.1) * rbmSpin (z.1 p.1 p.2.2)) +
       (∑ p ∈ lay.hiddenLinks, rbmSpin (z.2 p.1 p.2.1) * rbmSpin (z.2 p.1 p.2.2)))

private theorem spin_square (b : Bool) : rbmSpin b * rbmSpin b = 1 := by
  cases b <;> norm_num [rbmSpin,bitVal]

/-- On every accepted sample the dimensionless physical energy equals the RBM
energy plus a constant determined solely by the fields and the number of chain links. -/
theorem aligned_energy (lay : SpinLayout n m l) (b : Fin n → ℝ) (c : Fin m → ℝ)
    (W : Fin n → Fin m → ℝ) (β J : ℝ) (hβ : 0 < β)
    (hv : ∀ i, ∑ r, lay.visibleSite i r = visibleField b W i)
    (hh : ∀ j, ∑ r, lay.hiddenSite j r = hiddenField c W j)
    (z : ChainSample n m l) (hz : ChainAligned z) :
    β * embeddedEnergy lay W β J z = rbmConfigEnergy b c W (chainReadout z) -
      energyOffset b c W - β*J*(lay.visibleLinks.card + (lay.hiddenLinks.card : ℝ)) := by
  have hvl (p : Fin n × Fin (l+1) × Fin (l+1)) :
      rbmSpin (z.1 p.1 p.2.1) * rbmSpin (z.1 p.1 p.2.2) = 1 := by
    rw [hz.1 p.1 p.2.1,hz.1 p.1 p.2.2,spin_square]
  have hhl (p : Fin m × Fin (l+1) × Fin (l+1)) :
      rbmSpin (z.2 p.1 p.2.1) * rbmSpin (z.2 p.1 p.2.2) = 1 := by
    rw [hz.2 p.1 p.2.1,hz.2 p.1 p.2.2,spin_square]
  rw [←rbm_gibbs_exponent b c W (chainReadout z) β hβ]
  simp only [embeddedEnergy,hvl,hhl,Finset.sum_const,nsmul_eq_mul,mul_one,logicalSpinEnergy,chainReadout]
  have vis (i : Fin n) : (∑ r, lay.visibleSite i r * rbmSpin (z.1 i r)) =
      visibleField b W i * rbmSpin (z.1 i 0) := by
    rw [←hv,Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by rw [hz.1 i r]
  have hid (j : Fin m) : (∑ r, lay.hiddenSite j r * rbmSpin (z.2 j r)) =
      hiddenField c W j * rbmSpin (z.2 j 0) := by
    rw [←hh,Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by rw [hz.2 j r]
  simp_rw [vis,hid,hz.1 _ (lay.crossVisible _ _),hz.2 _ (lay.crossHidden _ _)]
  ring

/-- Reindexing the complete accepted physical ensemble gives the logical Gibbs
expectation for every observable (and hence the visible–hidden moments in Eq. (22)). -/
theorem strict_logical_expectation (lay : SpinLayout n m l) (b : Fin n → ℝ) (c : Fin m → ℝ)
    (W : Fin n → Fin m → ℝ) (β J : ℝ) (hβ : 0 < β)
    (hv : ∀ i, ∑ r, lay.visibleSite i r = visibleField b W i)
    (hh : ∀ j, ∑ r, lay.hiddenSite j r = hiddenField c W j) (f : RbmConfig n m → ℝ) :
    let A := {z : ChainSample n m l // ChainAligned z}
    @restrictedGibbsExpect A β (fun z => embeddedEnergy lay W β J z.val)
      (@Finset.univ A (Fintype.ofFinite A)) (fun z => f (chainReadout z.val)) =
      modelExpectation 1 (rbmConfigEnergy b c W) f := by
  classical
  let A := {z : ChainSample n m l // ChainAligned z}
  let := Fintype.ofFinite A
  let e := alignedEquiv n m l
  let K := Real.exp (energyOffset b c W + β*J*(lay.visibleLinks.card + (lay.hiddenLinks.card : ℝ)))
  have hweight (z : A) : boltzmannWeightAt β (embeddedEnergy lay W β J) z.val =
      K * boltzmannWeightAt 1 (rbmConfigEnergy b c W) (e z) := by
    unfold boltzmannWeightAt
    rw [aligned_energy lay b c W β J hβ hv hh z.val z.property,one_mul,←Real.exp_add]
    congr 1
    change _ = energyOffset b c W + _ + -(rbmConfigEnergy b c W (chainReadout z.val))
    ring
  dsimp only
  unfold restrictedGibbsExpect modelExpectation partitionFunction
  have hn := e.sum_comp (fun x => f x * boltzmannWeightAt 1 (rbmConfigEnergy b c W) x)
  have hd := e.sum_comp (boltzmannWeightAt 1 (rbmConfigEnergy b c W))
  change (∑ z : A, f (e z) * boltzmannWeightAt β (embeddedEnergy lay W β J) z.val) /
    (∑ z : A, boltzmannWeightAt β (embeddedEnergy lay W β J) z.val) = _
  simp_rw [hweight,mul_left_comm (f _) K,← Finset.mul_sum]
  rw [hn,hd,mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Equation (22) is exact for the visible–hidden bit moment of the strictly
accepted Gibbs ensemble with admissible physical coefficient allocations. -/
theorem strict_visible_hidden_moment (lay : SpinLayout n m l) (b : Fin n → ℝ) (c : Fin m → ℝ)
    (W : Fin n → Fin m → ℝ) (β J : ℝ) (hβ : 0 < β)
    (hv : ∀ i, ∑ r, lay.visibleSite i r = visibleField b W i)
    (hh : ∀ j, ∑ r, lay.hiddenSite j r = hiddenField c W j) (i : Fin n) (j : Fin m) :
    let A := {z : ChainSample n m l // ChainAligned z}
    @restrictedGibbsExpect A β (fun z => embeddedEnergy lay W β J z.val)
      (@Finset.univ A (Fintype.ofFinite A))
      (fun z => bitVal (z.val.1 i 0) * bitVal (z.val.2 j 0)) =
      modelExpectation 1 (rbmConfigEnergy b c W)
        (fun x => bitVal (x.1 i) * bitVal (x.2 j)) :=
  strict_logical_expectation lay b c W β J hβ hv hh (fun x => bitVal (x.1 i) * bitVal (x.2 j))

end Qatlib.Papers.AnnealingDNN15.MainResults
