/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMachineLearning.Papers.AnnealingDNN15.MainResults.CoefficientMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The square Chimera layout and the four-gauge sampling schedule

[AdachiHenderson2015], §§3.2.2–3.2.3 and §4. Each square-grid cell contains
four vertical and four horizontal qubits. A visible vertical chain and a hidden
horizontal chain meet in a unique intra-cell coupler. Figure 5 alternates the two
orientation masks between adjacent cells. Reindexing physical signs together with
all programmed fields and couplers preserves the ideal Ising target.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AnnealingDNN15.MainResults

open scoped BigOperators

/-- A chain is given by its column or row and a lane in the cell. -/
abbrev GridChain (side : ℕ) := Fin side × Fin 4

/-- A physical site has a cell coordinate and one of four vertical or four horizontal lanes. -/
abbrev GridSite (side : ℕ) := Fin side × Fin side × (Fin 4 ⊕ Fin 4)

/-- A physical cross-chain coupler has a cell, one vertical lane and one horizontal lane. -/
abbrev GridCoupler (side : ℕ) := Fin side × Fin side × Fin 4 × Fin 4

/-- Each logical visible–hidden pair determines its unique physical crossing. -/
def gridCrossing (side : ℕ) : (GridChain side × GridChain side) ≃ GridCoupler side where
  toFun p := (p.2.1,p.1.1,p.1.2,p.2.2)
  invFun p := ((p.2.1,p.2.2.1),(p.1,p.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Counts of sites, chains per orientation, and available cross-chain couplers. -/
theorem square_grid_resources (side : ℕ) :
    Fintype.card (GridSite side) = 8*side^2 ∧ Fintype.card (GridChain side) = 4*side ∧
      Fintype.card (GridCoupler side) = (4*side)^2 := by
  refine ⟨?_,?_,?_⟩ <;> simp only [GridSite,GridChain,GridCoupler,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin] <;> ring

/-- A 16-by-16 cell square provides the stated ideal 2048-qubit extension and
a separate crossing for each of the 64-by-64 logical pairs. -/
theorem extended_grid_resources :
    Fintype.card (GridSite 16) = 2048 ∧ Fintype.card (GridChain 16) = 64 ∧
      Fintype.card (GridCoupler 16) = 4096 := by
  exact square_grid_resources 16

/-- The four gauge programs, in the source order I, G, −G, −I. -/
abbrev SampleGauge := Fin 4

/-- At the first cell the horizontal lanes flip, and the flipped orientation alternates
between cells in the checkerboard. -/
def checkerFlip {side : ℕ} (site : GridSite side) : Bool :=
  match site.2.2 with
  | .inl _ => decide ((site.1.val+site.2.1.val)%2 = 1)
  | .inr _ => decide ((site.1.val+site.2.1.val)%2 = 0)

/-- The four masks are identity, the checkerboard, its complement, and all sites. -/
def SampleGauge.mask {side : ℕ} (g : SampleGauge) (q : GridSite side) : Bool :=
  ![false,checkerFlip q,!(checkerFlip q),true] g

/-- The checkerboard flips exactly one endpoint of every within-cell visible–hidden edge. -/
theorem opposite_crossing_masks {side : ℕ} (r c : Fin side) (u v : Fin 4) :
    checkerFlip (r,c,Sum.inl u) ≠ checkerFlip (r,c,Sum.inr v) := by
  have h : (r.val+c.val)%2 = 0 ∨ (r.val+c.val)%2 = 1 := by omega
  rcases h with h | h <;> simp [checkerFlip,h]

/-- Neighboring cell sums have opposite parity flags for either choice of parity. -/
private theorem adjacent_parity_flags (s t parity : ℕ) (h : t = s + 1) (hp : parity < 2) :
    decide (s % 2 = parity) ≠ decide (t % 2 = parity) := by
  by_cases hs : s % 2 = parity
  · have ht : t % 2 ≠ parity := by omega
    simp [hs, ht]
  · have ht : t % 2 = parity := by omega
    simp [hs, ht]

/-- Along a visible chain, the checkerboard flips exactly one endpoint of each
vertical link between consecutive cells. Its gauge-transformed coupling changes sign. -/
theorem opposite_vertical_chain_masks {side : ℕ} (r r' c : Fin side) (lane : Fin 4)
    (h : r'.val = r.val + 1) :
    checkerFlip (r, c, Sum.inl lane) ≠ checkerFlip (r', c, Sum.inl lane) := by
  exact adjacent_parity_flags (r.val + c.val) (r'.val + c.val) 1 (by omega) (by decide)

/-- Along a hidden chain, the checkerboard flips exactly one endpoint of each
horizontal link between consecutive cells. Its gauge-transformed coupling changes sign. -/
theorem opposite_horizontal_chain_masks {side : ℕ} (r c c' : Fin side) (lane : Fin 4)
    (h : c'.val = c.val + 1) :
    checkerFlip (r, c, Sum.inr lane) ≠ checkerFlip (r, c', Sum.inr lane) := by
  exact adjacent_parity_flags (r.val + c.val) (r.val + c'.val) 0 (by omega) (by decide)

/-- Reprogram all Ising fields and pair terms along with the spins. Every term in the
ideal Hamiltonian keeps exactly the same energy under any selected spin-flip mask. -/
theorem gauge_preserves_energy {I : Type*} [Fintype I] (mask x : I → Bool) (h : I → ℝ)
    (edges : Finset (I × I)) (J : I × I → ℝ) :
    let s (i : I) := if mask i then (-1 : ℝ) else 1
    let y (i : I) := Bool.xor (x i) (mask i)
    (-(∑ i, s i * h i * rbmSpin (y i)) -
      (∑ e ∈ edges, (s e.1 * s e.2 * J e) * rbmSpin (y e.1) * rbmSpin (y e.2))) =
    (-(∑ i, h i * rbmSpin (x i)) - (∑ e ∈ edges, J e * rbmSpin (x e.1) * rbmSpin (x e.2))) := by
  dsimp only
  let s (i : I) : ℝ := if mask i then -1 else 1
  let y (i : I) := rbmSpin (Bool.xor (x i) (mask i))
  have undo (i : I) : s i * y i = rbmSpin (x i) := by
    cases hm : mask i <;> cases hx : x i <;>
      norm_num [s,y,hm,hx,rbmSpin,Qatlib.Papers.AnnealingDNN15.MainResults.RbmEnergy.bitVal]
  have sf (i : I) : s i * h i * y i = h i * rbmSpin (x i) := by
    rw [←undo i]; ring
  have jf (e : I × I) : s e.1 * s e.2 * J e * y e.1 * y e.2 =
      J e * rbmSpin (x e.1) * rbmSpin (x e.2) := by
    rw [←undo e.1,←undo e.2]; ring
  change -(∑ i, s i * h i * y i) - (∑ e ∈ edges, s e.1 * s e.2 * J e * y e.1 * y e.2) = _
  simp_rw [sf,jf]

/-- The reported four programs with 100 anneals apiece generate 400 raw samples
per training iteration. Strict or majority filtering partitions that actual schedule. -/
theorem retained_and_rejected_samples (iters : ℕ) (keep : Fin iters × SampleGauge × Fin 100 → Bool) :
    (Finset.univ.filter (fun z => keep z = true)).card +
      (Finset.univ.filter (fun z => keep z ≠ true)).card = iters * 400 := by
  rw [Finset.card_filter_add_card_filter_not]
  simp [Fintype.card_prod,show Fintype.card SampleGauge = 4 by decide]

end Qatlib.Papers.AnnealingDNN15.MainResults
