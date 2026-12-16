/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMachineLearning.Papers.AnnealingDNN15.MainResults.RbmEnergy.SourceRbmEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The RBM-to-Ising coefficient map

[AdachiHenderson2015], Eqs. (2), (17)–(20). Using the sign of the
negative-log Boltzmann energy in Eq. (2), the change x=(S+1)/2 contributes
one quarter of each visible–hidden coupling to each endpoint's field and
one quarter to its spin–spin coupling. A constant is independent of the word.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AnnealingDNN15.MainResults

open Qatlib.Papers.AnnealingDNN15.MainResults.RbmEnergy
open scoped BigOperators

variable {n m : ℕ}

/-- The visible field after changing all logical coordinates from bits to spins. -/
def visibleField (b : Fin n → ℝ) (W : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  b i / 2 + ∑ j, W i j / 4

/-- The hidden field includes the column sum of the interaction matrix. -/
def hiddenField (c : Fin m → ℝ) (W : Fin n → Fin m → ℝ) (j : Fin m) : ℝ :=
  c j / 2 + ∑ i, W i j / 4

/-- The configuration-independent change of the energy zero. -/
def energyOffset (b : Fin n → ℝ) (c : Fin m → ℝ) (W : Fin n → Fin m → ℝ) : ℝ :=
  -(∑ i, b i/2) - (∑ j, c j/2) - ∑ i, ∑ j, W i j/4

/-- The logical spin Hamiltonian with the corrected sign convention of Eq. (2). -/
def logicalSpinEnergy (b : Fin n → ℝ) (c : Fin m → ℝ) (W : Fin n → Fin m → ℝ)
    (v : Fin n → ℝ) (h : Fin m → ℝ) : ℝ :=
  -(∑ i, visibleField b W i * v i) - (∑ j, hiddenField c W j * h j) -
    ∑ i, ∑ j, W i j / 4 * v i * h j

/-- Expanding the actual RBM bias and interaction matrices under x=(S+1)/2
gives the compiled Ising fields, couplings and additive constant in every dimension. -/
theorem rbm_spin_coefficients (b : Fin n → ℝ) (c : Fin m → ℝ) (W : Fin n → Fin m → ℝ)
    (v : Fin n → ℝ) (h : Fin m → ℝ) :
    rbmEnergy b c W (fun i => (v i+1)/2) (fun j => (h j+1)/2) =
      logicalSpinEnergy b c W v h + energyOffset b c W := by
  have vis (i) : b i * ((v i+1)/2) = b i/2 * v i + b i/2 := by ring
  have hid (j) : c j * ((h j+1)/2) = c j/2 * h j + c j/2 := by ring
  have int (i j) : W i j * ((v i+1)/2) * ((h j+1)/2) =
      W i j/4 * v i * h j + W i j/4 * v i + W i j/4 * h j + W i j/4 := by ring
  simp only [rbmEnergy,logicalSpinEnergy,energyOffset,visibleField,hiddenField,
    vis,hid,int,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun (j : Fin m) (i : Fin n) => W i j/4 * h j)]
  ring

/-- The spin sign associated to a Boolean qubit under Eq. (19). -/
def rbmSpin (x : Bool) : ℝ := 2 * bitVal x - 1

/-- At inverse effective temperature β>0 the hardware fields and couplings are
divided by β. The exponent of the Gibbs weight then reproduces Eq. (2) up to
the same constant on every logical configuration. -/
theorem rbm_gibbs_exponent (b : Fin n → ℝ) (c : Fin m → ℝ) (W : Fin n → Fin m → ℝ)
    (x : RbmConfig n m) (β : ℝ) (hβ : 0 < β) :
    β * (logicalSpinEnergy b c W (fun i => rbmSpin (x.1 i)) (fun j => rbmSpin (x.2 j))/β) =
      rbmConfigEnergy b c W x - energyOffset b c W := by
  have h := rbm_spin_coefficients b c W (fun i => rbmSpin (x.1 i)) (fun j => rbmSpin (x.2 j))
  have hb (t : Bool) : (rbmSpin t+1)/2 = bitVal t := by unfold rbmSpin; ring
  simp only [hb] at h
  rw [mul_div_cancel₀ _ hβ.ne']
  unfold rbmConfigEnergy
  linarith

end Qatlib.Papers.AnnealingDNN15.MainResults
