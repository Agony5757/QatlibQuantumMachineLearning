module

import QatlibQuantumMachineLearning.Papers.ExactTNN23.CouponBoundary
import QatlibQuantumMachineLearning.Papers.ExactTNN23.TrainingRisk
import QatlibQuantumMachineLearning.Papers.ExactTNN23.CopyObstruction
import QatlibQuantumMachineLearning.Papers.ExactTNN23.RefinedFlip
import QatlibQuantumMachineLearning.Papers.ExactTNN23.QuerySchedule
import QatlibQuantumMachineLearning.Papers.ExactTNN23.JuntaFilters

open Matrix Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.ExactTNN23
open Qatlib.Concepts.LchsSimulation.StaticLchs

example : MeasureProb
    (ApplyGate (tnnGate (fun (_ : Reg 1) => false)) (uniformExample (fun x : Reg 1 => x 0)))
    (labelOne (Reg 1)) = 1 / 2 := by
  rw [tnn_bitstring_error_probability]
  have hcard : (tnnErrors (fun x : Reg 1 => x 0) (fun _ => false)).card = 1 := by decide
  rw [hcard]
  norm_num

example {n : ℕ} (c h : Reg n → Bool) (hne : h ≠ c) :
    sweepMiss c h (angleCap (minAngle n)) 5 ≤ 1 / 20 :=
  tnn_false_stop_95 c h hne (tnn_cap_minimizes n) le_rfl

example (c h : Reg 1 → Bool) :
    trainingRisk c (angleCap (minAngle 1)) 8 (scanBudget 1) h ≤ 1 / 20 :=
  tnn_training_95 c h (tnn_cap_minimizes 1) (by decide)

example (n : ℕ) :
    (∑ m ∈ Finset.range 4, 5 * preparedInputQueries (preparedAAWord (graphSeed n) m)) = 80 := by
  simpa using (tnn_sweep_preparations n 3 5)

example (V : Matrix (Bool × (Bool × Bool)) ((Fin 3 → Bool × Bool) × (Bool × Bool)) ℂ)
    (hV : Vᴴ * V = 1) :
    ¬ ∀ c : Bool → Bool, ∃ garbage : QState Bool,
      V *ᵥ TensorState (graphCopies c 3) (Ket (true, false)) =
        TensorState garbage (ApplyGate (exampleFlip c) (Ket (true, false))) :=
  tnn_no_exact_copy_flip 3 V hV

example (c : Reg 4 → Bool) :
    MeasureProb (refineRound c (opposite c) (Real.pi / 10) 2) ({true} ×ˢ labelOne (Reg 4)) <
      Real.sin (5 * Real.pi / 14) ^ 2 :=
  (refine_eq72_counterexample c).2.2

example : (∑ _ ∈ dyadicRounds (refineCap 8), (2 : ℕ) ^ 2) ≤ 44 :=
  (junta_scan_shots (n := 8) (by decide) 2).2

example : 64 ≤ ∑ m ∈ dyadicRounds (refineCap 8), m * 2 ^ 2 :=
  junta_scan_reflections 8 2

example (V : Matrix (Bool × ((Bool × Bool) × Bool))
    ((Fin 4 → (Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) ℂ)
    (hV : Vᴴ * V = 1) :
    ¬ ∀ c : Bool × Bool → Bool, isFirstJunta c → ∃ junk : QState Bool,
      V *ᵥ TensorState (graphCopies c 4) juntaProbe =
        TensorState junk (ApplyGate (exampleFlip c) juntaProbe) :=
  junta_no_exact_copy_flip 4 V hV

example (c : Finset (Fin 4) → Bool) (R : Finset (Fin 4)) (hR : R.card ≤ 2)
    (hdep : ∀ x, c x = c (x ∩ R)) (hzero : c ∅ = false) :
    ∃ P : Finset (Finset (Fin 4)), P.card < 4 ∧ ∀ x, monomialParity P x = c x := by
  obtain ⟨P, hP, _, hfit⟩ := positive_junta_principals c R 2 hR hdep hzero
  exact ⟨P, hP, hfit⟩

example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Unit) :
    p.expect (fun _ => (singletonCover (fun _ => 0) : ℝ)) ≠
      Fintype.card (Fin 1) * Real.log (Fintype.card (Fin 1)) :=
  (coupon_eq26_counterexample p (fun _ _ => 0)).2
