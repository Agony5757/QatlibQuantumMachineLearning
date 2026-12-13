module

import QatlibQuantumMachineLearning.Papers.GuptaZiaQNN02.ThresholdAndEqualityCircuits

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.GuptaZiaQNN02

#check @lemma42_th_by_ec
#check @lemma43_et_by_weighted_tc
#check @lemma44_weight_sign_and_complement
#check @lemma45_nand_by_et
#check @theorem46_inner_product_error_bound
#check @theorem46_error_recurrence_step
#check @theorem412_repaired_complex_to_int_separation
#check @erratum_e001_theorem412_complex_mixing_witness

example {n : ℕ} (Δ : ℕ) (x : Fin n → Bool) :
    let level2 : Fin Δ → Bool := fun k =>
      decide ((∑ i : Fin n, bitZ (x i)) - (k.val : ℤ) ≠ 0)
    let level1 : Bool :=
      decide ((∑ k : Fin Δ, bitZ (level2 k)) - ((Δ : ℤ) - 1) ≠ 0)
    level1 = thGate (Δ : ℤ) x :=
  lemma42_th_by_ec Δ x

example {n : ℕ} (w : Fin n → ℤ) (x : Fin n → Bool) :
    let g1 := wthGate w 1 x
    let g2 := wthGate (fun i => -w i) 1 x
    decide ((1 : ℤ) ≤ bitZ g1 + bitZ g2) = etGate w x :=
  lemma43_et_by_weighted_tc w x

example (x₁ x₂ : Bool) : etGate ![1, 1, -2] ![x₁, x₂, true] = !(x₁ && x₂) :=
  lemma45_nand_by_et x₁ x₂

example (R I M : ℤ) (hM : 0 < M) (hR : |R| < M) :
    (R + M * I = 0) ↔ (R = 0 ∧ I = 0) :=
  theorem412_repaired_complex_to_int_separation R I M hM hR

example :
    let s : ℕ := 4
    let p : ℕ := 1
    let M_printed : ℤ := 2 ^ (2 + p)
    let M_repaired : ℤ := 2 ^ (s + p + 1)
    let R : ℤ := 8
    let I : ℤ := -1
    (R ≤ (2 ^ s : ℤ) * (2 ^ p : ℤ)) ∧
    (R ≠ 0 ∧ I ≠ 0 ∧ R + M_printed * I = 0) ∧
    ((2 ^ s : ℤ) * (2 ^ p : ℤ) < M_repaired ∧ R + M_repaired * I ≠ 0) :=
  erratum_e001_theorem412_complex_mixing_witness
