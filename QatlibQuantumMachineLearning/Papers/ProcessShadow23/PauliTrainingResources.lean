module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliThresholdLearning
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

/-! Counting the low-degree coefficients for the training resource bound. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

private theorem card_pauli_weight_eq_le (n weight : ℕ) :
    Fintype.card {p : Fin n → Fin 4 // pauliWeight p = weight} ≤ n.choose weight * 3^weight := by
  let Sites := ↥(Finset.univ.powersetCard weight : Finset (Finset (Fin n)))
  let W := {p : Fin n → Fin 4 // pauliWeight p = weight}
  let support (p : W) := (Finset.univ.filter fun i => p.val i ≠ 0)
  have hCard (p : W) : (support p).card = weight := p.property
  let index (p : W) : Sites := ⟨support p, Finset.mem_powersetCard_univ.mpr (hCard p)⟩
  let encode (p : W) : Σ s : Sites, s.val → Fin 3 :=
    ⟨index p, fun i => (p.val i).pred (Finset.mem_filter.mp i.property).2⟩
  let decode (data : Σ s : Sites, s.val → Fin 3) (i : Fin n) : Fin 4 :=
    if hi : i ∈ data.1.val then (data.2 ⟨i, hi⟩).succ else 0
  have hDecode (p : W) (i : Fin n) : decode (encode p) i = p.val i := by
    by_cases hp : p.val i = 0
    · have hout : i ∉ (encode p).1.val := by simp [encode, index, support, hp]
      simp [decode, hout, hp]
    · have hin : i ∈ (encode p).1.val := by simp [encode, index, support, hp]
      simp only [decode, dite_eq_left hin]
      exact Fin.succ_pred _ hp
  have hInj : Function.Injective encode := by
    intro p q he
    apply Subtype.ext
    funext i
    rw [← hDecode p i, he, hDecode q i]
  have count (s : Sites) : Fintype.card (s.val → Fin 3) = 3^weight := by
    have hc : s.val.card = weight := Finset.mem_powersetCard_univ.mp s.property
    simp [hc]
  have hSites : Fintype.card Sites = n.choose weight := by
    dsimp only [Sites]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    simp
  calc
    _ ≤ Fintype.card (Σ s : Sites, s.val → Fin 3) := Fintype.card_le_of_injective encode hInj
    _ = _ := by
      rw [Fintype.card_sigma]
      simp_rw [count]
      simp [hSites]

/-- Every possible low-degree feature is counted by the size of its support
and the three choices on that support. The bound also covers zero qubits
and degrees larger than the register. -/
theorem card_low_degree_pauli_le (n k : ℕ) :
    Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} ≤
      (k + 1) * (3 * max n 1)^k := by
  let L := {p : Fin n → Fin 4 // pauliWeight p ≤ k}
  let W := fun j : Fin (k + 1) => {p : Fin n → Fin 4 // pauliWeight p = j.val}
  let encode (p : L) : Σ j : Fin (k + 1), W j :=
    ⟨⟨pauliWeight p.val, Nat.lt_succ_of_le p.property⟩, ⟨p.val, rfl⟩⟩
  have hInj : Function.Injective encode := by
    intro p q h
    exact Subtype.ext (congrArg (fun s : Σ j : Fin (k + 1), W j => s.2.val) h)
  calc
    _ ≤ Fintype.card (Σ j : Fin (k + 1), W j) := Fintype.card_le_of_injective encode hInj
    _ = ∑ j, Fintype.card (W j) := Fintype.card_sigma
    _ ≤ ∑ j : Fin (k + 1), n.choose j.val * 3^j.val :=
      Finset.sum_le_sum (fun j _ => card_pauli_weight_eq_le n j.val)
    _ ≤ ∑ _j : Fin (k + 1), (3 * max n 1)^k := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ n^j.val * 3^j.val := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
        _ = (n * 3)^j.val := (mul_pow _ _ _).symm
        _ ≤ (3 * max n 1)^j.val := by
          apply Nat.pow_le_pow_left
          rw [mul_comm n 3]
          exact Nat.mul_le_mul_left _ (le_max_left _ _)
        _ ≤ (3 * max n 1)^k :=
          pow_le_pow_right₀ (by omega) (Nat.le_of_lt_succ j.isLt)
    _ = _ := by simp

/-- A sufficient sample count for the shared stabilizer queries of one
output observable. The logarithm counts all low-degree feature failures,
and the denominator is governed by the accuracy left after oracle error. -/
theorem pauli_training_failure_bound_le (n k samples : ℕ) (accuracy τ δ : ℝ) (hδ : 0 < δ)
    (hSamples : Real.log (2 * ((k+1) * (3 * max n 1)^k : ℕ) / δ) ≤
      (samples : ℝ) * (accuracy - τ)^2 / 2) :
    (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) *
      (2 * Real.exp (-(samples : ℝ) * (accuracy - τ)^2 / 2)) ≤ δ := by
  let count : ℝ := ((k+1) * (3 * max n 1)^k : ℕ)
  have hcNat : 0 < (k+1) * (3 * max n 1)^k := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hc : 0 < count := by
    change 0 < ((((k+1) * (3 * max n 1)^k : ℕ)) : ℝ)
    exact_mod_cast hcNat
  have hArg : 0 < 2 * count / δ := by positivity
  have hCount : (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) ≤ count := by
    change _ ≤ ((((k+1) * (3 * max n 1)^k : ℕ)) : ℝ)
    exact_mod_cast card_low_degree_pauli_le n k
  change Real.log (2 * count / δ) ≤ (samples : ℝ) * (accuracy - τ)^2 / 2 at hSamples
  have hExp : Real.exp (-(samples : ℝ) * (accuracy - τ)^2 / 2) ≤
      Real.exp (-Real.log (2 * count / δ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ count * (2 * Real.exp (-(samples : ℝ) * (accuracy - τ)^2 / 2)) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ ≤ count * (2 * Real.exp (-Real.log (2 * count / δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) hc.le
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log hArg]
      field_simp

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
