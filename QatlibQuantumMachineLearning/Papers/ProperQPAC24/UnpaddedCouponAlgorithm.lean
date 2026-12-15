module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 3 Unpadded Quantum Coupon Collector (Algorithm 1 & Theorem 1.2)

Formalizes Section 3.1 (Algorithm 1, both classical and quantum branches), Section 3.2 (exact
projective measurement mechanics, 1-step quantum Markov kernel `algorithm1StepProb`, iterated
`ℓ`-step distribution `algorithm1Dist`, conditional expectation contraction Eq. (3.1), and
Markov's inequality), and Theorem 1.2 of Nayak and Sinha ("Proper versus Improper Quantum PAC
Learning", arXiv:2403.03295v1, pp. 3 and 8–12).

Also formalizes confirmed erratum `e003` directly on `algorithm1Dist`: the p. 12 exponential step
`(3m ln m - c(n - 3m))/n ≤ 1 - c` requires `3m ln(e m / δ) ≤ n` rather than `3m ln(e m) ≤ n`.
For `n = 3, k = 2, S = {0, 1}, m = 1, δ = 1/1000`, all printed hypotheses of Theorem 1.2 hold and
`k ln m + k ln(e/δ) < 16`, yet the actual 16-step failure probability of Algorithm 1 strictly
exceeds `δ` (being at least `(2/3)^16 > 1/1000`). Both exact repaired forms of Theorem 1.2 are
proved end-to-end on `algorithm1Dist` and on the computational-basis classical branch.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-! ## Uniform subset states and projective measurements in Algorithm 1 -/

/-- Uniform superposition `|ψ_A⟩ = |A|^{-1/2} ∑_{x ∈ A} |x⟩` on `Fin n`. -/
def subsetState {n : ℕ} (A : Finset (Fin n)) : QState (Fin n) :=
  fun x => if x ∈ A then ((Real.sqrt (A.card : ℝ))⁻¹ : ℂ) else 0

/-- `subsetState A` is normalized for every nonempty subset `A ⊆ Fin n`. -/
theorem subsetState_normalized {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) :
    Normalized (subsetState A) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  change ∑ x : Fin n, ‖subsetState A x‖ ^ 2 = 1
  have hterm (x : Fin n) : ‖subsetState A x‖ ^ 2 = if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
    by_cases hx : x ∈ A
    · simp [subsetState, hx, norm_inv, Complex.norm_real, Real.sq_sqrt hpos.le]
    · simp [subsetState, hx]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Orthogonal projector `Π_G` onto `span{|x⟩ : x ∈ G}` (Algorithm 1, Step 11). -/
def subsetProjector {n : ℕ} (G : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun x => if x ∈ G then (1 : ℂ) else 0

/-- Measurement 1 (Steps 11–12): exact Born probabilities of outcomes `a = 0` (`Π_G`) and
`a = 1` (`I - Π_G`) on `|ψ_S⟩`. -/
theorem algorithm1_meas1_probs {n : ℕ} {S G : Finset (Fin n)} (hS : S.Nonempty) :
    let j := (S ∩ G).card
    let k := S.card
    (∑ x : Fin n, ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 = (j : ℝ) / (k : ℝ)) ∧
    (∑ x : Fin n, ‖ApplyGate (1 - subsetProjector G) (subsetState S) x‖ ^ 2 =
      ((k - j : ℕ) : ℝ) / (k : ℝ)) := by
  intro j k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hS.card_pos
  constructor
  · have hterm (x : Fin n) :
        ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 =
          if x ∈ S ∩ G then (k : ℝ)⁻¹ else 0 := by
      dsimp [ApplyGate, subsetProjector]
      rw [Matrix.mulVec_diagonal]
      by_cases hxS : x ∈ S <;> by_cases hxG : x ∈ G <;>
        simp [subsetState, hxS, hxG, norm_inv, Complex.norm_real, k, Real.sq_sqrt hk_pos.le]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
    rfl
  · have hterm (x : Fin n) :
        ‖ApplyGate (1 - subsetProjector G) (subsetState S) x‖ ^ 2 =
          if x ∈ S \ G then (k : ℝ)⁻¹ else 0 := by
      dsimp [ApplyGate, subsetProjector]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply]
      rw [Matrix.mulVec_diagonal]
      by_cases hxS : x ∈ S <;> by_cases hxG : x ∈ G <;>
        simp [subsetState, hxS, hxG, norm_inv, Complex.norm_real, k, Real.sq_sqrt hk_pos.le]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
    have hcard : (S \ G).card = k - j := by
      have h := Finset.card_sdiff_add_card_inter S G
      omega
    rw [hcard]

/-- Measurement 2 (Steps 17–21): on the residual state `|ψ_{S ∩ U}⟩` (where `U = univ \ G`),
let `A = S ∩ U` (`|A| = k - j > 0`) and `C = U \ S` (`|C| = l`), so `U = A ∪ C` disjointly
with `|U| = (k - j) + l`. Then:
1. `⟨ψ_U | ψ_A⟩ = √(|A| / |U|)`;
2. The unnormalized residual state `v = (I - |ψ_U⟩⟨ψ_U|) |ψ_A⟩` has mass `|C|² / |U|²` on `A`
   (rogue coupon added, `J → J + 1`), mass `|A| * |C| / |U|²` on `C` (fresh complement coupon
   collected, `L → L - 1`), and vanishes outside `U`. -/
theorem algorithm1_meas2_branch_masses {n : ℕ} {S G : Finset (Fin n)}
    (hSU : (S ∩ (Finset.univ \ G)).Nonempty) :
    let U := Finset.univ \ G
    let A := S ∩ U
    let C := U \ S
    let v : QState (Fin n) := ApplyGate (1 - outerProduct (subsetState U)) (subsetState A)
    Inner (subsetState U) (subsetState A) = ((Real.sqrt ((A.card : ℝ) / (U.card : ℝ))) : ℂ) ∧
    (∑ x ∈ A, ‖v x‖ ^ 2 = (C.card : ℝ) ^ 2 / (U.card : ℝ) ^ 2) ∧
    (∑ x ∈ C, ‖v x‖ ^ 2 = (A.card : ℝ) * (C.card : ℝ) / (U.card : ℝ) ^ 2) ∧
    (∀ x : Fin n, x ∉ U → v x = 0) := by
  intro U A C v
  have hAU : A ⊆ U := Finset.inter_subset_right
  have hCU : C ⊆ U := Finset.sdiff_subset
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hSU.card_pos
  have hU_nonempty : U.Nonempty := hSU.mono hAU
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_nonempty.card_pos
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_inter.mp hxA).1
  have hunion : A ∪ C = U := by
    ext x
    simp only [A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hxS : x ∈ S <;> tauto
  have hcard_sum : (A.card : ℝ) + (C.card : ℝ) = (U.card : ℝ) := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h
    exact_mod_cast h.symm
  have hinner : Inner (subsetState U) (subsetState A) =
      ((Real.sqrt ((A.card : ℝ) / (U.card : ℝ))) : ℂ) := by
    simp only [inner_apply, subsetState]
    have hterm (x : Fin n) :
        (starRingEnd ℂ) (if x ∈ U then ((Real.sqrt (U.card : ℝ))⁻¹ : ℂ) else 0) *
          (if x ∈ A then ((Real.sqrt (A.card : ℝ))⁻¹ : ℂ) else 0) =
          if x ∈ A then ((Real.sqrt (U.card : ℝ))⁻¹ : ℂ) * ((Real.sqrt (A.card : ℝ))⁻¹ : ℂ) else 0 := by
      by_cases hxA : x ∈ A
      · have hxU : x ∈ U := hAU hxA
        simp [hxA, hxU, Complex.conj_ofReal]
      · simp [hxA]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_div hA_pos.le]
    congr 1
    have hsqA : (A.card : ℝ) * (Real.sqrt (A.card : ℝ))⁻¹ = Real.sqrt (A.card : ℝ) := by
      have hne : Real.sqrt (A.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      field_simp [hne]
      exact (Real.sq_sqrt hA_pos.le).symm
    calc (A.card : ℝ) * ((Real.sqrt (U.card : ℝ))⁻¹ * (Real.sqrt (A.card : ℝ))⁻¹)
        = ((A.card : ℝ) * (Real.sqrt (A.card : ℝ))⁻¹) * (Real.sqrt (U.card : ℝ))⁻¹ := by ring
      _ = Real.sqrt (A.card : ℝ) / Real.sqrt (U.card : ℝ) := by rw [hsqA, div_eq_mul_inv]
  have hv_apply (x : Fin n) :
      v x = subsetState A x - Inner (subsetState U) (subsetState A) * subsetState U x := by
    dsimp [v, ApplyGate]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, outerProduct_mulVec]
    rfl
  have hprod_in_U :
      ((Real.sqrt ((A.card : ℝ) / (U.card : ℝ))) : ℂ) * ((Real.sqrt (U.card : ℝ))⁻¹ : ℂ) =
        ((Real.sqrt (A.card : ℝ) / (U.card : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Real.sqrt_div hA_pos.le]
    congr 1
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hU_pos.le, div_eq_mul_inv]
  refine ⟨hinner, ?_, ?_, ?_⟩
  · have hterm (x : Fin n) (hx : x ∈ A) :
        ‖v x‖ ^ 2 = ((C.card : ℝ) / ((U.card : ℝ) * Real.sqrt (A.card : ℝ))) ^ 2 := by
      have hxU : x ∈ U := hAU hx
      rw [hv_apply, hinner]
      simp only [subsetState, hx, hxU, ↓reduceIte]
      rw [hprod_in_U, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      congr 1
      have hsqA_ne : Real.sqrt (A.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      field_simp [hU_pos.ne', hsqA_ne]
      rw [Real.sq_sqrt hA_pos.le]
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_pow, mul_pow,
      Real.sq_sqrt hA_pos.le]
    field_simp [hA_pos.ne', hU_pos.ne']
  · have hterm (x : Fin n) (hx : x ∈ C) :
        ‖v x‖ ^ 2 = (A.card : ℝ) / (U.card : ℝ) ^ 2 := by
      have hxU : x ∈ U := hCU hx
      have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hx
      rw [hv_apply, hinner]
      simp only [subsetState, hxA, hxU, ↓reduceIte, zero_sub, norm_neg]
      rw [hprod_in_U, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hA_pos.le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro x hxU
    have hxA : x ∉ A := fun hx => hxU (hAU hx)
    rw [hv_apply]
    simp [subsetState, hxA, hxU]

/-! ## Random walk contraction (Section 3.2, Eq. (3.1)) -/

/-- Exact 1-step conditional expectation `E[K_{t+1} | J_t = j, L_t = l]` of the symmetric
difference `K_t = J_t + L_t` in Algorithm 1 (Section 3.2, p. 12). -/
def stepExpectedK (k j l : ℕ) : ℝ :=
  if j = k ∧ l = 0 then (k : ℝ) - 1
  else
    let r : ℝ := (j : ℝ) + (l : ℝ)
    let kj : ℝ := ((k - j : ℕ) : ℝ)
    let denom : ℝ := kj + (l : ℝ)
    r + kj * (l : ℝ) ^ 2 / ((k : ℝ) * denom ^ 2) - (j : ℝ) / (k : ℝ) -
      kj ^ 2 * (l : ℝ) / ((k : ℝ) * denom ^ 2)

/-- Section 3.2 key contraction inequality (p. 12): for all `1 ≤ k < n`, `m = n - k`,
`0 ≤ j ≤ k`, and `0 ≤ l ≤ m`,
`E[K_{t+1} | J_t = j, L_t = l] ≤ (j + l) * (1 - (1 / k) * (1 - 3 m / n))`. -/
theorem stepExpectedK_le {n k j l : ℕ} (hk : 0 < k) (hkn : k < n)
    (hjk : j ≤ k) (hlm : l ≤ n - k) :
    stepExpectedK k j l ≤
      ((j : ℝ) + (l : ℝ)) * (1 - (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hkn.le]
  have hkj_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjk]
  unfold stepExpectedK
  split_ifs with htop
  · rcases htop with ⟨hj_eq, hl_eq⟩
    rw [hj_eq, hl_eq]
    simp only [Nat.cast_zero, add_zero]
    have h1 : 0 ≤ 3 * ((n - k : ℕ) : ℝ) / (n : ℝ) := by positivity
    have h2 : (k : ℝ) * (1 - 1 / (k : ℝ)) = (k : ℝ) - 1 := by field_simp [hk_pos.ne']
    have h3 : (k : ℝ) * (1 - 1 / (k : ℝ)) ≤
        (k : ℝ) * (1 - (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
      have : (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (k : ℝ) := by
        nlinarith [div_pos one_pos hk_pos]
      nlinarith
    linarith
  · by_cases hl0 : l = 0
    · subst hl0
      simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, sub_zero]
      have h1 : 0 ≤ 3 * ((n - k : ℕ) : ℝ) / (n : ℝ) := by positivity
      have h2 : (j : ℝ) - (j : ℝ) / (k : ℝ) = (j : ℝ) * (1 - 1 / (k : ℝ)) := by ring
      have h3 : (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (k : ℝ) := by
        nlinarith [div_pos one_pos hk_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0)
      have hkj_nonneg : (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hd_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) + (l : ℝ) := by linarith
      have hr_pos : (0 : ℝ) < (j : ℝ) + (l : ℝ) := by positivity
      have hident :
          ((j : ℝ) + (l : ℝ)) + ((k - j : ℕ) : ℝ) * (l : ℝ) ^ 2 / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ)) ^ 2) -
              (j : ℝ) / (k : ℝ) - ((k - j : ℕ) : ℝ) ^ 2 * (l : ℝ) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ)) ^ 2) =
            ((j : ℝ) + (l : ℝ)) * (1 - 1 / (k : ℝ)) +
              (l : ℝ) ^ 2 * (3 * ((k - j : ℕ) : ℝ) + (l : ℝ)) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ)) ^ 2) := by
        field_simp [hk_pos.ne', hd_pos.ne']
        ring
      rw [hident]
      have hstep1 :
          (l : ℝ) ^ 2 * (3 * ((k - j : ℕ) : ℝ) + (l : ℝ)) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ)) ^ 2) ≤
            3 * (l : ℝ) ^ 2 / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 3 * ((k - j : ℕ) : ℝ) + (l : ℝ) ≤ 3 * (((k - j : ℕ) : ℝ) + (l : ℝ)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h3
          (show (0 : ℝ) ≤ (l : ℝ) ^ 2 * ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ))) by positivity)
        linarith
      have hquad : ((k : ℝ) + (l : ℝ)) * (l : ℝ) ≤ (((k - j : ℕ) : ℝ) + (l : ℝ)) * ((j : ℝ) + (l : ℝ)) := by
        rw [hkj_cast]
        have hdiff : ((k : ℝ) - (j : ℝ) + (l : ℝ)) * ((j : ℝ) + (l : ℝ)) - ((k : ℝ) + (l : ℝ)) * (l : ℝ) =
            (j : ℝ) * ((k : ℝ) - (j : ℝ)) := by ring
        have hj_le_R : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
        have : 0 ≤ (j : ℝ) * ((k : ℝ) - (j : ℝ)) := mul_nonneg (Nat.cast_nonneg j) (by linarith)
        linarith
      have hratio : (l : ℝ) / ((k : ℝ) + (l : ℝ)) ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos, hm_cast]
        have hl_le : (l : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (l : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hlm
          linarith
        nlinarith
      have hfrac_le :
          (l : ℝ) ^ 2 / ((((k - j : ℕ) : ℝ) + (l : ℝ)) * ((j : ℝ) + (l : ℝ))) ≤
            ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        have h1 :
            (l : ℝ) ^ 2 / ((((k - j : ℕ) : ℝ) + (l : ℝ)) * ((j : ℝ) + (l : ℝ))) ≤
              (l : ℝ) ^ 2 / (((k : ℝ) + (l : ℝ)) * (l : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hquad
        have h2 : (l : ℝ) ^ 2 / (((k : ℝ) + (l : ℝ)) * (l : ℝ)) = (l : ℝ) / ((k : ℝ) + (l : ℝ)) := by
          field_simp [hl_pos.ne', (show (k : ℝ) + (l : ℝ) ≠ 0 by positivity)]
        linarith
      have hstep2 :
          3 * (l : ℝ) ^ 2 / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ))) ≤
            ((j : ℝ) + (l : ℝ)) * ((1 / (k : ℝ)) * (3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
        have hrewrite :
            3 * (l : ℝ) ^ 2 / ((k : ℝ) * (((k - j : ℕ) : ℝ) + (l : ℝ))) =
              ((j : ℝ) + (l : ℝ)) * ((3 / (k : ℝ)) *
                ((l : ℝ) ^ 2 / ((((k - j : ℕ) : ℝ) + (l : ℝ)) * ((j : ℝ) + (l : ℝ))))) := by
          field_simp [hk_pos.ne', hd_pos.ne', hr_pos.ne']
        rw [hrewrite]
        have hmul := mul_le_mul_of_nonneg_left hfrac_le (show (0 : ℝ) ≤ 3 / (k : ℝ) by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul hr_pos.le
        refine hmul2.trans_eq ?_
        ring
      have hrhs :
          ((j : ℝ) + (l : ℝ)) * (1 - (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) =
            ((j : ℝ) + (l : ℝ)) * (1 - 1 / (k : ℝ)) +
              ((j : ℝ) + (l : ℝ)) * ((1 / (k : ℝ)) * (3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by ring
      linarith

/-- Induction for Eq. (3.1): if `E[K_0] = m` and `E[K_{t+1}] ≤ E[K_t] * (1 - (1/k)(1 - 3m/n))`
with nonnegative factor `1 - (1/k)(1 - 3m/n)`, then
`E[K_t] ≤ m * (1 - (1/k)(1 - 3m/n))^t ≤ m * exp(-(t/k) * (1 - 3m/n))`. -/
theorem eq3_1_expected_K_bound {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (EK : ℕ → ℝ) (hEK0 : EK 0 = ((n - k : ℕ) : ℝ))
    (hstep : ∀ t, EK (t + 1) ≤
      EK t * (1 - (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))))
    (h3m : 3 * ((n - k : ℕ) : ℝ) ≤ (n : ℝ)) (t : ℕ) :
    EK t ≤ ((n - k : ℕ) : ℝ) * (1 - (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) ^ t ∧
    EK t ≤ ((n - k : ℕ) : ℝ) *
      Real.exp (-((t : ℝ) / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_nonneg : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  set α : ℝ := 1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ)
  have hα0 : 0 ≤ α := by
    dsimp [α]
    have : 3 * ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr h3m
    linarith
  have hα1 : α ≤ 1 := by
    dsimp [α]
    have : 0 ≤ 3 * ((n - k : ℕ) : ℝ) / (n : ℝ) := by positivity
    linarith
  have hfac_nonneg : 0 ≤ 1 - (1 / (k : ℝ)) * α := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h1k : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
    nlinarith
  have hpow : EK t ≤ ((n - k : ℕ) : ℝ) * (1 - (1 / (k : ℝ)) * α) ^ t := by
    induction t with
    | zero => simp [hEK0]
    | succ t ih =>
      calc EK (t + 1)
          ≤ EK t * (1 - (1 / (k : ℝ)) * α) := hstep t
        _ ≤ (((n - k : ℕ) : ℝ) * (1 - (1 / (k : ℝ)) * α) ^ t) * (1 - (1 / (k : ℝ)) * α) :=
            mul_le_mul_of_nonneg_right ih hfac_nonneg
        _ = ((n - k : ℕ) : ℝ) * (1 - (1 / (k : ℝ)) * α) ^ (t + 1) := by rw [pow_succ]; ring
  refine ⟨hpow, hpow.trans ?_⟩
  have h1e : 1 - (1 / (k : ℝ)) * α ≤ Real.exp (-((1 / (k : ℝ)) * α)) := by
    have := Real.add_one_le_exp (-((1 / (k : ℝ)) * α))
    linarith
  have hpow_le : (1 - (1 / (k : ℝ)) * α) ^ t ≤ Real.exp (-((t : ℝ) / (k : ℝ)) * α) := by
    calc (1 - (1 / (k : ℝ)) * α) ^ t
        ≤ (Real.exp (-((1 / (k : ℝ)) * α))) ^ t := pow_le_pow_left₀ hfac_nonneg h1e t
      _ = Real.exp (-((t : ℝ) / (k : ℝ)) * α) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact mul_le_mul_of_nonneg_left hpow_le hm_nonneg

/-! ## Exact 1-step quantum Markov kernel and `ℓ`-step Algorithm 1 distribution -/

/-- Symmetric difference distance `K(S, G) = |S ∩ G| + |(univ \ G) \ S| = |(univ \ G) Δ S|`. -/
def symDiffCard {n : ℕ} (S G : Finset (Fin n)) : ℕ :=
  (S ∩ G).card + ((Finset.univ \ G) \ S).card

private lemma symDiffCard_eq_zero_iff {n : ℕ} (S G : Finset (Fin n)) :
    symDiffCard S G = 0 ↔ Finset.univ \ G = S := by
  unfold symDiffCard
  rw [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    constructor
    · intro hxU
      by_contra hxS
      have : x ∈ (Finset.univ \ G) \ S := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
      rw [h2] at this
      exact Finset.notMem_empty x this
    · intro hxS
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxG
      have : x ∈ S ∩ G := Finset.mem_inter.mpr ⟨hxS, hxG⟩
      rw [h1] at this
      exact Finset.notMem_empty x this
  · intro h
    constructor
    · ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxS hxG
      rw [← h] at hxS
      exact (Finset.mem_sdiff.mp hxS).2 hxG
    · rw [h, Finset.sdiff_self]

private lemma symDiffCard_empty {n : ℕ} (S : Finset (Fin n)) :
    symDiffCard S ∅ = n - S.card := by
  unfold symDiffCard
  simp [Finset.card_sdiff]

private lemma symDiffCard_erase_of_mem {n : ℕ} {S G : Finset (Fin n)} {x : Fin n}
    (hxS : x ∈ S) (hxG : x ∈ G) :
    symDiffCard S (G.erase x) + 1 = symDiffCard S G := by
  unfold symDiffCard
  have h1 : S ∩ G.erase x = (S ∩ G).erase x := by
    ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  have h2 : (Finset.univ \ G.erase x) \ S = (Finset.univ \ G) \ S := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hyS⟩
      refine ⟨fun hyG => hy ⟨fun heq => hyS (heq ▸ hxS), hyG⟩, hyS⟩
    · rintro ⟨hyG, hyS⟩
      exact ⟨fun h => hyG h.2, hyS⟩
  rw [h1, h2]
  have hcard : ((S ∩ G).erase x).card + 1 = (S ∩ G).card :=
    Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hxS, hxG⟩)
  omega

private lemma symDiffCard_insert_of_mem_S {n : ℕ} {S G : Finset (Fin n)} {x : Fin n}
    (hxS : x ∈ S) (hxG : x ∉ G) :
    symDiffCard S (insert x G) = symDiffCard S G + 1 := by
  unfold symDiffCard
  have h1 : S ∩ insert x G = insert x (S ∩ G) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
    · rintro ⟨hyS, rfl | hyG⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyS, hyG⟩
    · rintro (rfl | ⟨hyS, hyG⟩)
      · exact ⟨hxS, Or.inl rfl⟩
      · exact ⟨hyS, Or.inr hyG⟩
  have h2 : (Finset.univ \ insert x G) \ S = (Finset.univ \ G) \ S := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨_, hyG⟩, hyS⟩; exact ⟨hyG, hyS⟩
    · rintro ⟨hyG, hyS⟩; exact ⟨⟨fun heq => hyS (heq ▸ hxS), hyG⟩, hyS⟩
  rw [h1, h2, Finset.card_insert_of_notMem (fun h => hxG (Finset.mem_inter.mp h).2)]
  omega

private lemma symDiffCard_insert_of_not_mem_S {n : ℕ} {S G : Finset (Fin n)} {x : Fin n}
    (hxS : x ∉ S) (hxG : x ∉ G) :
    symDiffCard S (insert x G) + 1 = symDiffCard S G := by
  unfold symDiffCard
  have h1 : S ∩ insert x G = S ∩ G := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hyS, rfl | hyG⟩
      · exact absurd hyS hxS
      · exact ⟨hyS, hyG⟩
    · rintro ⟨hyS, hyG⟩; exact ⟨hyS, Or.inr hyG⟩
  have h2 : (Finset.univ \ insert x G) \ S = ((Finset.univ \ G) \ S).erase x := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
      Finset.mem_erase]
    tauto
  rw [h1, h2]
  have hxmem : x ∈ (Finset.univ \ G) \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxG⟩, hxS⟩
  have hcard : (((Finset.univ \ G) \ S).erase x).card + 1 = ((Finset.univ \ G) \ S).card :=
    Finset.card_erase_add_one hxmem
  omega

/-- Exact 1-step Markov transition probability `P(G_{t+1} = G' | G_t = G)` induced by the
projective measurements in Steps 11–21 of Algorithm 1 on a fresh quantum copy `|ψ_S⟩`. -/
def algorithm1StepProb {n : ℕ} (S G G' : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n, if G.erase x = G' then
      ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 else 0) +
  if (S ∩ (Finset.univ \ G)).Nonempty then
    let p1 := ∑ x : Fin n, ‖ApplyGate (1 - subsetProjector G) (subsetState S) x‖ ^ 2
    let U := Finset.univ \ G
    let A := S ∩ U
    let v := ApplyGate (1 - outerProduct (subsetState U)) (subsetState A)
    p1 * ((if G = G' then ‖Inner (subsetState U) (subsetState A)‖ ^ 2 else 0) +
          (∑ x : Fin n, if insert x G = G' then ‖v x‖ ^ 2 else 0))
  else 0

/-- Iterated `t`-step state distribution `P(G_t = G)` of Algorithm 1 starting from `G_0 = ∅`. -/
def algorithm1Dist {n : ℕ} (S : Finset (Fin n)) : ℕ → Finset (Fin n) → ℝ
  | 0, G => if G = ∅ then 1 else 0
  | t + 1, G' => ∑ G : Finset (Fin n), algorithm1Dist S t G * algorithm1StepProb S G G'

lemma algorithm1StepProb_nonneg {n : ℕ} (S G G' : Finset (Fin n)) :
    0 ≤ algorithm1StepProb S G G' := by
  unfold algorithm1StepProb
  apply add_nonneg
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · by_cases hSU : (S ∩ (Finset.univ \ G)).Nonempty
    · rw [ite_eq_left hSU]
      apply mul_nonneg
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · apply add_nonneg
        · split_ifs <;> positivity
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    · rw [ite_eq_right hSU]

lemma algorithm1Dist_nonneg {n : ℕ} (S : Finset (Fin n)) (t : ℕ) (G : Finset (Fin n)) :
    0 ≤ algorithm1Dist S t G := by
  induction t generalizing G with
  | zero =>
    unfold algorithm1Dist
    split_ifs <;> norm_num
  | succ t ih =>
    unfold algorithm1Dist
    exact Finset.sum_nonneg fun H _ => mul_nonneg (ih H) (algorithm1StepProb_nonneg S H G)

/-- The 1-step quantum transition kernel `algorithm1StepProb S G` sums to `1` over all subsets `G'`. -/
theorem algorithm1StepProb_sum_one {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (G : Finset (Fin n)) :
    ∑ G' : Finset (Fin n), algorithm1StepProb S G G' = 1 := by
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 := algorithm1_meas1_probs (S := S) (G := G) hS
  unfold algorithm1StepProb
  rw [Finset.sum_add_distrib]
  have hsum1 :
      (∑ G' : Finset (Fin n), ∑ x : Fin n,
          if G.erase x = G' then ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 else 0) =
        ((S ∩ G).card : ℝ) / (S.card : ℝ) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact h1.1
  rw [hsum1]
  by_cases hSU : (S ∩ (Finset.univ \ G)).Nonempty
  · simp only [hSU, ↓reduceIte]
    rw [← Finset.mul_sum]
    have h2 := algorithm1_meas2_branch_masses (S := S) (G := G) hSU
    set U := Finset.univ \ G
    set A := S ∩ U
    set C := U \ S
    set v := ApplyGate (1 - outerProduct (subsetState U)) (subsetState A)
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_inter.mp hxA).1
    have hunion : A ∪ C = U := by
      ext x; simp only [A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxS : x ∈ S <;> tauto
    have hU_nonempty : U.Nonempty := hSU.mono Finset.inter_subset_right
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_nonempty.card_pos
    have hcard_sum : (A.card : ℝ) + (C.card : ℝ) = (U.card : ℝ) := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h
      exact_mod_cast h.symm
    have hsum_v : ∑ x : Fin n, ‖v x‖ ^ 2 =
        ((C.card : ℝ) ^ 2 + (A.card : ℝ) * (C.card : ℝ)) / (U.card : ℝ) ^ 2 := by
      have hsplit : ∑ x : Fin n, ‖v x‖ ^ 2 = ∑ x ∈ U, ‖v x‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ U) ?_
        intro x _ hxU
        have hv0 : v x = 0 := h2.2.2.2 x hxU
        rw [hv0, norm_zero, zero_pow two_ne_zero]
      have hA_eq : ∑ x ∈ A, ‖v x‖ ^ 2 = (C.card : ℝ) ^ 2 / (U.card : ℝ) ^ 2 := h2.2.1
      have hC_eq : ∑ x ∈ C, ‖v x‖ ^ 2 = (A.card : ℝ) * (C.card : ℝ) / (U.card : ℝ) ^ 2 := h2.2.2.1
      calc ∑ x : Fin n, ‖v x‖ ^ 2
          = ∑ x ∈ U, ‖v x‖ ^ 2 := hsplit
        _ = ∑ x ∈ A ∪ C, ‖v x‖ ^ 2 := by rw [hunion]
        _ = ∑ x ∈ A, ‖v x‖ ^ 2 + ∑ x ∈ C, ‖v x‖ ^ 2 := Finset.sum_union hdisj
        _ = (C.card : ℝ) ^ 2 / (U.card : ℝ) ^ 2 + (A.card : ℝ) * (C.card : ℝ) / (U.card : ℝ) ^ 2 := by
            rw [hA_eq, hC_eq]
        _ = ((C.card : ℝ) ^ 2 + (A.card : ℝ) * (C.card : ℝ)) / (U.card : ℝ) ^ 2 := by rw [add_div]
    have hinner_sq : ‖Inner (subsetState U) (subsetState A)‖ ^ 2 = (A.card : ℝ) / (U.card : ℝ) := by
      rw [h2.1, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    have hsum2 :
        (∑ G' : Finset (Fin n),
            ((if G = G' then ‖Inner (subsetState U) (subsetState A)‖ ^ 2 else 0) +
              ∑ x : Fin n, if insert x G = G' then ‖v x‖ ^ 2 else 0)) = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ G),
        Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hinner_sq, hsum_v]
      field_simp [hU_pos.ne']
      nlinarith [hcard_sum]
    rw [hsum2, mul_one, h1.2]
    have hj_le : (S ∩ G).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    rw [Nat.cast_sub hj_le]
    field_simp [hk_pos.ne']
    ring
  · simp only [hSU, ↓reduceIte, Finset.sum_const_zero, add_zero]
    have hSG : S ∩ G = S := by
      ext x
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hxS
      by_contra hxG
      exact hSU ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxG⟩⟩⟩
    rw [hSG, div_self hk_pos.ne']

/-- Exact 1-step conditional expectation identity linking the quantum transition kernel
`algorithm1StepProb` directly to `stepExpectedK` (Section 3.2, p. 12). -/
theorem algorithm1StepProb_expected_symDiff {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (G : Finset (Fin n)) :
    ∑ G' : Finset (Fin n), algorithm1StepProb S G G' * (symDiffCard S G' : ℝ) =
      stepExpectedK S.card (S ∩ G).card ((Finset.univ \ G) \ S).card := by
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 := algorithm1_meas1_probs (S := S) (G := G) hS
  set j := (S ∩ G).card
  set l := ((Finset.univ \ G) \ S).card
  set k := S.card
  set U := Finset.univ \ G
  set A := S ∩ U
  set C := U \ S
  have hj_le : j ≤ k := Finset.card_le_card Finset.inter_subset_left
  have hA_card : A.card = k - j := by
    have h : A = S \ G := by
      ext x; simp only [A, U, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [h]
    have hsum := Finset.card_sdiff_add_card_inter S G
    omega
  have hterm1_eval :
      (∑ G' : Finset (Fin n),
          (∑ x : Fin n, if G.erase x = G' then
              ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 else 0) *
            (symDiffCard S G' : ℝ)) =
        ((j : ℝ) / (k : ℝ)) * ((j : ℝ) + (l : ℝ) - 1) := by
    have hswap :
        (∑ G' : Finset (Fin n),
            (∑ x : Fin n, if G.erase x = G' then
                ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 else 0) *
              (symDiffCard S G' : ℝ)) =
          ∑ x : Fin n, ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 *
            (symDiffCard S (G.erase x) : ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hite (G' : Finset (Fin n)) :
          (if G.erase x = G' then ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 else 0) *
            (symDiffCard S G' : ℝ) =
            if G.erase x = G' then
              ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 * (symDiffCard S G' : ℝ)
            else 0 := by split_ifs <;> ring
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hswap]
    have hpt (x : Fin n) :
        ‖ApplyGate (subsetProjector G) (subsetState S) x‖ ^ 2 * (symDiffCard S (G.erase x) : ℝ) =
          if x ∈ S ∩ G then (k : ℝ)⁻¹ * ((j : ℝ) + (l : ℝ) - 1) else 0 := by
      dsimp [ApplyGate, subsetProjector]
      rw [Matrix.mulVec_diagonal]
      by_cases hxS : x ∈ S <;> by_cases hxG : x ∈ G
      · have hsd := symDiffCard_erase_of_mem hxS hxG
        have hsdR : (symDiffCard S (G.erase x) : ℝ) = (j : ℝ) + (l : ℝ) - 1 := by
          have : (symDiffCard S (G.erase x) : ℝ) + 1 = (symDiffCard S G : ℝ) := by exact_mod_cast hsd
          have hcur : (symDiffCard S G : ℝ) = (j : ℝ) + (l : ℝ) := by
            unfold symDiffCard; push_cast; rfl
          linarith
        simp [subsetState, hxS, hxG, norm_inv, Complex.norm_real, k, Real.sq_sqrt hk_pos.le, hsdR]
      · simp [subsetState, hxS, hxG]
      · simp [subsetState, hxS, hxG]
      · simp [subsetState, hxS, hxG]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  unfold algorithm1StepProb
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, hterm1_eval]
  by_cases hSU : (S ∩ (Finset.univ \ G)).Nonempty
  · simp only [hSU, ↓reduceIte]
    have h2 := algorithm1_meas2_branch_masses (S := S) (G := G) hSU
    set v := ApplyGate (1 - outerProduct (subsetState U)) (subsetState A)
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_inter.mp hxA).1
    have hunion : A ∪ C = U := by
      ext x; simp only [A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxS : x ∈ S <;> tauto
    have hU_nonempty : U.Nonempty := hSU.mono Finset.inter_subset_right
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_nonempty.card_pos
    have hU_card : (U.card : ℝ) = ((k - j : ℕ) : ℝ) + (l : ℝ) := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, hA_card] at h
      exact_mod_cast h
    have hA_pos : 0 < A.card := hSU.card_pos
    have hj_ne_k : j ≠ k := by omega
    have hinner_sq : ‖Inner (subsetState U) (subsetState A)‖ ^ 2 =
        ((k - j : ℕ) : ℝ) / (U.card : ℝ) := by
      rw [h2.1, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), hA_card]
    have hterm2_eval :
        (∑ G' : Finset (Fin n),
            ((∑ x : Fin n, ‖ApplyGate (1 - subsetProjector G) (subsetState S) x‖ ^ 2) *
              ((if G = G' then ‖Inner (subsetState U) (subsetState A)‖ ^ 2 else 0) +
                ∑ x : Fin n, if insert x G = G' then ‖v x‖ ^ 2 else 0)) *
              (symDiffCard S G' : ℝ)) =
          (((k - j : ℕ) : ℝ) / (k : ℝ)) *
            ((((k - j : ℕ) : ℝ) / (U.card : ℝ)) * ((j : ℝ) + (l : ℝ)) +
              ((l : ℝ) ^ 2 / (U.card : ℝ) ^ 2) * ((j : ℝ) + (l : ℝ) + 1) +
              (((k - j : ℕ) : ℝ) * (l : ℝ) / (U.card : ℝ) ^ 2) * ((j : ℝ) + (l : ℝ) - 1)) := by
      rw [h1.2]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have hstay :
          (∑ G' : Finset (Fin n),
              (if G = G' then ‖Inner (subsetState U) (subsetState A)‖ ^ 2 else 0) *
                (symDiffCard S G' : ℝ)) =
            (((k - j : ℕ) : ℝ) / (U.card : ℝ)) * ((j : ℝ) + (l : ℝ)) := by
        have hite (G' : Finset (Fin n)) :
            (if G = G' then ‖Inner (subsetState U) (subsetState A)‖ ^ 2 else 0) *
              (symDiffCard S G' : ℝ) =
              if G = G' then
                ‖Inner (subsetState U) (subsetState A)‖ ^ 2 * (symDiffCard S G' : ℝ)
              else 0 := by split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun G' _ => hite G'), Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_univ G), hinner_sq]
        unfold symDiffCard; push_cast; rfl
      have hmove :
          (∑ G' : Finset (Fin n),
              (∑ x : Fin n, if insert x G = G' then ‖v x‖ ^ 2 else 0) *
                (symDiffCard S G' : ℝ)) =
            ((l : ℝ) ^ 2 / (U.card : ℝ) ^ 2) * ((j : ℝ) + (l : ℝ) + 1) +
              (((k - j : ℕ) : ℝ) * (l : ℝ) / (U.card : ℝ) ^ 2) * ((j : ℝ) + (l : ℝ) - 1) := by
        have hswap :
            (∑ G' : Finset (Fin n),
                (∑ x : Fin n, if insert x G = G' then ‖v x‖ ^ 2 else 0) *
                  (symDiffCard S G' : ℝ)) =
              ∑ x : Fin n, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hite (G' : Finset (Fin n)) :
              (if insert x G = G' then ‖v x‖ ^ 2 else 0) * (symDiffCard S G' : ℝ) =
                if insert x G = G' then ‖v x‖ ^ 2 * (symDiffCard S G' : ℝ) else 0 := by
            split_ifs <;> ring
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hswap]
        have hsplit :
            ∑ x : Fin n, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) =
              ∑ x ∈ U, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ U) ?_
          intro x _ hxU
          have hv0 : v x = 0 := h2.2.2.2 x hxU
          rw [hv0, norm_zero, zero_pow two_ne_zero, zero_mul]
        rw [hsplit]
        have hsum_union :
            ∑ x ∈ U, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) =
              ∑ x ∈ A, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) +
                ∑ x ∈ C, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) := by
          rw [← hunion, Finset.sum_union hdisj]
        rw [hsum_union]
        have hA_sum :
            ∑ x ∈ A, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) =
              ((l : ℝ) ^ 2 / (U.card : ℝ) ^ 2) * ((j : ℝ) + (l : ℝ) + 1) := by
          have hpt (x : Fin n) (hx : x ∈ A) :
              ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) =
                ‖v x‖ ^ 2 * ((j : ℝ) + (l : ℝ) + 1) := by
            have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
            have hxG : x ∉ G := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
            have hsd := symDiffCard_insert_of_mem_S hxS hxG
            have hsdR : (symDiffCard S (insert x G) : ℝ) = (j : ℝ) + (l : ℝ) + 1 := by
              have : (symDiffCard S (insert x G) : ℝ) = (symDiffCard S G : ℝ) + 1 := by
                exact_mod_cast hsd
              have hcur : (symDiffCard S G : ℝ) = (j : ℝ) + (l : ℝ) := by
                unfold symDiffCard; push_cast; rfl
              linarith
            rw [hsdR]
          have hA_eq : ∑ x ∈ A, ‖v x‖ ^ 2 = (C.card : ℝ) ^ 2 / (U.card : ℝ) ^ 2 := h2.2.1
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hA_eq]
        have hC_sum :
            ∑ x ∈ C, ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) =
              (((k - j : ℕ) : ℝ) * (l : ℝ) / (U.card : ℝ) ^ 2) * ((j : ℝ) + (l : ℝ) - 1) := by
          have hpt (x : Fin n) (hx : x ∈ C) :
              ‖v x‖ ^ 2 * (symDiffCard S (insert x G) : ℝ) =
                ‖v x‖ ^ 2 * ((j : ℝ) + (l : ℝ) - 1) := by
            have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
            have hxG : x ∉ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
            have hsd := symDiffCard_insert_of_not_mem_S hxS hxG
            have hsdR : (symDiffCard S (insert x G) : ℝ) = (j : ℝ) + (l : ℝ) - 1 := by
              have : (symDiffCard S (insert x G) : ℝ) + 1 = (symDiffCard S G : ℝ) := by
                exact_mod_cast hsd
              have hcur : (symDiffCard S G : ℝ) = (j : ℝ) + (l : ℝ) := by
                unfold symDiffCard; push_cast; rfl
              linarith
            rw [hsdR]
          have hC_eq : ∑ x ∈ C, ‖v x‖ ^ 2 = (A.card : ℝ) * (C.card : ℝ) / (U.card : ℝ) ^ 2 := h2.2.2.1
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hC_eq, hA_card]
        rw [hA_sum, hC_sum]
      rw [hstay, hmove]
      ring
    rw [hterm2_eval]
    unfold stepExpectedK
    rw [ite_eq_right (fun h => hj_ne_k h.1)]
    have hdenom_ne : ((k - j : ℕ) : ℝ) + (l : ℝ) ≠ 0 := by rw [← hU_card]; exact hU_pos.ne'
    have hj_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hj_le]
    rw [hU_card]
    field_simp [hk_pos.ne', hdenom_ne]
    rw [hj_cast]
    ring
  · simp only [hSU, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    have hSG : S ∩ G = S := by
      ext x
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hxS
      by_contra hxG
      exact hSU ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxG⟩⟩⟩
    have hj_eq : j = k := congrArg Finset.card hSG
    rw [hj_eq, div_self hk_pos.ne', one_mul]
    unfold stepExpectedK
    split_ifs with htop
    · rw [htop.2]; simp
    · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, add_zero, zero_pow two_ne_zero,
        div_self hk_pos.ne', sub_zero]

/-- End-to-end expected symmetric difference bound for the actual `ℓ`-step quantum distribution
`algorithm1Dist` (Eq. (3.1), Section 3.2, p. 12). -/
theorem algorithm1Dist_expected_symDiff_le {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {S : Finset (Fin n)} (hS : S.card = k)
    (h3m : 3 * ((n - k : ℕ) : ℝ) ≤ (n : ℝ)) (t : ℕ) :
    ∑ G : Finset (Fin n), algorithm1Dist S t G * (symDiffCard S G : ℝ) ≤
      ((n - k : ℕ) : ℝ) *
        Real.exp (-((t : ℝ) / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let EK : ℕ → ℝ := fun s => ∑ G : Finset (Fin n), algorithm1Dist S s G * (symDiffCard S G : ℝ)
  have hEK0 : EK 0 = ((n - k : ℕ) : ℝ) := by
    dsimp [EK, algorithm1Dist]
    have hite (G : Finset (Fin n)) :
        (if G = ∅ then (1 : ℝ) else 0) * (symDiffCard S G : ℝ) =
          if G = ∅ then (symDiffCard S G : ℝ) else 0 := by split_ifs <;> ring
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, symDiffCard_empty, hS]
  have hstep : ∀ s, EK (s + 1) ≤
      EK s * (1 - (1 / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    intro s
    dsimp [EK, algorithm1Dist]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine Finset.sum_le_sum fun G _ => ?_
    rw [algorithm1StepProb_expected_symDiff hS_ne G, hS]
    have hj_le : (S ∩ G).card ≤ k := by rw [← hS]; exact Finset.card_le_card Finset.inter_subset_left
    have hl_le : ((Finset.univ \ G) \ S).card ≤ n - k := by
      have hsub : (Finset.univ \ G) \ S ⊆ Finset.univ \ S :=
        Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl S)
      have hle := Finset.card_le_card hsub
      simpa [Finset.card_sdiff, hS] using hle
    have hle := stepExpectedK_le hk hkn hj_le hl_le
    have hcur : ((S ∩ G).card : ℝ) + (((Finset.univ \ G) \ S).card : ℝ) = (symDiffCard S G : ℝ) := by
      unfold symDiffCard; push_cast; rfl
    rw [hcur] at hle
    exact mul_le_mul_of_nonneg_left hle (algorithm1Dist_nonneg S s G)
  exact (eq3_1_expected_K_bound hk hkn EK hEK0 hstep h3m t).2

/-- Markov's inequality on `algorithm1Dist`: the probability that Algorithm 1's output
`T = univ \ G` differs from `S` is bounded by `E[K_t]`. -/
theorem algorithm1Dist_failure_prob_le_expected_symDiff {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    (∑ G : Finset (Fin n), if Finset.univ \ G ≠ S then algorithm1Dist S t G else 0) ≤
      ∑ G : Finset (Fin n), algorithm1Dist S t G * (symDiffCard S G : ℝ) := by
  refine Finset.sum_le_sum fun G _ => ?_
  have hnn := algorithm1Dist_nonneg S t G
  split_ifs with hne
  · have hpos : 1 ≤ symDiffCard S G := by
      by_contra hlt
      have h0 : symDiffCard S G = 0 := by omega
      exact hne ((symDiffCard_eq_zero_iff S G).mp h0)
    have hposR : (1 : ℝ) ≤ (symDiffCard S G : ℝ) := Nat.one_le_cast.mpr hpos
    nlinarith
  · exact mul_nonneg hnn (Nat.cast_nonneg _)

/-! ## Confirmed erratum `e003` and end-to-end repaired Theorem 1.2 (all regimes) -/

/-- Confirmed erratum `e003` (p. 12 & Theorem 1.2): for `n = 3, k = 2, m = 1, δ = 1/1000`,
all hypotheses of Theorem 1.2's first case hold (`1 < k < n`, `3m ln(e m) = 3 ≤ n`), and
`k ln m + k ln(e / δ) < 16`, yet the stay-at-`∅` probability `(k / (k + 1))^16 = (2/3)^16`
strictly exceeds `δ = 1/1000`. -/
theorem erratum_e003_theorem1_2_counterexample :
    let n : ℕ := 3
    let k : ℕ := 2
    let m : ℕ := n - k
    let δ : ℝ := 1 / 1000
    1 < k ∧ k < n ∧
    3 * (m : ℝ) * Real.log (Real.exp 1 * (m : ℝ)) ≤ (n : ℝ) ∧
    (k : ℝ) * Real.log (m : ℝ) + (k : ℝ) * Real.log (Real.exp 1 / δ) < 16 ∧
    δ < ((k : ℝ) / ((k : ℝ) + 1)) ^ 16 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · simp [Real.log_exp]
  · have hlog1000 : Real.log 1000 < 7 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h
        norm_num at h ⊢
        linarith
      have hpow : (2.7 : ℝ) ^ 7 < Real.exp 7 := by
        rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at hpow ⊢
      linarith
    have hdiv : Real.exp 1 / (1 / 1000 : ℝ) = Real.exp 1 * 1000 := by ring
    have hm1 : ((3 - 2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hm1, Real.log_one, mul_zero, zero_add, hdiv, Real.log_mul (Real.exp_pos 1).ne' (by norm_num),
      Real.log_exp]
    push_cast
    linarith
  · norm_num

/-- Connection of `erratum_e003_theorem1_2_counterexample` to Algorithm 1's actual quantum
measurements and `ℓ`-step distribution: at `G = ∅` on `Fin (k + 1)` with `|S| = k`,
`algorithm1StepProb S ∅ ∅ = k / (k + 1)`, hence `((k : ℝ) / (k + 1)) ^ ℓ ≤ algorithm1Dist S ℓ ∅`. -/
theorem algorithm1_empty_stay_prob {k : ℕ} (hk : 0 < k) {S : Finset (Fin (k + 1))}
    (hS : S.card = k) (ℓ : ℕ) :
    (∑ x : Fin (k + 1), ‖ApplyGate (1 - subsetProjector ∅) (subsetState S) x‖ ^ 2 = 1) ∧
    ‖Inner (subsetState (Finset.univ \ ∅)) (subsetState (S ∩ (Finset.univ \ ∅)))‖ ^ 2 =
      (k : ℝ) / ((k : ℝ) + 1) ∧
    ((k : ℝ) / ((k : ℝ) + 1)) ^ ℓ ≤ algorithm1Dist S ℓ ∅ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := (algorithm1_meas1_probs (G := ∅) hS_ne).2
  have hSU : (S ∩ (Finset.univ \ ∅)).Nonempty := by simpa using hS_ne
  have h2 := (algorithm1_meas2_branch_masses (S := S) (G := ∅) hSU).1
  have hp1 : ∑ x : Fin (k + 1), ‖ApplyGate (1 - subsetProjector ∅) (subsetState S) x‖ ^ 2 = 1 := by
    simpa [hS, div_self hk_pos.ne'] using h1
  have hinner : ‖Inner (subsetState (Finset.univ \ ∅)) (subsetState (S ∩ (Finset.univ \ ∅)))‖ ^ 2 =
      (k : ℝ) / ((k : ℝ) + 1) := by
    rw [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hA : (S ∩ (Finset.univ \ ∅)).card = k := by simpa using hS
    have hU : (Finset.univ \ (∅ : Finset (Fin (k + 1)))).card = k + 1 := by simp
    rw [hA, hU, Real.sq_sqrt (by positivity)]
    push_cast; rfl
  refine ⟨hp1, hinner, ?_⟩
  have hstep_ge : (k : ℝ) / ((k : ℝ) + 1) ≤ algorithm1StepProb S ∅ ∅ := by
    unfold algorithm1StepProb
    rw [ite_eq_left hSU, hp1, one_mul, ite_eq_left rfl, hinner]
    have h1nn : 0 ≤ ∑ x : Fin (k + 1), if (∅ : Finset (Fin (k + 1))).erase x = ∅ then
        ‖ApplyGate (subsetProjector ∅) (subsetState S) x‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2nn : 0 ≤ ∑ x : Fin (k + 1), if insert x ∅ = (∅ : Finset (Fin (k + 1))) then
        ‖ApplyGate (1 - outerProduct (subsetState (Finset.univ \ ∅)))
            (subsetState (S ∩ (Finset.univ \ ∅))) x‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
  induction ℓ with
  | zero => simp [algorithm1Dist]
  | succ t ih =>
    unfold algorithm1Dist
    have hterm : algorithm1Dist S t ∅ * algorithm1StepProb S ∅ ∅ ≤
        ∑ G : Finset (Fin (k + 1)), algorithm1Dist S t G * algorithm1StepProb S G ∅ :=
      Finset.single_le_sum (fun G _ => mul_nonneg (algorithm1Dist_nonneg S t G)
        (algorithm1StepProb_nonneg S G ∅)) (Finset.mem_univ ∅)
    calc ((k : ℝ) / ((k : ℝ) + 1)) ^ (t + 1)
        = ((k : ℝ) / ((k : ℝ) + 1)) ^ t * ((k : ℝ) / ((k : ℝ) + 1)) := pow_succ _ t
      _ ≤ algorithm1Dist S t ∅ * algorithm1StepProb S ∅ ∅ :=
          mul_le_mul ih hstep_ge (by positivity) (algorithm1Dist_nonneg S t ∅)
      _ ≤ ∑ G : Finset (Fin (k + 1)), algorithm1Dist S t G * algorithm1StepProb S G ∅ := hterm

/-- Direct end-to-end refutation of the printed Theorem 1.2 small-`δ` regime on `algorithm1Dist`:
for `n = 3, k = 2, S = {0, 1}, δ = 1/1000`, `3m ln(e m) ≤ n` and `k ln m + k ln(e/δ) < 16`,
yet Algorithm 1's actual 16-step failure probability `P(T ≠ S)` strictly exceeds `δ`. -/
theorem erratum_e003_algorithm1_counterexample :
    let S : Finset (Fin 3) := {0, 1}
    let δ : ℝ := 1 / 1000
    S.card = 2 ∧
    3 * ((3 - 2 : ℕ) : ℝ) * Real.log (Real.exp 1 * ((3 - 2 : ℕ) : ℝ)) ≤ (3 : ℝ) ∧
    (2 : ℝ) * Real.log ((3 - 2 : ℕ) : ℝ) + (2 : ℝ) * Real.log (Real.exp 1 / δ) < 16 ∧
    δ < ∑ G : Finset (Fin 3), if Finset.univ \ G ≠ S then algorithm1Dist S 16 G else 0 := by
  dsimp only
  have hS : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hce := erratum_e003_theorem1_2_counterexample
  have hstay := (algorithm1_empty_stay_prob (k := 2) (by decide) hS 16).2.2
  have hne : Finset.univ \ (∅ : Finset (Fin 3)) ≠ ({0, 1} : Finset (Fin 3)) := by decide
  have hfail_ge : algorithm1Dist ({0, 1} : Finset (Fin 3)) 16 ∅ ≤
      ∑ G : Finset (Fin 3),
        if Finset.univ \ G ≠ ({0, 1} : Finset (Fin 3)) then
          algorithm1Dist ({0, 1} : Finset (Fin 3)) 16 G else 0 := by
    have h := Finset.single_le_sum
      (f := fun G : Finset (Fin 3) =>
        if Finset.univ \ G ≠ ({0, 1} : Finset (Fin 3)) then
          algorithm1Dist ({0, 1} : Finset (Fin 3)) 16 G else 0)
      (fun G _ => by split_ifs; exact algorithm1Dist_nonneg _ 16 G; exact le_rfl)
      (Finset.mem_univ (∅ : Finset (Fin 3)))
    rwa [ite_eq_left hne] at h
  refine ⟨hS, hce.2.2.1, hce.2.2.2.1, ?_⟩
  have hlt : (1 / 1000 : ℝ) < ((2 : ℝ) / ((2 : ℝ) + 1)) ^ 16 := hce.2.2.2.2
  linarith

/-- Theorem 1.2, Regime 1 (classical branch scalar tail): `k * (1 - 1/k)^ℓ ≤ δ` whenever
`ℓ ≥ k ln k + k ln(1 / δ)`. -/
theorem theorem1_2_classical_regime {k ℓ : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (hℓ : (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log (1 / δ) ≤ (ℓ : ℝ)) :
    (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ℓ ≤ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.one_le_cast.mpr hk)
    linarith
  have h1e : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  have hexp : (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ℓ ≤ (k : ℝ) * Real.exp (-((ℓ : ℝ) / (k : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
    calc (1 - 1 / (k : ℝ)) ^ ℓ
        ≤ (Real.exp (-(1 / (k : ℝ)))) ^ ℓ := pow_le_pow_left₀ hfac_nonneg h1e ℓ
      _ = Real.exp (-((ℓ : ℝ) / (k : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
  refine hexp.trans ?_
  have hle : Real.log (k : ℝ) + Real.log (1 / δ) ≤ (ℓ : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; linarith
  have hneg : Real.log (k : ℝ) - (ℓ : ℝ) / (k : ℝ) ≤ Real.log δ := by
    rw [one_div, Real.log_inv] at hle; linarith
  calc (k : ℝ) * Real.exp (-((ℓ : ℝ) / (k : ℝ)))
      = Real.exp (Real.log (k : ℝ)) * Real.exp (-((ℓ : ℝ) / (k : ℝ))) := by rw [Real.exp_log hk_pos]
    _ = Real.exp (Real.log (k : ℝ) - (ℓ : ℝ) / (k : ℝ)) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
    _ = δ := Real.exp_log hδ

/-- End-to-end Theorem 1.2, Regime 1 (Algorithm 1, Steps 5–7): measuring `ℓ` independent copies of
`|ψ_S⟩` in the computational basis fails to recover `S` with probability at most `δ` whenever
`ℓ ≥ k ln k + k ln(1 / δ)`. -/
theorem algorithm1_classical_failure_le {n k ℓ : ℕ} (hk : 0 < k)
    {S : Finset (Fin n)} (hS : S.card = k) {δ : ℝ} (hδ : 0 < δ)
    (hℓ : (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log (1 / δ) ≤ (ℓ : ℝ)) :
    (∑ w : Fin ℓ → Fin n,
        if Finset.image w Finset.univ ≠ S then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0) ≤
      δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpt_le (w : Fin ℓ → Fin n) :
      (if Finset.image w Finset.univ ≠ S then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0) ≤
        ∑ x ∈ S, if x ∉ Finset.image w Finset.univ then
          ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0 := by
    have hp_nn : 0 ≤ ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 :=
      Finset.prod_nonneg fun _ _ => by positivity
    split_ifs with hne
    · by_cases hall : ∀ i : Fin ℓ, w i ∈ S
      · have hsub : Finset.image w Finset.univ ⊆ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact hall i
        have hex : ∃ x ∈ S, x ∉ Finset.image w Finset.univ := by
          by_contra hnone
          push Not at hnone
          exact hne (Finset.Subset.antisymm hsub fun x hx => hnone x hx)
        rcases hex with ⟨x, hxS, hxnot⟩
        have hsingle := Finset.single_le_sum
          (f := fun y : Fin n => if y ∉ Finset.image w Finset.univ then
            ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0)
          (fun _ _ => by split_ifs <;> linarith) hxS
        simpa [hxnot] using hsingle
      · push Not at hall
        rcases hall with ⟨i, hi⟩
        have hzero : ∏ j : Fin ℓ, ‖subsetState S (w j)‖ ^ 2 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [subsetState, hi])
        rw [hzero]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hunion :
      (∑ w : Fin ℓ → Fin n,
          if Finset.image w Finset.univ ≠ S then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0) ≤
        ∑ x ∈ S, ∑ w : Fin ℓ → Fin n,
          if x ∉ Finset.image w Finset.univ then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0 := by
    calc _ ≤ ∑ w : Fin ℓ → Fin n, ∑ x ∈ S,
              if x ∉ Finset.image w Finset.univ then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0 :=
            Finset.sum_le_sum fun w _ => hpt_le w
      _ = _ := Finset.sum_comm
  have hmiss (x : Fin n) (hxS : x ∈ S) :
      (∑ w : Fin ℓ → Fin n,
          if x ∉ Finset.image w Finset.univ then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0) =
        (1 - 1 / (k : ℝ)) ^ ℓ := by
    have hprod_eq (w : Fin ℓ → Fin n) :
        (if x ∉ Finset.image w Finset.univ then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0) =
          ∏ i : Fin ℓ, if w i ≠ x then ‖subsetState S (w i)‖ ^ 2 else 0 := by
      by_cases hnot : x ∉ Finset.image w Finset.univ
      · rw [ite_eq_left hnot]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : w i ≠ x := fun h => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
        rw [ite_eq_left hne]
      · rw [ite_eq_right hnot]
        push Not at hnot
        rcases Finset.mem_image.mp hnot with ⟨i, _, hi⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (y : Fin n) =>
        if y ≠ x then ‖subsetState S y‖ ^ 2 else 0)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hnorm := subsetState_normalized hS_ne
    change ∑ y : Fin n, ‖subsetState S y‖ ^ 2 = 1 at hnorm
    have hsplit : (∑ y : Fin n, if y ≠ x then ‖subsetState S y‖ ^ 2 else 0) +
        ‖subsetState S x‖ ^ 2 = ∑ y : Fin n, ‖subsetState S y‖ ^ 2 := by
      have hite (y : Fin n) :
          (if y ≠ x then ‖subsetState S y‖ ^ 2 else 0) +
            (if y = x then ‖subsetState S y‖ ^ 2 else 0) = ‖subsetState S y‖ ^ 2 := by
        by_cases hy : y = x <;> simp [hy]
      rw [← Finset.sum_congr rfl (fun y _ => hite y), Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
    have hxnorm : ‖subsetState S x‖ ^ 2 = 1 / (k : ℝ) := by
      simp [subsetState, hxS, norm_inv, Complex.norm_real, hS, Real.sq_sqrt hk_pos.le, one_div]
    linarith
  calc (∑ w : Fin ℓ → Fin n,
          if Finset.image w Finset.univ ≠ S then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0)
      ≤ ∑ x ∈ S, ∑ w : Fin ℓ → Fin n,
          if x ∉ Finset.image w Finset.univ then ∏ i : Fin ℓ, ‖subsetState S (w i)‖ ^ 2 else 0 :=
        hunion
    _ = ∑ _x ∈ S, (1 - 1 / (k : ℝ)) ^ ℓ := Finset.sum_congr rfl fun x hx => hmiss x hx
    _ = (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul, hS]
    _ ≤ δ := theorem1_2_classical_regime hk hδ hℓ

/-- Repaired Theorem 1.2, Regime 2a scalar tail (exact printed sample count
`ℓ ≥ k ln m + k ln(e / δ)`): holds whenever `3m ln(e m / δ) ≤ n`. -/
theorem theorem1_2_quantum_exact_samples {n k ℓ : ℕ} (hk : 0 < k) (hkn : k < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hregime : 3 * ((n - k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ) / δ) ≤ (n : ℝ))
    (hℓ : (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) + (k : ℝ) * Real.log (Real.exp 1 / δ) ≤ (ℓ : ℝ)) :
    ((n - k : ℕ) : ℝ) *
      Real.exp (-((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) ≤ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  set m : ℝ := ((n - k : ℕ) : ℝ)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * m / δ) := by
    have hge : Real.exp 1 ≤ Real.exp 1 * m / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * m / δ) := Real.log_le_log (Real.exp_pos 1) hge
  have h3m_le_n : 3 * m ≤ (n : ℝ) := by nlinarith
  have hα_nonneg : 0 ≤ 1 - 3 * m / (n : ℝ) := by
    have : 3 * m / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr h3m_le_n
    linarith
  have hℓk : Real.log m + Real.log (Real.exp 1 / δ) ≤ (ℓ : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; linarith
  have hlog_split : Real.log (Real.exp 1 * m / δ) = 1 + Real.log m - Real.log δ := by
    rw [Real.log_div (by positivity) hδ0.ne', Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne',
      Real.log_exp]
  have hlog_ed : Real.log (Real.exp 1 / δ) = 1 - Real.log δ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hδ0.ne', Real.log_exp]
  have hexp_le : Real.log m - ((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * m / (n : ℝ)) ≤ Real.log δ := by
    have h1 : (Real.log m + (1 - Real.log δ)) * (1 - 3 * m / (n : ℝ)) ≤
        ((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * m / (n : ℝ)) := by
      rw [← hlog_ed]
      exact mul_le_mul_of_nonneg_right hℓk hα_nonneg
    have h2 : (3 * m / (n : ℝ)) * (1 + Real.log m - Real.log δ) ≤ 1 := by
      rw [← hlog_split, div_mul_eq_mul_div, div_le_one hn_pos]
      exact hregime
    linarith
  calc m * Real.exp (-((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * m / (n : ℝ)))
      = Real.exp (Real.log m) * Real.exp (-((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * m / (n : ℝ))) := by
        rw [Real.exp_log hm_pos]
    _ = Real.exp (Real.log m - ((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * m / (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp_le
    _ = δ := Real.exp_log hδ0

/-- End-to-end repaired Theorem 1.2, Regime 2a on `algorithm1Dist`: when `3m ln(e m / δ) ≤ n`
and `ℓ ≥ k ln m + k ln(e / δ)`, Algorithm 1 fails to recover `S` with probability at most `δ`. -/
theorem algorithm1_quantum_exact_samples_failure_le {n k ℓ : ℕ} (hk : 0 < k) (hkn : k < n)
    {S : Finset (Fin n)} (hS : S.card = k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hregime : 3 * ((n - k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ) / δ) ≤ (n : ℝ))
    (hℓ : (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) + (k : ℝ) * Real.log (Real.exp 1 / δ) ≤ (ℓ : ℝ)) :
    (∑ G : Finset (Fin n), if Finset.univ \ G ≠ S then algorithm1Dist S ℓ G else 0) ≤ δ := by
  have hm_ge1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ) / δ) := by
    have hge : Real.exp 1 ≤ Real.exp 1 * ((n - k : ℕ) : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ) / δ) := Real.log_le_log (Real.exp_pos 1) hge
  have h3m : 3 * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith
  exact (algorithm1Dist_failure_prob_le_expected_symDiff S ℓ).trans
    ((algorithm1Dist_expected_symDiff_le hk hkn hS h3m ℓ).trans
      (theorem1_2_quantum_exact_samples hk hkn hδ0 hδ1 hregime hℓ))

/-- Repaired Theorem 1.2, Regime 2b scalar tail (original printed regime `3m ln(e m) ≤ n` with
`3m < n`): for any `δ > 0`, taking `ℓ ≥ k ln m + k (1 + ln(1 / δ)) / (1 - 3m / n)` gives
`E[K_ℓ] ≤ δ`. -/
theorem theorem1_2_quantum_original_regime {n k ℓ : ℕ} (hk : 0 < k) (hkn : k < n)
    {δ : ℝ} (hδ0 : 0 < δ)
    (h3m_lt : 3 * ((n - k : ℕ) : ℝ) < (n : ℝ))
    (hregime : 3 * ((n - k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ)) ≤ (n : ℝ))
    (hℓ : (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) +
      (k : ℝ) * (1 + Real.log (1 / δ)) / (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ (ℓ : ℝ)) :
    ((n - k : ℕ) : ℝ) *
      Real.exp (-((ℓ : ℝ) / (k : ℝ)) * (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ))) ≤ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℝ := ((n - k : ℕ) : ℝ)
  set α : ℝ := 1 - 3 * m / (n : ℝ)
  have hα_pos : 0 < α := by
    dsimp [α]
    have : 3 * m / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr h3m_lt
    linarith
  have hℓk : Real.log m + (1 + Real.log (1 / δ)) / α ≤ (ℓ : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hmul : (Real.log m + (1 + Real.log (1 / δ)) / α) * (k : ℝ) =
        (k : ℝ) * Real.log m + (k : ℝ) * (1 + Real.log (1 / δ)) / α := by ring
    linarith
  have hmul_α : Real.log m * α + (1 + Real.log (1 / δ)) ≤ ((ℓ : ℝ) / (k : ℝ)) * α := by
    have h1 := mul_le_mul_of_nonneg_right hℓk hα_pos.le
    have hlhs : (Real.log m + (1 + Real.log (1 / δ)) / α) * α =
        Real.log m * α + (1 + Real.log (1 / δ)) := by
      field_simp [hα_pos.ne']
    linarith
  have h3m_log : (3 * m / (n : ℝ)) * Real.log m ≤ 1 := by
    have h1 : 3 * m * (1 + Real.log m) ≤ (n : ℝ) := by
      rwa [Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp] at hregime
    have h2 : 3 * m * Real.log m ≤ (n : ℝ) := by linarith
    rw [div_mul_eq_mul_div, div_le_one hn_pos]
    exact h2
  have hexp_le : Real.log m - ((ℓ : ℝ) / (k : ℝ)) * α ≤ Real.log δ := by
    have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    rw [hinv] at hmul_α
    have hdiff : Real.log m - Real.log m * α = (3 * m / (n : ℝ)) * Real.log m := by
      dsimp [α]; ring
    linarith
  calc m * Real.exp (-((ℓ : ℝ) / (k : ℝ)) * α)
      = Real.exp (Real.log m) * Real.exp (-((ℓ : ℝ) / (k : ℝ)) * α) := by rw [Real.exp_log hm_pos]
    _ = Real.exp (Real.log m - ((ℓ : ℝ) / (k : ℝ)) * α) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp_le
    _ = δ := Real.exp_log hδ0

/-- End-to-end repaired Theorem 1.2, Regime 2b on `algorithm1Dist`: under the original printed
regime `3m ln(e m) ≤ n` (`3m < n`) and `ℓ ≥ k ln m + k (1 + ln(1 / δ)) / (1 - 3m / n)`,
Algorithm 1 fails to recover `S` with probability at most `δ`. -/
theorem algorithm1_quantum_original_regime_failure_le {n k ℓ : ℕ} (hk : 0 < k) (hkn : k < n)
    {S : Finset (Fin n)} (hS : S.card = k) {δ : ℝ} (hδ0 : 0 < δ)
    (h3m_lt : 3 * ((n - k : ℕ) : ℝ) < (n : ℝ))
    (hregime : 3 * ((n - k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((n - k : ℕ) : ℝ)) ≤ (n : ℝ))
    (hℓ : (k : ℝ) * Real.log ((n - k : ℕ) : ℝ) +
      (k : ℝ) * (1 + Real.log (1 / δ)) / (1 - 3 * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ (ℓ : ℝ)) :
    (∑ G : Finset (Fin n), if Finset.univ \ G ≠ S then algorithm1Dist S ℓ G else 0) ≤ δ :=
  (algorithm1Dist_failure_prob_le_expected_symDiff S ℓ).trans
    ((algorithm1Dist_expected_symDiff_le hk hkn hS h3m_lt.le ℓ).trans
      (theorem1_2_quantum_original_regime hk hkn hδ0 h3m_lt hregime hℓ))

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
