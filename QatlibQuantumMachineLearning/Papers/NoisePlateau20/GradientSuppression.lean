module

public import QatlibQuantumMachineLearning.Papers.NoisePlateau20.PauliNoiseContraction

/-!
# Noise-induced barren plateaus: cost concentration, gradient suppression, and extensions

Formalizes the main theorems, corollaries, and extensions of Wang, Fontana, Cerezo, Sharma,
Sone, Cincio, and Coles (arXiv:2007.14384v6, `NoisePlateau20`):
- **Lemma 1 (Eqs. 9–10, c010)**: noisy cost concentration
  `|C̃ - Tr(O)/2ⁿ| ≤ √(2 ln 2) N_O ‖ω‖_∞ √n q^(cL + 1)` by moving the final self-adjoint Pauli
  noise layer onto the traceless Pauli observable and applying trace Hölder;
- **Theorem 1 (Eqs. 11–12, c011)**: noise-induced barren plateau gradient bound
  `|∂_{lm} C̃| ≤ √(8 ln 2) N_O ‖ω‖_∞ ‖η_lm‖_1 √n q^(cL + 1)` via Supplementary Lemma 8 branch
  decomposition and cancellation of the shared maximally mixed fixed point;
- **Supplementary Note 2(a) (Eqs. 98–101, c012)**: depolarizing factorization `p = 4 min_i p_i`,
  `q̂ = 1 - p` yielding the alternate decay factor `q q̂^L`;
- **Corollary 1 (Eqs. 13–14, c013)**: exponential-in-`n` gradient suppression `O(2^(-α n))` at
  linear depth `L ≥ γ n` with polynomial prefactor;
- **Remark 1 (Eqs. 15–16, c014)**: shared / affine-tied parameters across `g` slots;
- **Proposition 1 (Eqs. 17–18, c016)**: symmetric local bit-flip readout noise (`0 ≤ q_M ≤ 1`)
  contributing the extra locality factor `q_M^(w_min)`;
- **Corollary 2 & Remark 4 (Eqs. 19–20, 125–129, c017, c021)**: QAOA depth `L = p(k_P + k_M)` and
  finite dataset-summed training cost gradient bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NoisePlateau20

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- Traceless Pauli-expanded observable `O_tl = ∑_{w ∈ S} ω_w P_w` supported on a finite set `S`
of non-identity Pauli words. -/
noncomputable def pauliObservable {n : ℕ} (S : Finset (Fin n → Fin 4))
    (ω : (Fin n → Fin 4) → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ w ∈ S, (ω w : ℂ) • pauliWord w

/-- Operator-norm contraction of a Pauli-expanded observable under the final self-adjoint
tensor local Pauli noise layer: if `S` contains no identity word, `∀ w ∈ S, |ω w| ≤ ωMax`, and
every local Pauli rate has magnitude at most `q ∈ [0, 1]`, then
`‖𝒩(O_tl)‖_op ≤ q · |S| · ωMax`. -/
theorem opNorm_tensorPauliChannel_pauliObservable_le {n : ℕ}
    (qX qY qZ : Fin n → ℝ) {q ωMax : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) (hω : ∀ w ∈ S, |ω w| ≤ ωMax) :
    ‖tensorPauliChannel qX qY qZ (pauliObservable S ω)‖ ≤ q * (S.card : ℝ) * ωMax := by
  have hact :
      tensorPauliChannel qX qY qZ (pauliObservable S ω) =
        ∑ w ∈ S, ((pauliChannelEigenvalue qX qY qZ w * ω w : ℝ) : ℂ) • pauliWord w := by
    unfold pauliObservable tensorPauliChannel
    have hcoeff (u : Fin n → Fin 4) :
        pauliCoefficient (∑ w ∈ S, (ω w : ℂ) • pauliWord w) u =
          if u ∈ S then (ω u : ℂ) else 0 := by
      unfold pauliCoefficient
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        rw [Finset.sum_eq_single u]
        · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
          simp only [↓reduceIte]
          have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
          calc (1 / 2 : ℂ) ^ n * ((ω u : ℂ) * (2 : ℂ) ^ n)
              = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * (ω u : ℂ) := by ring
            _ = (ω u : ℂ) := by rw [h1, one_mul]
        · intro w _ hwu
          have huw : u ≠ w := Ne.symm hwu
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
          simp only [huw, ↓reduceIte, mul_zero]
        · intro hnu; exact absurd hu hnu
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwu : u ≠ w := fun heq => hu (heq ▸ hw)
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
        simp only [hwu, ↓reduceIte, mul_zero]
    simp_rw [hcoeff]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp [hw, Complex.ofReal_mul]
    · intro w _ hnw
      simp [hnw]
  rw [hact]
  calc ‖∑ w ∈ S, ((pauliChannelEigenvalue qX qY qZ w * ω w : ℝ) : ℂ) • pauliWord w‖
      ≤ ∑ w ∈ S, ‖((pauliChannelEigenvalue qX qY qZ w * ω w : ℝ) : ℂ) • pauliWord w‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _w ∈ S, q * ωMax := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h1 : |pauliChannelEigenvalue qX qY qZ w| ≤ q :=
          abs_pauliChannelEigenvalue_le_of_ne_zero qX qY qZ hq0 hq1 hX hY hZ (hS w hw)
        have h2 : |ω w| ≤ ωMax := hω w hw
        have h3 : ‖pauliWord w‖ ≤ 1 := opNorm_pauliWord_le_one w
        have h12 : |pauliChannelEigenvalue qX qY qZ w| * |ω w| ≤ q * ωMax :=
          mul_le_mul h1 h2 (abs_nonneg _) hq0
        calc |pauliChannelEigenvalue qX qY qZ w| * |ω w| * ‖pauliWord w‖
            ≤ |pauliChannelEigenvalue qX qY qZ w| * |ω w| * 1 :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |pauliChannelEigenvalue qX qY qZ w| * |ω w| := mul_one _
          _ ≤ q * ωMax := h12
    _ = q * (S.card : ℝ) * ωMax := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Lemma 1 (Eqs. 9–10, cost concentration)**:
Moving the final self-adjoint Pauli channel `𝒩` onto the traceless Pauli observable `O_tl`
and applying trace Hölder (`|Tr(A B)| ≤ ‖A‖₁ ‖B‖_op`) together with `suppLemma7_trace_norm_decay`
gives:
`|Re Tr(O_tl 𝒩(ρ_L - I/2ⁿ))| ≤ √(2 ln 2) · N_O · ‖ω‖_∞ · √n · q^(c L + 1)`,
where `c = 1 / (2 ln 2)` and `N_O = |S|`. -/
theorem lemma1_noisy_cost_concentration {n L : ℕ}
    (qX qY qZ : Fin n → ℝ) {q ωMax traceNormL : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (Δρ : Matrix (Reg n) (Reg n) ℂ)
    (hholder : |(Matrix.trace (tensorPauliChannel qX qY qZ (pauliObservable S ω) * Δρ)).re| ≤
      traceNormL * ‖tensorPauliChannel qX qY qZ (pauliObservable S ω)‖)
    (hdecay : traceNormL ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ)) *
      q ^ ((1 / (2 * Real.log 2)) * (L : ℝ))) :
    |(Matrix.trace (pauliObservable S ω * tensorPauliChannel qX qY qZ Δρ)).re| ≤
      Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1) := by
  rw [tensorPauliChannel_selfAdjoint]
  have hop := opNorm_tensorPauliChannel_pauliObservable_le qX qY qZ (le_of_lt hq0) hq1 hX hY hZ
    S hS ω hω
  have h1 :
      |(Matrix.trace (tensorPauliChannel qX qY qZ (pauliObservable S ω) * Δρ)).re| ≤
        (Real.sqrt (2 * Real.log 2 * (n : ℝ)) * q ^ ((1 / (2 * Real.log 2)) * (L : ℝ))) *
          (q * (S.card : ℝ) * ωMax) := by
    calc |(Matrix.trace (tensorPauliChannel qX qY qZ (pauliObservable S ω) * Δρ)).re|
        ≤ traceNormL * ‖tensorPauliChannel qX qY qZ (pauliObservable S ω)‖ := hholder
      _ ≤ (Real.sqrt (2 * Real.log 2 * (n : ℝ)) * q ^ ((1 / (2 * Real.log 2)) * (L : ℝ))) *
            (q * (S.card : ℝ) * ωMax) :=
          mul_le_mul hdecay hop (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt hq0) _))
  refine h1.trans (le_of_eq ?_)
  have hlog2 : 0 ≤ 2 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  rw [Real.sqrt_mul hlog2 (n : ℝ), Real.rpow_add hq0, Real.rpow_one]
  ring

/-- **Theorem 1 (Eqs. 11–12, Noise-Induced Barren Plateau)**:
When the derivative `∂_{lm} C̃` decomposes over the Pauli terms `H_lm = ∑_{ν ∈ T} η_ν P_ν`
into shifted branches `∂_{lm} C̃ = ∑_{ν ∈ T} η_ν (C_ν^+ - C_ν^-)` (via Supplementary Lemma 8),
and each shifted branch concentrates around the same maximally mixed cost `c₀ = Tr(O)/2ⁿ`
with deviation at most `G = √(2 ln 2) N_O ‖ω‖_∞ √n q^(cL + 1)` (by Lemma 1), the shared
center `c₀` cancels and yields:
`|∂_{lm} C̃| ≤ √(8 ln 2) · N_O · ‖ω‖_∞ · (∑_{ν ∈ T} |η_ν|) · √n · q^(cL + 1)`. -/
theorem theorem1_noisy_gradient_bound {I : Type*} (T : Finset I)
    (η : I → ℝ) (cPlus cMinus : I → ℝ) (c₀ : ℝ)
    {n L : ℕ} {q N_O ωMax : ℝ}
    (hplus : ∀ ν ∈ T, |cPlus ν - c₀| ≤
      Real.sqrt (2 * Real.log 2) * N_O * ωMax * Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1))
    (hminus : ∀ ν ∈ T, |cMinus ν - c₀| ≤
      Real.sqrt (2 * Real.log 2) * N_O * ωMax * Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1)) :
    |∑ ν ∈ T, η ν * (cPlus ν - cMinus ν)| ≤
      Real.sqrt (8 * Real.log 2) * N_O * ωMax * (∑ ν ∈ T, |η ν|) * Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1) := by
  set G : ℝ := Real.sqrt (2 * Real.log 2) * N_O * ωMax * Real.sqrt (n : ℝ) *
      q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1)
  have hbranch : ∀ ν ∈ T, |cPlus ν - cMinus ν| ≤ 2 * G := by
    intro ν hν
    have hsplit : cPlus ν - cMinus ν = (cPlus ν - c₀) - (cMinus ν - c₀) := by ring
    rw [hsplit]
    calc |(cPlus ν - c₀) - (cMinus ν - c₀)|
        ≤ |cPlus ν - c₀| + |cMinus ν - c₀| := abs_sub _ _
      _ ≤ G + G := add_le_add (hplus ν hν) (hminus ν hν)
      _ = 2 * G := by ring
  have hsum :
      |∑ ν ∈ T, η ν * (cPlus ν - cMinus ν)| ≤ (∑ ν ∈ T, |η ν|) * (2 * G) := by
    calc |∑ ν ∈ T, η ν * (cPlus ν - cMinus ν)|
        ≤ ∑ ν ∈ T, |η ν * (cPlus ν - cMinus ν)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ν ∈ T, |η ν| * |cPlus ν - cMinus ν| :=
          Finset.sum_congr rfl fun ν _ => abs_mul _ _
      _ ≤ ∑ ν ∈ T, |η ν| * (2 * G) :=
          Finset.sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left (hbranch ν hν) (abs_nonneg _)
      _ = (∑ ν ∈ T, |η ν|) * (2 * G) := (Finset.sum_mul _ _ _).symm
  refine hsum.trans (le_of_eq ?_)
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hsqrt8 : Real.sqrt (8 * Real.log 2) = 2 * Real.sqrt (2 * Real.log 2) := by
    calc Real.sqrt (8 * Real.log 2)
        = Real.sqrt (4 * (2 * Real.log 2)) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (2 * Real.log 2) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (2 * Real.log 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp [G]
  rw [hsqrt8]
  ring

/-- **Supplementary Note 2(a) (Eqs. 98–101)**:
For a single-qubit Pauli mixture `p_0 + p_1 + p_2 + p_3 = 1` with `p_i ≥ 0`, factoring out
depolarizing probability `p = 4 min_i p_i` leaves a valid residual Pauli probability distribution
`p'_i = (p_i - p/4) / (1 - p)` (whenever `p < 1`), yielding contraction factor `q̂ = 1 - p`
per layer and overall bound `q q̂^L` when combined with `suppLemma5_depolarizing_entropy_decay`. -/
theorem pauli_mixture_depolarizing_factorization (p : Fin 4 → ℝ)
    (hsum : ∑ i : Fin 4, p i = 1)
    {pMin : ℝ} (hmin : ∀ i, pMin ≤ p i) (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin < 1) :
    let dep := 4 * pMin
    let qHat := 1 - dep
    let pRes : Fin 4 → ℝ := fun i => (p i - dep / 4) / qHat
    (0 < qHat ∧ qHat ≤ 1) ∧
    (∀ i, 0 ≤ pRes i) ∧
    (∑ i : Fin 4, pRes i = 1) ∧
    (∀ i, p i = dep * (1 / 4) + qHat * pRes i) := by
  intro dep qHat pRes
  have hqpos : 0 < qHat := by dsimp [qHat, dep]; linarith
  have hqle1 : qHat ≤ 1 := by dsimp [qHat, dep]; linarith
  refine ⟨⟨hqpos, hqle1⟩, ?_, ?_, ?_⟩
  · intro i
    dsimp [pRes, dep]
    exact div_nonneg (by linarith [hmin i]) (le_of_lt hqpos)
  · dsimp [pRes]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have h4 : (4 : ℕ) • (dep / 4) = dep := by rw [nsmul_eq_mul]; norm_num; ring
    rw [h4]
    exact div_self (ne_of_gt hqpos)
  · intro i
    dsimp [pRes]
    rw [mul_div_cancel₀ _ (ne_of_gt hqpos)]
    ring

/-- **Corollary 1 (Eqs. 13–14, exponential gradient suppression)**:
For fixed local noise parameter `0 < q < 1`, linear depth `L ≥ γ n` (`γ > 0`), and any
polynomial prefactor `P ≤ C · 2^(β n)` with `0 ≤ β < c γ (-log₂ q)` (`c = 1/(2 ln 2)`),
the Theorem 1 bound decays exponentially in `n`:
`P · q^(c L + 1) ≤ (C q) · 2^(-α n)` with strictly positive rate `α = c γ (-log₂ q) - β > 0`. -/
theorem corollary1_exponential_gradient_suppression {n L : ℕ}
    {q γ P C β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hL : γ * (n : ℝ) ≤ (L : ℝ)) (hP0 : 0 ≤ P) (hP : P ≤ C * (2 : ℝ) ^ (β * (n : ℝ)))
    (hβ : β < (1 / (2 * Real.log 2)) * γ * (-Real.logb 2 q)) :
    let α := (1 / (2 * Real.log 2)) * γ * (-Real.logb 2 q) - β
    0 < α ∧
    P * q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1) ≤ (C * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α
  set c : ℝ := 1 / (2 * Real.log 2)
  have hc0 : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hα : 0 < α := by dsimp [α, c]; linarith
  refine ⟨hα, ?_⟩
  have hqL : q ^ (c * (L : ℝ)) ≤ q ^ (c * γ * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hq0 (le_of_lt hq1) ?_
    have := mul_le_mul_of_nonneg_left hL (le_of_lt hc0)
    linarith
  have hq_eq : q ^ (c * γ * (n : ℝ)) = (2 : ℝ) ^ (-(c * γ * (-Real.logb 2 q)) * (n : ℝ)) := by
    have hbase : q = (2 : ℝ) ^ Real.logb 2 q :=
      (Real.rpow_logb (by norm_num) (by norm_num) hq0).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h1 : P * q ^ (c * (L : ℝ) + 1) ≤
      (C * (2 : ℝ) ^ (β * (n : ℝ))) * (q ^ (c * γ * (n : ℝ)) * q) := by
    rw [Real.rpow_add hq0, Real.rpow_one]
    exact mul_le_mul hP (mul_le_mul_of_nonneg_right hqL (le_of_lt hq0))
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hq0) _) (le_of_lt hq0))
      (le_trans hP0 hP)
  refine h1.trans (le_of_eq ?_)
  rw [hq_eq]
  have hcomb : (2 : ℝ) ^ (β * (n : ℝ)) * (2 : ℝ) ^ (-(c * γ * (-Real.logb 2 q)) * (n : ℝ)) =
      (2 : ℝ) ^ (-α * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; dsimp [α, c]; ring
  calc (C * (2 : ℝ) ^ (β * (n : ℝ))) * ((2 : ℝ) ^ (-(c * γ * (-Real.logb 2 q)) * (n : ℝ)) * q)
      = (C * q) * ((2 : ℝ) ^ (β * (n : ℝ)) *
          (2 : ℝ) ^ (-(c * γ * (-Real.logb 2 q)) * (n : ℝ))) := by ring
    _ = (C * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by rw [hcomb]

/-- **Remark 1 (Eqs. 15–16, shared / affine-tied parameters)**:
When a parameter `θ` enters `g` slots with affine slopes `a_s` and per-slot derivative bounds
`|∂_s C̃| ≤ B`, the chain-rule total derivative satisfies
`|∑_{s ∈ G} a_s ∂_s C̃| ≤ (∑_{s ∈ G} |a_s|) · B` (and `g · B` for equal unit ties `a_s = 1`). -/
theorem remark1_shared_parameter_gradient_bound {J : Type*} (G : Finset J)
    (a dC : J → ℝ) {B : ℝ} (hB : ∀ s ∈ G, |dC s| ≤ B) :
    |∑ s ∈ G, a s * dC s| ≤ (∑ s ∈ G, |a s|) * B := by
  calc |∑ s ∈ G, a s * dC s|
      ≤ ∑ s ∈ G, |a s * dC s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ G, |a s| * |dC s| := Finset.sum_congr rfl fun s _ => abs_mul _ _
    _ ≤ ∑ s ∈ G, |a s| * B :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hB s hs) (abs_nonneg _)
    _ = (∑ s ∈ G, |a s|) * B := (Finset.sum_mul _ _ _).symm

/-- **Proposition 1 (Eqs. 17–18, measurement readout noise)**:
Under independent symmetric local bit-flip readout noise with contraction parameter
`0 ≤ q_M ≤ 1` (flip probability `(1 - q_M) / 2`), each Pauli string `P_w` of weight
`pauliWeight w ≥ wMin` is attenuated by `q_M ^ (pauliWeight w) ≤ q_M ^ wMin`.
Combined with the final Pauli circuit noise layer `q`, the effective observable operator norm
satisfies `‖𝒩_M(𝒩(O_tl))‖_op ≤ q_M ^ wMin · q · N_O · ‖ω‖_∞`, multiplying both the Lemma 1
cost-concentration bound and Theorem 1 gradient bound by `q_M ^ wMin`. -/
theorem proposition1_readout_noise_attenuation {n : ℕ}
    (qX qY qZ : Fin n → ℝ) {q qM ωMax : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqM0 : 0 ≤ qM) (hqM1 : qM ≤ 1)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    (S : Finset (Fin n → Fin 4)) (wMin : ℕ)
    (hS : ∀ w ∈ S, w ≠ 0 ∧ wMin ≤ pauliWeight w)
    (ω : (Fin n → Fin 4) → ℝ) (hω : ∀ w ∈ S, |ω w| ≤ ωMax) :
    ‖tensorPauliChannel (fun _ => qM) (fun _ => qM) (fun _ => qM)
        (tensorPauliChannel qX qY qZ (pauliObservable S ω))‖ ≤
      qM ^ wMin * (q * (S.card : ℝ) * ωMax) := by
  have hcomp :
      tensorPauliChannel (fun _ => qM) (fun _ => qM) (fun _ => qM)
        (tensorPauliChannel qX qY qZ (pauliObservable S ω)) =
      tensorPauliChannel qX qY qZ
        (pauliObservable S (fun w => qM ^ pauliWeight w * ω w)) := by
    have hMeig (w : Fin n → Fin 4) :
        pauliChannelEigenvalue (fun _ => qM) (fun _ => qM) (fun _ => qM) w = qM ^ pauliWeight w := by
      unfold pauliChannelEigenvalue pauliWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => w j ≠ 0)]
      have h1 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
            pauliSiteRate (fun _ => qM) (fun _ => qM) (fun _ => qM) j (w j) =
          qM ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by
        calc ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
              pauliSiteRate (fun _ => qM) (fun _ => qM) (fun _ => qM) j (w j)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0), qM := by
                refine Finset.prod_congr rfl fun j hj => ?_
                have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
                unfold pauliSiteRate; simp only [hne, ↓reduceIte]; split_ifs <;> rfl
          _ = qM ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by simp
      have h2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬w j ≠ 0),
            pauliSiteRate (fun _ => qM) (fun _ => qM) (fun _ => qM) j (w j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hz : w j = 0 := by simpa [Finset.mem_filter] using hj
        simp [pauliSiteRate, hz]
      rw [h1, h2, mul_one]
    have hcoeff_obs (f : (Fin n → Fin 4) → ℝ) (u : Fin n → Fin 4) :
        pauliCoefficient (pauliObservable S f) u = if u ∈ S then (f u : ℂ) else 0 := by
      unfold pauliObservable pauliCoefficient
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        rw [Finset.sum_eq_single u]
        · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
          simp only [↓reduceIte]
          have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
          calc (1 / 2 : ℂ) ^ n * ((f u : ℂ) * (2 : ℂ) ^ n)
              = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * (f u : ℂ) := by ring
            _ = (f u : ℂ) := by rw [h1, one_mul]
        · intro w _ hwu
          have huw : u ≠ w := Ne.symm hwu
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
          simp only [huw, ↓reduceIte, mul_zero]
        · intro hnu; exact absurd hu hnu
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwu : u ≠ w := fun heq => hu (heq ▸ hw)
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
        simp only [hwu, ↓reduceIte, mul_zero]
    have hcoeff_N (A : Matrix (Reg n) (Reg n) ℂ) (u : Fin n → Fin 4) :
        pauliCoefficient (tensorPauliChannel qX qY qZ A) u =
          (pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u := by
      unfold pauliCoefficient tensorPauliChannel
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.sum_eq_single u]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
        simp only [↓reduceIte]
        have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 2 : ℂ) ^ n * ((pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u * (2 : ℂ) ^ n)
            = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) *
                ((pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u) := by ring
          _ = (pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u := by rw [h1, one_mul]
      · intro w _ hwu
        have huw : u ≠ w := Ne.symm hwu
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
        simp only [huw, ↓reduceIte, mul_zero]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    change (∑ w : Fin n → Fin 4,
        ((pauliChannelEigenvalue (fun _ => qM) (fun _ => qM) (fun _ => qM) w : ℂ) *
          pauliCoefficient (tensorPauliChannel qX qY qZ (pauliObservable S ω)) w) • pauliWord w) =
      (∑ w : Fin n → Fin 4,
        ((pauliChannelEigenvalue qX qY qZ w : ℂ) *
          pauliCoefficient (pauliObservable S (fun w => qM ^ pauliWeight w * ω w)) w) • pauliWord w)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hMeig w, hcoeff_N, hcoeff_obs, hcoeff_obs]
    split_ifs
    · congr 1; push_cast; ring
    · simp
  rw [hcomp]
  have hω_scaled : ∀ w ∈ S, |qM ^ pauliWeight w * ω w| ≤ qM ^ wMin * ωMax := by
    intro w hw
    rw [abs_mul, abs_of_nonneg (pow_nonneg hqM0 _)]
    have hpow : qM ^ pauliWeight w ≤ qM ^ wMin :=
      pow_le_pow_of_le_one hqM0 hqM1 (hS w hw).2
    exact mul_le_mul hpow (hω w hw) (abs_nonneg _) (pow_nonneg hqM0 _)
  have hbound := opNorm_tensorPauliChannel_pauliObservable_le qX qY qZ hq0 hq1 hX hY hZ S
    (fun w hw => (hS w hw).1) (fun w => qM ^ pauliWeight w * ω w) hω_scaled
  linarith [show q * (S.card : ℝ) * (qM ^ wMin * ωMax) =
    qM ^ wMin * (q * (S.card : ℝ) * ωMax) by ring]

/-- **Corollary 2 & Remark 4 (Eqs. 19–20, 125–129)**:
For a finite training dataset `D` of `(ρ_i, O_i)` pairs evaluated through a common noisy
`p`-round QAOA circuit of total depth `L = p * (k_P + k_M)` with `g` tied parameter slots,
summing the per-datum Theorem 1 + Remark 1 bounds replaces `N_O ‖ω‖_∞` by
`∑_{i ∈ D} N_{O_i} ‖ω_i‖_∞`. -/
theorem remark4_training_sum_gradient_bound {I : Type*} (D : Finset I)
    (dC : I → ℝ) (N_O ωMax : I → ℝ) {g n p kP kM : ℕ} {q ηL1 : ℝ}
    (hitem : ∀ i ∈ D, |dC i| ≤
      (g : ℝ) * Real.sqrt (8 * Real.log 2) * N_O i * ωMax i * ηL1 * Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * ((p * (kP + kM) : ℕ) : ℝ) + 1)) :
    |∑ i ∈ D, dC i| ≤
      (g : ℝ) * Real.sqrt (8 * Real.log 2) * (∑ i ∈ D, N_O i * ωMax i) * ηL1 *
        Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * ((p * (kP + kM) : ℕ) : ℝ) + 1) := by
  calc |∑ i ∈ D, dC i|
      ≤ ∑ i ∈ D, |dC i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ D,
          (g : ℝ) * Real.sqrt (8 * Real.log 2) * N_O i * ωMax i * ηL1 * Real.sqrt (n : ℝ) *
            q ^ ((1 / (2 * Real.log 2)) * ((p * (kP + kM) : ℕ) : ℝ) + 1) :=
        Finset.sum_le_sum hitem
    _ = (g : ℝ) * Real.sqrt (8 * Real.log 2) * (∑ i ∈ D, N_O i * ωMax i) * ηL1 *
          Real.sqrt (n : ℝ) *
          q ^ ((1 / (2 * Real.log 2)) * ((p * (kP + kM) : ℕ) : ℝ) + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

end QatlibQuantumMachineLearning.Papers.NoisePlateau20
