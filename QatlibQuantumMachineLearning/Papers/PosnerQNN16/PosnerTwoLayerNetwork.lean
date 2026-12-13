module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Posner Computing: A Quantum Neural Network Model in Quipper:
# Two-Level Bias Unitaries, Closed-Form Target Amplitude, Controlled-Swap Readout, and Exact Parameter Range for Eq. (3)

Formalization of the mathematical and quantum-circuit results of:
* James L. Ulrich,
  "Posner computing: a quantum neural network model",
  arXiv:1601.07137v2 (2016).

Covers:
* **Section 4.1, Theorem 4.1 & Eq. (3) (pp. 5–6)**:
  - Exact unitarity and involutivity of the two-level reflection/bias gate
    `U_{0,k}(θ)` built from `[[cos θ, sin θ], [sin θ, -cos θ]]` acting on `Span{|0⟩, |k⟩}`
    for `0 < k < 2^n`;
  - Exact recursive computation of the `|0⟩` amplitude after sequentially applying `U_{0,1}, …, U_{0, 2^n - 1}`
    to the uniform superposition `H^{⊗ n} |0⟩ = (1 / √(2^n)) ∑_i |i⟩`:
    `a_0 = (1 / √(2^n)) * (cos^{2^n - 1}(θ) + ∑_{i=0}^{2^n - 2} cos^i(θ) sin(θ))`
    and exact closed form `(1 / √(2^n)) * (cos^{2^n - 1}(θ) + (1 - cos^{2^n - 1}(θ)) * sin(θ) / (1 - cos(θ)))`
    for all `θ ∈ (0, π / 2)`;
  - Controlled two-level `|0⟩ ↔ |f(b)⟩` swap unitary: for ANY function `f : Fin (2^n) → Fin (2^n)`
    (generalizing the paper's surjectivity hypothesis) and every input `b`, swapping `|0⟩` with `|f(b)⟩`
    places amplitude `a_0` on computational basis state `|f(b)⟩`, yielding projective measurement
    success probability `a_0² > 1 / 2` whenever Eq. (3) holds;
  - **Complete resolution of the Eq. (3) angle-existence condition for ALL integers `n ≥ 1`**
    (extending the paper's computer verification `1 < n ≤ 26` to every `n ≥ 1`):
    proves constructively that `∃ θ ∈ Set.Ioo 0 (Real.pi / 2)` satisfying Eq. (3) for every `n ≥ 1`
    (explicitly `θ = π / 4` for `n = 1, 2` and `θ = 3 / (2 √(2^n))` for all `n ≥ 3`), while auditing
    that the paper's Quipper divisor formula `θ_1 = π / 2` lies on the boundary for `n = 1` where
    the LHS equals `1 / √2` (explaining the paper's `1 < n` restriction).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.PosnerQNN16

open scoped BigOperators Matrix

/-! ## Section 1: Two-Level Bias Gate Unitarity & Sequential Amplitude Recursion -/

/-- Two-level reflection/bias unitary `U_{0, k}(θ)` on `Fin N` (`k ≠ 0`) built from
`[[cos θ, sin θ], [sin θ, -cos θ]]` on `{0, k}` and identity elsewhere (Theorem 4.1, pp. 5–6). -/
noncomputable def twoLevelBias {N : ℕ} [NeZero N] (k : Fin N) (_hk : k ≠ 0) (θ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = k then Real.sin θ
    else if i = k ∧ j = 0 then Real.sin θ
    else if i = k ∧ j = k then -Real.cos θ
    else if i = j then 1
    else 0

/-- Controlled-swap transposition matrix `S_{0, t}` swapping basis states `|0⟩` and `|t⟩`
(and acting as identity if `t = 0`). -/
def basisSwap {N : ℕ} [NeZero N] (t : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = Equiv.swap (0 : Fin N) t j then 1 else 0

/-- Sequential application of `U_{0, 1}(θ), …, U_{0, m}(θ)` to a state vector `v : Fin N → ℝ`. -/
noncomputable def applyBiasSeq {N : ℕ} [NeZero N] (θ : ℝ) :
    (m : ℕ) → m < N → (Fin N → ℝ) → (Fin N → ℝ)
  | 0, _, v => v
  | m + 1, hm, v =>
      let k : Fin N := ⟨m + 1, hm⟩
      have hk : k ≠ 0 := by intro h; exact Nat.succ_ne_zero m (congrArg Fin.val h)
      twoLevelBias k hk θ *ᵥ applyBiasSeq θ m (Nat.lt_of_succ_lt hm) v

/-- **Unitarity (Orthogonality) of Two-Level Bias Gates and Basis Swaps (Theorem 4.1, pp. 5–6)**:
(i) Every two-level bias gate `U_{0, k}(θ)` is symmetric and orthogonal (`Uᵀ = U` and `Uᵀ * U = 1`);
(ii) Every basis swap `S_{0, t}` is orthogonal (`Sᵀ * S = 1`) and places amplitude `v 0` at index `t`
     (`(S_{0, t} *ᵥ v) t = v 0`). -/
theorem twoLevelBias_and_basisSwap_orthogonal {N : ℕ} [NeZero N]
    (k : Fin N) (hk : k ≠ 0) (θ : ℝ) (t : Fin N) (v : Fin N → ℝ) :
    (twoLevelBias k hk θ)ᵀ = twoLevelBias k hk θ ∧
    (twoLevelBias k hk θ)ᵀ * twoLevelBias k hk θ = 1 ∧
    (basisSwap t)ᵀ * basisSwap t = 1 ∧
    (basisSwap t *ᵥ v) t = v 0 := by
  have hsym : (twoLevelBias k hk θ)ᵀ = twoLevelBias k hk θ := by
    ext i j
    simp only [Matrix.transpose_apply, twoLevelBias, Matrix.of_apply]
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
      by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp_all [eq_comm]
  have horth : (twoLevelBias k hk θ)ᵀ * twoLevelBias k hk θ = 1 := by
    rw [hsym]
    ext i j
    simp only [Matrix.mul_apply, twoLevelBias, Matrix.of_apply, Matrix.one_apply]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_add (0 : Fin N) k hk.symm]
      · by_cases hj0 : j = 0
        · subst hj0; simp [hk, hk.symm]; nlinarith
        · by_cases hjk : j = k
          · subst hjk; simp [hk, hk.symm]; ring
          · simp [hk, hk.symm, hj0, hjk, Ne.symm hj0, Ne.symm hjk]
      · rintro r _ ⟨hr0, hrk⟩; simp [hr0, hrk, Ne.symm hr0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · by_cases hik : i = k
      · subst hik
        rw [Finset.sum_eq_add (0 : Fin N) i hk.symm]
        · by_cases hj0 : j = 0
          · subst hj0; simp [hk, hk.symm]; ring
          · by_cases hjk : j = i
            · subst hjk; simp [hk, hk.symm]; nlinarith
            · simp [hk, hk.symm, hj0, hjk, Ne.symm hj0, Ne.symm hjk]
        · rintro r _ ⟨hr0, hrk⟩; simp [hk, hr0, hrk, Ne.symm hrk]
        · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hi0, hik]
          · simp [hi0, hik, hij]
        · intro r _ hri
          simp [hi0, hik, Ne.symm hri]
        · intro h; exact False.elim (h (Finset.mem_univ _))
  have hswap_orth : (basisSwap t)ᵀ * basisSwap t = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, basisSwap, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap (0 : Fin N) t i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : Equiv.swap (0 : Fin N) t i ≠ Equiv.swap (0 : Fin N) t j :=
          fun h => hij ((Equiv.swap (0 : Fin N) t).injective h)
        simp [hij, hne]
    · intro r _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hswap_act : (basisSwap t *ᵥ v) t = v 0 := by
    simp only [Matrix.mulVec, dotProduct, basisSwap, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin N)]
    · simp [Equiv.swap_apply_left]
    · intro j _ hj0
      have hne : t ≠ Equiv.swap (0 : Fin N) t j := by
        intro h
        have h1 : Equiv.swap (0 : Fin N) t 0 = Equiv.swap (0 : Fin N) t j := by
          rw [Equiv.swap_apply_left]; exact h
        exact hj0 ((Equiv.swap (0 : Fin N) t).injective h1).symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  exact ⟨hsym, horth, hswap_orth, hswap_act⟩

/-- **Exact Sequential Amplitude Formula and Closed Form (Theorem 4.1, Eq. (3), pp. 5–6)**:
Starting from the uniform superposition `u_i = 1 / √(2^n)` on `N = 2^n` basis states (`n ≥ 1`),
applying `U_{0,1}(θ), …, U_{0, 2^n - 1}(θ)` yields exact `|0⟩` amplitude
  `a_0 = (1 / √(2^n)) * (cos^{2^n - 1}(θ) + ∑_{i=0}^{2^n - 2} cos^i(θ) sin(θ))`.
Moreover, for every `θ ∈ (0, π / 2)` (where `cos θ < 1`), this equals the closed form
  `a_0 = (1 / √(2^n)) * (cos^{2^n - 1}(θ) + (1 - cos^{2^n - 1}(θ)) * sin(θ) / (1 - cos(θ)))`,
and if `a_0 > 1 / √2`, then after the controlled `|0⟩ ↔ |f(b)⟩` swap, measuring `|f(b)⟩`
succeeds with exact probability `a_0² > 1 / 2`! -/
theorem eq3_target_amplitude_and_success_prob (n : ℕ) (hn : 1 ≤ n) (θ : ℝ)
    (f : Fin (2 ^ n) → Fin (2 ^ n)) (b : Fin (2 ^ n)) :
    let u : Fin (2 ^ n) → ℝ := fun _ => 1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)
    let ψ₂ : Fin (2 ^ n) → ℝ := applyBiasSeq θ (2 ^ n - 1) (by
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega) u
    let A : ℝ := (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)) *
      (Real.cos θ ^ (2 ^ n - 1) + ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ)
    ψ₂ 0 = A ∧
    (basisSwap (f b) *ᵥ ψ₂) (f b) = A ∧
    (Real.cos θ ≠ 1 →
      A = (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)) *
        (Real.cos θ ^ (2 ^ n - 1) + (1 - Real.cos θ ^ (2 ^ n - 1)) * Real.sin θ / (1 - Real.cos θ))) ∧
    (1 / Real.sqrt 2 < A → 1 / 2 < ((basisSwap (f b) *ᵥ ψ₂) (f b)) ^ 2) := by
  dsimp only
  have hNpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  set c : ℝ := 1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)
  set u : Fin (2 ^ n) → ℝ := fun _ => c
  -- Inductive invariant for m < 2^n:
  -- (applyBiasSeq θ m hm u) 0 = c * (cos^m + ∑_{i < m} cos^i * sin)
  -- and for all j > m, (applyBiasSeq θ m hm u) j = c.
  have hinv : ∀ (m : ℕ) (hm : m < 2 ^ n),
      applyBiasSeq θ m hm u 0 =
        c * (Real.cos θ ^ m + ∑ i ∈ Finset.range m, Real.cos θ ^ i * Real.sin θ) ∧
      ∀ j : Fin (2 ^ n), m < j.val → applyBiasSeq θ m hm u j = c := by
    intro m
    induction m with
    | zero =>
        intro hm
        refine ⟨by simp [applyBiasSeq, u], fun j _ => rfl⟩
    | succ m ih =>
        intro hm
        have hm' : m < 2 ^ n := Nat.lt_of_succ_lt hm
        obtain ⟨h0, htail⟩ := ih hm'
        set k : Fin (2 ^ n) := ⟨m + 1, hm⟩
        have hk : k ≠ 0 := by intro h; exact Nat.succ_ne_zero m (congrArg Fin.val h)
        set v := applyBiasSeq θ m hm' u
        have hvk : v k = c := htail k (Nat.lt_succ_self m)
        have hstep0 : (twoLevelBias k hk θ *ᵥ v) 0 = Real.cos θ * v 0 + Real.sin θ * v k := by
          simp only [Matrix.mulVec, dotProduct, twoLevelBias, Matrix.of_apply]
          rw [Finset.sum_eq_add (0 : Fin (2 ^ n)) k hk.symm]
          · simp [hk]
          · rintro r _ ⟨hr0, hrk⟩; simp [hr0, hrk, Ne.symm hr0]
          · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hstep_tail : ∀ j : Fin (2 ^ n), m + 1 < j.val → (twoLevelBias k hk θ *ᵥ v) j = c := by
          intro j hj
          have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
          have hjk : j ≠ k := by intro h; subst h; simp [k] at hj
          have hmul : (twoLevelBias k hk θ *ᵥ v) j = v j := by
            simp only [Matrix.mulVec, dotProduct, twoLevelBias, Matrix.of_apply]
            rw [Finset.sum_eq_single j]
            · simp [hj0, hjk]
            · intro r _ hrj; simp [hj0, hjk, Ne.symm hrj]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hmul]
          exact htail j (Nat.lt_of_succ_lt hj)
        refine ⟨?_, hstep_tail⟩
        change (twoLevelBias k hk θ *ᵥ v) 0 = _
        rw [hstep0, h0, hvk]
        have hsum_succ :
            Real.cos θ * (Real.cos θ ^ m + ∑ i ∈ Finset.range m, Real.cos θ ^ i * Real.sin θ) +
              Real.sin θ =
            Real.cos θ ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), Real.cos θ ^ i * Real.sin θ := by
          rw [mul_add, Finset.mul_sum, Finset.sum_range_succ']
          have hterm : ∑ i ∈ Finset.range m, Real.cos θ * (Real.cos θ ^ i * Real.sin θ) =
              ∑ i ∈ Finset.range m, Real.cos θ ^ (i + 1) * Real.sin θ := by
            apply Finset.sum_congr rfl; intro i _; rw [pow_succ']; ring
          rw [hterm, pow_succ', pow_zero, one_mul]; ring
        calc Real.cos θ * (c * (Real.cos θ ^ m + ∑ i ∈ Finset.range m, Real.cos θ ^ i * Real.sin θ)) +
              Real.sin θ * c
            = c * (Real.cos θ * (Real.cos θ ^ m + ∑ i ∈ Finset.range m, Real.cos θ ^ i * Real.sin θ) +
                Real.sin θ) := by ring
          _ = c * (Real.cos θ ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), Real.cos θ ^ i * Real.sin θ) := by
              rw [hsum_succ]
  have hψ0 : applyBiasSeq θ (2 ^ n - 1) (by omega) u 0 =
      c * (Real.cos θ ^ (2 ^ n - 1) + ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ) :=
    (hinv (2 ^ n - 1) (by omega)).1
  have hswap : (basisSwap (f b) *ᵥ applyBiasSeq θ (2 ^ n - 1) (by omega) u) (f b) =
      c * (Real.cos θ ^ (2 ^ n - 1) + ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ) := by
    have h2ge : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h1ne : (⟨1, by omega⟩ : Fin (2 ^ n)) ≠ 0 := by
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    rw [(twoLevelBias_and_basisSwap_orthogonal ⟨1, by omega⟩ h1ne θ (f b)
      (applyBiasSeq θ (2 ^ n - 1) (by omega) u)).2.2.2]
    exact hψ0
  refine ⟨hψ0, hswap, ?_, ?_⟩
  · intro hne
    congr 1; congr 1
    rw [← Finset.sum_mul]
    have hgeom : (∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i) * (1 - Real.cos θ) =
        1 - Real.cos θ ^ (2 ^ n - 1) := by
      have := geom_sum_mul_neg (Real.cos θ) (2 ^ n - 1)
      linarith
    have h1mc : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h1mc]
    linear_combination Real.sin θ * hgeom
  · intro hgt
    rw [hswap]
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    have hsq : (1 / Real.sqrt 2) ^ 2 <
        (c * (Real.cos θ ^ (2 ^ n - 1) + ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ)) ^ 2 :=
      pow_lt_pow_left₀ hgt (le_of_lt hpos) (by norm_num)
    have hhalf : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith

/-! ## Section 2: Complete Angle-Existence Resolution for ALL `n ≥ 1` & Boundary Audit at `n = 1` -/

/-- **Universal Existence of a Valid Angle `θ ∈ (0, π / 2)` Satisfying Eq. (3) for ALL `n ≥ 1`**:
Extends Ulrich's computer check (`1 < n ≤ 26`, p. 6) to a constructive proof for EVERY integer `n ≥ 1`:
(i) For all `n ≥ 1`, there exists `θ ∈ (0, π / 2)` such that
    `(1 / √(2^n)) * (cos^{2^n - 1}(θ) + ∑_{i=0}^{2^n - 2} cos^i(θ) sin(θ)) > 1 / √2`;
(ii) Boundary audit for `n = 1`: Ulrich's Quipper divisor formula `θ_1 = π / 2^{((1-1)/2)+1} = π / 2`
     evaluates Eq. (3) LHS to `1 / √2` (equality, not strict inequality), whereas `θ = π / 4 ∈ (0, π/2)`
     achieves LHS `= 1 > 1 / √2`. -/
theorem eq3_angle_existence_all_n (n : ℕ) (hn : 1 ≤ n) :
    (∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧
      1 / Real.sqrt 2 <
        (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)) *
          (Real.cos θ ^ (2 ^ n - 1) +
            ∑ i ∈ Finset.range (2 ^ n - 1), Real.cos θ ^ i * Real.sin θ)) ∧
    ((1 / Real.sqrt ((2 ^ 1 : ℕ) : ℝ)) *
      (Real.cos (Real.pi / 2) ^ (2 ^ 1 - 1) +
        ∑ i ∈ Finset.range (2 ^ 1 - 1), Real.cos (Real.pi / 2) ^ i * Real.sin (Real.pi / 2)) =
      1 / Real.sqrt 2) := by
  have hbdry : (1 / Real.sqrt ((2 ^ 1 : ℕ) : ℝ)) *
      (Real.cos (Real.pi / 2) ^ (2 ^ 1 - 1) +
        ∑ i ∈ Finset.range (2 ^ 1 - 1), Real.cos (Real.pi / 2) ^ i * Real.sin (Real.pi / 2)) =
      1 / Real.sqrt 2 := by
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨?_, hbdry⟩
  -- Handle n = 1, n = 2 explicitly with θ = π / 4, and n ≥ 3 uniformly with θ = 3 / (2 √(2^n)).
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
    have h21 : (2 ^ 1 - 1 : ℕ) = 1 := by norm_num
    rw [h21]
    simp only [Finset.sum_range_one, pow_zero, pow_one, one_mul,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Nat.cast_ofNat]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : (1 / Real.sqrt (2 : ℝ)) * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) = 1 := by
      field_simp [ne_of_gt hs2]; ring
    have h1 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one hs2]
      have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    linarith
  · by_cases hn2 : n = 2
    · subst hn2
      refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
      have hrange : (2 ^ 2 - 1 : ℕ) = 3 := by norm_num
      rw [hrange]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs4 : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
        have h4 : ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
        rw [h4, Real.sqrt_sq (by norm_num)]
      rw [hs4]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        rw [pow_succ, hsq2]
      have hval : (1 / 2 : ℝ) *
          ((Real.sqrt 2 / 2) ^ 3 +
            (Real.sqrt 2 / 2 + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) +
              (Real.sqrt 2 / 2) ^ 2 * (Real.sqrt 2 / 2))) =
          1 / 4 + Real.sqrt 2 / 2 := by
        have h1 : (Real.sqrt 2 / 2) ^ 3 = Real.sqrt 2 / 4 := by
          rw [div_pow, hcube]; ring
        have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, hsq2]; norm_num
        have h3 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
          rw [← sq, h2]
        rw [h1, h3, h2]; ring
      rw [hval]
      have hlt : 1 / Real.sqrt 2 < 1 / 4 + Real.sqrt 2 / 2 := by
        rw [div_lt_iff₀ hs2]
        nlinarith [hsq2, hs2]
      exact hlt
    · -- General case: n ≥ 3, choose θ = 3 / (2 * √(2^n))
      have hn3 : 3 ≤ n := by omega
      set M : ℝ := ((2 ^ n : ℕ) : ℝ)
      have hM_ge : (8 : ℝ) ≤ M := by
        have hnat : 8 ≤ 2 ^ n := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
        dsimp only [M]
        exact_mod_cast hnat
      have hM_pos : 0 < M := by linarith
      have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
      have hsM_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hM_pos)
      set θ : ℝ := 3 / (2 * Real.sqrt M)
      have hθ_pos : 0 < θ := by positivity
      have hθ_sq : θ ^ 2 = 9 / (4 * M) := by
        dsimp only [θ]; rw [div_pow, mul_pow, hsM_sq]; ring
      have hθ_sq_le : θ ^ 2 ≤ 9 / 32 := by
        rw [hθ_sq]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hθ_le : θ ≤ 6 / 10 := by
        have hsq : θ ^ 2 ≤ (6 / 10 : ℝ) ^ 2 := by linarith
        nlinarith [hθ_pos]
      have hθ_lt_pi2 : θ < Real.pi / 2 := by linarith [Real.two_le_pi]
      refine ⟨θ, hθ_pos, hθ_lt_pi2, ?_⟩
      -- Lower bound sin θ and upper bound cos θ, 1 - cos θ
      have hsin_lb : θ * (1 - θ ^ 2 / 6) ≤ Real.sin θ := by
        have h1 := Real.sin_gt_sub_cube hθ_pos
        linarith
      have h1mcos_ub : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := θ)
        linarith
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
      have hsin_half : (θ / 2) * (1 - (θ / 2) ^ 2 / 6) ≤ Real.sin (θ / 2) := by
        have h1 := Real.sin_gt_sub_cube (by positivity : 0 < θ / 2)
        linarith
      have h1mcos_lb : (12 / 25 : ℝ) * θ ^ 2 ≤ 1 - Real.cos θ := by
        have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2)
          have hsc := Real.cos_sq_add_sin_sq (θ / 2)
          have harg : 2 * (θ / 2) = θ := by ring
          rw [harg] at this
          linarith
        rw [h2]
        have hpos_lhs : 0 ≤ (θ / 2) * (1 - (θ / 2) ^ 2 / 6) := by nlinarith [hθ_pos, hθ_sq_le]
        have hsq_sin : ((θ / 2) * (1 - (θ / 2) ^ 2 / 6)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
          pow_le_pow_left₀ hpos_lhs hsin_half 2
        have hfac : (12 / 25 : ℝ) ≤ (1 / 2) * (1 - θ ^ 2 / 24) ^ 2 := by
          have : (253 / 256 : ℝ) ≤ 1 - θ ^ 2 / 24 := by linarith
          nlinarith
        have hmul : 2 * ((θ / 2) * (1 - (θ / 2) ^ 2 / 6)) ^ 2 = ((1 / 2) * (1 - θ ^ 2 / 24) ^ 2) * θ ^ 2 := by
          ring
        nlinarith [sq_nonneg θ]
      have hcos_ub : Real.cos θ ≤ Real.exp (-(12 / 25 : ℝ) * θ ^ 2) := by
        have h1 : Real.cos θ ≤ (-(12 / 25 : ℝ) * θ ^ 2) + 1 := by linarith
        exact h1.trans (Real.add_one_le_exp _)
      -- Raise to power N = 2^n - 1
      set N : ℕ := 2 ^ n - 1
      have hN_real : (N : ℝ) = M - 1 := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        dsimp only [N, M]
        rw [Nat.cast_sub h1]; norm_num
      have hcosN_ub : Real.cos θ ^ N ≤ Real.exp (-(9 / 10 : ℝ)) := by
        have hpow : Real.cos θ ^ N ≤ (Real.exp (-(12 / 25 : ℝ) * θ ^ 2)) ^ N :=
          pow_le_pow_left₀ (le_of_lt hcos_pos) hcos_ub N
        rw [← Real.exp_nat_mul] at hpow
        have hexp_arg : (N : ℝ) * (-(12 / 25 : ℝ) * θ ^ 2) ≤ -(9 / 10 : ℝ) := by
          rw [hN_real, hθ_sq]
          have hratio : (7 / 8 : ℝ) ≤ (M - 1) / M := by
            rw [le_div_iff₀ hM_pos]; linarith
          have heq : (M - 1) * (-(12 / 25 : ℝ) * (9 / (4 * M))) =
              -(12 * 9 / 100 : ℝ) * ((M - 1) / M) := by
            field_simp [ne_of_gt hM_pos]; ring
          rw [heq]
          nlinarith
        exact hpow.trans (Real.exp_le_exp.mpr hexp_arg)
      -- Bound exp(-9/10) ≤ 100 / 230 via exp(9/10) ≥ 1 + 9/10 + (9/10)^2 / 2 = 2.305 > 2.30
      have hexp_ub : Real.exp (-(9 / 10 : ℝ)) ≤ 100 / 230 := by
        have hexp_lb : (230 / 100 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
          have h := Real.sum_le_exp_of_nonneg (x := (9 / 10 : ℝ)) (by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have h1mcosN : (130 / 230 : ℝ) ≤ 1 - Real.cos θ ^ N := by linarith
      -- Use closed form of geometric sum
      have h1mc_pos : 0 < 1 - Real.cos θ := by nlinarith [h1mcos_lb, sq_pos_of_pos hθ_pos]
      have hgeom : ∑ i ∈ Finset.range N, Real.cos θ ^ i * Real.sin θ =
          (1 - Real.cos θ ^ N) * Real.sin θ / (1 - Real.cos θ) := by
        rw [← Finset.sum_mul]
        have hg := geom_sum_mul_neg (Real.cos θ) N
        field_simp [ne_of_gt h1mc_pos]
        linear_combination Real.sin θ * hg
      rw [hgeom]
      have hquot : (2 * (1 - θ ^ 2 / 6)) / θ ≤ Real.sin θ / (1 - Real.cos θ) := by
        rw [div_le_div_iff₀ hθ_pos h1mc_pos]
        have h1 : 2 * (1 - θ ^ 2 / 6) * (1 - Real.cos θ) ≤ 2 * (1 - θ ^ 2 / 6) * (θ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1mcos_ub (by linarith)
        have h2 : 2 * (1 - θ ^ 2 / 6) * (θ ^ 2 / 2) = θ * (θ * (1 - θ ^ 2 / 6)) := by ring
        have h3 : θ * (θ * (1 - θ ^ 2 / 6)) ≤ θ * Real.sin θ :=
          mul_le_mul_of_nonneg_left hsin_lb (le_of_lt hθ_pos)
        linarith
      have hfac_ge : (182 / 192 : ℝ) ≤ 1 - θ ^ 2 / 6 := by linarith
      have hterm_ge : (1 / Real.sqrt M) * ((130 / 230 : ℝ) * ((2 * (182 / 192 : ℝ)) / θ)) ≤
          (1 / Real.sqrt M) * ((1 - Real.cos θ ^ N) * Real.sin θ / (1 - Real.cos θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_div_assoc (1 - Real.cos θ ^ N)]
        apply mul_le_mul h1mcosN _ (by positivity) (by linarith)
        have hstep : (2 * (182 / 192 : ℝ)) / θ ≤ (2 * (1 - θ ^ 2 / 6)) / θ :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hθ_pos)
        exact hstep.trans hquot
      have hsimp_const : (1 / Real.sqrt M) * ((130 / 230 : ℝ) * ((2 * (182 / 192 : ℝ)) / θ)) =
          (4 / 3 : ℝ) * (130 / 230 : ℝ) * (182 / 192 : ℝ) := by
        dsimp only [θ]
        field_simp [ne_of_gt hsM_pos]
        ring
      have hcosN_nn : 0 ≤ Real.cos θ ^ N := pow_nonneg (le_of_lt hcos_pos) N
      have hlb_num : (1 / Real.sqrt 2) < (4 / 3 : ℝ) * (130 / 230 : ℝ) * (182 / 192 : ℝ) := by
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsq : (1 / Real.sqrt 2) ^ 2 < ((4 / 3 : ℝ) * (130 / 230 : ℝ) * (182 / 192 : ℝ)) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [hs2]
      have hadd_nn : 0 ≤ (1 / Real.sqrt M) * Real.cos θ ^ N := by positivity
      calc 1 / Real.sqrt 2
          < (4 / 3 : ℝ) * (130 / 230 : ℝ) * (182 / 192 : ℝ) := hlb_num
        _ = (1 / Real.sqrt M) * ((130 / 230 : ℝ) * ((2 * (182 / 192 : ℝ)) / θ)) := hsimp_const.symm
        _ ≤ (1 / Real.sqrt M) * ((1 - Real.cos θ ^ N) * Real.sin θ / (1 - Real.cos θ)) := hterm_ge
        _ ≤ (1 / Real.sqrt M) * Real.cos θ ^ N +
              (1 / Real.sqrt M) * ((1 - Real.cos θ ^ N) * Real.sin θ / (1 - Real.cos θ)) := by linarith
        _ = (1 / Real.sqrt M) * (Real.cos θ ^ N + (1 - Real.cos θ ^ N) * Real.sin θ / (1 - Real.cos θ)) := by
              ring

end QatlibQuantumMachineLearning.Papers.PosnerQNN16
