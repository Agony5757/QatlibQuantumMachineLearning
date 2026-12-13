module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covert Statistical Queries, Covert Parity & Quadratic Learning, and Multi-Copy Covert Templates

Formalization of Sections 3 and 4 of:
* Abhishek Anand, Matthias C. Caro, Ari Karchmer, and Saachi Mutreja,
  "Covert Quantum Learning: Privately and Verifiably Learning from Quantum Data",
  arXiv:2510.07193v1 (2025).

Covers:
* **Section 3.1 Proposition 1** (Eqs. (6)–(8), pp. 21–22): random-projection covert SQ decoding error
  decomposition via Cauchy-Schwarz `|(R c)·(R m + ε) - c·m| ≤ δ` under Johnson-Lindenstrauss event
  `ε₀ = δ/(2 B_c B_m) ≤ 1`, `τ_e = δ/(4 B_c √m_e)` and perfect strategy privacy (`γ_p = 0`).
* **Section 3.2 Propositions 2–3** (Definition 15, pp. 23–24): task-independent randomized shadow
  encoding implies zero total-variation leakage (`γ_p = 0`).
* **Section 4.1 Observation 3** (Eqs. (11)–(15), pp. 26–27): exact balanced-parity counting over
  `GF(2)^n`, private SQ expectation `1/2` vs `0` (Eq. (15)), `τ_pri = 1/6` tournament soundness
  with `2^k - 1 < 2 / δ_p` queries, and `2^{-k} ≤ δ_p` target-covertness.
* **Section 4.2 Theorem 4** (Eq. (16), pp. 28–30) & **Confirmed Erratum `e001`**:
  - Diagonal cancellation `(A + A^T)_{i,i} = 0` in `GF(2)` ensuring 2-copy Bell sampling
    `z = (A + A^T) y` leaks zero bits about the `n` diagonal entries (`2^{-n}` privacy),
    off-diagonal recovery for upper-triangular `A`, and `τ_pri = 1/3` influence thresholding;
  - **Erratum `e001`** (pp. 29–30): the printed formula `y^T (A + A^T) y` is a scalar that is
    identically `0` over `GF(2)` for every matrix `A` and every vector `y` (the true Bell-sampling
    output is the `n`-bit vector `z = (A + A^T) y`).
* **Section 4.3 Covert Learning Template & Propositions 4–5** (pp. 31–32): partition-based guessing
  bound `(min_i |C_i|)^{-1}` (instantiating `1/2`, `1/2^{|S|}`, and `1/2^n`) and Footnote 19
  density-matrix positivity threshold `2 ε ≤ 1 / |S|`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CovertQLearn25

open scoped BigOperators Matrix

/-! ## Section 1: Covert SQ via Random Projections & Shadow Privacy (Section 3, Props. 1–3) -/

/-- Real Euclidean inner product on `Fin N → ℝ`. -/
def dotR {N : ℕ} (u v : Fin N → ℝ) : ℝ := ∑ i : Fin N, u i * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑_i u_i²`. -/
def normSqR {N : ℕ} (u : Fin N → ℝ) : ℝ := ∑ i : Fin N, (u i) ^ 2

/-- Finite-dimensional Cauchy-Schwarz inequality `|u · v| ≤ √(‖u‖₂²) * √(‖v‖₂²)`. -/
theorem abs_dotR_le_sqrt_mul_sqrt {N : ℕ} (u v : Fin N → ℝ) :
    |dotR u v| ≤ Real.sqrt (normSqR u) * Real.sqrt (normSqR v) := by
  have hcs : (dotR u v) ^ 2 ≤ normSqR u * normSqR v := by
    unfold dotR normSqR
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu : 0 ≤ normSqR u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : 0 ≤ normSqR v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : |dotR u v| ^ 2 ≤ (Real.sqrt (normSqR u) * Real.sqrt (normSqR v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact hcs
  have hprod_nn : 0 ≤ Real.sqrt (normSqR u) * Real.sqrt (normSqR v) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (dotR u v), hprod_nn]

/-- **Proposition 1 Completeness Bound (Section 3.1 Eqs. (7)–(8), pp. 21–22)**:
Given public norm bounds `‖c‖₂ ≤ B_c`, `‖m‖₂ ≤ B_m` (`B_c, B_m > 0`), target accuracy `δ > 0`,
sketch dimension `m_e ≥ 1`, `ε₀ = δ / (2 B_c B_m) ≤ 1`, and per-query tolerance
`τ_e = δ / (4 B_c √m_e)`:
whenever the JL event holds (`|(Rc)·(Rm) - c·m| ≤ ε₀ √(‖c‖₂²) √(‖m‖₂²)` and
`‖Rc‖₂² ≤ (1 + ε₀) ‖c‖₂²`) and the oracle noise satisfies `|ε_j| ≤ τ_e` for every `j`,
the decoded estimate `v_est = (Rc) · (Rm + ε)` satisfies `|v_est - c · m| ≤ δ`. -/
theorem proposition1_covert_sq_completeness {N m_e : ℕ}
    (hm_e : 1 ≤ m_e) (c m : Fin N → ℝ) (Rc Rm noise : Fin m_e → ℝ)
    (Bc Bm δ : ℝ) (hBc : 0 < Bc) (hBm : 0 < Bm) (hδ : 0 < δ)
    (hc : normSqR c ≤ Bc ^ 2) (hm : normSqR m ≤ Bm ^ 2)
    (hε0_le1 : δ / (2 * Bc * Bm) ≤ 1)
    (hJL_dot : |dotR Rc Rm - dotR c m| ≤ (δ / (2 * Bc * Bm)) * (Real.sqrt (normSqR c) * Real.sqrt (normSqR m)))
    (hJL_norm : normSqR Rc ≤ (1 + δ / (2 * Bc * Bm)) * normSqR c)
    (hnoise : ∀ j : Fin m_e, |noise j| ≤ δ / (4 * Bc * Real.sqrt (m_e : ℝ))) :
    |dotR Rc (fun j => Rm j + noise j) - dotR c m| ≤ δ := by
  have hm_pos : (0 : ℝ) < (m_e : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm_e)
  have hsqrt_m_pos : 0 < Real.sqrt (m_e : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsplit : dotR Rc (fun j => Rm j + noise j) - dotR c m =
      (dotR Rc Rm - dotR c m) + dotR Rc noise := by
    unfold dotR
    have hadd : ∑ j : Fin m_e, Rc j * (Rm j + noise j) =
        (∑ j : Fin m_e, Rc j * Rm j) + ∑ j : Fin m_e, Rc j * noise j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  have htri : |dotR Rc (fun j => Rm j + noise j) - dotR c m| ≤
      |dotR Rc Rm - dotR c m| + |dotR Rc noise| := by
    rw [hsplit]; exact abs_add_le _ _
  -- Part 1: Approximation Error ≤ δ / 2
  have hsqrt_c : Real.sqrt (normSqR c) ≤ Bc := by
    have h := Real.sqrt_le_sqrt hc
    rwa [Real.sqrt_sq (le_of_lt hBc)] at h
  have hsqrt_m : Real.sqrt (normSqR m) ≤ Bm := by
    have h := Real.sqrt_le_sqrt hm
    rwa [Real.sqrt_sq (le_of_lt hBm)] at h
  have happ : |dotR Rc Rm - dotR c m| ≤ δ / 2 := by
    have h1 : Real.sqrt (normSqR c) * Real.sqrt (normSqR m) ≤ Bc * Bm :=
      mul_le_mul hsqrt_c hsqrt_m (Real.sqrt_nonneg _) (le_of_lt hBc)
    have hε0_nn : 0 ≤ δ / (2 * Bc * Bm) := by positivity
    have h2 : (δ / (2 * Bc * Bm)) * (Real.sqrt (normSqR c) * Real.sqrt (normSqR m)) ≤
        (δ / (2 * Bc * Bm)) * (Bc * Bm) :=
      mul_le_mul_of_nonneg_left h1 hε0_nn
    have h3 : (δ / (2 * Bc * Bm)) * (Bc * Bm) = δ / 2 := by
      field_simp [ne_of_gt hBc, ne_of_gt hBm]
    linarith
  -- Part 2: Noise Error ≤ (2 Bc) * (τ_e √m_e) = δ / 2
  set τe : ℝ := δ / (4 * Bc * Real.sqrt (m_e : ℝ))
  have hτe_pos : 0 < τe := by positivity
  have hRc_le : Real.sqrt (normSqR Rc) ≤ 2 * Bc := by
    have h1 : normSqR Rc ≤ (2 * Bc) ^ 2 := by
      have hc_nn : 0 ≤ normSqR c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h2 : (1 + δ / (2 * Bc * Bm)) * normSqR c ≤ 2 * Bc ^ 2 := by nlinarith
      nlinarith
    have h := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h
  have hnoise_norm : Real.sqrt (normSqR noise) ≤ τe * Real.sqrt (m_e : ℝ) := by
    have hsq : normSqR noise ≤ (τe * Real.sqrt (m_e : ℝ)) ^ 2 := by
      unfold normSqR
      calc ∑ j : Fin m_e, (noise j) ^ 2
          ≤ ∑ _j : Fin m_e, τe ^ 2 := by
            apply Finset.sum_le_sum; intro j _
            have hj := hnoise j
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hj 2
        _ = (m_e : ℝ) * τe ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (τe * Real.sqrt (m_e : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  have hnoi : |dotR Rc noise| ≤ δ / 2 := by
    have hcs := abs_dotR_le_sqrt_mul_sqrt Rc noise
    have hmul : Real.sqrt (normSqR Rc) * Real.sqrt (normSqR noise) ≤
        (2 * Bc) * (τe * Real.sqrt (m_e : ℝ)) :=
      mul_le_mul hRc_le hnoise_norm (Real.sqrt_nonneg _) (by linarith)
    have hcancel : (2 * Bc) * (τe * Real.sqrt (m_e : ℝ)) = δ / 2 := by
      simp only [τe]
      field_simp [ne_of_gt hBc, ne_of_gt hsqrt_m_pos]
      ring
    linarith
  linarith

/-- **Perfect Strategy Covertness (`γ_p = 0`, Section 3 Propositions 1–3 & Definition 15)**:
Whenever the public query encoder's output distribution `encDist q` is independent of the private
target query `q` (equalling a fixed simulator distribution `simDist`), the total variation distance
— and hence any adversary's distinguishing advantage `|P[A(E(q)) = 1] - P[A(Sim) = 1]|` — is
identically `0`. -/
theorem strategy_covert_perfect_privacy {Ω Q : Type*} [Fintype Ω]
    (encDist : Q → Ω → ℝ) (simDist : Ω → ℝ)
    (hindep : ∀ q : Q, ∀ ω : Ω, encDist q ω = simDist ω)
    (A : Ω → ℝ) (q : Q) :
    |(∑ ω : Ω, encDist q ω * A ω) - (∑ ω : Ω, simDist ω * A ω)| = 0 := by
  have heq : ∑ ω : Ω, encDist q ω * A ω = ∑ ω : Ω, simDist ω * A ω := by
    apply Finset.sum_congr rfl; intro ω _; rw [hindep q ω]
  rw [heq, sub_self, abs_zero]

/-! ## Section 2: Covert Parity Learning via Public Examples & Private SQs (Section 4.1, Observation 3) -/

/-- `GF(2)` inner product `s · x = ∑_i s_i * x_i` on `Fin n → ZMod 2`. -/
def gf2Dot {n : ℕ} (s x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, s i * x i

/-- Exact balanced parity disagreement count (Section 4.1 Eq. (12), p. 27):
for any two distinct parity vectors `t₁ ≠ t₂` in `(ZMod 2)^n`, the set
`X_{t₁ ≠ t₂} = {x : t₁ · x ≠ t₂ · x}` has cardinality identically `2^(n - 1)`
(equivalently `2 * |X_{t₁ ≠ t₂}| = 2^n`). -/
theorem gf2_parity_disagree_card {n : ℕ} (t₁ t₂ : Fin n → ZMod 2) (hne : t₁ ≠ t₂) :
    2 * (Finset.univ.filter (fun x : Fin n → ZMod 2 => gf2Dot t₁ x ≠ gf2Dot t₂ x)).card =
      2 ^ n := by
  -- Find an index i₀ where t₁ i₀ ≠ t₂ i₀; flipping coordinate i₀ bijects agreeing and disagreeing x!
  have hex : ∃ i₀ : Fin n, t₁ i₀ ≠ t₂ i₀ := by
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hex
  let flip : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
    fun x => Function.update x i₀ (x i₀ + 1)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x; funext i
    by_cases h : i = i₀
    · subst h; simp only [flip, Function.update_self]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · simp [flip, h]
  have hflip_diff : ∀ x, gf2Dot t₁ (flip x) - gf2Dot t₂ (flip x) =
      (gf2Dot t₁ x - gf2Dot t₂ x) + (t₁ i₀ - t₂ i₀) := by
    intro x
    have hstep : ∀ t : Fin n → ZMod 2, gf2Dot t (flip x) = gf2Dot t x + t i₀ := by
      intro t
      unfold gf2Dot
      have hsub : ∑ i : Fin n, t i * flip x i =
          (∑ i : Fin n, t i * x i) + ∑ i : Fin n, if i = i₀ then t i else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        by_cases h : i = i₀
        · subst h; simp [flip]; ring
        · simp [flip, h]
      rw [hsub]
      congr 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne'; exact ite_eq_right_iff.mpr (fun heq => False.elim (hne' heq))
      · intro habs; exact False.elim (habs (Finset.mem_univ i₀))
    rw [hstep t₁, hstep t₂]; ring
  have hzmod_ne_one : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
  have hdiff_one : t₁ i₀ - t₂ i₀ = 1 := hzmod_ne_one (t₁ i₀) (t₂ i₀) hi₀
  -- Bijection between disagree set and agree set via flip
  set S_dis := Finset.univ.filter (fun x : Fin n → ZMod 2 => gf2Dot t₁ x ≠ gf2Dot t₂ x)
  set S_eq := Finset.univ.filter (fun x : Fin n → ZMod 2 => gf2Dot t₁ x = gf2Dot t₂ x)
  have hcard_eq : S_dis.card = S_eq.card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [S_dis, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hd := hflip_diff x
      rw [hdiff_one] at hd
      have hx1 : gf2Dot t₁ x - gf2Dot t₂ x = 1 := hzmod_ne_one _ _ hx
      rw [hx1] at hd
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2] at hd
      exact sub_eq_zero.mp hd
    · intro x₁ _ x₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [S_dis, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hd := hflip_diff y
      rw [hdiff_one, sub_eq_zero.mpr hy, zero_add] at hd
      intro heq
      rw [sub_eq_zero.mpr heq] at hd
      exact zero_ne_one hd
  have htotal : S_dis.card + S_eq.card = 2 ^ n := by
    have hdisj : Disjoint S_dis S_eq := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx1 hx2
      simp only [S_dis, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hx1 hx2
    have hunion : S_dis ∪ S_eq = Finset.univ := by
      ext x
      simp only [S_dis, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ne_or_eq (gf2Dot t₁ x) (gf2Dot t₂ x)
    have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_univ]
  omega

/-- **Observation 3 SQ Expectation & Tournament Separation (Section 4.1 Eqs. (13)–(15), p. 27)**:
For distinct candidates `t₁ ≠ t₂` in `(ZMod 2)^n`, the pairwise tournament query
`q_{t₁, t₂}(x, y) = 1[t₁·x ≠ t₂·x ∧ t₁·x = y]` satisfies:
(i) exact uniform expectation `1/2` when `s = t₁` and `0` when `s = t₂` (Eq. (15));
(ii) any `1/6`-tolerance SQ response `α` satisfies `α ≥ 1/3` when `s = t₁` and `α < 1/3` when
`s = t₂`, so the true parity `s` wins every tournament match it plays. -/
theorem observation3_parity_tournament_separation {n : ℕ}
    (t₁ t₂ : Fin n → ZMod 2) (hne : t₁ ≠ t₂) (α₁ α₂ : ℝ) :
    let qExp : (Fin n → ZMod 2) → ℝ := fun s =>
      (∑ x : Fin n → ZMod 2,
        if gf2Dot t₁ x ≠ gf2Dot t₂ x ∧ gf2Dot t₁ x = gf2Dot s x then (1 : ℝ) else 0) / (2 ^ n : ℝ)
    qExp t₁ = 1 / 2 ∧ qExp t₂ = 0 ∧
    (|α₁ - qExp t₁| ≤ 1 / 6 → 1 / 3 ≤ α₁) ∧
    (|α₂ - qExp t₂| ≤ 1 / 6 → α₂ < 1 / 3) := by
  dsimp only
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hq1 : (∑ x : Fin n → ZMod 2,
      if gf2Dot t₁ x ≠ gf2Dot t₂ x ∧ gf2Dot t₁ x = gf2Dot t₁ x then (1 : ℝ) else 0) / (2 ^ n : ℝ) =
      1 / 2 := by
    have hsum : (∑ x : Fin n → ZMod 2,
        if gf2Dot t₁ x ≠ gf2Dot t₂ x ∧ gf2Dot t₁ x = gf2Dot t₁ x then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun x : Fin n → ZMod 2 => gf2Dot t₁ x ≠ gf2Dot t₂ x)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hc : (2 : ℝ) * ((Finset.univ.filter (fun x : Fin n → ZMod 2 => gf2Dot t₁ x ≠ gf2Dot t₂ x)).card : ℝ) =
        (2 ^ n : ℝ) := by exact_mod_cast gf2_parity_disagree_card t₁ t₂ hne
    rw [div_eq_div_iff (ne_of_gt h2n_pos) (by norm_num)]
    linarith
  have hq2 : (∑ x : Fin n → ZMod 2,
      if gf2Dot t₁ x ≠ gf2Dot t₂ x ∧ gf2Dot t₁ x = gf2Dot t₂ x then (1 : ℝ) else 0) / (2 ^ n : ℝ) =
      0 := by
    simp
  refine ⟨hq1, hq2, ?_, ?_⟩
  · intro h1; rw [hq1] at h1; linarith [(abs_le.mp h1).1]
  · intro h2; rw [hq2] at h2; linarith [(abs_le.mp h2).2]

/-- **Observation 3 Tournament Query Count & Privacy Bound (Section 4.1 p. 27)**:
On an affine subspace `S` of size `2^k` where `k = ⌈log₂(1/δ_p)⌉` (i.e. `1 / δ_p ≤ 2^k < 2 / δ_p`),
a binary elimination tournament makes exactly `2^k - 1 < 2 / δ_p` private SQ queries, while the
adversary's uniform guessing probability on `S` is `2^{-k} ≤ δ_p`. -/
theorem observation3_query_and_privacy_bounds {k : ℕ} {δp : ℝ}
    (hδp : 0 < δp) (hlo : 1 / δp ≤ (2 : ℝ) ^ k) (hhi : (2 : ℝ) ^ k < 2 / δp) :
    ((2 : ℝ) ^ k - 1) < 2 / δp ∧ (1 : ℝ) / (2 : ℝ) ^ k ≤ δp := by
  constructor
  · linarith
  · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ h2k]
    have h := (div_le_iff₀ hδp).mp hlo
    linarith

/-! ## Section 3: Covert Quadratic Function Learning & Confirmed Erratum `e001` (Section 4.2, Theorem 4) -/

/-- **Theorem 4 Bell-Sampling Off-Diagonal Matrix & Diagonal Privacy (Section 4.2, pp. 29–30)**:
For any `A : Matrix (Fin n) (Fin n) (ZMod 2)`:
(i) The symmetric matrix `M = A + Aᵀ` has identically zero diagonal (`(A + Aᵀ) i i = 0`);
(ii) Changing only the diagonal of `A` leaves `A + Aᵀ` — and hence every 2-copy Bell-sampling
     vector `z = (A + Aᵀ) y` — completely unchanged (so `2^n` diagonal choices are perfectly
     indistinguishable to the adversary, yielding `2^{-n}` privacy);
(iii) If `A` is upper-triangular (`A i j = 0` for `j < i`), then for every `i < j`,
      `(A + Aᵀ) i j = A i j`, so recovering `A + Aᵀ` determines all off-diagonal entries of `A`. -/
theorem theorem4_bell_sampling_diagonal_privacy_and_offdiag {n : ℕ}
    (A A' : Matrix (Fin n) (Fin n) (ZMod 2))
    (hoff : ∀ i j : Fin n, i ≠ j → A i j = A' i j)
    (hupper : ∀ i j : Fin n, j < i → A i j = 0) :
    (∀ i : Fin n, (A + Aᵀ) i i = 0) ∧
    (A + Aᵀ = A' + A'ᵀ) ∧
    (∀ i j : Fin n, i < j → (A + Aᵀ) i j = A i j) := by
  have hchar2 : ∀ z : ZMod 2, z + z = 0 := by
    intro z; fin_cases z <;> decide
  refine ⟨fun i => by simp [hchar2], ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [hchar2]
    · simp only [Matrix.add_apply, Matrix.transpose_apply, hoff i j hij, hoff j i (Ne.symm hij)]
  · intro i j hij
    simp only [Matrix.add_apply, Matrix.transpose_apply, hupper j i hij, add_zero]

/-- **Theorem 4 Step 5 Private Influence Threshold (Section 4.2 p. 30)**:
After uncomputing off-diagonal terms, the residual Boolean function is `x ↦ ∑_i A_{ii} x_i` whose
exact `i`-th variable influence equals `0` if `A_{ii} = 0` and `1` if `A_{ii} = 1`. With QSQ
tolerance `τ_pri = 1/3`, thresholding at `1/2` (`Î_i ≤ 1/2` vs `Î_i > 1/2`) recovers `A_{ii}`
deterministically. -/
theorem theorem4_influence_threshold {Ihat : ℝ} :
    (|Ihat - 0| ≤ 1 / 3 → Ihat ≤ 1 / 2) ∧ (|Ihat - 1| ≤ 1 / 3 → 1 / 2 < Ihat) := by
  constructor
  · intro h; linarith [(abs_le.mp h).2]
  · intro h; linarith [(abs_le.mp h).1]

/-- **Confirmed Erratum `e001` (Section 4.2, Theorem 4 proof, PDF pp. 29–30)**:
In Steps 3–4 and the Privacy paragraph of Theorem 4, the paper writes the 2-copy Bell-sampling
measurement output as the scalar `z_{j_ℓ} = y_{j_ℓ}^T (A + A^T) y_{j_ℓ}` (instead of the `n`-bit
vector `z_{j_ℓ} = (A + A^T) y_{j_ℓ}`). Over `GF(2)` (`ZMod 2`), for EVERY matrix `A` and EVERY
vector `y`, the quadratic form `y^T (A + A^T) y` is IDENTICALLY ZERO (`= 0`) and carries zero
information about `A`! -/
theorem erratum_e001_theorem4_printed_quadratic_identically_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    ∑ i : Fin n, y i * (∑ j : Fin n, (A + Aᵀ) i j * y j) = 0 := by
  have hchar2 : ∀ z : ZMod 2, z + z = 0 := by intro z; fin_cases z <;> decide
  have h1 : ∑ i : Fin n, y i * (∑ j : Fin n, (A + Aᵀ) i j * y j) =
      (∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j) +
      (∑ i : Fin n, ∑ j : Fin n, y i * A j i * y j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [Matrix.add_apply, Matrix.transpose_apply]; ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, y i * A j i * y j =
      ∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, h2, hchar2]

/-! ## Section 4: Partition Covert Learning Template & Propositions 4–5 (Section 4.3, pp. 31–32) -/

/-- **Section 4.3 Partition Covert Learning Template (p. 31)**:
Let a finite concept space `C` be partitioned into blocks by `block : C → I`. If every block has
size at least `M` (`1 ≤ M`), then any deterministic (or randomized, by averaging) adversary
guessing `guess : I → C` solely from the public block index `block c` succeeds on a uniformly
random `c ∈ C` with probability at most `1 / M`!
This directly instantiates:
* Observation 3 (`M = 2^k`),
* Theorem 4 (`M = 2^n`),
* Proposition 4 (`M = 2` for single Pauli sign and `M = 2^{|S|}` for all signs in `S`),
* Proposition 5 (`M = 2^n` for stabilizer generator signs). -/
theorem section43_partition_covert_guessing_bound {C I : Type*} [Fintype C] [Fintype I]
    [DecidableEq C] [DecidableEq I]
    (block : C → I) (guess : I → C) (M : ℕ)
    (hblock_size : ∀ i : I, (∃ c : C, block c = i) →
      M ≤ (Finset.univ.filter (fun c : C => block c = i)).card) :
    M * (Finset.univ.filter (fun c : C => guess (block c) = c)).card ≤ Fintype.card C := by
  set S_win := Finset.univ.filter (fun c : C => guess (block c) = c)
  set I_hit := S_win.image block
  -- Each block i contains at most one winning element (namely guess i)!
  have hinj : S_win.card ≤ I_hit.card := by
    have hcard_eq : S_win.card = I_hit.card := by
      refine Finset.card_bij (fun c _ => block c) ?_ ?_ ?_
      · intro c hc; exact Finset.mem_image_of_mem block hc
      · intro c₁ hc₁ c₂ hc₂ hblk
        simp only [S_win, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        rw [← hc₁, ← hc₂, hblk]
      · intro i hi
        obtain ⟨c, hc, hci⟩ := Finset.mem_image.mp hi
        exact ⟨c, hc, hci⟩
    exact le_of_eq hcard_eq
  -- The disjoint union of blocks indexed by I_hit has size at least M * |I_hit| and fits inside univ.
  have hsum_le : ∑ i ∈ I_hit, (Finset.univ.filter (fun c : C => block c = i)).card ≤ Fintype.card C := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_univ _
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr ?_
      intro c hci hcj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hci hcj
      exact hij (hci.symm.trans hcj)
  have hlower : M * I_hit.card ≤ ∑ i ∈ I_hit, (Finset.univ.filter (fun c : C => block c = i)).card := by
    calc M * I_hit.card = ∑ _i ∈ I_hit, M := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I_hit, (Finset.univ.filter (fun c : C => block c = i)).card := by
          apply Finset.sum_le_sum; intro i hi
          obtain ⟨c, _, hci⟩ := Finset.mem_image.mp hi
          exact hblock_size i ⟨c, hci⟩
  calc M * S_win.card ≤ M * I_hit.card := Nat.mul_le_mul_left M hinj
    _ ≤ ∑ i ∈ I_hit, (Finset.univ.filter (fun c : C => block c = i)).card := hlower
    _ ≤ Fintype.card C := hsum_le

/-- **Proposition 4 Footnote 19 Positivity Threshold (p. 32)**:
If `2 * ε ≤ 1 / |S|` (`|S| ≥ 1`, `ε ≥ 0`), then for every sign vector `b : S → Bool` and any
operator norm bound `‖∑_{P ∈ S} (-1)^{b_P} P‖_∞ ≤ |S|`, we have `2 * ε * ‖∑ (-1)^{b_P} P‖_∞ ≤ 1`,
guaranteeing that `ρ_b = (I + 2 ε ∑ (-1)^{b_P} P) / 2^n` is positive semidefinite. -/
theorem proposition4_footnote19_positivity_bound {cardS : ℕ} {ε opNorm : ℝ}
    (hS : 1 ≤ cardS) (hε : 0 ≤ ε) (hop : opNorm ≤ (cardS : ℝ))
    (hthresh : 2 * ε ≤ 1 / (cardS : ℝ)) :
    2 * ε * opNorm ≤ 1 := by
  have hSpos : (0 : ℝ) < (cardS : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hS)
  have h1 : 2 * ε * opNorm ≤ 2 * ε * (cardS : ℝ) := by nlinarith
  have h2 : 2 * ε * (cardS : ℝ) ≤ 1 := by
    have := (le_div_iff₀ hSpos).mp hthresh
    linarith
  linarith

end QatlibQuantumMachineLearning.Papers.CovertQLearn25
