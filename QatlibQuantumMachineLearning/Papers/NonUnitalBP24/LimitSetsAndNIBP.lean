module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Beyond unital noise in variational quantum algorithms: noise-induced barren plateaus and limit sets

Formalizes the core theoretical results of Singkanipa and Lidar
(arXiv:2402.08721v6, Quantum 9, 1617 (2025), `NonUnitalBP24`):
- **Proposition 1 & Lemmas 1–2 (Eqs. 13–16)**:
  affine coherence-vector representation `v' = M v + c`; unital CPTP maps have zero affine
  shift (`c = 0`) and purity nonincrease `P' ≤ P` is equivalent to coherence-norm contraction
  `‖v'‖² ≤ ‖v‖²`;
- **Definition 1, Lemma 3 & Corollary 1 (Eqs. 17–18)**:
  HS-contractivity `‖(M v₁ + c) - (M v₂ + c)‖ ≤ r ‖v₁ - v₂‖` (`r < 1`) is independent of `c`,
  characterizes contraction of `M`, and is preserved under left/right composition with orthogonal
  (unitary-induced) transformations `O`;
- **Theorem 1 & Corollary 2 (Noise-Induced Limit Set, Eqs. 48–52)**:
  for `L`-layer HS-contractive non-unital evolution `v_L = (∏ Ω_l) v_0 + d_L`, the memory term
  decays exponentially `|C(θ) - C_L| ≤ ‖h‖ p^L ‖v_0‖` while `C_L` lies inside the NILS interval
  `[(1/d) Tr(H) - Λ_∞, (1/d) Tr(H) + Λ_∞]` with `Λ_∞ = ‖h‖ C_d / (1 - p)`;
- **Theorem 2 & Corollary 3 (Unital NIBP, Eqs. 60–64)**:
  for unital contractive layers (`c_l = 0`, factor `r < 1`), parameter-shift gradients decay
  exponentially `|∂C/∂θ| ≤ ‖h‖ r^L`;
- **Theorem 3 (Non-unital deep-circuit late-layer gradient decomposition, Eqs. 76–79)**:
  splitting the shifted coherence difference `ṽ_L = w̃_L + ẽ_L` shows that the initial-state
  term `‖w̃_L‖ ≤ 2 p^L` decays exponentially while the shift-driven late-layer term `‖ẽ_L‖` is
  lower-bounded by `(∏_{i=l+1}^L σ_min(M_i)) ‖(Ω_l⁺ - Ω_l⁻) d_{l-1}‖`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

open Matrix
open scoped BigOperators Matrix

/-! ## Euclidean coherence-vector geometry & Proposition 1 / Lemmas 1–2 -/

/-- Squared Euclidean norm `‖v‖² = ∑_i v_i²` of a coherence vector `v : Fin m → ℝ`. -/
def vecNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, (v i) ^ 2

/-- Euclidean norm `‖v‖ = √(∑_i v_i²)` of a coherence vector. -/
noncomputable def vecNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := Real.sqrt (vecNormSq v)

/-- Coherence-vector norm squared is nonnegative. -/
theorem vecNormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Coherence-vector norm is nonnegative. -/
theorem vecNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

/-- Cauchy–Schwarz inequality `|v ⬝ᵥ h| ≤ ‖v‖ * ‖h‖` on `Fin m → ℝ`. -/
theorem abs_dotProduct_le_vecNorm_mul {m : ℕ} (v h : Fin m → ℝ) :
    |dotProduct v h| ≤ vecNorm v * vecNorm h := by
  have hsq : (dotProduct v h) ^ 2 ≤ vecNormSq v * vecNormSq h := by
    unfold dotProduct vecNormSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v h
  have hprod_nonneg : 0 ≤ vecNorm v * vecNorm h := mul_nonneg (vecNorm_nonneg v) (vecNorm_nonneg h)
  have hsq' : |dotProduct v h| ^ 2 ≤ (vecNorm v * vecNorm h) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm, vecNorm, Real.sq_sqrt (vecNormSq_nonneg v),
      Real.sq_sqrt (vecNormSq_nonneg h)]
    exact hsq
  exact (sq_le_sq₀ (abs_nonneg _) hprod_nonneg).mp hsq'

/-- Triangle inequality `‖u + v‖ ≤ ‖u‖ + ‖v‖` for coherence vectors. -/
theorem vecNorm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have h1 : vecNormSq (u + v) = vecNormSq u + 2 * dotProduct u v + vecNormSq v := by
    unfold vecNormSq dotProduct
    simp only [Pi.add_apply]
    have hterm (i : Fin m) : (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : dotProduct u v ≤ vecNorm u * vecNorm v :=
    (le_abs_self _).trans (abs_dotProduct_le_vecNorm_mul u v)
  have hrhs : 0 ≤ vecNorm u + vecNorm v := add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm, Real.sq_sqrt (vecNormSq_nonneg _), h1]
    have hu : vecNormSq u = vecNorm u ^ 2 := (Real.sq_sqrt (vecNormSq_nonneg u)).symm
    have hv : vecNormSq v = vecNorm v ^ 2 := (Real.sq_sqrt (vecNormSq_nonneg v)).symm
    nlinarith
  exact (sq_le_sq₀ (vecNorm_nonneg _) hrhs).mp hsq

/-- Subtraction triangle inequality `‖u - v‖ ≤ ‖u‖ + ‖v‖`. -/
theorem vecNorm_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  have hneg : vecNorm (-v) = vecNorm v := by
    unfold vecNorm vecNormSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => by simp
  have hsub : u - v = u + (-v) := sub_eq_add_neg u v
  rw [hsub, ← hneg]
  exact vecNorm_add_le u (-v)

/-- **Proposition 1 & Lemma 2 (Eqs. 14b, 16a–b)**:
1. For any unital channel (`N(I) = I`) and traceless nice operator basis `{F_i}` (`Tr(F_i) = 0`),
   the affine shift vector vanishes: `c_i = (1 / d) Tr(F_i N(I)) = 0`;
2. Given purity `P = 1 / d + ‖v‖²`, purity nonincrease `P' ≤ P` is equivalent to coherence-norm
   nonincrease `‖v'‖ ≤ ‖v‖`. -/
theorem prop1_lemma2_unital_zero_shift_and_purity {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    (d : ℝ) (F : Fin m → Matrix A A ℂ) (hFtr : ∀ i, (F i).trace = 0)
    (NI : Matrix A A ℂ) (hunital : NI = 1) (v v' : Fin m → ℝ) :
    (∀ i : Fin m, (1 / d) * (F i * NI).trace.re = 0) ∧
    (1 / d + vecNormSq v' ≤ 1 / d + vecNormSq v ↔ vecNorm v' ≤ vecNorm v) := by
  constructor
  · intro i
    rw [hunital, Matrix.mul_one, hFtr i, Complex.zero_re, mul_zero]
  · constructor
    · intro h
      exact Real.sqrt_le_sqrt (by linarith)
    · intro h
      have hsq : vecNorm v' ^ 2 ≤ vecNorm v ^ 2 :=
        (sq_le_sq₀ (vecNorm_nonneg v') (vecNorm_nonneg v)).mpr h
      rw [vecNorm, vecNorm, Real.sq_sqrt (vecNormSq_nonneg v'),
        Real.sq_sqrt (vecNormSq_nonneg v)] at hsq
      linarith

/-! ## Definition 1, Lemma 3 & Corollary 1: HS-contractivity -/

/-- Affine coherence-vector transformation `v' = M v + c` (Proposition 1, Eq. 13). -/
def affineMap {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (c v : Fin m → ℝ) : Fin m → ℝ :=
  M *ᵥ v + c

/-- **Lemma 3 (Eq. 17c–d)**:
An affine map `v ↦ M v + c` is `r`-contractive in coherence norm (`‖(M v₁ + c) - (M v₂ + c)‖ ≤ r ‖v₁ - v₂‖`
for all `v₁, v₂`) if and only if the linear part `M` satisfies `‖M v‖ ≤ r ‖v‖` for all `v`. -/
theorem lemma3_hs_contractive_iff_linear {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (c : Fin m → ℝ) (r : ℝ) :
    (∀ v₁ v₂, vecNorm (affineMap M c v₁ - affineMap M c v₂) ≤ r * vecNorm (v₁ - v₂)) ↔
    (∀ v, vecNorm (M *ᵥ v) ≤ r * vecNorm v) := by
  constructor
  · intro h v
    have hv := h v 0
    have hdiff : affineMap M c v - affineMap M c 0 = M *ᵥ v := by
      unfold affineMap
      rw [Matrix.mulVec_zero, zero_add, add_sub_cancel_right]
    rw [hdiff, sub_zero] at hv
    exact hv
  · intro h v₁ v₂
    have hdiff : affineMap M c v₁ - affineMap M c v₂ = M *ᵥ (v₁ - v₂) := by
      unfold affineMap
      rw [Matrix.mulVec_sub]
      ext i; simp
    rw [hdiff]
    exact h (v₁ - v₂)

/-- **Corollary 1 (Eq. 18)**:
If `M` contracts coherence norm by `r` (`‖M v‖ ≤ r ‖v‖`) and `O` is orthogonal
(`‖O v‖ = ‖v‖` for all `v`), then both `M O` and `O M` contract coherence norm by `r`. -/
theorem corollary1_orthogonal_compose_contractive {m : ℕ}
    (M O : Matrix (Fin m) (Fin m) ℝ) {r : ℝ}
    (hM : ∀ v, vecNorm (M *ᵥ v) ≤ r * vecNorm v)
    (hO : ∀ v, vecNorm (O *ᵥ v) = vecNorm v) (v : Fin m → ℝ) :
    vecNorm ((M * O) *ᵥ v) ≤ r * vecNorm v ∧
    vecNorm ((O * M) *ᵥ v) ≤ r * vecNorm v := by
  constructor
  · rw [← Matrix.mulVec_mulVec]
    simpa [hO v] using hM (O *ᵥ v)
  · rw [← Matrix.mulVec_mulVec, hO (M *ᵥ v)]
    exact hM v

/-! ## Theorem 1 & Corollary 2: Layered contraction and Noise-Induced Limit Set (NILS) -/

/-- Recursive `L`-layer coherence evolution `v_0 ↦ v_L` under affine layers `(Ω_l, c_l)`. -/
def layeredCoherence {m : ℕ} :
    (L : ℕ) → (Fin L → Matrix (Fin m) (Fin m) ℝ) → (Fin L → (Fin m → ℝ)) →
      (Fin m → ℝ) → (Fin m → ℝ)
  | 0, _, _, v0 => v0
  | L + 1, Ω, c, v0 =>
      Ω (Fin.last L) *ᵥ layeredCoherence L (fun i => Ω i.castSucc) (fun i => c i.castSucc) v0 +
        c (Fin.last L)

/-- Homogeneous `L`-layer product `W_L(v0) = Ω_L ... Ω_1 v0` (starting at `v0`, shifts `0`). -/
def layeredHomog {m : ℕ} (L : ℕ) (Ω : Fin L → Matrix (Fin m) (Fin m) ℝ) (v0 : Fin m → ℝ) :
    Fin m → ℝ :=
  layeredCoherence L Ω (fun _ => 0) v0

/-- Shift-only `L`-layer vector `d_L` (starting at `0` with shifts `c_l`, Eq. 43c / 49a). -/
def layeredShift {m : ℕ} (L : ℕ) (Ω : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (c : Fin L → (Fin m → ℝ)) : Fin m → ℝ :=
  layeredCoherence L Ω c 0

/-- Exact affine decomposition `v_L = Ω_L ... Ω_1 v_0 + d_L` (Eq. 43a). -/
theorem layeredCoherence_decomp {m : ℕ} :
    ∀ (L : ℕ) (Ω : Fin L → Matrix (Fin m) (Fin m) ℝ) (c : Fin L → (Fin m → ℝ)) (v0 : Fin m → ℝ),
      layeredCoherence L Ω c v0 = layeredHomog L Ω v0 + layeredShift L Ω c
  | 0, _, _, v0 => by
      simp [layeredCoherence, layeredHomog, layeredShift]
  | L + 1, Ω, c, v0 => by
      have ih := layeredCoherence_decomp L (fun i => Ω i.castSucc) (fun i => c i.castSucc) v0
      unfold layeredHomog layeredShift at ih ⊢
      dsimp only [layeredCoherence]
      rw [ih, Matrix.mulVec_add]
      ext i
      simp only [Pi.add_apply, add_zero]
      ring

/-- Homogeneous contraction bound `‖Ω_L ... Ω_1 v_0‖ ≤ p^L ‖v_0‖` when each layer contracts by `p`. -/
theorem layeredHomog_norm_le {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) :
    ∀ (L : ℕ) (Ω : Fin L → Matrix (Fin m) (Fin m) ℝ)
      (_hΩ : ∀ l v, vecNorm (Ω l *ᵥ v) ≤ p * vecNorm v) (v0 : Fin m → ℝ),
      vecNorm (layeredHomog L Ω v0) ≤ p ^ L * vecNorm v0
  | 0, _, _, v0 => by simp [layeredHomog, layeredCoherence]
  | L + 1, Ω, hΩ, v0 => by
      unfold layeredHomog layeredCoherence
      simp only [add_zero]
      have ih := layeredHomog_norm_le hp0 L (fun i => Ω i.castSucc) (fun i => hΩ i.castSucc) v0
      unfold layeredHomog at ih
      calc vecNorm (Ω (Fin.last L) *ᵥ layeredCoherence L (fun i => Ω i.castSucc) (fun _ => 0) v0)
          ≤ p * vecNorm (layeredCoherence L (fun i => Ω i.castSucc) (fun _ => 0) v0) :=
              hΩ (Fin.last L) _
        _ ≤ p * (p ^ L * vecNorm v0) := mul_le_mul_of_nonneg_left ih hp0
        _ = p ^ (L + 1) * vecNorm v0 := by rw [pow_succ]; ring

/-- Geometric series upper bound on the accumulated non-unital shift `d_L` (Eq. 50):
if `‖Ω_l v‖ ≤ p ‖v‖` (`0 ≤ p < 1`) and `‖c_l‖ ≤ C_d`, then
`‖d_L‖ ≤ C_d * (1 - p^L) / (1 - p) ≤ C_d / (1 - p)`. -/
theorem layeredShift_norm_le {m : ℕ} {p Cd : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hCd : 0 ≤ Cd) :
    ∀ (L : ℕ) (Ω : Fin L → Matrix (Fin m) (Fin m) ℝ) (c : Fin L → (Fin m → ℝ))
      (_hΩ : ∀ l v, vecNorm (Ω l *ᵥ v) ≤ p * vecNorm v)
      (_hc : ∀ l, vecNorm (c l) ≤ Cd),
      vecNorm (layeredShift L Ω c) ≤ Cd * (1 - p ^ L) / (1 - p) ∧
      vecNorm (layeredShift L Ω c) ≤ Cd / (1 - p)
  | 0, Ω, c, _, _ => by
      have h0 : vecNorm (layeredShift 0 Ω c) = 0 := by
        unfold layeredShift layeredCoherence vecNorm vecNormSq; simp
      have hden : 0 < 1 - p := by linarith
      rw [h0]
      exact ⟨by simp, div_nonneg hCd (le_of_lt hden)⟩
  | L + 1, Ω, c, hΩ, hc => by
      have hden : 0 < 1 - p := by linarith
      have ih := (layeredShift_norm_le hp0 hp1 hCd L
        (fun i => Ω i.castSucc) (fun i => c i.castSucc)
        (fun i => hΩ i.castSucc) (fun i => hc i.castSucc)).1
      unfold layeredShift at ih ⊢
      dsimp only [layeredCoherence]
      have htri := vecNorm_add_le
        (Ω (Fin.last L) *ᵥ layeredCoherence L (fun i => Ω i.castSucc) (fun i => c i.castSucc) 0)
        (c (Fin.last L))
      have hstep :
          vecNorm (Ω (Fin.last L) *ᵥ layeredCoherence L (fun i => Ω i.castSucc)
            (fun i => c i.castSucc) 0) ≤ p * (Cd * (1 - p ^ L) / (1 - p)) :=
        (hΩ (Fin.last L) _).trans (mul_le_mul_of_nonneg_left ih hp0)
      have hbound :
          vecNorm (Ω (Fin.last L) *ᵥ layeredCoherence L (fun i => Ω i.castSucc)
            (fun i => c i.castSucc) 0 + c (Fin.last L)) ≤
          Cd * (1 - p ^ (L + 1)) / (1 - p) := by
        have halg : p * (Cd * (1 - p ^ L) / (1 - p)) + Cd =
            Cd * (1 - p ^ (L + 1)) / (1 - p) := by
          rw [pow_succ]
          field_simp [ne_of_gt hden]
          ring
        linarith [hc (Fin.last L)]
      have hpn : 0 ≤ p ^ (L + 1) := pow_nonneg hp0 (L + 1)
      have hinf : Cd * (1 - p ^ (L + 1)) / (1 - p) ≤ Cd / (1 - p) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
        nlinarith
      exact ⟨hbound, hbound.trans hinf⟩

/-- **Theorem 1 & Corollary 2 (Noise-Induced Limit Set, Eqs. 48, 50–52)**:
For cost `C(θ) = c0 + v_L ⬝ᵥ h` and shift center `C_L = c0 + d_L ⬝ᵥ h`, under per-layer
contraction `p ∈ [0, 1)` and shift bound `‖c_l‖ ≤ C_d`:
1. `|C(θ) - C_L| ≤ ‖h‖ * p^L * ‖v_0‖` (exponential concentration onto `C_L`, Theorem 1);
2. `C_L ∈ [c0 - Λ_∞, c0 + Λ_∞]` where `Λ_∞ = ‖h‖ * C_d / (1 - p)` (NILS interval, Corollary 2). -/
theorem theorem1_and_nils_interval {m L : ℕ} {p Cd : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hCd : 0 ≤ Cd)
    (Ω : Fin L → Matrix (Fin m) (Fin m) ℝ) (c : Fin L → (Fin m → ℝ))
    (hΩ : ∀ l v, vecNorm (Ω l *ᵥ v) ≤ p * vecNorm v)
    (hc : ∀ l, vecNorm (c l) ≤ Cd)
    (v0 h : Fin m → ℝ) (c0 : ℝ) :
    let vL := layeredCoherence L Ω c v0
    let dL := layeredShift L Ω c
    let Λinf := vecNorm h * Cd / (1 - p)
    |(c0 + dotProduct vL h) - (c0 + dotProduct dL h)| ≤ vecNorm h * (p ^ L * vecNorm v0) ∧
    c0 - Λinf ≤ c0 + dotProduct dL h ∧
    c0 + dotProduct dL h ≤ c0 + Λinf := by
  intro vL dL Λinf
  have hdec := layeredCoherence_decomp L Ω c v0
  have hdiff : (c0 + dotProduct vL h) - (c0 + dotProduct dL h) =
      dotProduct (layeredHomog L Ω v0) h := by
    dsimp [vL, dL]
    rw [hdec, add_dotProduct]
    ring
  have hconc : |(c0 + dotProduct vL h) - (c0 + dotProduct dL h)| ≤
      vecNorm h * (p ^ L * vecNorm v0) := by
    rw [hdiff]
    have hcs := abs_dotProduct_le_vecNorm_mul (layeredHomog L Ω v0) h
    have hhom := layeredHomog_norm_le hp0 L Ω hΩ v0
    calc |dotProduct (layeredHomog L Ω v0) h|
        ≤ vecNorm (layeredHomog L Ω v0) * vecNorm h := hcs
      _ ≤ (p ^ L * vecNorm v0) * vecNorm h :=
            mul_le_mul_of_nonneg_right hhom (vecNorm_nonneg h)
      _ = vecNorm h * (p ^ L * vecNorm v0) := mul_comm _ _
  have hshift := (layeredShift_norm_le hp0 hp1 hCd L Ω c hΩ hc).2
  have hd_abs : |dotProduct dL h| ≤ Λinf := by
    calc |dotProduct dL h|
        ≤ vecNorm dL * vecNorm h := abs_dotProduct_le_vecNorm_mul dL h
      _ ≤ (Cd / (1 - p)) * vecNorm h := mul_le_mul_of_nonneg_right hshift (vecNorm_nonneg h)
      _ = Λinf := by dsimp [Λinf]; ring
  have hbounds := abs_le.mp hd_abs
  exact ⟨hconc, by linarith, by linarith⟩

/-! ## Theorem 2 (Unital NIBP) & Theorem 3 (Non-unital late-layer decomposition) -/

/-- **Theorem 2 (Eqs. 60–64)**:
For unital contractive circuits (`c_l = 0` on both parameter-shifted branches `Ω⁺, Ω⁻` with
contraction factor `r ∈ [0, 1)` and `‖v_0‖ ≤ 1`), the parameter-shift gradient
`g = (1 / 2) ((v_L⁺ - v_L⁻) ⬝ᵥ h)` satisfies `|g| ≤ ‖h‖ * r^L`. -/
theorem theorem2_unital_nibp_gradient_bound {m L : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (Ωp Ωm : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (hΩp : ∀ l v, vecNorm (Ωp l *ᵥ v) ≤ r * vecNorm v)
    (hΩm : ∀ l v, vecNorm (Ωm l *ᵥ v) ≤ r * vecNorm v)
    (v0 h : Fin m → ℝ) (hv0 : vecNorm v0 ≤ 1) :
    |(1 / 2 : ℝ) * dotProduct (layeredHomog L Ωp v0 - layeredHomog L Ωm v0) h| ≤
      vecNorm h * r ^ L := by
  have hp := layeredHomog_norm_le hr0 L Ωp hΩp v0
  have hm := layeredHomog_norm_le hr0 L Ωm hΩm v0
  have hsub : vecNorm (layeredHomog L Ωp v0 - layeredHomog L Ωm v0) ≤ 2 * r ^ L := by
    have htri := vecNorm_sub_le (layeredHomog L Ωp v0) (layeredHomog L Ωm v0)
    have hrL : 0 ≤ r ^ L := pow_nonneg hr0 L
    have hv : r ^ L * vecNorm v0 ≤ r ^ L := by nlinarith
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcs := abs_dotProduct_le_vecNorm_mul (layeredHomog L Ωp v0 - layeredHomog L Ωm v0) h
  calc (1 / 2 : ℝ) * |dotProduct (layeredHomog L Ωp v0 - layeredHomog L Ωm v0) h|
      ≤ (1 / 2 : ℝ) * (vecNorm (layeredHomog L Ωp v0 - layeredHomog L Ωm v0) * vecNorm h) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((2 * r ^ L) * vecNorm h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub (vecNorm_nonneg h)) (by norm_num)
    _ = vecNorm h * r ^ L := by ring

/-- **Theorem 3 (Eqs. 76–79)**:
Splitting the parameter-shift coherence difference at layer `l` after suffix transformation `T_tail`
into initial-state memory `w̃_L = T_tail *ᵥ (ΔΩ *ᵥ w_pre)` and accumulated non-unital shift signal
`ẽ_L = T_tail *ᵥ (ΔΩ *ᵥ d_pre)`:
1. The initial-state contribution vanishes exponentially `‖w̃_L‖ ≤ 2 p^L` whenever
   `‖T_tail v‖ ≤ p_tail ‖v‖`, `‖ΔΩ v‖ ≤ 2 p_l ‖v‖`, `‖w_pre‖ ≤ p_pre`, with `p_tail * p_l * p_pre = p^L`;
2. If the tail layers preserve singular value lower bound `‖T_tail v‖ ≥ σ_tail ‖v‖`, the
   shift-driven late-layer gradient vector obeys `‖ẽ_L‖ ≥ σ_tail ‖ΔΩ *ᵥ d_pre‖` and
   `‖ṽ_L‖ ≥ σ_tail ‖ΔΩ *ᵥ d_pre‖ - 2 p^L`. -/
theorem theorem3_nonunital_late_layer_decomp {m : ℕ}
    (T_tail ΔΩ : Matrix (Fin m) (Fin m) ℝ)
    (w_pre d_pre : Fin m → ℝ) {p_tail p_l p_pre σ_tail : ℝ}
    (hpt : 0 ≤ p_tail) (hpl : 0 ≤ p_l)
    (hT_ub : ∀ v, vecNorm (T_tail *ᵥ v) ≤ p_tail * vecNorm v)
    (hΔ_ub : ∀ v, vecNorm (ΔΩ *ᵥ v) ≤ 2 * p_l * vecNorm v)
    (hw_ub : vecNorm w_pre ≤ p_pre)
    (hT_lb : ∀ v, σ_tail * vecNorm v ≤ vecNorm (T_tail *ᵥ v)) :
    let wTilde := T_tail *ᵥ (ΔΩ *ᵥ w_pre)
    let eTilde := T_tail *ᵥ (ΔΩ *ᵥ d_pre)
    let vTilde := T_tail *ᵥ (ΔΩ *ᵥ (w_pre + d_pre))
    vTilde = wTilde + eTilde ∧
    vecNorm wTilde ≤ 2 * (p_tail * p_l * p_pre) ∧
    σ_tail * vecNorm (ΔΩ *ᵥ d_pre) ≤ vecNorm eTilde ∧
    σ_tail * vecNorm (ΔΩ *ᵥ d_pre) - 2 * (p_tail * p_l * p_pre) ≤ vecNorm vTilde := by
  intro wTilde eTilde vTilde
  have hdec : vTilde = wTilde + eTilde := by
    dsimp [vTilde, wTilde, eTilde]
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
  have hw_le : vecNorm wTilde ≤ 2 * (p_tail * p_l * p_pre) := by
    dsimp [wTilde]
    calc vecNorm (T_tail *ᵥ (ΔΩ *ᵥ w_pre))
        ≤ p_tail * vecNorm (ΔΩ *ᵥ w_pre) := hT_ub _
      _ ≤ p_tail * (2 * p_l * vecNorm w_pre) := mul_le_mul_of_nonneg_left (hΔ_ub w_pre) hpt
      _ ≤ p_tail * (2 * p_l * p_pre) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_ub (by positivity)) hpt
      _ = 2 * (p_tail * p_l * p_pre) := by ring
  have he_ge : σ_tail * vecNorm (ΔΩ *ᵥ d_pre) ≤ vecNorm eTilde := hT_lb (ΔΩ *ᵥ d_pre)
  have hv_ge : σ_tail * vecNorm (ΔΩ *ᵥ d_pre) - 2 * (p_tail * p_l * p_pre) ≤ vecNorm vTilde := by
    have htri : vecNorm eTilde ≤ vecNorm vTilde + vecNorm wTilde := by
      have heq : eTilde = vTilde - wTilde := by rw [hdec]; ext i; simp
      rw [heq]
      exact vecNorm_sub_le vTilde wTilde
    linarith
  exact ⟨hdec, hw_le, he_ge, hv_ge⟩

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
