module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Universality Conditions of Unified Classical and Quantum Reservoir Computing (`UnifiedQRC24`):
# BCTI Filter-Functional Bijection, Compact Input-History Stone-Weierstrass Universality,
# Strict Contraction vs. CPTP Nonexpansivity, and Spatial Multiplexing Algebra Closure

Formalization of the mathematical, topological, and quantum-reservoir results of:
* Francesco Monzani and Enrico Prati,
  "Universality conditions of unified classical and quantum reservoir computing",
  arXiv:2401.15067v3 (2024).

Covers:
* **Section 2.1, Lemma 2.6 & Remark 2.10 (pp. 3–4)**:
  - Exact bijection between causal, time-invariant filters `B : (ℤ → U) → (ℤ → V)` and
    past-dependent functionals `H : (ℤ → U) → V` via `H_B(u) = B u 0` and
    `(B_H u)_t = H(u_{-t})`.
* **Sections 2.2–2.3, Lemma 2.14, Theorem 2.15, & Lemma 2.19 (pp. 4–6)**:
  - For any compact input space `K` (in particular `[0, 1]` of §4.2 Eq. (11)), the space of
    left-infinite input histories `ℕ → K` is compact in the product topology (`Pi.compactSpace`).
  - Under any strictly positive fading weight `ω : ℕ → ℝ` (`0 < ω k ≤ 1`, `ω → 0`), a sequence of
    histories converges in the compact product topology if and only if the fading-memory sup-distance
    `sup_k ω_k dist(u_k, v_k)` vanishes (connecting Lemma 2.19's fading metric directly to Tychonoff
    compactness).
  - Stone-Weierstrass universality (`Lemma 2.14` & `Theorem 2.15`): any family `H ⊆ C(X, ℝ)` on a
    compact input-history space `X` that contains constants, is closed under linear combinations and
    products (polynomial algebra), and separates orbits approximates every continuous functional
    `F : C(X, ℝ)` uniformly within arbitrary `ε > 0`.
* **Section 3.1 Lemma 3.3 & Section 4.1–4.2 Eq. (10)–(11) (pp. 7, 9–10)**:
  - **Strict contraction implies quantitative Echo State Property & Fading Memory**: for any
    `r ≥ 0`, iterating a uniformly `r`-contractive, `L`-input-Lipschitz reservoir map `F` over
    `T` steps contracts the initial-state distance by `r^T` and damps input perturbations at lag
    `k` by the weight `L * r^(T-1-k)`.
  - **Separation from mere nonexpansivity (`r = 1`)**: the identity channel `C(ρ, u) = ρ` on the
    qubit density matrices `|0⟩⟨0|`, `|1⟩⟨1|` is trace preserving and exactly nonexpansive in the
    squared Frobenius norm (`‖C ρ − C σ‖_F² = ‖ρ − σ‖_F²`), yet fails the Echo State Property for
    every horizon `T` (the initial-state distance never decays). Likewise the trace-preserving
    qubit-1 reset map `ρ ↦ diag(1 − u, u) ⊗ Tr₁(ρ)`, i.e. Eq. (11) with `U_H^τ = I`, maps
    `|00⟩⟨00|` and `|01⟩⟨01|` to distinct states for every input `u`, so the fading memory of
    Eq. (11) cannot follow from trace preservation alone (complete positivity of the reset map
    is not formalized).
* **Section 4.3 Spatial Multiplexing Algebra Closure (p. 10)**:
  - Parallel filter splitting `(E₁, E₂)` realizes arbitrary linear combinations `h₁(r₁) + λ h₂(r₂)`
    and products `h₁(r₁) · h₂(r₂)`.
  - On quantum density matrices `ρ₁ ⊗ ρ₂`, the product readout is an exact linear observable
    expectation via Kronecker trace factorization:
    `Tr((O₁ ⊗ O₂)(ρ₁ ⊗ ρ₂)) = Tr(O₁ ρ₁) · Tr(O₂ ρ₂)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.UnifiedQRC24

open scoped BigOperators Matrix

/-! ## Section 1: Causal Time-Invariant Filters & Functional Bijection (Lemma 2.6) -/

/-- Time-delayed orbit `(shiftOrbit τ u)_t := u_{t - τ}` (Definition 2.3). -/
def shiftOrbit {U : Type*} (τ : ℤ) (u : ℤ → U) : ℤ → U :=
  fun t => u (t - τ)

/-- A filter `B : (ℤ → U) → (ℤ → V)` is causal (Definition 2.4.i). -/
def IsCausalFilter {U V : Type*} (B : (ℤ → U) → (ℤ → V)) : Prop :=
  ∀ (u v : ℤ → U) (τ : ℤ), (∀ t : ℤ, t ≤ τ → u t = v t) → B u τ = B v τ

/-- A filter `B : (ℤ → U) → (ℤ → V)` is time-invariant (Definition 2.4.ii). -/
def IsTimeInvariantFilter {U V : Type*} (B : (ℤ → U) → (ℤ → V)) : Prop :=
  ∀ (u : ℤ → U) (τ t : ℤ), B (shiftOrbit τ u) t = B u (t - τ)

/-- A functional `H : (ℤ → U) → V` depends only on the past half-line `t ≤ 0` (Remark 2.10). -/
def IsPastFunctional {U V : Type*} (H : (ℤ → U) → V) : Prop :=
  ∀ (u v : ℤ → U), (∀ t : ℤ, t ≤ 0 → u t = v t) → H u = H v

/-- Functional associated to a filter: `H_B(u) := (B u)_0` (Lemma 2.6). -/
def filterToFunctional {U V : Type*} (B : (ℤ → U) → (ℤ → V)) : (ℤ → U) → V :=
  fun u => B u 0

/-- Filter associated to a functional: `(B_H u)_t := H(u_{-t})` (Lemma 2.6). -/
def functionalToFilter {U V : Type*} (H : (ℤ → U) → V) : (ℤ → U) → (ℤ → V) :=
  fun u t => H (shiftOrbit (-t) u)

/-- **Theorem 1 (Section 2.1, Lemma 2.6 & Remark 2.10)**:
The maps `filterToFunctional` and `functionalToFilter` form an exact bijection between causal,
time-invariant filters and past-dependent functionals:
(i) Every causal filter yields a past-dependent functional;
(ii) Every functional yields a time-invariant filter, which is causal whenever the functional is
     past-dependent;
(iii) `functionalToFilter (filterToFunctional B) = B` for every time-invariant filter `B`;
(iv) `filterToFunctional (functionalToFilter H) = H` for every functional `H`. -/
theorem lemma2_6_bcti_filter_functional_bijection {U V : Type*} :
    (∀ B : (ℤ → U) → (ℤ → V), IsCausalFilter B → IsPastFunctional (filterToFunctional B)) ∧
    (∀ H : (ℤ → U) → V, IsTimeInvariantFilter (functionalToFilter H)) ∧
    (∀ H : (ℤ → U) → V, IsPastFunctional H → IsCausalFilter (functionalToFilter H)) ∧
    (∀ B : (ℤ → U) → (ℤ → V), IsTimeInvariantFilter B →
      functionalToFilter (filterToFunctional B) = B) ∧
    (∀ H : (ℤ → U) → V, filterToFunctional (functionalToFilter H) = H) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hC u v huv
    exact hC u v 0 huv
  · intro H u τ t
    change H (fun s => u (s - (-t) - τ)) = H (fun s => u (s - (-(t - τ))))
    congr 1
    funext s
    congr 1
    ring
  · intro H hP u v τ huv
    apply hP
    intro s hs
    simp only [shiftOrbit, sub_neg_eq_add]
    exact huv (s + τ) (by omega)
  · intro B hTI
    funext u t
    simp only [functionalToFilter, filterToFunctional]
    have h := hTI u (-t) 0
    simpa using h
  · intro H
    funext u
    change H (fun s => u (s - (-0))) = H u
    congr 1
    funext s
    simp

/-! ## Section 2: Compact Input-History Topology & Stone-Weierstrass Universality
    (Lemma 2.14, Theorem 2.15, Lemma 2.19) -/

/-- Closed unit-interval input histories `ℕ → [0, 1]` indexing `t = -k` (`k : ℕ`), as in §4.2 Eq. (11). -/
abbrev UnitHistory : Type := ℕ → Set.Icc (0 : ℝ) 1

/-- Fading-memory weighted sup-distance `d_ω(u, v) = sup_{k : ℕ} ω k * dist (u k) (v k)`
(Definition 2.18). -/
noncomputable def fadingSupDist {K : Type*} [PseudoMetricSpace K]
    (ω : ℕ → ℝ) (u v : ℕ → K) : ℝ :=
  ⨆ k : ℕ, ω k * dist (u k) (v k)

/-- **Theorem 2 (Sections 2.2–2.3, Lemma 2.14, Theorem 2.15, & Lemma 2.19)**:
(i) **Tychonoff compactness of bounded history spaces (`Lemma 2.19`)**: for any compact space `K`
    (in particular `Set.Icc (0 : ℝ) 1`), the history space `ℕ → K` is compact;
(ii) **Fading metric vs. compact product topology (`Lemma 2.19`)**: on any bounded metric alphabet
     `K` (`∀ x y, dist x y ≤ D`) with fading weight `ω : ℕ → ℝ` (`0 < ω k`, `ω k ≤ 1`,
     `ω → 0`), a sequence of histories `u_n` converges to `u` in the compact product topology
     (`∀ k, u_n k → u k`) if and only if `fadingSupDist ω (u_n) u → 0`;
(iii) **Stone-Weierstrass universality (`Lemma 2.14` & `Theorem 2.15`)**: on ANY compact space `X`,
      if a family `H : Set C(X, ℝ)` contains all constant maps, is closed under addition,
      scalar multiplication, and multiplication (polynomial algebra), and separates points of `X`,
      then for every continuous functional `F : C(X, ℝ)` and every `ε > 0`, there exists `h ∈ H`
      with `∀ u : X, |h u - F u| < ε`;
(iv) Concrete instantiation on the compact `[0, 1]`-valued input histories `UnitHistory` of §4.2. -/
theorem lemma2_14_thm2_15_lemma2_19_compact_history_universality :
    (∀ (K : Type*) [TopologicalSpace K] [CompactSpace K], CompactSpace (ℕ → K)) ∧
    (∀ {K : Type*} [MetricSpace K] (D : ℝ), 0 ≤ D → (∀ x y : K, dist x y ≤ D) →
      ∀ (ω : ℕ → ℝ), (∀ k, 0 < ω k) → (∀ k, ω k ≤ 1) →
      Filter.Tendsto ω Filter.atTop (nhds 0) →
      ∀ (u : ℕ → ℕ → K) (u₀ : ℕ → K),
        (∀ k : ℕ, Filter.Tendsto (fun n => u n k) Filter.atTop (nhds (u₀ k))) ↔
        Filter.Tendsto (fun n => fadingSupDist ω (u n) u₀) Filter.atTop (nhds 0)) ∧
    (∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] (H : Set C(X, ℝ)),
      (∀ c : ℝ, ContinuousMap.const X c ∈ H) →
      (∀ f ∈ H, ∀ g ∈ H, ∀ c : ℝ, f + c • g ∈ H) →
      (∀ f ∈ H, ∀ g ∈ H, f * g ∈ H) →
      (∀ x y : X, x ≠ y → ∃ f ∈ H, f x ≠ f y) →
      ∀ (F : C(X, ℝ)) (ε : ℝ), 0 < ε →
        ∃ h ∈ H, ∀ x : X, |h x - F x| < ε) ∧
    CompactSpace UnitHistory := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _
    infer_instance
  · intro K _ D hD hdiam ω hωpos hωle hω0 u u₀
    have hbdd : ∀ (n : ℕ), BddAbove (Set.range fun k : ℕ => ω k * dist (u n k) (u₀ k)) := by
      intro n
      refine ⟨D, ?_⟩
      rintro _ ⟨k, rfl⟩
      calc
        ω k * dist (u n k) (u₀ k) ≤ 1 * D :=
          mul_le_mul (hωle k) (hdiam _ _) dist_nonneg zero_le_one
        _ = D := one_mul D
    have hnonneg : ∀ (n : ℕ), 0 ≤ fadingSupDist ω (u n) u₀ := by
      intro n
      exact le_trans (mul_nonneg (hωpos 0).le dist_nonneg) (le_ciSup (hbdd n) 0)
    constructor
    · intro hcoord
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hω_ev : ∃ K₀ : ℕ, ∀ k ≥ K₀, ω k * D < ε / 2 := by
        by_cases hD0 : D = 0
        · refine ⟨0, fun k _ => ?_⟩
          rw [hD0, mul_zero]
          linarith
        · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
          have h := (Metric.tendsto_atTop.mp hω0) (ε / (2 * D)) (by positivity)
          rcases h with ⟨K₀, hK₀⟩
          refine ⟨K₀, fun k hk => ?_⟩
          have hk' := hK₀ k hk
          rw [Real.dist_eq, sub_zero, abs_of_pos (hωpos k)] at hk'
          have hmul := mul_lt_mul_of_pos_right hk' hDpos
          have hdiv : ε / (2 * D) * D = ε / 2 := by field_simp [hDpos.ne']
          linarith
      rcases hω_ev with ⟨K₀, hK₀⟩
      have hfin : ∀ k ∈ Finset.range K₀, ∃ N : ℕ, ∀ n ≥ N, dist (u n k) (u₀ k) < ε / 2 := by
        intro k _
        exact (Metric.tendsto_atTop.mp (hcoord k)) (ε / 2) (by positivity)
      choose Nfin hNfin using hfin
      let N₀ : ℕ := (Finset.range K₀).sup (fun k => if hk : k ∈ Finset.range K₀ then Nfin k hk else 0)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
      have hle_half : fadingSupDist ω (u n) u₀ ≤ ε / 2 := by
        refine ciSup_le fun k => ?_
        by_cases hk : k < K₀
        · have hkmem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hk
          have hNk : Nfin k hkmem ≤ N₀ := by
            have hle := Finset.le_sup (f := fun j => if hj : j ∈ Finset.range K₀ then Nfin j hj else 0) hkmem
            dsimp only [N₀]
            rwa [dite_eq_left hkmem] at hle
          have hdist : dist (u n k) (u₀ k) < ε / 2 := hNfin k hkmem n (le_trans hNk hn)
          calc
            ω k * dist (u n k) (u₀ k) ≤ 1 * (ε / 2) :=
              mul_le_mul (hωle k) hdist.le dist_nonneg zero_le_one
            _ = ε / 2 := one_mul _
        · have hge : K₀ ≤ k := Nat.le_of_not_lt hk
          calc
            ω k * dist (u n k) (u₀ k) ≤ ω k * D :=
              mul_le_mul_of_nonneg_left (hdiam _ _) (hωpos k).le
            _ ≤ ε / 2 := (hK₀ k hge).le
      linarith
    · intro hsup k
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h := (Metric.tendsto_atTop.mp hsup) (ω k * ε) (mul_pos (hωpos k) hε)
      rcases h with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun n hn => ?_⟩
      have hlt := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)] at hlt
      have hle : ω k * dist (u n k) (u₀ k) ≤ fadingSupDist ω (u n) u₀ := le_ciSup (hbdd n) k
      have hprod : ω k * dist (u n k) (u₀ k) < ω k * ε := lt_of_le_of_lt hle hlt
      exact lt_of_mul_lt_mul_left hprod (hωpos k).le
  · intro X _ _ H hconst hlin hmul hsep F ε hε
    let A : Subalgebra ℝ C(X, ℝ) :=
      { carrier := H
        mul_mem' := fun {f g} hf hg => hmul f hf g hg
        one_mem' := by simpa using hconst 1
        add_mem' := fun {f g} hf hg => by simpa using hlin f hf g hg 1
        zero_mem' := by simpa using hconst 0
        algebraMap_mem' := fun r => by
          have halg : algebraMap ℝ C(X, ℝ) r = ContinuousMap.const X r := rfl
          rw [halg]
          exact hconst r }
    have hAsep : A.SeparatesPoints := by
      intro x y hxy
      rcases hsep x y hxy with ⟨f, hfH, hfne⟩
      exact ⟨f, ⟨f, hfH, rfl⟩, hfne⟩
    rcases ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hAsep F ε hε
      with ⟨⟨h, hh⟩, hdist⟩
    refine ⟨h, hh, fun x => ?_⟩
    have hx : ‖(h - F) x‖ ≤ ‖h - F‖ := ContinuousMap.norm_coe_le_norm (h - F) x
    have hreal : |h x - F x| = ‖(h - F) x‖ := by simp [Real.norm_eq_abs]
    linarith
  · infer_instance

/-! ## Section 3: Strict Contraction vs. CPTP Nonexpansivity (Lemma 3.3 & §4.1–4.2) -/

/-- Kronecker (tensor) product `A ⊗ B` of complex matrices on `α × β`. -/
def kronMat {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Squared Frobenius norm `‖M‖_F² = Tr(Mᴴ M)`. -/
def frobSq {α : Type*} [Fintype α] (M : Matrix α α ℂ) : ℂ := Matrix.trace (Mᴴ * M)

/-- Run a discrete-time reservoir update `F : S → U → S` for `T` steps from initial state `x₀`
along input sequence `u : Fin T → U`. -/
def runReservoir {S U : Type*} : (T : ℕ) → (S → U → S) → S → (Fin T → U) → S
  | 0, _, x₀, _ => x₀
  | T + 1, F, x₀, u => F (runReservoir T F x₀ (fun k => u k.castSucc)) (u (Fin.last T))

/-- **Theorem 3 (Section 3.1 Lemma 3.3 & Sections 4.1–4.2 Eqs. (10)–(11))**:
(i) **Quantitative Echo State Property under contraction (`r ≥ 0`)**: if `F` is
    `r`-contractive in state (`∀ x y u, dist (F x u) (F y u) ≤ r * dist x y`), then for every
    horizon `T` and any two initial states `x₀, y₀`,
    `dist (runReservoir T F x₀ u) (runReservoir T F y₀ u) ≤ r ^ T * dist x₀ y₀`;
(ii) **Quantitative Fading Memory under strict contraction**: if `F` is also `L`-Lipschitz in
     input (`∀ x u v, dist (F x u) (F x v) ≤ L * dist u v`), then for any two `T`-step inputs
     `u, v` from the same initial state `x₀`,
     `dist (runReservoir T F x₀ u) (runReservoir T F x₀ v) ≤ L * ∑ k : Fin T, r ^ (T - 1 - k.1) * dist (u k) (v k)`;
(iii) **Separation from mere nonexpansivity (`r = 1`, §4.1)**: the identity channel
      `C(ρ, u) = ρ` on `Matrix (Fin 2) (Fin 2) ℂ` is trace preserving and exactly nonexpansive in
      the squared Frobenius norm (`frobSq (C ρ − C σ) = frobSq (ρ − σ)`), yet maps the two
      distinct Hermitian unit-trace density states `|0⟩⟨0|` and `|1⟩⟨1|` to themselves for EVERY
      horizon `T` (`runReservoir T C |0⟩⟨0| u ≠ runReservoir T C |1⟩⟨1| u`);
(iv) **Uncoupled 2-qubit Eq. (11) witness (`U_H^τ = I`)**: the trace-preserving qubit-1 reset map
      `ρ ↦ diag(1 − u, u) ⊗ Tr₁(ρ)` on `Fin 2 × Fin 2` preserves trace and maps `|00⟩⟨00|` and
      `|01⟩⟨01|` to distinct states for every input `u` (complete positivity is not formalized),
      so the fading memory required of Eq. (11) does not follow from trace preservation alone. -/
theorem lemma3_3_contraction_vs_nonexpansive_cptp :
    (∀ {S U : Type*} [PseudoMetricSpace S] (F : S → U → S) (r : ℝ), 0 ≤ r →
      (∀ x y u, dist (F x u) (F y u) ≤ r * dist x y) →
      ∀ (T : ℕ) (x₀ y₀ : S) (u : Fin T → U),
        dist (runReservoir T F x₀ u) (runReservoir T F y₀ u) ≤ r ^ T * dist x₀ y₀) ∧
    (∀ {S U : Type*} [PseudoMetricSpace S] [PseudoMetricSpace U]
      (F : S → U → S) (r L : ℝ), 0 ≤ r → 0 ≤ L →
      (∀ x y u, dist (F x u) (F y u) ≤ r * dist x y) →
      (∀ x u v, dist (F x u) (F x v) ≤ L * dist u v) →
      ∀ (T : ℕ) (x₀ : S) (u v : Fin T → U),
        dist (runReservoir T F x₀ u) (runReservoir T F x₀ v) ≤
          L * ∑ k : Fin T, r ^ (T - 1 - k.1) * dist (u k) (v k)) ∧
    (let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
     let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
     let idCh : Matrix (Fin 2) (Fin 2) ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ρ _ => ρ
     Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧ ρ₀ᴴ = ρ₀ ∧ ρ₁ᴴ = ρ₁ ∧
     (∀ ρ u, Matrix.trace (idCh ρ u) = Matrix.trace ρ) ∧
     (∀ ρ σ u v, frobSq (idCh ρ u - idCh σ v) = frobSq (ρ - σ)) ∧
     (∀ (T : ℕ) (u : Fin T → ℝ),
       runReservoir T idCh ρ₀ u ≠ runReservoir T idCh ρ₁ u)) ∧
    (let resetCh : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℝ →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun ρ u =>
          kronMat
            !![(1 - (u : ℂ)), 0; 0, (u : ℂ)]
            (Matrix.of fun a b => ∑ q : Fin 2, ρ (q, a) (q, b))
     let σ₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
       kronMat !![1, 0; 0, 0] !![1, 0; 0, 0]
     let σ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
       kronMat !![1, 0; 0, 0] !![0, 0; 0, 1]
     (∀ ρ u, Matrix.trace (resetCh ρ u) = Matrix.trace ρ) ∧
     (∀ u : ℝ, resetCh σ₀ u ≠ resetCh σ₁ u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S U _ F r hr hcontr T
    induction T with
    | zero =>
      intro x₀ y₀ u
      simp [runReservoir]
    | succ T ih =>
      intro x₀ y₀ u
      simp only [runReservoir]
      calc
        dist (F (runReservoir T F x₀ fun k => u k.castSucc) (u (Fin.last T)))
            (F (runReservoir T F y₀ fun k => u k.castSucc) (u (Fin.last T)))
            ≤ r * dist (runReservoir T F x₀ fun k => u k.castSucc)
                (runReservoir T F y₀ fun k => u k.castSucc) := hcontr _ _ _
        _ ≤ r * (r ^ T * dist x₀ y₀) :=
              mul_le_mul_of_nonneg_left (ih x₀ y₀ _) hr
        _ = r ^ (T + 1) * dist x₀ y₀ := by ring
  · intro S U _ _ F r L hr hL hcontr hlip T
    induction T with
    | zero =>
      intro x₀ u v
      simp only [runReservoir, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        dist_self, le_refl]
    | succ T ih =>
      intro x₀ u v
      simp only [runReservoir]
      let u' : Fin T → U := fun k => u k.castSucc
      let v' : Fin T → U := fun k => v k.castSucc
      have htri :
          dist (F (runReservoir T F x₀ u') (u (Fin.last T)))
              (F (runReservoir T F x₀ v') (v (Fin.last T))) ≤
            dist (F (runReservoir T F x₀ u') (u (Fin.last T)))
              (F (runReservoir T F x₀ v') (u (Fin.last T))) +
            dist (F (runReservoir T F x₀ v') (u (Fin.last T)))
              (F (runReservoir T F x₀ v') (v (Fin.last T))) := dist_triangle _ _ _
      have h1 :
          dist (F (runReservoir T F x₀ u') (u (Fin.last T)))
              (F (runReservoir T F x₀ v') (u (Fin.last T))) ≤
            r * (L * ∑ k : Fin T, r ^ (T - 1 - k.1) * dist (u' k) (v' k)) :=
        le_trans (hcontr _ _ _) (mul_le_mul_of_nonneg_left (ih x₀ u' v') hr)
      have h2 :
          dist (F (runReservoir T F x₀ v') (u (Fin.last T)))
              (F (runReservoir T F x₀ v') (v (Fin.last T))) ≤
            L * dist (u (Fin.last T)) (v (Fin.last T)) := hlip _ _ _
      have hsum :
          L * ∑ k : Fin (T + 1), r ^ (T + 1 - 1 - k.1) * dist (u k) (v k) =
            r * (L * ∑ k : Fin T, r ^ (T - 1 - k.1) * dist (u' k) (v' k)) +
              L * dist (u (Fin.last T)) (v (Fin.last T)) := by
        rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        have hlast : r ^ (T + 1 - 1 - (Fin.last T : Fin (T + 1)).1) = 1 := by
          rw [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
        rw [hlast, one_mul]
        congr 1
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : T + 1 - 1 - (Fin.castSucc k : Fin (T + 1)).1 = (T - 1 - (k : ℕ)) + 1 := by
          rw [Fin.val_castSucc, Nat.add_sub_cancel]
          have hlt : (k : ℕ) < T := k.isLt
          omega
        change L * (r ^ (T + 1 - 1 - ↑(Fin.castSucc k)) * dist (u (Fin.castSucc k)) (v (Fin.castSucc k))) =
          r * (L * (r ^ (T - 1 - ↑k) * dist (u' k) (v' k)))
        rw [hk, pow_succ']
        change L * (r * r ^ (T - 1 - ↑k) * dist (u (Fin.castSucc k)) (v (Fin.castSucc k))) =
          r * (L * (r ^ (T - 1 - ↑k) * dist (u (Fin.castSucc k)) (v (Fin.castSucc k))))
        ring
      linarith
  · dsimp only
    have hrun : ∀ (T : ℕ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin T → ℝ),
        runReservoir T (fun ρ _ => ρ) ρ u = ρ := by
      intro T
      induction T with
      | zero => intro ρ _; rfl
      | succ T ih => intro ρ u; exact ih ρ _
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    · simp [Matrix.trace]
    · simp [Matrix.trace]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · intro T u heq
      rw [hrun, hrun] at heq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
      norm_num at h00
  · dsimp only
    refine ⟨?_, ?_⟩
    · intro ρ u
      have htr1 : Matrix.trace (Matrix.of fun a b => ∑ q : Fin 2, ρ (q, a) (q, b)) =
          Matrix.trace ρ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two]
        ring
      have htr2 : Matrix.trace !![(1 - (u : ℂ)), 0; 0, (u : ℂ)] = 1 := by
        simp [Matrix.trace]
      have hkron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
          Matrix.trace (kronMat A B) = Matrix.trace A * Matrix.trace B := by
        intro A B
        simp only [Matrix.trace, Matrix.diag, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      exact (hkron _ _).trans (by rw [htr2, htr1, one_mul])
    · intro u heq
      by_cases hu : u = 1
      · subst hu
        have h11 := congrArg
          (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (1, 1) (1, 1)) heq
        simp [kronMat, Matrix.of_apply, Fin.sum_univ_two] at h11
      · have h00 := congrArg
          (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (0, 0) (0, 0)) heq
        simp only [kronMat, Matrix.of_apply, Fin.sum_univ_two] at h00
        norm_num at h00
        have hre := congrArg Complex.re h00
        norm_num at hre
        exact hu (by linarith)

/-! ## Section 4: Spatial Multiplexing Algebra Closure & Kronecker Product Readout (§4.3) -/

/-- Parallel (spatially multiplexed) composition of two independent reservoir filters `E₁, E₂`
driven by the same input orbit `u` (§4.3, p. 10). -/
def parallelFilter {U S₁ S₂ : Type*}
    (E₁ : (ℤ → U) → (ℤ → S₁)) (E₂ : (ℤ → U) → (ℤ → S₂)) :
    (ℤ → U) → (ℤ → S₁ × S₂) :=
  fun u t => (E₁ u t, E₂ u t)

/-- **Theorem 4 (Section 4.3 Spatial Multiplexing & Kronecker Trace Factorization, p. 10)**:
(i) Parallel composition `parallelFilter E₁ E₂` preserves both causality and time-invariance;
(ii) Choosing the readout `(r₁, r₂) ↦ h₁ r₁ + λ * h₂ r₂` (resp. `h₁ r₁ * h₂ r₂`) on the parallel
     state `(E₁ u, E₂ u)` realizes the exact linear combination `R₁ + λ R₂` (resp. product
     `R₁ · R₂`) of the individual reservoir functionals;
(iii) **Quantum Kronecker product readout**: for ANY finite-dimensional registers `α, β`, any
      observables `O₁ : Matrix α α ℂ`, `O₂ : Matrix β β ℂ`, and any density matrices
      `ρ₁ : Matrix α α ℂ`, `ρ₂ : Matrix β β ℂ`, the product of expectation values equals the
      single linear trace expectation of `O₁ ⊗ O₂` on the uncoupled joint state `ρ₁ ⊗ ρ₂`:
      `Tr((O₁ ⊗ O₂) (ρ₁ ⊗ ρ₂)) = Tr(O₁ ρ₁) · Tr(O₂ ρ₂)`. -/
theorem sec4_spatial_multiplexing_algebra_and_readout :
    (∀ {U S₁ S₂ : Type*} (E₁ : (ℤ → U) → (ℤ → S₁)) (E₂ : (ℤ → U) → (ℤ → S₂)),
      IsCausalFilter E₁ → IsCausalFilter E₂ → IsCausalFilter (parallelFilter E₁ E₂)) ∧
    (∀ {U S₁ S₂ : Type*} (E₁ : (ℤ → U) → (ℤ → S₁)) (E₂ : (ℤ → U) → (ℤ → S₂)),
      IsTimeInvariantFilter E₁ → IsTimeInvariantFilter E₂ →
      IsTimeInvariantFilter (parallelFilter E₁ E₂)) ∧
    (∀ {U S₁ S₂ : Type*} (E₁ : (ℤ → U) → (ℤ → S₁)) (E₂ : (ℤ → U) → (ℤ → S₂))
      (h₁ : S₁ → ℝ) (h₂ : S₂ → ℝ) (c : ℝ) (u : ℤ → U) (t : ℤ),
      ((fun p : S₁ × S₂ => h₁ p.1 + c * h₂ p.2) (parallelFilter E₁ E₂ u t) =
        h₁ (E₁ u t) + c * h₂ (E₂ u t)) ∧
      ((fun p : S₁ × S₂ => h₁ p.1 * h₂ p.2) (parallelFilter E₁ E₂ u t) =
        h₁ (E₁ u t) * h₂ (E₂ u t))) ∧
    (∀ {α β : Type*} [Fintype α] [Fintype β]
      (O₁ ρ₁ : Matrix α α ℂ) (O₂ ρ₂ : Matrix β β ℂ),
      Matrix.trace (kronMat O₁ O₂ * kronMat ρ₁ ρ₂) =
        Matrix.trace (O₁ * ρ₁) * Matrix.trace (O₂ * ρ₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U S₁ S₂ E₁ E₂ hC₁ hC₂ u v τ huv
    simp only [parallelFilter]
    exact Prod.ext (hC₁ u v τ huv) (hC₂ u v τ huv)
  · intro U S₁ S₂ E₁ E₂ hTI₁ hTI₂ u τ t
    simp only [parallelFilter]
    exact Prod.ext (hTI₁ u τ t) (hTI₂ u τ t)
  · intro U S₁ S₂ E₁ E₂ h₁ h₂ c u t
    exact ⟨rfl, rfl⟩
  · intro α β _ _ O₁ ρ₁ O₂ ρ₂
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronMat, Matrix.of_apply,
      Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, (O₁ a a' * O₂ b b') * (ρ₁ a' a * ρ₂ b' b)
          = ∑ a : α, ∑ b : β, (∑ a' : α, O₁ a a' * ρ₁ a' a) * (∑ b' : β, O₂ b b' * ρ₂ b' b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => by ring
      _ = (∑ a : α, ∑ a' : α, O₁ a a' * ρ₁ a' a) * (∑ b : β, ∑ b' : β, O₂ b b' * ρ₂ b' b) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

end QatlibQuantumMachineLearning.Papers.UnifiedQRC24
