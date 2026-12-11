module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence

/-!
# The power of quantum neural networks: effective dimension and generalization bounds

Formalizes the core mathematical, asymptotic, and circuit-counting results of Abbas, Sutter,
Zoufal, Lucchi, Figalli, and Woerner (arXiv:2011.00027v1, `PowerQnn20`):
- **Circuit parity and parameter counts (§2, Appendix A, c001–c003)**: even/odd parity Born
  probabilities sum to `1`, all-pairs feature/entangler count `S(S - 1)/2`, and variational
  parameter count `d = (D + 1) S`;
- **Fisher information matrix (§3.1, §3.4, Eq. 1, c004, c017)**: symmetry, positive
  semidefiniteness `vᵀ F v = E[(v · s)²] ≥ 0`, and coordinate-wise second-moment trace bound
  `Tr(F) ≤ d (ω_S + ω_S²)`;
- **Normalized Fisher & effective dimension (Definition 3.1, Eq. 2, c005)**: exact mean-trace
  normalization `E_θ[Tr(F̂)] = d` and finite-scale effective dimension `d_{γ,n}`;
- **Lemma B.2, Theorem 3.2 & §3.3 (Eqs. 3–5, 7–11, c006, c008, c010)**: Hölder cover
  discretization + union-bound generalization error, exact exponent substitution
  `n ε² / (2 B²) = 16 π M² log n / (γ B²)` at `ε = 4 M √(2 π log n / (γ n))`, and power-law
  vanishing whenever `γ < 32 π M² / (d_eff B²)`;
- **Remark 3.3 & Appendix B.3–B.4 (c011, c012)**: asymptotic convergence sandwich of `d_{γ,n}`
  to maximal Fisher rank `r`, and strict non-monotonicity witness showing `log(1 + κ) / log κ`
  is strictly decreasing for `κ > 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.PowerQnn20

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Circuit parity readout and parameter counts (§2, Appendix A) -/

/-- Even-parity bitstring predicate on `S` qubits (even number of `true` bits). -/
def isEvenParity {S : ℕ} (b : Fin S → Bool) : Bool :=
  (Finset.univ.filter fun j : Fin S => b j = true).card % 2 == 0

/-- **Section 2 (Fig. 1, c001)**: On any `S`-qubit computational-basis Born distribution `p`,
the even-parity and odd-parity class probabilities sum to `1`. -/
theorem even_add_odd_parity_prob_eq_one {S : ℕ} (p : FinDist (Fin S → Bool)) :
    eventProb p (Finset.univ.filter fun b => isEvenParity b = true) +
      eventProb p (Finset.univ.filter fun b => isEvenParity b = false) = 1 := by
  unfold eventProb
  have hcompl :
      (Finset.univ.filter fun b : Fin S → Bool => isEvenParity b = false) =
      (Finset.univ.filter fun b : Fin S → Bool => isEvenParity b = true)ᶜ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    cases isEvenParity b <;> simp
  rw [hcompl, Finset.sum_add_sum_compl, p.sum_one]

/-- **Appendix A.2 (Fig. 5, c003)**: Number of trainable scalar angles in the depth-`D`,
`S`-qubit variational ansatz (initial `RY` layer plus `D` alternating CNOT + `RY` layers). -/
def variationalAngleCount (D S : ℕ) : ℕ := (D + 1) * S

/-- **Appendix A.1–A.2 (c002, c003)**: Number of unordered qubit pairs in an all-pairs RZZ or
CNOT entangling block on `S` qubits equals `S (S - 1) / 2` and `variationalAngleCount D S = (D + 1) S`. -/
theorem ansatz_angle_and_pair_counts (D S : ℕ) :
    variationalAngleCount D S = S + D * S ∧
      (Finset.univ.filter fun p : Fin S × Fin S => p.1 < p.2).card = S.choose 2 := by
  constructor
  · unfold variationalAngleCount; ring
  · have hbij :
        (Finset.univ.filter fun p : Fin S × Fin S => p.1 < p.2).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin S))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin S))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
        have h1 : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2
        have h2 : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2
        have hmem1 : a₁ ∈ ({a₂, b₂} : Finset (Fin S)) := heq ▸ Finset.mem_insert_self _ _
        have hmem2 : b₁ ∈ ({a₂, b₂} : Finset (Fin S)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hmem3 : a₂ ∈ ({a₁, b₁} : Finset (Fin S)) := heq.symm ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
        have ha : a₁ = a₂ := by
          rcases hmem1 with h | h
          · exact h
          · rcases hmem3 with h' | h'
            · exact h'.symm
            · exact absurd (lt_trans h1 (h'.symm ▸ h2)) (h ▸ lt_irrefl _)
        have hb : b₁ = b₂ := by
          rcases hmem2 with h | h
          · exfalso
            have : b₁ = a₁ := h.trans ha.symm
            rw [this] at h1
            exact lt_irrefl _ h1
          · exact h
        exact Prod.ext ha hb
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Fisher information matrix: symmetry, PSD, trace bound (§3.1, §3.4) -/

/-- Classical Fisher information matrix `F_{ij} = E_p[s_i(ω) s_j(ω)]` for a finite joint law `p`
and score vector `s : Ω → Fin d → ℝ` (Eq. 1). -/
def fisherMatrix {Ω : Type*} [Fintype Ω] {d : ℕ}
    (p : FinDist Ω) (s : Ω → Fin d → ℝ) (i j : Fin d) : ℝ :=
  p.expect (fun ω => s ω i * s ω j)

/-- **Section 3.1 (c004)**: The Fisher information matrix is symmetric. -/
theorem fisherMatrix_symm {Ω : Type*} [Fintype Ω] {d : ℕ}
    (p : FinDist Ω) (s : Ω → Fin d → ℝ) (i j : Fin d) :
    fisherMatrix p s i j = fisherMatrix p s j i := by
  unfold fisherMatrix expect
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- **Section 3.1 (c004)**: The Fisher information matrix is positive semidefinite:
`vᵀ F v = E_p[(∑_i v_i s_i(ω))²] ≥ 0` for every `v : Fin d → ℝ`. -/
theorem fisherMatrix_psd {Ω : Type*} [Fintype Ω] {d : ℕ}
    (p : FinDist Ω) (s : Ω → Fin d → ℝ) (v : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, v i * fisherMatrix p s i j * v j := by
  have heq :
      ∑ i : Fin d, ∑ j : Fin d, v i * fisherMatrix p s i j * v j =
        p.expect (fun ω => (∑ i : Fin d, v i * s ω i) ^ 2) := by
    unfold fisherMatrix expect
    have hinner (i : Fin d) :
        ∑ j : Fin d, v i * (∑ ω : Ω, p.prob ω * (s ω i * s ω j)) * v j =
        ∑ ω : Ω, p.prob ω * ∑ j : Fin d, (v i * s ω i) * (v j * s ω j) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (p.nonneg ω) (sq_nonneg _)

/-- **Section 3.4 (p. 7, c017)**: If every score coordinate has mean magnitude `|E[s_j]| ≤ ω_S`
and variance `E[(s_j - E[s_j])²] ≤ ω_S`, then its second moment is at most `ω_S + ω_S²`,
and `Tr(F) = ∑_j F_{jj} ≤ d (ω_S + ω_S²)`. -/
theorem fisherMatrix_trace_bound {Ω : Type*} [Fintype Ω] {d : ℕ}
    (p : FinDist Ω) (s : Ω → Fin d → ℝ) {ωS : ℝ} (hω0 : 0 ≤ ωS)
    (hmean : ∀ j : Fin d, |p.expect (fun ω => s ω j)| ≤ ωS)
    (hvar : ∀ j : Fin d,
      p.expect (fun ω => (s ω j - p.expect (fun ω' => s ω' j)) ^ 2) ≤ ωS) :
    ∑ j : Fin d, fisherMatrix p s j j ≤ (d : ℝ) * (ωS + ωS ^ 2) := by
  have hdiag (j : Fin d) : fisherMatrix p s j j ≤ ωS + ωS ^ 2 := by
    set m : ℝ := p.expect (fun ω => s ω j)
    have hdecomp :
        fisherMatrix p s j j =
          p.expect (fun ω => (s ω j - m) ^ 2) + m ^ 2 := by
      unfold fisherMatrix expect
      have h1 :
          ∑ ω : Ω, p.prob ω * (s ω j - m) ^ 2 =
            (∑ ω : Ω, p.prob ω * (s ω j * s ω j)) -
            2 * m * (∑ ω : Ω, p.prob ω * s ω j) +
            m ^ 2 * (∑ ω : Ω, p.prob ω) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1, p.sum_one, mul_one]
      have hm : ∑ ω : Ω, p.prob ω * s ω j = m := rfl
      rw [hm]; ring
    have hmsq : m ^ 2 ≤ ωS ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg m) hω0).mpr (hmean j)
      simpa [sq_abs] using h
    linarith [hvar j]
  calc ∑ j : Fin d, fisherMatrix p s j j
      ≤ ∑ _j : Fin d, (ωS + ωS ^ 2) := Finset.sum_le_sum fun j _ => hdiag j
    _ = (d : ℝ) * (ωS + ωS ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Normalized Fisher trace and effective dimension (Definition 3.1, Eq. 2) -/

/-- **Definition 3.1 (c005)**: Normalizing the Fisher trace by `d / E_θ[Tr F(θ)]` yields exact
mean trace `d`. -/
theorem normalized_fisher_mean_trace_eq_d {Θ : Type*} [Fintype Θ] (d : ℕ)
    (μ : FinDist Θ) (trF : Θ → ℝ) (hpos : 0 < μ.expect trF) :
    μ.expect (fun θ => ((d : ℝ) / μ.expect trF) * trF θ) = (d : ℝ) := by
  unfold expect at hpos ⊢
  have hpull :
      ∑ θ : Θ, μ.prob θ * ((d : ℝ) / (∑ θ' : Θ, μ.prob θ' * trF θ') * trF θ) =
        ((d : ℝ) / (∑ θ' : Θ, μ.prob θ' * trF θ')) * (∑ θ : Θ, μ.prob θ * trF θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => by ring
  rw [hpull, div_mul_cancel₀ _ (ne_of_gt hpos)]

/-- Effective dimension formula (Definition 3.1, Eq. 2):
`d_{γ,n} = 2 log(avgSqrtDet) / log κ`. -/
noncomputable def effectiveDim (κ avgSqrtDet : ℝ) : ℝ :=
  2 * Real.log avgSqrtDet / Real.log κ

/-! ## Lemma B.2, Theorem 3.2 & §3.3 generalization bounds (Eqs. 3–5, 7–11) -/

open Classical in
/-- **Lemma B.2 (Eqs. 7–10, c008)**:
Given a finite cover `C` of the parameter space `Θ` such that every `θ ∈ Θ` is approximated by
some `c ∈ C` with empirical-minus-population risk drift at most `ε / 2`, and every cover center
`c ∈ C` has two-sided concentration tail `Pr(|R(c) - R̂(c)| ≥ ε / 2) ≤ 2 exp(-n ε² / (2 B²))`,
the uniform deviation event `∃ θ, |R(θ) - R̂(θ)| ≥ ε` has probability at most
`2 |C| exp(-n ε² / (2 B²))`. -/
theorem lemmaB2_cover_generalization_bound {Ω Θ : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (C : Finset Θ)
    (gap : Θ → Ω → ℝ) {ε B : ℝ} {n : ℕ}
    (hcover : ∀ θ : Θ, ∃ c ∈ C, ∀ ω : Ω, |gap θ ω - gap c ω| ≤ ε / 2)
    (htail : ∀ c ∈ C,
      eventProb μ (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2)))) :
    eventProb μ (Finset.univ.filter fun ω => ∃ θ : Θ, ε ≤ |gap θ ω|) ≤
      2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
  have hsub :
      (Finset.univ.filter fun ω : Ω => ∃ θ : Θ, ε ≤ |gap θ ω|) ⊆
      C.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|) := by
    intro ω hω
    obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hω).2
    obtain ⟨c, hcC, hdiff⟩ := hcover θ
    refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have htri : |gap θ ω| ≤ |gap θ ω - gap c ω| + |gap c ω| := by
      have := abs_add_le (gap θ ω - gap c ω) (gap c ω)
      simpa [sub_add_cancel] using this
    linarith [hdiff ω]
  have hmono :
      eventProb μ (Finset.univ.filter fun ω : Ω => ∃ θ : Θ, ε ≤ |gap θ ω|) ≤
      eventProb μ (C.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => μ.nonneg ω)
  have hunion : ∀ S : Finset Θ,
      eventProb μ (S.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|)) ≤
        ∑ c ∈ S, eventProb μ (Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [eventProb]
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      unfold eventProb at ih ⊢
      have hsub_u :
          ∑ ω ∈ (Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap a ω|) ∪
              s.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|), μ.prob ω ≤
          (∑ ω ∈ Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap a ω|, μ.prob ω) +
            ∑ ω ∈ s.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|),
              μ.prob ω := by
        have h := Finset.sum_union_inter
          (s₁ := Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap a ω|)
          (s₂ := s.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|))
          (f := μ.prob)
        have hinter : 0 ≤ ∑ ω ∈ (Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap a ω|) ∩
            s.biUnion (fun c => Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|), μ.prob ω :=
          Finset.sum_nonneg fun ω _ => μ.nonneg ω
        linarith
      linarith
  calc eventProb μ (Finset.univ.filter fun ω : Ω => ∃ θ : Θ, ε ≤ |gap θ ω|)
      ≤ ∑ c ∈ C, eventProb μ (Finset.univ.filter fun ω : Ω => ε / 2 ≤ |gap c ω|) :=
          hmono.trans (hunion C)
    _ ≤ ∑ _c ∈ C, (2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2)))) :=
          Finset.sum_le_sum htail
    _ = 2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Theorem 3.2 & §3.3 (Eq. 5, Eq. 11, c006, c010)**:
At the Theorem 3.2 deviation threshold `ε = 4 M √(2 π log n / (γ n))` (`n ≥ 2`, `γ > 0`, `B > 0`),
the Hoeffding exponent equals `-16 π M² log n / (γ B²)`, and multiplying a covering factor
`n^(d_eff / 2)` by `exp(-16 π M² log n / (γ B²))` equals `n^(-β)` with strictly positive decay
exponent `β = 16 π M² / (γ B²) - d_eff / 2 > 0` whenever `γ < 32 π M² / (d_eff B²)`. -/
theorem theorem32_exponent_and_decay {n : ℕ} (hn : 2 ≤ n)
    {M γ B dEff : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hγ_small : dEff * γ * B ^ 2 < 32 * Real.pi * M ^ 2) :
    let ε := 4 * M * Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)))
    let β := 16 * Real.pi * M ^ 2 / (γ * B ^ 2) - dEff / 2
    ((n : ℝ) * ε ^ 2 / (2 * B ^ 2) = 16 * Real.pi * M ^ 2 * Real.log (n : ℝ) / (γ * B ^ 2)) ∧
    0 < β ∧
    ((n : ℝ) ^ (dEff / 2) * Real.exp (-(16 * Real.pi * M ^ 2 * Real.log (n : ℝ) / (γ * B ^ 2))) =
      (n : ℝ) ^ (-β)) := by
  intro ε β
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : 0 ≤ 2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ε]
    rw [mul_pow, mul_pow, Real.sq_sqrt harg]
    field_simp [ne_of_gt hn0, ne_of_gt hγ, ne_of_gt hB]
    ring
  · dsimp [β]
    have hden : 0 < γ * B ^ 2 := by positivity
    have h1 : dEff / 2 < 16 * Real.pi * M ^ 2 / (γ * B ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      linarith
    linarith
  · rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add]
    congr 1
    dsimp [β]
    field_simp [ne_of_gt hγ, ne_of_gt hB]
    ring

/-! ## Remark 3.3 (rank limit) & Appendix B.4 (non-monotonicity counterexample) -/

/-- **Remark 3.3 / Appendix B.3 (c011)**:
For a constant PSD Fisher matrix with `r` positive eigenvalues `λ_i ∈ [λ_min, λ_max]`
(`0 < λ_min`) and `d - r` zero eigenvalues, for every `κ > 1`:
`r + r log(λ_min) / log κ ≤ d_eff(κ) ≤ r + r log(λ_max + 1/κ) / log κ`,
so `d_eff(κ) → r` as `κ → ∞`. -/
theorem remark33_effectiveDim_rank_sandwich {r : ℕ} (lam : Fin r → ℝ)
    {lamMin lamMax κ : ℝ} (hmin : 0 < lamMin) (hκ : 1 < κ)
    (hlo : ∀ i, lamMin ≤ lam i) (hhi : ∀ i, lam i ≤ lamMax) :
    let detVal := ∏ i : Fin r, (1 + κ * lam i)
    (r : ℝ) + (r : ℝ) * Real.log lamMin / Real.log κ ≤
      effectiveDim κ (Real.sqrt detVal) ∧
    effectiveDim κ (Real.sqrt detVal) ≤
      (r : ℝ) + (r : ℝ) * Real.log (lamMax + 1 / κ) / Real.log κ := by
  intro detVal
  have hκ0 : 0 < κ := by linarith
  have hlogκ : 0 < Real.log κ := Real.log_pos hκ
  have hfac_pos : ∀ i : Fin r, 0 < 1 + κ * lam i := fun i => by
    have : 0 < lam i := lt_of_lt_of_le hmin (hlo i)
    positivity
  have hdet_pos : 0 < detVal := Finset.prod_pos fun i _ => hfac_pos i
  have heff_eq : effectiveDim κ (Real.sqrt detVal) = Real.log detVal / Real.log κ := by
    unfold effectiveDim
    rw [Real.log_sqrt (le_of_lt hdet_pos)]
    ring
  rw [heff_eq]
  have hlog_det : Real.log detVal = ∑ i : Fin r, Real.log (1 + κ * lam i) := by
    dsimp [detVal]
    exact Real.log_prod fun i _ => ne_of_gt (hfac_pos i)
  rw [hlog_det]
  have hterm_lo (i : Fin r) : Real.log κ + Real.log lamMin ≤ Real.log (1 + κ * lam i) := by
    rw [← Real.log_mul (ne_of_gt hκ0) (ne_of_gt hmin)]
    exact Real.log_le_log (mul_pos hκ0 hmin) (by nlinarith [hlo i])
  have hterm_hi (i : Fin r) : Real.log (1 + κ * lam i) ≤ Real.log κ + Real.log (lamMax + 1 / κ) := by
    have hlamMax : 0 < lamMax + 1 / κ := by
      have : 0 < lamMax := lt_of_lt_of_le hmin (le_trans (hlo i) (hhi i))
      positivity
    rw [← Real.log_mul (ne_of_gt hκ0) (ne_of_gt hlamMax)]
    refine Real.log_le_log (hfac_pos i) ?_
    have hmul : κ * (lamMax + 1 / κ) = 1 + κ * lamMax := by
      field_simp [ne_of_gt hκ0]; ring
    rw [hmul]
    nlinarith [hhi i]
  constructor
  · have hsum_lo : (r : ℝ) * (Real.log κ + Real.log lamMin) ≤ ∑ i : Fin r, Real.log (1 + κ * lam i) := by
      calc (r : ℝ) * (Real.log κ + Real.log lamMin)
          = ∑ _i : Fin r, (Real.log κ + Real.log lamMin) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin r, Real.log (1 + κ * lam i) := Finset.sum_le_sum fun i _ => hterm_lo i
    have hdiv := div_le_div_of_nonneg_right hsum_lo (le_of_lt hlogκ)
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [ne_of_gt hlogκ]
  · have hsum_hi : ∑ i : Fin r, Real.log (1 + κ * lam i) ≤ (r : ℝ) * (Real.log κ + Real.log (lamMax + 1 / κ)) := by
      calc ∑ i : Fin r, Real.log (1 + κ * lam i)
          ≤ ∑ _i : Fin r, (Real.log κ + Real.log (lamMax + 1 / κ)) :=
              Finset.sum_le_sum fun i _ => hterm_hi i
        _ = (r : ℝ) * (Real.log κ + Real.log (lamMax + 1 / κ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiv := div_le_div_of_nonneg_right hsum_hi (le_of_lt hlogκ)
    refine le_trans hdiv (le_of_eq ?_)
    field_simp [ne_of_gt hlogκ]

/-- **Appendix B.4 (c012, non-monotonicity witness)**:
For a constant normalized rank-one `1×1` Fisher matrix (`F̂ = [1]`), the effective dimension
`effectiveDim κ (√(1 + κ)) = log(1 + κ) / log κ` is strictly decreasing on `(1, ∞)`
(in particular `effectiveDim 4 (√5) < effectiveDim 2 (√3)`), proving that finite-scale
effective dimension is not guaranteed to increase monotonically with sample size `n`. -/
theorem appendixB4_rankOne_effectiveDim_strictAnti :
    StrictAntiOn (fun κ : ℝ => effectiveDim κ (Real.sqrt (1 + κ))) (Set.Ioi 1) := by
  have heq : ∀ κ ∈ Set.Ioi (1 : ℝ),
      effectiveDim κ (Real.sqrt (1 + κ)) = Real.log (1 + κ) / Real.log κ := by
    intro κ hκ
    unfold effectiveDim
    rw [Real.log_sqrt (by linarith [Set.mem_Ioi.mp hκ])]
    ring
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  dsimp only
  rw [heq κ₁ hκ₁, heq κ₂ hκ₂]
  have hanti : StrictAntiOn (fun κ : ℝ => Real.log (1 + κ) / Real.log κ) (Set.Ioi 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
    · refine ContinuousOn.div ?_ ?_ ?_
      · exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
          (fun x hx => by linarith [Set.mem_Ioi.mp hx])
      · exact ContinuousOn.log continuous_id.continuousOn
          (fun x hx => by linarith [Set.mem_Ioi.mp hx])
      · intro x hx
        exact ne_of_gt (Real.log_pos (Set.mem_Ioi.mp hx))
    · intro x hx
      rw [interior_Ioi] at hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := by linarith
      have h1x : 0 < 1 + x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos hx1
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + x)) x := by
        have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
          simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
        simpa [one_div] using hadd.log (ne_of_gt h1x)
      have hd2 : HasDerivAt (fun s : ℝ => Real.log s) (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hx0)
      have hd : HasDerivAt (fun κ : ℝ => Real.log (1 + κ) / Real.log κ)
          ((1 / (1 + x) * Real.log x - Real.log (1 + x) * (1 / x)) / Real.log x ^ 2) x :=
        hd1.div hd2 (ne_of_gt hlogx)
      rw [hd.deriv]
      have hnum : (1 / (1 + x)) * Real.log x - Real.log (1 + x) * (1 / x) < 0 := by
        have hlt1 : 1 / (1 + x) < 1 / x :=
          one_div_lt_one_div_of_lt hx0 (by linarith)
        have hlt2 : Real.log x < Real.log (1 + x) :=
          Real.log_lt_log hx0 (by linarith)
        have h1 : (1 / (1 + x)) * Real.log x < (1 / x) * Real.log x :=
          mul_lt_mul_of_pos_right hlt1 hlogx
        have h2 : (1 / x) * Real.log x < (1 / x) * Real.log (1 + x) :=
          mul_lt_mul_of_pos_left hlt2 (by positivity)
        linarith
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hlogx)
  exact hanti hκ₁ hκ₂ hlt

end QatlibQuantumMachineLearning.Papers.PowerQnn20
