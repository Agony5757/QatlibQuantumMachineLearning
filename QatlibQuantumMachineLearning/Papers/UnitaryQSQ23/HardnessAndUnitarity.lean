module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.JuntaAndShallow
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential QSQ lower bounds and unitarity-testing reduction (arXiv:2310.02254v3, §7)

Formalizes Section 7 (`c008`) together with Erratum `e003`:
- **Lemma 7.2 (Quantum Statistical Dimension lower bound)**: Adaptive `q`-query QSQ
  decision-tree lower bound using the Helstrom effect between the reference state `σ`
  and the fixed output state produced under the `σ`-oracle adversary.
- **Lemma 7.3 (Chebyshev variance bound)**: Bounding the tail probability of any
  contraction observable around the ensemble average `σ = E_μ[ρ]` by `Var_μ(Tr(M ρ)) / τ²`.
- **Lemma 7.4 (Schwartz–Zippel over `𝔽_2^n`) & Corollary 7.1**: Exact inductive proof
  that every nonzero multilinear polynomial of degree `≤ d` over `𝔽_2` is nonzero on at
  least a `2^{-d}` fraction of `{0, 1}^n`, giving `Pr[f_A(x) ≠ f_B(x)] ∈ [1/4, 3/4]` for
  distinct upper-triangular `A, B ∈ 𝔽_2^{n × n}`, paired with an explicit `n = 2` collision
  witness showing that unrestricted non-upper-triangular matrices `E_{01} ≠ E_{10}` define
  the same quadratic Boolean function.
- **Theorem 7.1 (Unconditional exponential QSQ lower bound)**: Self-contained proof of
  the exact variance upper bound `Var_A(Tr(M ρ_A)) ≤ 2 / 2^n` for uniform upper-triangular
  quadratic phase oracles (bypassing both Lemma 3.1 Part 2's Erratum `e001` and external
  reference Ref. [22] Eq. (36)), yielding `(q + 1) ≥ (1 - δ) · τ² · 2^{n - 1}` for all
  `n ≥ 2` and `2(τ + ε) < 5/8` (in particular `ε = 0.05, τ ≤ 0.015`).
- **Corollary 7.2 & Erratum `e003`**: Explicit counterexample proving that not every
  `2n`-qubit density matrix (`n ≥ 1`) is the Choi state of a CPTP channel (refuting p. 31),
  paired with the exact valid reduction from unitarity testing to purity testing on the
  valid Choi-state domain `{ρ | Tr_out(ρ) = 2⁻ⁿ I_n}`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Matrix Finset
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Foundations.ChannelTheory.ChoiKraus
open ProcessShadow23 (stateOfMatrix)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ### Part 1: Lemmas 7.2 and 7.3 — Adaptive QSQ lower bound and variance bound -/

/-- An adaptive `q`-query QSQ algorithm on register `I`: at each step it chooses a
Hermitian contraction `M` (`‖M‖ ≤ 1`) and branches on the real oracle reply. -/
inductive AdaptiveQSQAlg (I : Type*) [Fintype I] [DecidableEq I] : ℕ → Type _
  | done (out : MState I) : AdaptiveQSQAlg I 0
  | query {q : ℕ} (M : Matrix I I ℂ) (hH : M.IsHermitian) (hN : ‖M‖ ≤ 1)
      (next : ℝ → AdaptiveQSQAlg I q) : AdaptiveQSQAlg I (q + 1)

/-- Execute an adaptive QSQ algorithm against a reply oracle, recording the list of
queried observables and the final output state. -/
def runAlg {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ {q : ℕ}, AdaptiveQSQAlg I q → (Matrix I I ℂ → ℝ) → List (Matrix I I ℂ) × MState I
  | 0, .done out, _ => ([], out)
  | _ + 1, .query M _ _ next, oracle =>
      let res := runAlg (next (oracle M)) oracle
      (M :: res.1, res.2)

theorem runAlg_length {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (alg : AdaptiveQSQAlg I q) (oracle : Matrix I I ℂ → ℝ) :
    (runAlg alg oracle).1.length = q := by
  induction alg with
  | done out => rfl
  | query M _ _ next ih =>
      simp only [runAlg, List.length_cons, ih (oracle M)]

theorem runAlg_mem_valid {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (alg : AdaptiveQSQAlg I q) (oracle : Matrix I I ℂ → ℝ) {M : Matrix I I ℂ}
    (hM : M ∈ (runAlg alg oracle).1) :
    M.IsHermitian ∧ ‖M‖ ≤ 1 := by
  induction alg with
  | done out => simp [runAlg] at hM
  | query M0 hH hN next ih =>
      simp only [runAlg, List.mem_cons] at hM
      rcases hM with rfl | htail
      · exact ⟨hH, hN⟩
      · exact ih (oracle M0) htail

/-- A reply function is a valid `τ`-QSQ oracle for `ρ` when every Hermitian contraction
receives a reply within `τ` of `Re Tr(M ρ)`. -/
def ValidQSQOracle {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : MState I) (τ : ℝ) (oracle : Matrix I I ℂ → ℝ) : Prop :=
  ∀ M : Matrix I I ℂ, M.IsHermitian → ‖M‖ ≤ 1 →
    |oracle M - (M * ρ.M.mat).trace.re| ≤ τ

/-- If two oracles agree on every observable queried along the first run, they produce
identical transcripts and identical outputs. -/
theorem runAlg_eq_of_agree {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (alg : AdaptiveQSQAlg I q) (o₁ o₂ : Matrix I I ℂ → ℝ)
    (hagree : ∀ M ∈ (runAlg alg o₁).1, o₂ M = o₁ M) :
    runAlg alg o₂ = runAlg alg o₁ := by
  induction alg with
  | done out => rfl
  | query M hH hN next ih =>
      have hM : o₂ M = o₁ M := hagree M (by simp [runAlg])
      have htail : ∀ M' ∈ (runAlg (next (o₁ M)) o₁).1, o₂ M' = o₁ M' :=
        fun M' hM' => hagree M' (by simp [runAlg, hM'])
      simp only [runAlg, hM, ih (o₁ M) htail]

/-- Helstrom effect projector: for any two density matrices `σ₁, σ₂`, there exists a
Hermitian effect `0 ≤ P ≤ 1` (`‖P‖ ≤ 1`) achieving `Re Tr(P (σ₁ - σ₂)) = traceDist σ₁ σ₂`. -/
theorem helstrom_effect_exists {I : Type*} [Fintype I] [DecidableEq I]
    (σ₁ σ₂ : MState I) :
    ∃ P : Matrix I I ℂ,
      P.PosSemidef ∧ (1 - P).PosSemidef ∧ P.IsHermitian ∧ ‖P‖ ≤ 1 ∧
      (P * (σ₁.M.mat - σ₂.M.mat)).trace.re = traceDist σ₁.M.mat σ₂.M.mat := by
  let D : Matrix I I ℂ := σ₁.M.mat - σ₂.M.mat
  have hDH : D.IsHermitian := σ₁.M.H.sub σ₂.M.H
  let U : Matrix.unitaryGroup I ℂ := hDH.eigenvectorUnitary
  let ev : I → ℝ := hDH.eigenvalues
  have hU_mul : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hU_mul' : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  have hD_spec : D = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hDH.spectral_theorem
  let ind : I → ℝ := fun i => if 0 ≤ ev i then 1 else 0
  let P : Matrix I I ℂ := U.val * Matrix.diagonal (fun i => (ind i : ℂ)) * U.valᴴ
  have hP_pos : P.PosSemidef := by
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U.val
    unfold ind
    split_ifs <;> simp
  have h1mP_eq : 1 - P = U.val * Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ)) * U.valᴴ := by
    calc
      1 - P = U.val * 1 * U.valᴴ - U.val * Matrix.diagonal (fun i => (ind i : ℂ)) * U.valᴴ := by
            rw [Matrix.mul_one, hU_mul']
      _ = U.val * (1 - Matrix.diagonal (fun i => (ind i : ℂ))) * U.valᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U.val * Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ)) * U.valᴴ := by
            congr 2
            ext i j
            simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  have h1mP_pos : (1 - P).PosSemidef := by
    rw [h1mP_eq]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U.val
    unfold ind
    split_ifs <;> simp
  have hP_norm : ‖P‖ ≤ 1 :=
    opNorm_le_one_of_posSemidef_one_add_sub P hP_pos.isHermitian
      (Matrix.PosSemidef.one.add hP_pos) h1mP_pos
  have htr_PD : (P * D).trace.re = ∑ i : I, ind i * ev i := by
    have hmul : P * D = U.val * Matrix.diagonal (fun i => ((ind i * ev i : ℝ) : ℂ)) * U.valᴴ := by
      conv_lhs => rw [hD_spec]
      unfold P
      calc
        U.val * Matrix.diagonal (fun i => (ind i : ℂ)) * U.valᴴ *
            (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ)
            = U.val * Matrix.diagonal (fun i => (ind i : ℂ)) * (U.valᴴ * U.val) *
              Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
                simp only [Matrix.mul_assoc]
        _ = U.val * (Matrix.diagonal (fun i => (ind i : ℂ)) *
              Matrix.diagonal (fun i => (ev i : ℂ))) * U.valᴴ := by
                rw [hU_mul, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
        _ = U.val * Matrix.diagonal (fun i => ((ind i * ev i : ℝ) : ℂ)) * U.valᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2
                ext i j
                simp [Matrix.diagonal_apply]
    have htr : (P * D).trace = ∑ i : I, ((ind i * ev i : ℝ) : ℂ) := by
      rw [hmul, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hsum_ev : ∑ i : I, ev i = 0 := by
    have h1 := congrArg Complex.re hDH.sum_eigenvalues_eq_trace
    have htr1 : σ₁.M.mat.trace.re = 1 := σ₁.tr
    have htr2 : σ₂.M.mat.trace.re = 1 := σ₂.tr
    have htr0 : D.trace.re = 0 := by
      simp only [D, Matrix.trace_sub, Complex.sub_re]
      linarith
    simpa [ev, Complex.re_sum, Complex.ofReal_re, htr0] using h1
  have hTN : D.traceNorm = ∑ i : I, |ev i| :=
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hDH
  have htwice : 2 * ∑ i : I, ind i * ev i = ∑ i : I, |ev i| := by
    have hpt (i : I) : 2 * (ind i * ev i) = |ev i| + ev i := by
      unfold ind
      by_cases h : 0 ≤ ev i
      · rw [ite_eq_left h, abs_of_nonneg h]; ring
      · rw [ite_eq_right h, abs_of_neg (not_le.mp h)]; ring
    calc
      2 * ∑ i : I, ind i * ev i = ∑ i : I, 2 * (ind i * ev i) := Finset.mul_sum _ _ _
      _ = ∑ i : I, (|ev i| + ev i) := Finset.sum_congr rfl fun i _ => hpt i
      _ = (∑ i : I, |ev i|) + ∑ i : I, ev i := Finset.sum_add_distrib
      _ = ∑ i : I, |ev i| := by rw [hsum_ev, add_zero]
  refine ⟨P, hP_pos, h1mP_pos, hP_pos.isHermitian, hP_norm, ?_⟩
  rw [htr_PD]
  unfold traceDist
  change _ = (1 / 2 : ℝ) * D.traceNorm
  rw [hTN]
  linarith

/-- Lemma 7.2 (Quantum Statistical Dimension lower bound, Ref. [22] Lemma 15 / Eq. (198)):
for any finite concept family `C : ι → MState I`, probability distribution `μ`, reference
state `σ`, and adaptive `q`-query QSQ algorithm `alg` that learns concepts in a set `S` of
`μ`-probability at least `1 - δ` to trace distance `≤ ε` against every valid `τ`-QSQ oracle,
if `min_i traceDist (C i) σ > 2 * (τ + ε)` and `p_max` upper-bounds
`Pr_{i ~ μ}[|Tr(M (C i - σ))| > τ]` over all Hermitian contractions `M`, then:
1. `1 - δ ≤ (q + 1) * p_max`, and
2. whenever `p_max ≤ δ`, `1 - 2 * δ ≤ q * p_max`. -/
theorem lemma72_qsd_lower_bound {I ι : Type*} [Fintype I] [DecidableEq I]
    [Fintype ι] [DecidableEq ι]
    (C : ι → MState I) (μ : ι → ℝ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (σ : MState I) {q : ℕ} (alg : AdaptiveQSQAlg I q)
    {τ ε δ p_max : ℝ} (hτ : 0 ≤ τ)
    (hsep : ∀ i : ι, 2 * (τ + ε) < traceDist (C i).M.mat σ.M.mat)
    (hpmax : ∀ M : Matrix I I ℂ, M.IsHermitian → ‖M‖ ≤ 1 →
      (∑ i ∈ Finset.univ.filter (fun i => τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re|), μ i) ≤
        p_max)
    (S : Finset ι) (hS_mass : 1 - δ ≤ ∑ i ∈ S, μ i)
    (hS_ok : ∀ i ∈ S, ∀ oracle : Matrix I I ℂ → ℝ,
      ValidQSQOracle (C i) τ oracle →
      traceDist (C i).M.mat (runAlg alg oracle).2.M.mat ≤ ε) :
    1 - δ ≤ ((q : ℝ) + 1) * p_max ∧ (p_max ≤ δ → 1 - 2 * δ ≤ (q : ℝ) * p_max) := by
  let oσ : Matrix I I ℂ → ℝ := fun M => (M * σ.M.mat).trace.re
  let resσ := runAlg alg oσ
  let qs : List (Matrix I I ℂ) := resσ.1
  let σout : MState I := resσ.2
  obtain ⟨P, hP_pos, h1mP_pos, hP_herm, hP_norm, hP_td⟩ := helstrom_effect_exists σout σ
  let obsList : List (Matrix I I ℂ) := P :: qs
  have hobs_valid : ∀ M ∈ obsList, M.IsHermitian ∧ ‖M‖ ≤ 1 := by
    intro M hM
    simp only [obsList, List.mem_cons] at hM
    rcases hM with rfl | htail
    · exact ⟨hP_herm, hP_norm⟩
    · exact runAlg_mem_valid alg oσ htail
  have hcover : ∀ i ∈ S, ∃ M ∈ obsList, τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| := by
    intro i hi
    by_cases hq : ∀ M ∈ qs, |(M * ((C i).M.mat - σ.M.mat)).trace.re| ≤ τ
    · refine ⟨P, by simp [obsList], ?_⟩
      let oi : Matrix I I ℂ → ℝ := fun M =>
        if |(M * ((C i).M.mat - σ.M.mat)).trace.re| ≤ τ then oσ M else (M * (C i).M.mat).trace.re
      have hoi_valid : ValidQSQOracle (C i) τ oi := by
        intro M _ _
        unfold oi oσ
        split_ifs with h
        · have hsub : (M * σ.M.mat).trace.re - (M * (C i).M.mat).trace.re =
              -(M * ((C i).M.mat - σ.M.mat)).trace.re := by
            rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
          rw [hsub, abs_neg]; exact h
        · rw [sub_self, abs_zero]; exact hτ
      have hagree : ∀ M ∈ (runAlg alg oσ).1, oi M = oσ M := fun M hM => by
        dsimp only [oi]
        rw [ite_eq_left (hq M hM)]
      have hrun_eq : runAlg alg oi = resσ := runAlg_eq_of_agree alg oσ oi hagree
      have htd_i : traceDist (C i).M.mat σout.M.mat ≤ ε := by
        have h := hS_ok i hi oi hoi_valid
        simpa [σout, hrun_eq] using h
      have htri : traceDist (C i).M.mat σ.M.mat ≤
          traceDist (C i).M.mat σout.M.mat + traceDist σout.M.mat σ.M.mat := by
        unfold traceDist
        have hsub : (C i).M.mat - σ.M.mat =
            ((C i).M.mat - σout.M.mat) + (σout.M.mat - σ.M.mat) := by abel
        have hadd := Matrix.traceNorm_add_le ((C i).M.mat - σout.M.mat) (σout.M.mat - σ.M.mat)
        rw [hsub]; linarith
      have hP_diff : |(P * ((C i).M.mat - σout.M.mat)).trace.re| ≤
          traceDist (C i).M.mat σout.M.mat := by
        have htr0 : ((C i).M.mat - σout.M.mat).trace = 0 := by
          have him (ρ : MState I) : ρ.M.mat.trace.im = 0 := by
            have := congrArg Complex.im (Matrix.trace_conjTranspose ρ.M.mat)
            rw [ρ.M.H.eq] at this
            simp only [RCLike.star_def, Complex.conj_im] at this
            linarith
          have htr1 : (C i).M.mat.trace.re = 1 := (C i).tr
          have htr2 : σout.M.mat.trace.re = 1 := σout.tr
          rw [Matrix.trace_sub]
          exact Complex.ext (by rw [Complex.sub_re, htr1, htr2, sub_self, Complex.zero_re])
            (by rw [Complex.sub_im, him (C i), him σout, sub_self, Complex.zero_im])
        have hP_ge0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_pos
        have hP_le1 : P ≤ 1 := sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr h1mP_pos)
        exact abs_trace_effect_mul_traceless_le_half_traceNorm P ((C i).M.mat - σout.M.mat)
          hP_ge0 hP_le1 htr0
      have hdecomp :
          (P * ((C i).M.mat - σ.M.mat)).trace.re =
            (P * (σout.M.mat - σ.M.mat)).trace.re + (P * ((C i).M.mat - σout.M.mat)).trace.re := by
        have hmat : (C i).M.mat - σ.M.mat = (σout.M.mat - σ.M.mat) + ((C i).M.mat - σout.M.mat) := by
          abel
        rw [hmat, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      have hgt : τ < (P * ((C i).M.mat - σ.M.mat)).trace.re := by
        have h1 := (abs_le.mp hP_diff).1
        have h2 := hsep i
        linarith
      exact hgt.trans_le (le_abs_self _)
    · push Not at hq
      obtain ⟨M, hM, hgt⟩ := hq
      exact ⟨M, by simp [obsList, hM], hgt⟩
  -- Union bound over `obsList`:
  have hunion :
      (∑ i ∈ S, μ i) ≤
        (obsList.map fun M =>
          ∑ i ∈ Finset.univ.filter (fun i => τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re|), μ i).sum := by
    have hpt (i : ι) (hi : i ∈ S) :
        μ i ≤ (obsList.map fun M =>
          if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0).sum := by
      obtain ⟨M, hM, hgt⟩ := hcover i hi
      have hnonneg : ∀ x ∈ obsList.map (fun M =>
          if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0), 0 ≤ x := by
        intro x hx
        obtain ⟨M', _, rfl⟩ := List.mem_map.mp hx
        split_ifs
        · exact hμ_nn i
        · exact le_rfl
      have hmem : μ i ∈ obsList.map (fun M =>
          if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0) :=
        List.mem_map.mpr ⟨M, hM, ite_eq_left hgt⟩
      exact List.single_le_sum hnonneg _ hmem
    have hsum_list (L : List (Matrix I I ℂ)) :
        (∑ i ∈ S, (L.map fun M =>
          if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0).sum) =
        (L.map fun M =>
          ∑ i ∈ S, if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0).sum := by
      induction L with
      | nil => simp
      | cons M tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    calc
      ∑ i ∈ S, μ i
          ≤ ∑ i ∈ S, (obsList.map fun M =>
              if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0).sum :=
            Finset.sum_le_sum hpt
      _ = (obsList.map fun M =>
            ∑ i ∈ S, if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0).sum :=
            hsum_list obsList
      _ ≤ (obsList.map fun M =>
            ∑ i ∈ Finset.univ.filter (fun i => τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re|), μ i).sum := by
            have hle_list : ∀ L : List (Matrix I I ℂ),
                (L.map fun M =>
                  ∑ i ∈ S, if τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re| then μ i else 0).sum ≤
                (L.map fun M =>
                  ∑ i ∈ Finset.univ.filter (fun i => τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re|), μ i).sum := by
              intro L
              induction L with
              | nil => simp
              | cons M tl ih =>
                  simp only [List.map_cons, List.sum_cons]
                  refine add_le_add ?_ ih
                  rw [Finset.sum_filter]
                  exact Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> [exact hμ_nn i; exact le_rfl]
            exact hle_list obsList
  have hlist_bound :
      (obsList.map fun M =>
        ∑ i ∈ Finset.univ.filter (fun i => τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re|), μ i).sum ≤
        (obsList.length : ℝ) * p_max := by
    have haux : ∀ L : List (Matrix I I ℂ),
        (∀ M ∈ L, M.IsHermitian ∧ ‖M‖ ≤ 1) →
        (L.map fun M =>
          ∑ i ∈ Finset.univ.filter (fun i => τ < |(M * ((C i).M.mat - σ.M.mat)).trace.re|), μ i).sum ≤
          (L.length : ℝ) * p_max := by
      intro L hL
      induction L with
      | nil => simp
      | cons M tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hpmax M (hL M (by simp)).1 (hL M (by simp)).2
          have h2 := ih fun M' hM' => hL M' (by simp [hM'])
          linarith
    exact haux obsList hobs_valid
  have hlen : (obsList.length : ℝ) = (q : ℝ) + 1 := by
    simp [obsList, qs, resσ, runAlg_length]
  rw [hlen] at hlist_bound
  have hmain : 1 - δ ≤ ((q : ℝ) + 1) * p_max := by linarith
  refine ⟨hmain, fun hpd => ?_⟩
  linarith

/-- Lemma 7.3 (Chebyshev variance bound, Ref. [22] Theorem 16 / Eq. (199)):
for any finite distribution `μ`, observable values `f : ι → ℝ`, mean `m`, and `τ > 0`,
`Pr_μ[|f i - m| > τ] ≤ (∑ i, μ i * (f i - m)²) / τ²`. -/
theorem lemma73_chebyshev_variance_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (hμ_nn : ∀ i, 0 ≤ μ i) (f : ι → ℝ) (m τ : ℝ) (hτ : 0 < τ) :
    (∑ i ∈ Finset.univ.filter (fun i => τ < |f i - m|), μ i) ≤
      (∑ i : ι, μ i * (f i - m) ^ 2) / τ ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    (∑ i ∈ Finset.univ.filter (fun i => τ < |f i - m|), μ i) * τ ^ 2
        = ∑ i ∈ Finset.univ.filter (fun i => τ < |f i - m|), μ i * τ ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => τ < |f i - m|), μ i * (f i - m) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hlt : τ < |f i - m| := (Finset.mem_filter.mp hi).2
        have hsq : τ ^ 2 ≤ (f i - m) ^ 2 := by
          rw [← sq_abs (f i - m)]
          exact pow_le_pow_left₀ (le_of_lt hτ) (le_of_lt hlt) 2
        exact mul_le_mul_of_nonneg_left hsq (hμ_nn i)
    _ ≤ ∑ i : ι, μ i * (f i - m) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hμ_nn i) (sq_nonneg _)

/-! ### Part 2: Lemma 7.4 (Schwartz–Zippel over `𝔽_2^n`) and Corollary 7.1 -/

/-- Convert a Boolean bit to `ZMod 2`. -/
def bitZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Evaluate a multilinear polynomial over `𝔽_2` given by its monomial indicator `c`. -/
def evalPoly {m : ℕ} (c : Finset (Fin m) → ZMod 2) (x : Reg m) : ZMod 2 :=
  ∑ S : Finset (Fin m), c S * ∏ i ∈ S, bitZ2 (x i)

/-- Lemma 7.4 (Schwartz–Zippel lemma over `𝔽_2^n`, Eq. (201)): every nonzero multilinear
polynomial over `𝔽_2` of degree at most `d` is nonzero on at least `2^n / 2^d` inputs
(expressed integer-cleanly as `2^n ≤ 2^d * #{x | p(x) ≠ 0}`). -/
theorem lemma74_schwartz_zippel_f2 :
    ∀ {m d : ℕ} (c : Finset (Fin m) → ZMod 2),
      (∀ S : Finset (Fin m), d < S.card → c S = 0) →
      (∃ S : Finset (Fin m), c S ≠ 0) →
      2 ^ m ≤ 2 ^ d * (Finset.univ.filter fun x : Reg m => evalPoly c x ≠ 0).card := by
  intro m
  induction m with
  | zero =>
      intro d c _ hne
      obtain ⟨S, hS⟩ := hne
      have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hSe
      have heval (x : Reg 0) : evalPoly c x ≠ 0 := by
        unfold evalPoly
        rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
        · simpa using hS
        · intro T _ hT; exact (hT (Finset.eq_empty_of_isEmpty T)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hcard : (Finset.univ.filter fun x : Reg 0 => evalPoly c x ≠ 0).card = 1 := by
        have hfilt : (Finset.univ.filter fun x : Reg 0 => evalPoly c x ≠ 0) = Finset.univ := by
          ext x; simp [heval x]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      rw [pow_zero, hcard, mul_one]
      exact Nat.one_le_pow d 2 (by norm_num)
  | succ m ih =>
      intro d c hdeg hne
      let c₀ : Finset (Fin m) → ZMod 2 := fun T => c (T.map (Fin.succEmb m))
      let c₁ : Finset (Fin m) → ZMod 2 := fun T => c (insert 0 (T.map (Fin.succEmb m)))
      let pre (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
        S.preimage Fin.succ (Fin.succ_injective m).injOn
      have hmem_pre (S : Finset (Fin (m + 1))) (j : Fin m) : j ∈ pre S ↔ j.succ ∈ S :=
        Finset.mem_preimage
      have heval_split (b : Bool) (y : Reg m) :
          evalPoly c (Fin.cons (α := fun _ => Bool) b y) = evalPoly c₀ y + bitZ2 b * evalPoly c₁ y := by
        unfold evalPoly
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ S)]
        have hpart0 :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ S),
              c S * ∏ i ∈ S, bitZ2 (Fin.cons (α := fun _ => Bool) b y i)) = evalPoly c₀ y := by
          unfold evalPoly c₀
          refine Finset.sum_nbij pre ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h01 : (0 : Fin (m + 1)) ∉ S₁ := (Finset.mem_filter.mp hS₁).2
            have h02 : (0 : Fin (m + 1)) ∉ S₂ := (Finset.mem_filter.mp hS₂).2
            ext k
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [h01, h02]
            · have h := Finset.ext_iff.mp hEq j
              rwa [hmem_pre, hmem_pre] at h
          · intro T _
            refine ⟨T.map (Fin.succEmb m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp
            · ext j
              rw [hmem_pre]
              simp
          · intro S hS
            have h0 : (0 : Fin (m + 1)) ∉ S := (Finset.mem_filter.mp hS).2
            have hmap : (pre S).map (Fin.succEmb m) = S := by
              ext k
              refine Fin.cases ?_ (fun j => ?_) k
              · simp [h0]
              · simp only [Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
                  Fin.succ_inj, exists_eq_right, hmem_pre]
            rw [hmap]
            congr 1
            conv_lhs => rw [← hmap]
            rw [Finset.prod_map]
            rfl
        have hpart1 :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => ¬ (0 : Fin (m + 1)) ∉ S),
              c S * ∏ i ∈ S, bitZ2 (Fin.cons (α := fun _ => Bool) b y i)) = bitZ2 b * evalPoly c₁ y := by
          unfold evalPoly c₁
          rw [Finset.mul_sum]
          refine Finset.sum_nbij pre ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h01 : (0 : Fin (m + 1)) ∈ S₁ := not_not.mp (Finset.mem_filter.mp hS₁).2
            have h02 : (0 : Fin (m + 1)) ∈ S₂ := not_not.mp (Finset.mem_filter.mp hS₂).2
            ext k
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [h01, h02]
            · have h := Finset.ext_iff.mp hEq j
              rwa [hmem_pre, hmem_pre] at h
          · intro T _
            refine ⟨insert 0 (T.map (Fin.succEmb m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            ext j
            rw [hmem_pre]
            simp
          · intro S hS
            have h0 : (0 : Fin (m + 1)) ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
            have hmap : insert 0 ((pre S).map (Fin.succEmb m)) = S := by
              ext k
              refine Fin.cases ?_ (fun j => ?_) k
              · simp [h0]
              · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
                  Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right, hmem_pre]
            rw [hmap]
            have hnotmem : (0 : Fin (m + 1)) ∉ (pre S).map (Fin.succEmb m) := by simp
            conv_lhs => rw [← hmap]
            rw [Finset.prod_insert hnotmem, Finset.prod_map]
            have hprod_eq :
                (∏ x ∈ pre S, bitZ2 (Fin.cons (α := fun _ => Bool) b y ((Fin.succEmb m) x))) =
                ∏ i ∈ pre S, bitZ2 (y i) :=
              Finset.prod_congr rfl fun _ _ => rfl
            rw [Fin.cons_zero, hprod_eq, hmap]
            ring
        rw [hpart0, hpart1]
        rfl
      -- Split `Reg (m + 1)` into `(Bool × Reg m)` via `Fin.cons`:
      let splitEquiv : Bool × Reg m ≃ Reg (m + 1) :=
        { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          invFun := fun x => (x 0, Fin.tail x)
          left_inv := fun ⟨b, y⟩ => by ext <;> simp
          right_inv := fun x => Fin.cons_self_tail x }
      have hcard_eq :
          (Finset.univ.filter fun x : Reg (m + 1) => evalPoly c x ≠ 0).card =
          (Finset.univ.filter fun y : Reg m => evalPoly c₀ y ≠ 0).card +
          (Finset.univ.filter fun y : Reg m => evalPoly c₀ y + evalPoly c₁ y ≠ 0).card := by
        have h1 :
            (Finset.univ.filter fun x : Reg (m + 1) => evalPoly c x ≠ 0).card =
            (Finset.univ.filter fun p : Bool × Reg m => evalPoly c (Fin.cons (α := fun _ => Bool) p.1 p.2) ≠ 0).card := by
          refine Finset.card_nbij (fun x => splitEquiv.symm x) ?_ ?_ ?_
          · intro x hx
            have h := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [splitEquiv, Fin.cons_self_tail] using h
          · intro x₁ _ x₂ _ hEq; exact splitEquiv.symm.injective hEq
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact ⟨splitEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
              splitEquiv.symm_apply_apply p⟩
        rw [h1]
        have hdisj :
            (Finset.univ.filter fun p : Bool × Reg m => evalPoly c (Fin.cons (α := fun _ => Bool) p.1 p.2) ≠ 0) =
            ((Finset.univ.filter fun y : Reg m => evalPoly c₀ y ≠ 0).image (fun y => (false, y))) ∪
            ((Finset.univ.filter fun y : Reg m => evalPoly c₀ y + evalPoly c₁ y ≠ 0).image (fun y => (true, y))) := by
          ext ⟨b, y⟩
          cases b <;> simp [heval_split, bitZ2]
        rw [hdisj, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective]
        · intro y₁ y₂ h; exact (Prod.mk.inj h).2
        · intro y₁ y₂ h; exact (Prod.mk.inj h).2
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
          exact Bool.noConfusion (Prod.mk.inj hEq).1
      rw [hcard_eq]
      by_cases hc1 : ∃ T : Finset (Fin m), c₁ T ≠ 0
      · obtain ⟨T0, hT0⟩ := hc1
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          have hcard_pos : 0 < (insert (0 : Fin (m + 1)) (T0.map (Fin.succEmb m))).card := by
            rw [Finset.card_insert_of_notMem (by simp)]; omega
          exact hT0 (hdeg _ (by omega))
        have hdeg1 : ∀ T : Finset (Fin m), d - 1 < T.card → c₁ T = 0 := by
          intro T hT
          apply hdeg (insert 0 (T.map (Fin.succEmb m)))
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
          omega
        have hih := ih c₁ hdeg1 ⟨T0, hT0⟩
        have hdom :
            (Finset.univ.filter fun y : Reg m => evalPoly c₁ y ≠ 0).card ≤
            (Finset.univ.filter fun y : Reg m => evalPoly c₀ y ≠ 0).card +
            (Finset.univ.filter fun y : Reg m => evalPoly c₀ y + evalPoly c₁ y ≠ 0).card := by
          have hsub :
              (Finset.univ.filter fun y : Reg m => evalPoly c₁ y ≠ 0) ⊆
              (Finset.univ.filter fun y : Reg m => evalPoly c₀ y ≠ 0) ∪
              (Finset.univ.filter fun y : Reg m => evalPoly c₀ y + evalPoly c₁ y ≠ 0) := by
            intro y hy
            have h1 : evalPoly c₁ y ≠ 0 := (Finset.mem_filter.mp hy).2
            by_cases h0 : evalPoly c₀ y = 0
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [h0] using h1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hpow_d : 2 ^ d = 2 * 2 ^ (d - 1) := by
          cases d with
          | zero => omega
          | succ d' => simp [pow_succ, mul_comm]
        rw [pow_succ, hpow_d, mul_comm (2 ^ m) 2, mul_assoc]
        exact Nat.mul_le_mul_left 2 (hih.trans (Nat.mul_le_mul_left (2 ^ (d - 1)) hdom))
      · push Not at hc1
        have hc1_zero (y : Reg m) : evalPoly c₁ y = 0 := by
          unfold evalPoly
          exact Finset.sum_eq_zero fun T _ => by rw [hc1 T, zero_mul]
        have hc0_ne : ∃ T : Finset (Fin m), c₀ T ≠ 0 := by
          obtain ⟨S, hS⟩ := hne
          by_cases h0 : (0 : Fin (m + 1)) ∈ S
          · exfalso
            let T := S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)
            have hmap : insert 0 (T.map (Fin.succEmb m)) = S := by
              ext k
              refine Fin.cases ?_ (fun j => ?_) k
              · simp [h0]
              · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
                  Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
                exact Finset.mem_preimage
            exact hS (hmap ▸ hc1 T)
          · let T := S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)
            have hmap : T.map (Fin.succEmb m) = S := by
              ext k
              refine Fin.cases ?_ (fun j => ?_) k
              · simp [h0]
              · simp only [Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
                  Fin.succ_inj, exists_eq_right]
                exact Finset.mem_preimage
            exact ⟨T, by simpa [c₀, hmap] using hS⟩
        have hdeg0 : ∀ T : Finset (Fin m), d < T.card → c₀ T = 0 := by
          intro T hT
          apply hdeg (T.map (Fin.succEmb m))
          rwa [Finset.card_map]
        have hih := ih c₀ hdeg0 hc0_ne
        have hfilt_eq :
            (Finset.univ.filter fun y : Reg m => evalPoly c₀ y + evalPoly c₁ y ≠ 0) =
            (Finset.univ.filter fun y : Reg m => evalPoly c₀ y ≠ 0) := by
          ext y; simp [hc1_zero y]
        rw [hfilt_eq, pow_succ, ← two_mul, mul_left_comm, mul_comm (2 ^ m) 2]
        exact Nat.mul_le_mul_left 2 hih

/-- Index set of upper-triangular entries `{(i, j) | i ≤ j}` of an `n × n` matrix. -/
abbrev UpperIdx (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Upper-triangular `n × n` matrices over `𝔽_2`, parameterized directly by their
`n(n+1)/2` independent entries on `UpperIdx n`. -/
abbrev UpperTri (n : ℕ) := UpperIdx n → ZMod 2

/-- Convert an `UpperTri n` parameterization to its `n × n` `𝔽_2`-matrix. -/
def upperTriMatrix (A : UpperTri n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if h : i ≤ j then A ⟨(i, j), h⟩ else 0

/-- Quadratic form `xᵀ A x mod 2` for an arbitrary `𝔽_2` matrix `A`. -/
def quadValMat (A : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Reg n) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * bitZ2 (x i) * bitZ2 (x j)

/-- Boolean quadratic function `f_A(x) = xᵀ A x mod 2` (Eq. (195)). -/
def quadFormMat (A : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Reg n) : Bool :=
  decide (quadValMat A x = 1)

/-- Quadratic form evaluated on an upper-triangular parameter `A : UpperTri n`. -/
def quadVal (A : UpperTri n) (x : Reg n) : ZMod 2 :=
  ∑ p : UpperIdx n, A p * bitZ2 (x p.1.1) * bitZ2 (x p.1.2)

/-- Boolean quadratic function `f_A(x)` for `A : UpperTri n`. -/
def quadForm (A : UpperTri n) (x : Reg n) : Bool :=
  decide (quadVal A x = 1)

theorem quadVal_eq_quadValMat (A : UpperTri n) (x : Reg n) :
    quadVal A x = quadValMat (upperTriMatrix A) x := by
  unfold quadVal quadValMat upperTriMatrix
  rw [← Fintype.sum_prod_type']
  have hsum :
      (∑ p : Fin n × Fin n,
        (if h : p.1 ≤ p.2 then A ⟨p, h⟩ else 0) * bitZ2 (x p.1) * bitZ2 (x p.2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
        (if h : p.1 ≤ p.2 then A ⟨p, h⟩ else 0) * bitZ2 (x p.1) * bitZ2 (x p.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    have hnot : ¬ p.1 ≤ p.2 := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    simp [hnot]
  rw [hsum]
  refine Finset.sum_nbij (fun p : UpperIdx n => p.1) ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
  · intro p₁ _ p₂ _ h; exact Subtype.ext h
  · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
  · intro p _; simp [p.2]

/-- Precision remark for Corollary 7.1: for unrestricted (non-upper-triangular) `n = 2`
matrices `E_{01} ≠ E_{10}`, the quadratic forms `f_{E_{01}}` and `f_{E_{10}}` are
identical, so Corollary 7.1's `[1/4, 3/4]` separation holds on upper-triangular matrices
(distinct quadratic functions) rather than arbitrary distinct `A ≠ B ∈ 𝔽_2^{n × n}`. -/
theorem corollary71_non_upperTri_collision :
    let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 1 ∧ j = 0 then 1 else 0
    E01 ≠ E10 ∧ ∀ x : Reg 2, quadFormMat E01 x = quadFormMat E10 x := by
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨fun h => ?_, fun x => ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    exact absurd h01 (by decide)
  · unfold quadFormMat quadValMat
    congr 1
    simp only [Fin.sum_univ_two]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> decide

/-- Represent `quadVal A` directly as a degree-`≤ 2` multilinear polynomial over `𝔽_2`. -/
def upperTriPoly (A : UpperTri n) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ p : UpperIdx n, if S = ({p.1.1, p.1.2} : Finset (Fin n)) then A p else 0

theorem upperTriPoly_pair (A : UpperTri n) (p0 : UpperIdx n) :
    upperTriPoly A ({p0.1.1, p0.1.2} : Finset (Fin n)) = A p0 := by
  unfold upperTriPoly
  rw [Finset.sum_eq_single p0]
  · simp
  · intro p _ hp
    have hne : ({p0.1.1, p0.1.2} : Finset (Fin n)) ≠ ({p.1.1, p.1.2} : Finset (Fin n)) := by
      intro hEq
      apply hp
      have h1 : p.1.1 ∈ ({p0.1.1, p0.1.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
      have h2 : p.1.2 ∈ ({p0.1.1, p0.1.2} : Finset (Fin n)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : p0.1.1 ∈ ({p.1.1, p.1.2} : Finset (Fin n)) := hEq.symm ▸ Finset.mem_insert_self _ _
      have h4 : p0.1.2 ∈ ({p.1.1, p.1.2} : Finset (Fin n)) :=
        hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      have hp12 : p.1.1.val ≤ p.1.2.val := p.2
      have hp012 : p0.1.1.val ≤ p0.1.2.val := p0.2
      have hfst : p.1.1 = p0.1.1 := Fin.ext (by
        rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
        · exact congrArg Fin.val h1
        · have := congrArg Fin.val h1; have := congrArg Fin.val h3; omega
        · have := congrArg Fin.val h1; have := congrArg Fin.val h3; omega
        · have := congrArg Fin.val h1; have := congrArg Fin.val h3; omega)
      have hsnd : p.1.2 = p0.1.2 := Fin.ext (by
        rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
        · have := congrArg Fin.val h2; have := congrArg Fin.val h4; omega
        · have := congrArg Fin.val h2; have := congrArg Fin.val h4; omega
        · have := congrArg Fin.val h2; have := congrArg Fin.val h4; omega
        · exact congrArg Fin.val h2)
      exact Subtype.ext (Prod.ext hfst hsnd)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem upperTriPoly_deg_le_two (A : UpperTri n) (S : Finset (Fin n)) (hS : 2 < S.card) :
    upperTriPoly A S = 0 := by
  unfold upperTriPoly
  refine Finset.sum_eq_zero fun p _ => ?_
  have hcard : ({p.1.1, p.1.2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hne : S ≠ ({p.1.1, p.1.2} : Finset (Fin n)) := fun h => by rw [h] at hS; omega
  simp [hne]

theorem evalPoly_upperTriPoly (A : UpperTri n) (x : Reg n) :
    evalPoly (upperTriPoly A) x = quadVal A x := by
  have hbit_sq (b : Bool) : bitZ2 b * bitZ2 b = bitZ2 b := by cases b <;> decide
  unfold evalPoly upperTriPoly quadVal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hite (S : Finset (Fin n)) :
      (if S = ({p.1.1, p.1.2} : Finset (Fin n)) then A p else 0) * ∏ i ∈ S, bitZ2 (x i) =
      if S = ({p.1.1, p.1.2} : Finset (Fin n)) then A p * ∏ i ∈ S, bitZ2 (x i) else 0 := by
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases heq : p.1.1 = p.1.2
  · rw [heq, Finset.pair_eq_singleton, Finset.prod_singleton, mul_assoc, hbit_sq]
  · rw [Finset.prod_pair heq, mul_assoc]

/-- Corollary 7.1 (Eq. (202)): for any distinct upper-triangular matrices `A ≠ B : UpperTri n`,
the Hamming weight of `f_A ⊕ f_B` lies in `[2^n / 4, 3 · 2^n / 4]`, equivalently
`1 / 4 ≤ Pr_{x ~ Unif}[f_A(x) ≠ f_B(x)] ≤ 3 / 4`. -/
theorem corollary71_upperTri_distance {A B : UpperTri n} (hAB : A ≠ B) :
    2 ^ n ≤ 4 * (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card ∧
    4 * (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card ≤ 3 * 2 ^ n := by
  let D : UpperTri n := fun p => A p + B p
  have hDne : ∃ p0 : UpperIdx n, D p0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAB
    funext p
    have h1 : A p + B p = 0 := hall p
    have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hz (A p) (B p) h1
  obtain ⟨p0, hp0⟩ := hDne
  have hdiff_iff (x : Reg n) : quadForm A x ≠ quadForm B x ↔ quadVal D x ≠ 0 := by
    have hadd : quadVal D x = quadVal A x + quadVal B x := by
      unfold quadVal D
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hadd]
    unfold quadForm
    have hz : ∀ a b : ZMod 2, (decide (a = 1) ≠ decide (b = 1)) ↔ a + b ≠ 0 := by decide
    exact hz (quadVal A x) (quadVal B x)
  have hfilt_eq :
      (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x) =
      (Finset.univ.filter fun x : Reg n => evalPoly (upperTriPoly D) x ≠ 0) := by
    ext x
    simp [hdiff_iff, evalPoly_upperTriPoly]
  have hlb : 2 ^ n ≤ 4 * (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card := by
    rw [hfilt_eq]
    have h1 := lemma74_schwartz_zippel_f2 (d := 2) (upperTriPoly D)
      (upperTriPoly_deg_le_two D) ⟨{p0.1.1, p0.1.2}, by rw [upperTriPoly_pair]; exact hp0⟩
    simpa using h1
  -- Apply Lemma 7.4 to `q(x) = 1 + quadVal D x`:
  let cQ : Finset (Fin n) → ZMod 2 := fun S => (if S = ∅ then 1 else 0) + upperTriPoly D S
  have hcQ_deg : ∀ S : Finset (Fin n), 2 < S.card → cQ S = 0 := by
    intro S hS
    have hne : S ≠ ∅ := fun h => by rw [h] at hS; simp at hS
    simp [cQ, hne, upperTriPoly_deg_le_two D S hS]
  have hcQ_ne : ∃ S : Finset (Fin n), cQ S ≠ 0 := by
    refine ⟨∅, ?_⟩
    have h0 : upperTriPoly D ∅ = 0 := by
      unfold upperTriPoly
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : (∅ : Finset (Fin n)) ≠ ({p.1.1, p.1.2} : Finset (Fin n)) :=
        (Finset.insert_ne_empty _ _).symm
      simp [hne]
    simp [cQ, h0]
  have heval_cQ (x : Reg n) : evalPoly cQ x = 1 + quadVal D x := by
    rw [← evalPoly_upperTriPoly D x]
    unfold evalPoly cQ
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ S : Finset (Fin n), (if S = ∅ then (1 : ZMod 2) else 0) * ∏ i ∈ S, bitZ2 (x i)) = 1 := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp
      · intro S _ hS; simp [hS]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1]
  have hlb_eq : 2 ^ n ≤ 4 * (Finset.univ.filter fun x : Reg n => quadForm A x = quadForm B x).card := by
    have hfilt2 :
        (Finset.univ.filter fun x : Reg n => quadForm A x = quadForm B x) =
        (Finset.univ.filter fun x : Reg n => evalPoly cQ x ≠ 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_cQ]
      have h1 := hdiff_iff x
      have hz : ∀ a : ZMod 2, (1 + a ≠ 0) ↔ a = 0 := by decide
      rw [hz, ← not_iff_not]
      exact h1
    rw [hfilt2]
    have h := lemma74_schwartz_zippel_f2 (d := 2) cQ hcQ_deg hcQ_ne
    simpa using h
  have htot :
      (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card +
      (Finset.univ.filter fun x : Reg n => quadForm A x = quadForm B x).card = 2 ^ n := by
    have hunion :
        (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x) ∪
        (Finset.univ.filter fun x : Reg n => quadForm A x = quadForm B x) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq _ _
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x)
        (Finset.univ.filter fun x : Reg n => quadForm A x = quadForm B x) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  exact ⟨hlb, by omega⟩

/-! ### Part 3: Unconditional variance bound and Theorem 7.1 (Exponential QSQ lower bound) -/

/-- Phase-oracle character `(-1)^{f_A(x) ⊕ f_A(y)} ∈ {-1, 1}` as a complex scalar. -/
def z2Sign (z : ZMod 2) : ℂ := if z = 1 then -1 else 1

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [z2Sign, h01, h11]

theorem z2Sign_real (z : ZMod 2) : star (z2Sign z) = z2Sign z := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases z with rfl | rfl <;> simp [z2Sign, h01]

/-- Orthogonality of characters on `UpperTri n`: summing `(-1)^{∑_p A_p c_p}` over all
`A : UpperTri n` gives `|UpperTri n|` when `c = 0` and `0` otherwise. -/
theorem sum_z2Sign_upperTri (c : UpperIdx n → ZMod 2) :
    (∑ A : UpperTri n, z2Sign (∑ p : UpperIdx n, A p * c p)) =
      if c = 0 then (Fintype.card (UpperTri n) : ℂ) else 0 := by
  have hprod (A : UpperTri n) :
      z2Sign (∑ p : UpperIdx n, A p * c p) = ∏ p : UpperIdx n, z2Sign (A p * c p) := by
    have haux : ∀ S : Finset (UpperIdx n),
        z2Sign (∑ p ∈ S, A p * c p) = ∏ p ∈ S, z2Sign (A p * c p) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [z2Sign]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, z2Sign_add, ih]
    exact haux Finset.univ
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (p : UpperIdx n) (a : ZMod 2) => z2Sign (a * c p))]
  have hcoord (p : UpperIdx n) :
      (∑ a : ZMod 2, z2Sign (a * c p)) = if c p = 0 then (2 : ℂ) else 0 := by
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hsum2 (f : ZMod 2 → ℂ) : (∑ a : ZMod 2, f a) = f 0 + f 1 := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair h01]
    have h2 : ∀ x : ZMod 2, (∑ a : ZMod 2, z2Sign (a * x)) = if x = 0 then (2 : ℂ) else 0 := by
      intro x
      rw [hsum2]
      rcases zmod2_cases x with rfl | rfl
      · simp [z2Sign, h01]; norm_num
      · simp [z2Sign, h01, h10]
    exact h2 (c p)
  simp_rw [hcoord]
  by_cases hc : c = 0
  · subst hc
    simp only [Pi.zero_apply, ite_true, Finset.prod_const, Finset.card_univ]
    simp [ZMod.card]
  · rw [ite_eq_right hc]
    have hex : ∃ p0 : UpperIdx n, c p0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    obtain ⟨p0, hp0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ p0) (by simp [hp0])

/-- Characteristic-2 identity underlying the exact 4-point collision count on `UpperTri n`. -/
private theorem z2_quad_four_point (xi xj di dj wi wj : ZMod 2) :
    xi * xj + (xi + di) * (xj + dj) + (xi + wi) * (xj + wj) +
      (xi + di + wi) * (xj + dj + wj) = di * wj + dj * wi := by
  decide +revert

/-- Exact 4-point collision lemma on `UpperTri n`: for `x ≠ y`, the quadratic moments
`x_i x_j + y_i y_j + u_i u_j + v_i v_j` vanish on all `i ≤ j` iff `(u, v) ∈ {(x, y), (y, x)}`. -/
theorem upperTri_four_point_solutions {x y u v : Reg n} (hxy : x ≠ y)
    (hvan : ∀ p : UpperIdx n,
      bitZ2 (x p.1.1) * bitZ2 (x p.1.2) + bitZ2 (y p.1.1) * bitZ2 (y p.1.2) +
      bitZ2 (u p.1.1) * bitZ2 (u p.1.2) + bitZ2 (v p.1.1) * bitZ2 (v p.1.2) = 0) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hbit_sq (b : Bool) : bitZ2 b * bitZ2 b = bitZ2 b := by cases b <;> decide
  have hbit_inj : Function.Injective bitZ2 := by
    intro a b hab; cases a <;> cases b <;> simp_all [bitZ2]
  let d : Fin n → ZMod 2 := fun i => bitZ2 (x i) + bitZ2 (y i)
  let w : Fin n → ZMod 2 := fun i => bitZ2 (x i) + bitZ2 (u i)
  have hdiag (i : Fin n) : bitZ2 (v i) = bitZ2 (x i) + d i + w i := by
    have h := hvan ⟨(i, i), le_rfl⟩
    simp only [hbit_sq] at h
    have hz : ∀ a b c e : ZMod 2, a + b + c + e = 0 → e = a + (a + b) + (a + c) := by decide
    exact hz (bitZ2 (x i)) (bitZ2 (y i)) (bitZ2 (u i)) (bitZ2 (v i)) h
  have hy_eq (i : Fin n) : bitZ2 (y i) = bitZ2 (x i) + d i := by
    have hz : ∀ a b : ZMod 2, b = a + (a + b) := by decide
    exact hz (bitZ2 (x i)) (bitZ2 (y i))
  have hu_eq (i : Fin n) : bitZ2 (u i) = bitZ2 (x i) + w i := by
    have hz : ∀ a b : ZMod 2, b = a + (a + b) := by decide
    exact hz (bitZ2 (x i)) (bitZ2 (u i))
  have hcross_le (i j : Fin n) (hij : i ≤ j) : d i * w j = d j * w i := by
    have h := hvan ⟨(i, j), hij⟩
    rw [hy_eq i, hy_eq j, hu_eq i, hu_eq j, hdiag i, hdiag j, z2_quad_four_point] at h
    have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hz (d i * w j) (d j * w i) h
  have hcross (i j : Fin n) : d i * w j = d j * w i := by
    rcases le_total i j with hij | hji
    · exact hcross_le i j hij
    · exact (hcross_le j i hji).symm
  have hd_ne : ∃ k : Fin n, d k = 1 := by
    by_contra hall
    push Not at hall
    apply hxy
    funext i
    have hne1 : d i ≠ 1 := hall i
    have h0 : d i = 0 := by
      have hz : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      exact hz (d i) hne1
    have hbeq : bitZ2 (x i) = bitZ2 (y i) := by
      have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hz (bitZ2 (x i)) (bitZ2 (y i)) h0
    exact hbit_inj hbeq
  obtain ⟨k, hk⟩ := hd_ne
  have hwk_cases : w k = 0 ∨ w k = 1 := by
    have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact hz (w k)
  rcases hwk_cases with hw0 | hw1
  · left
    have hw_all (j : Fin n) : w j = 0 := by
      have h := hcross k j
      rw [hk, one_mul, hw0, mul_zero] at h
      exact h
    constructor
    · funext i
      exact hbit_inj (by rw [hu_eq i, hw_all i, add_zero])
    · funext i
      exact hbit_inj (by rw [hdiag i, hw_all i, add_zero, ← hy_eq i])
  · right
    have hw_all (j : Fin n) : w j = d j := by
      have h := hcross k j
      rw [hk, one_mul, hw1, mul_one] at h
      exact h
    constructor
    · funext i
      exact hbit_inj (by rw [hu_eq i, hw_all i, ← hy_eq i])
    · funext i
      have hdd : ∀ a b : ZMod 2, a + b + b = a := by decide
      exact hbit_inj (by rw [hdiag i, hw_all i, hdd])

/-- Unconditional exact variance upper bound for uniform upper-triangular quadratic phase
oracles: for EVERY Hermitian `2n`-qubit observable `M` with `‖M‖ ≤ 1`,
`Var_{A ~ Unif(UpperTri n)}[Tr(M ρ_A)] ≤ 2 / 2^n`.
This bypasses both Lemma 3.1 Part 2 (Erratum `e001`) and Ref. [22] Eq. (36). -/
theorem phase_oracle_variance_bound (M : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
    (_hH : M.IsHermitian) (hN : ‖M‖ ≤ 1) :
    let N : ℝ := (Fintype.card (UpperTri n) : ℝ)
    let f : UpperTri n → ℝ := fun A =>
      (M * (choiState (phaseOracle (quadForm A))).M.mat).trace.re
    let μ : ℝ := (1 / N) * ∑ A : UpperTri n, f A
    (1 / N) * ∑ A : UpperTri n, (f A - μ) ^ 2 ≤ 2 / (2 : ℝ) ^ n := by
  dsimp only
  let N : ℝ := (Fintype.card (UpperTri n) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let K : Matrix (Reg n) (Reg n) ℂ := fun x y => M (x, x) (y, y)
  -- `‖K‖ ≤ ‖M‖ ≤ 1` since `K` is the compression of `M` to the diagonal subspace `{(x, x)}`:
  have hK_norm : ‖K‖ ≤ 1 := by
    refine l2_opNorm_le_of_mulVec_sq K 1 (by norm_num) fun v => ?_
    let vExt : Reg n × Reg n → ℂ := fun xy => if xy.1 = xy.2 then v xy.1 else 0
    have hv_sq : ∑ xy : Reg n × Reg n, ‖vExt xy‖ ^ 2 = ∑ x : Reg n, ‖v x‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [vExt]
      · intro y _ hyx; simp [vExt, Ne.symm hyx]
      · intro h; exact (h (Finset.mem_univ x)).elim
    have hmul_eq (x : Reg n) : (M *ᵥ vExt) (x, x) = (K *ᵥ v) x := by
      simp only [Matrix.mulVec, dotProduct, K, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp [vExt]
      · intro z _ hzy; simp [vExt, Ne.symm hzy]
      · intro h; exact (h (Finset.mem_univ y)).elim
    have hsub : ∑ x : Reg n, ‖(K *ᵥ v) x‖ ^ 2 ≤ ∑ xy : Reg n × Reg n, ‖(M *ᵥ vExt) xy‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← hmul_eq x]
      exact Finset.single_le_sum (f := fun y : Reg n => ‖(M *ᵥ vExt) (x, y)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have hle := mulVec_sq_le_l2_opNorm_sq M vExt
    rw [hv_sq] at hle
    have hM2 : ‖M‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg M]
    have hsum_nn : 0 ≤ ∑ x : Reg n, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  -- Frobenius norm bound `∑_{x, y} ‖K x y‖² ≤ 2^n`:
  have hK_frob : ∑ x : Reg n, ∑ y : Reg n, ‖K x y‖ ^ 2 ≤ (2 : ℝ) ^ n := by
    have hcol (y : Reg n) : ∑ x : Reg n, ‖K x y‖ ^ 2 ≤ 1 := by
      let ey : Reg n → ℂ := fun z => if z = y then 1 else 0
      have hey_sq : ∑ z : Reg n, ‖ey z‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single y]
        · simp [ey]
        · intro z _ hzy; simp [ey, hzy]
        · intro h; exact (h (Finset.mem_univ y)).elim
      have hKe (x : Reg n) : (K *ᵥ ey) x = K x y := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single y]
        · simp [ey]
        · intro z _ hzy; simp [ey, hzy]
        · intro h; exact (h (Finset.mem_univ y)).elim
      have hle := mulVec_sq_le_l2_opNorm_sq K ey
      simp_rw [hKe] at hle
      rw [hey_sq, mul_one] at hle
      nlinarith [norm_nonneg K]
    rw [Finset.sum_comm]
    calc
      ∑ y : Reg n, ∑ x : Reg n, ‖K x y‖ ^ 2
          ≤ ∑ _y : Reg n, (1 : ℝ) := Finset.sum_le_sum fun y _ => hcol y
      _ = (2 : ℝ) ^ n := by simp
  -- Express `Tr(M * choi (phaseOracleMat (quadForm A)))` in terms of `K` and `z2Sign`:
  have htr_A (A : UpperTri n) :
      (M * (choiState (phaseOracle (quadForm A))).M.mat).trace =
        ((1 / 2 : ℂ) ^ n) *
          ∑ x : Reg n, ∑ y : Reg n, K x y * z2Sign (quadVal A x + quadVal A y) := by
    change (M * choi (phaseOracleMat (quadForm A))).trace = _
    rw [choi, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      entries, phaseOracleMat, Matrix.diagonal_apply, Fintype.sum_prod_type]
    have hcollapse :
        (∑ a : Reg n, ∑ b : Reg n, ∑ c : Reg n, ∑ d : Reg n,
          M (a, b) (c, d) * ((if d = c then if quadForm A d then (-1 : ℂ) else 1 else 0) *
            star (if b = a then if quadForm A b then (-1 : ℂ) else 1 else 0))) =
        ∑ a : Reg n, ∑ c : Reg n,
          M (a, a) (c, c) * (z2Sign (quadVal A c) * star (z2Sign (quadVal A a))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp only [ite_true]
          congr 1
          have hsign (x : Reg n) : (if quadForm A x then (-1 : ℂ) else 1) = z2Sign (quadVal A x) := by
            unfold quadForm z2Sign
            by_cases h : quadVal A x = 1 <;> simp [h]
          rw [hsign c, hsign a]
        · intro d _ hdc; simp [hdc]
        · intro h; exact (h (Finset.mem_univ c)).elim
      · intro b _ hba
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
        simp [hba]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hcollapse]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [z2Sign_real, z2Sign_add, mul_comm (z2Sign (quadVal A y))]
  -- Mean over `A : UpperTri n` cancels all off-diagonal terms `x ≠ y`:
  let diagAvg : ℂ := ((1 / 2 : ℂ) ^ n) * ∑ x : Reg n, K x x
  have hmean_c :
      (∑ A : UpperTri n, (M * (choiState (phaseOracle (quadForm A))).M.mat).trace) =
        (Fintype.card (UpperTri n) : ℂ) * diagAvg := by
    simp_rw [htr_A, ← Finset.mul_sum]
    rw [show (Fintype.card (UpperTri n) : ℂ) * diagAvg =
        ((1 / 2 : ℂ) ^ n) * ((Fintype.card (UpperTri n) : ℂ) * ∑ x : Reg n, K x x) by
      unfold diagAvg; ring]
    congr 1
    rw [Finset.sum_comm]
    have hinner (x : Reg n) :
        (∑ A : UpperTri n, ∑ y : Reg n, K x y * z2Sign (quadVal A x + quadVal A y)) =
          (Fintype.card (UpperTri n) : ℂ) * K x x := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single x]
      · have h0 (A : UpperTri n) : quadVal A x + quadVal A x = 0 := by
          have hz : ∀ a : ZMod 2, a + a = 0 := by decide
          exact hz (quadVal A x)
        simp [h0, z2Sign]
      · intro y _ hyx
        rw [← Finset.mul_sum]
        have hlin (A : UpperTri n) :
            quadVal A x + quadVal A y =
              ∑ p : UpperIdx n, A p * (bitZ2 (x p.1.1) * bitZ2 (x p.1.2) +
                bitZ2 (y p.1.1) * bitZ2 (y p.1.2)) := by
          unfold quadVal
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
        simp_rw [hlin]
        rw [sum_z2Sign_upperTri]
        have hne : (fun p : UpperIdx n => bitZ2 (x p.1.1) * bitZ2 (x p.1.2) +
            bitZ2 (y p.1.1) * bitZ2 (y p.1.2)) ≠ 0 := by
          intro h0
          apply hyx
          funext i
          have hi := congrFun h0 ⟨(i, i), le_rfl⟩
          simp only [Pi.zero_apply] at hi
          have hbit_sq (b : Bool) : bitZ2 b * bitZ2 b = bitZ2 b := by cases b <;> decide
          rw [hbit_sq, hbit_sq] at hi
          have hbeq : bitZ2 (x i) = bitZ2 (y i) := by
            have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
            exact hz _ _ hi
          have hbit_inj : Function.Injective bitZ2 := by
            intro a b hab; cases a <;> cases b <;> simp_all [bitZ2]
          exact (hbit_inj hbeq).symm
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact (h (Finset.mem_univ x)).elim
    simp_rw [hinner, ← Finset.mul_sum]
  let g : UpperTri n → ℂ := fun A =>
    ((1 / 2 : ℂ) ^ n) *
      ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
        K x y * z2Sign (quadVal A x + quadVal A y)
  have hg_eq (A : UpperTri n) :
      (M * (choiState (phaseOracle (quadForm A))).M.mat).trace - diagAvg = g A := by
    rw [htr_A A]
    unfold diagAvg g
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h0 : quadVal A x + quadVal A x = 0 := by
      have hz : ∀ a : ZMod 2, a + a = 0 := by decide
      exact hz (quadVal A x)
    have hsplit :
        (∑ y : Reg n, K x y * z2Sign (quadVal A x + quadVal A y)) =
        K x x + ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
          K x y * z2Sign (quadVal A x + quadVal A y) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have hdiag : K x x * z2Sign (quadVal A x + quadVal A x) = K x x := by
        rw [h0]; simp [z2Sign]
      have herase : Finset.univ.erase x = Finset.univ.filter (fun y : Reg n => y ≠ x) := by
        ext y; simp
      rw [hdiag, herase]
    rw [hsplit]
    ring
  have hμ_eq : (1 / N) * (∑ A : UpperTri n,
      (M * (choiState (phaseOracle (quadForm A))).M.mat).trace.re) = diagAvg.re := by
    have hre := congrArg Complex.re hmean_c
    rw [Complex.re_sum, show ((Fintype.card (UpperTri n) : ℂ) * diagAvg).re = N * diagAvg.re by
      rw [show (Fintype.card (UpperTri n) : ℂ) = (N : ℂ) by simp [N], Complex.re_ofReal_mul]] at hre
    rw [hre]
    field_simp [ne_of_gt hN_pos]
  -- Bound `∑_A (f A - μ)² ≤ ∑_A ‖g A‖²`:
  have hreal_le_norm (A : UpperTri n) :
      ((M * (choiState (phaseOracle (quadForm A))).M.mat).trace.re - diagAvg.re) ^ 2 ≤ ‖g A‖ ^ 2 := by
    have hre : (g A).re = (M * (choiState (phaseOracle (quadForm A))).M.mat).trace.re - diagAvg.re := by
      rw [← hg_eq A, Complex.sub_re]
    rw [← hre, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g A)) 2
  -- Compute `∑_A ‖g A‖²` explicitly using `upperTri_four_point_solutions`:
  have hsum_norm_sq :
      (∑ A : UpperTri n, ((‖g A‖ ^ 2 : ℝ) : ℂ)) =
        ((1 / 4 : ℂ) ^ n) * (Fintype.card (UpperTri n) : ℂ) *
          ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
            (star (K x y) * K x y + star (K x y) * K y x) := by
    have hterm_sq (A : UpperTri n) :
        ((‖g A‖ ^ 2 : ℝ) : ℂ) = star (g A) * g A := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [hterm_sq]
    have h12star : star ((1 / 2 : ℂ) ^ n) * (1 / 2 : ℂ) ^ n = (1 / 4 : ℂ) ^ n := by
      have h : star ((1 / 2 : ℂ) ^ n) = (1 / 2 : ℂ) ^ n := by simp
      rw [h, ← mul_pow]; norm_num
    have hexpand (A : UpperTri n) :
        star (g A) * g A = ((1 / 4 : ℂ) ^ n) *
          ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
            ∑ u : Reg n, ∑ v ∈ Finset.univ.filter (fun v : Reg n => v ≠ u),
              star (K x y) * K u v *
                z2Sign (quadVal A x + quadVal A y + quadVal A u + quadVal A v) := by
      unfold g
      have hpull (c s : ℂ) : star (c * s) * (c * s) = (star c * c) * (star s * s) := by
        rw [star_mul']; ring
      rw [hpull, h12star]
      congr 1
      simp only [star_sum, star_mul', z2Sign_real]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [z2Sign_add]
      ring
    simp_rw [hexpand, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    -- Swap `∑ A` inside all 4 sums:
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyx : x ≠ y := (Finset.mem_filter.mp hy).2.symm
    rw [Finset.sum_comm]
    have hinner_u (u : Reg n) :
        (∑ A : UpperTri n, ∑ v ∈ Finset.univ.filter (fun v : Reg n => v ≠ u),
          star (K x y) * K u v *
            z2Sign (quadVal A x + quadVal A y + quadVal A u + quadVal A v)) =
        ∑ v ∈ Finset.univ.filter (fun v : Reg n => v ≠ u),
          if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then
            (Fintype.card (UpperTri n) : ℂ) * (star (K x y) * K u v)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum]
      let c4 : UpperIdx n → ZMod 2 := fun p =>
        bitZ2 (x p.1.1) * bitZ2 (x p.1.2) + bitZ2 (y p.1.1) * bitZ2 (y p.1.2) +
        bitZ2 (u p.1.1) * bitZ2 (u p.1.2) + bitZ2 (v p.1.1) * bitZ2 (v p.1.2)
      have hlin (A : UpperTri n) :
          quadVal A x + quadVal A y + quadVal A u + quadVal A v =
            ∑ p : UpperIdx n, A p * c4 p := by
        unfold quadVal c4
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hlin]
      rw [sum_z2Sign_upperTri c4]
      by_cases hsol : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      · rw [ite_eq_left hsol]
        have hc0 : c4 = 0 := by
          funext p
          have hz : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide
          have hz' : ∀ a b : ZMod 2, a + b + b + a = 0 := by decide
          rcases hsol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz _ _
          · exact hz' _ _
        rw [ite_eq_left hc0, mul_comm]
      · rw [ite_eq_right hsol]
        have hcne : c4 ≠ 0 := by
          intro h0
          exact hsol (upperTri_four_point_solutions hyx fun p => congrFun h0 p)
        rw [ite_eq_right hcne, mul_zero]
    simp_rw [hinner_u]
    -- Collapse `∑ u, ∑ v ≠ u, if (u=x ∧ v=y) ∨ (u=y ∧ v=x)`:
    have hcollapse :
        (∑ u : Reg n, ∑ v ∈ Finset.univ.filter (fun v : Reg n => v ≠ u),
          if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then
            (Fintype.card (UpperTri n) : ℂ) * (star (K x y) * K u v)
          else 0) =
        (Fintype.card (UpperTri n) : ℂ) * (star (K x y) * K x y + star (K x y) * K y x) := by
      have hterm_u (u : Reg n) :
          (∑ v ∈ Finset.univ.filter (fun v : Reg n => v ≠ u),
            if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then
              (Fintype.card (UpperTri n) : ℂ) * (star (K x y) * K u v)
            else 0) =
          if u = x then (Fintype.card (UpperTri n) : ℂ) * (star (K x y) * K x y)
          else if u = y then (Fintype.card (UpperTri n) : ℂ) * (star (K x y) * K y x)
          else 0 := by
        by_cases hux : u = x
        · subst hux
          rw [ite_eq_left rfl, Finset.sum_eq_single y]
          · simp
          · intro v _ hvy
            have h1 : ¬ ((u = u ∧ v = y) ∨ (u = y ∧ v = u)) := by
              rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
              · exact hvy rfl
              · exact hyx rfl
            rw [ite_eq_right h1]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx.symm⟩)).elim
        · rw [ite_eq_right hux]
          by_cases huy : u = y
          · subst huy
            rw [ite_eq_left rfl, Finset.sum_eq_single x]
            · simp
            · intro v _ hvx
              have h1 : ¬ ((u = x ∧ v = u) ∨ (u = u ∧ v = x)) := by
                rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
                · exact hux rfl
                · exact hvx rfl
              rw [ite_eq_right h1]
            · intro hnot
              exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hyx⟩)).elim
          · rw [ite_eq_right huy]
            refine Finset.sum_eq_zero fun v _ => ?_
            have h1 : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
              rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
              · exact hux rfl
              · exact huy rfl
            rw [ite_eq_right h1]
      simp_rw [hterm_u]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [ite_true]
      rw [Finset.sum_eq_single y]
      · simp [hyx.symm, mul_add]
      · intro u hu huy
        have hux : u ≠ x := (Finset.mem_erase.mp hu).1
        simp [hux, huy]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr ⟨hyx.symm, Finset.mem_univ y⟩)).elim
    exact hcollapse
  -- Take real parts and apply AM-GM (`Re(star a * b) ≤ (‖a‖² + ‖b‖²)/2`):
  have hsum_norm_re :
      (∑ A : UpperTri n, ‖g A‖ ^ 2) ≤ (1 / 4 : ℝ) ^ n * N * (2 * (2 : ℝ) ^ n) := by
    have hre := congrArg Complex.re hsum_norm_sq
    have hlhs : (∑ A : UpperTri n, ((‖g A‖ ^ 2 : ℝ) : ℂ)).re = ∑ A : UpperTri n, ‖g A‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun A _ => Complex.ofReal_re _
    have hrhs_re :
        (((1 / 4 : ℂ) ^ n) * (Fintype.card (UpperTri n) : ℂ) *
          ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
            (star (K x y) * K x y + star (K x y) * K y x)).re =
        (1 / 4 : ℝ) ^ n * N *
          ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
            (‖K x y‖ ^ 2 + (star (K x y) * K y x).re) := by
      rw [show ((1 / 4 : ℂ) ^ n) * (Fintype.card (UpperTri n) : ℂ) =
          (((1 / 4 : ℝ) ^ n * N : ℝ) : ℂ) by simp [N], Complex.re_ofReal_mul]
      congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.add_re, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hlhs, hrhs_re] at hre
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcross_le (x y : Reg n) :
        (star (K x y) * K y x).re ≤ (‖K x y‖ ^ 2 + ‖K y x‖ ^ 2) / 2 := by
      have h1 : (star (K x y) * K y x).re ≤ ‖star (K x y) * K y x‖ := Complex.re_le_norm _
      rw [norm_mul, norm_star] at h1
      nlinarith [sq_nonneg (‖K x y‖ - ‖K y x‖)]
    calc
      ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
          (‖K x y‖ ^ 2 + (star (K x y) * K y x).re)
          ≤ ∑ x : Reg n, ∑ y ∈ Finset.univ.filter (fun y : Reg n => y ≠ x),
              (‖K x y‖ ^ 2 + (‖K x y‖ ^ 2 + ‖K y x‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by linarith [hcross_le x y]
      _ ≤ ∑ x : Reg n, ∑ y : Reg n, (‖K x y‖ ^ 2 + (‖K x y‖ ^ 2 + ‖K y x‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun x _ =>
          Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
      _ = 2 * ∑ x : Reg n, ∑ y : Reg n, ‖K x y‖ ^ 2 := by
        have hswap : (∑ x : Reg n, ∑ y : Reg n, ‖K y x‖ ^ 2) =
            ∑ x : Reg n, ∑ y : Reg n, ‖K x y‖ ^ 2 := Finset.sum_comm
        simp only [Finset.sum_add_distrib, ← Finset.sum_div]
        linarith
      _ ≤ 2 * (2 : ℝ) ^ n := by linarith
  rw [hμ_eq]
  have hsum_var :
      (∑ A : UpperTri n,
        ((M * (choiState (phaseOracle (quadForm A))).M.mat).trace.re - diagAvg.re) ^ 2) ≤
      (1 / 4 : ℝ) ^ n * N * (2 * (2 : ℝ) ^ n) :=
    (Finset.sum_le_sum fun A _ => hreal_le_norm A).trans hsum_norm_re
  calc
    (1 / N) * ∑ A : UpperTri n,
        ((M * (choiState (phaseOracle (quadForm A))).M.mat).trace.re - diagAvg.re) ^ 2
        ≤ (1 / N) * ((1 / 4 : ℝ) ^ n * N * (2 * (2 : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_left hsum_var (by positivity)
    _ = 2 / (2 : ℝ) ^ n := by
      have h4 : (1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
        rw [← mul_pow]
        have h12 : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
        rw [h12, one_div, inv_pow, one_div]
      have hN_ne : N ≠ 0 := ne_of_gt hN_pos
      calc
        (1 / N) * ((1 / 4 : ℝ) ^ n * N * (2 * (2 : ℝ) ^ n))
            = 2 * ((1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n) := by field_simp [hN_ne]
        _ = 2 * (1 / (2 : ℝ) ^ n) := by rw [h4]
        _ = 2 / (2 : ℝ) ^ n := by ring

/-- Average Choi state `σ = E_{B ~ Unif(UpperTri n)}[choiState (phaseOracle (quadForm B))]`. -/
noncomputable def phaseOracleAvgState (n : ℕ) : MState (Reg n × Reg n) where
  M :=
    let mat := ((1 / (Fintype.card (UpperTri n) : ℂ))) •
      ∑ B : UpperTri n, (choiState (phaseOracle (quadForm B))).M.mat
    ⟨mat, Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
      have hc : (0 : ℂ) ≤ (1 / (Fintype.card (UpperTri n) : ℂ)) := by
        rw [show (1 / (Fintype.card (UpperTri n) : ℂ)) =
            (((1 / (Fintype.card (UpperTri n) : ℝ) : ℝ) : ℂ)) by push_cast; rfl]
        exact Complex.zero_le_real.mpr (by positivity)
      exact ((Matrix.posSemidef_sum Finset.univ fun B _ =>
        HermitianMat.zero_le_iff.mp (choiState (phaseOracle (quadForm B))).nonneg).smul hc).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    have hc : (0 : ℂ) ≤ (1 / (Fintype.card (UpperTri n) : ℂ)) := by
      rw [show (1 / (Fintype.card (UpperTri n) : ℂ)) =
          (((1 / (Fintype.card (UpperTri n) : ℝ) : ℝ) : ℂ)) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (Matrix.posSemidef_sum Finset.univ fun B _ =>
      HermitianMat.zero_le_iff.mp (choiState (phaseOracle (quadForm B))).nonneg).smul hc
  tr := by
    change (((1 / (Fintype.card (UpperTri n) : ℂ))) •
      ∑ B : UpperTri n, (choiState (phaseOracle (quadForm B))).M.mat).trace.re = 1
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr1 (B : UpperTri n) : (choiState (phaseOracle (quadForm B))).M.mat.trace = 1 :=
      choi_trace (phaseOracle (quadForm B))
    simp_rw [htr1]
    simp [one_div]

/-- Trace-distance separation from the ensemble average (Eqs. (207)–(210)):
for `n ≥ 2` and every `A : UpperTri n`, `5 / 8 ≤ traceDist ρ_A σ`. -/
theorem phase_oracle_avg_traceDist_ge (hn : 2 ≤ n) (A : UpperTri n) :
    (5 / 8 : ℝ) ≤ traceDist (choiState (phaseOracle (quadForm A))).M.mat
      (phaseOracleAvgState n).M.mat := by
  let ρA := choiState (phaseOracle (quadForm A))
  let σ := phaseOracleAvgState n
  have hP0 : ρA.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρA.nonneg
  have hP1 : (1 - ρA.M.mat).PosSemidef := by
    have hH := ρA.M.H
    let U := hH.eigenvectorUnitary
    have hU : U.val * U.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
    have hspec : ρA.M.mat = U.val * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    have hev_le1 (i : Reg n × Reg n) : hH.eigenvalues i ≤ 1 := by
      have hsum : ∑ j, hH.eigenvalues j = 1 := by
        have h := congrArg Complex.re hH.sum_eigenvalues_eq_trace
        simpa [Complex.re_sum, Complex.ofReal_re] using h.trans ρA.tr
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hP0.eigenvalues_nonneg j) (Finset.mem_univ i)
    have heq : 1 - ρA.M.mat =
        U.val * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * U.valᴴ := by
      conv_lhs => rw [hspec]
      calc
        1 - U.val * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.valᴴ
            = U.val * 1 * U.valᴴ -
              U.val * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.valᴴ := by
              rw [Matrix.mul_one, hU]
        _ = U.val * (1 - Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * U.valᴴ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U.val * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * U.valᴴ := by
              congr 2
              ext i j
              simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
    rw [heq]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.zero_le_real.mpr (sub_nonneg.mpr (hev_le1 i))).mul_mul_conjTranspose_same U.val
  have htr0 : (ρA.M.mat - σ.M.mat).trace = 0 := by
    have him (ρ : MState (Reg n × Reg n)) : ρ.M.mat.trace.im = 0 := by
      have := congrArg Complex.im (Matrix.trace_conjTranspose ρ.M.mat)
      rw [ρ.M.H.eq] at this
      simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    have htr1 : ρA.M.mat.trace.re = 1 := ρA.tr
    have htr2 : σ.M.mat.trace.re = 1 := σ.tr
    rw [Matrix.trace_sub]
    exact Complex.ext (by rw [Complex.sub_re, htr1, htr2, sub_self, Complex.zero_re])
      (by rw [Complex.sub_im, him ρA, him σ, sub_self, Complex.zero_im])
  have htd_ge : (ρA.M.mat * (ρA.M.mat - σ.M.mat)).trace.re ≤ traceDist ρA.M.mat σ.M.mat :=
    (le_abs_self _).trans (abs_trace_effect_mul_traceless_le_half_traceNorm ρA.M.mat _
      (Matrix.nonneg_iff_posSemidef.mpr hP0)
      (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hP1)) htr0)
  have hρA_sq : (ρA.M.mat * ρA.M.mat).trace.re = 1 := by
    change (choi (phaseOracleMat (quadForm A)) * choi (phaseOracleMat (quadForm A))).trace.re = 1
    rw [choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot]
    have hU : (phaseOracleMat (quadForm A))ᴴ * phaseOracleMat (quadForm A) = 1 := by
      change (phaseOracle (quadForm A)).valᴴ * (phaseOracle (quadForm A)).val = 1
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (phaseOracle (quadForm A)).property
    rw [hU, Matrix.trace_one, vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, trace_vecMulVec, dotProduct_comm, entries_dot, hU, Matrix.trace_one]
    simp [one_div, inv_pow]
  -- Bound overlap `(ρA * ρB).trace.re ≤ 1 / 4` for every `B ≠ A`:
  have hoverlap (B : UpperTri n) :
      (ρA.M.mat * (choiState (phaseOracle (quadForm B))).M.mat).trace.re ≤
        if B = A then 1 else 1 / 4 := by
    have htr_ov :
        (ρA.M.mat * (choiState (phaseOracle (quadForm B))).M.mat).trace.re =
          (1 - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) /
            (2 : ℝ) ^ n) ^ 2 := by
      change (choi (phaseOracleMat (quadForm A)) * choi (phaseOracleMat (quadForm B))).trace.re = _
      rw [choi, choi, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, entries_dot,
        vecMulVec_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_vecMulVec]
      have htr_AB : ((phaseOracleMat (quadForm A))ᴴ * phaseOracleMat (quadForm B)).trace =
          (((2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) : ℝ) : ℂ) := by
        unfold phaseOracleMat
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        have hterm (x : Reg n) :
            star (if quadForm A x then (-1 : ℂ) else 1) * (if quadForm B x then (-1 : ℂ) else 1) =
              1 - (if quadForm A x ≠ quadForm B x then (2 : ℂ) else 0) := by
          cases quadForm A x <;> cases quadForm B x <;> norm_num
        simp only [Pi.star_apply]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
      have hc : entries (phaseOracleMat (quadForm A)) ⬝ᵥ star (entries (phaseOracleMat (quadForm B))) =
          star (((phaseOracleMat (quadForm A))ᴴ * phaseOracleMat (quadForm B)).trace) := by
        rw [dotProduct_comm, star_dotProduct, entries_dot]
      rw [hc, htr_AB, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have heq :
          (1 / 2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ n *
            ((((2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) : ℝ) : ℂ) *
             (((2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) : ℝ) : ℂ))) =
          (((1 - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) /
            (2 : ℝ) ^ n) ^ 2 : ℝ) : ℂ) := by
        have hreal :
            (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n *
              (((2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ)) *
               ((2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ)))) =
            (1 - 2 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) /
              (2 : ℝ) ^ n) ^ 2 := by
          have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
          rw [one_div, inv_pow]
          field_simp [h2ne]
        rw [← hreal]
        push_cast
        ring
      rw [heq, Complex.ofReal_re]
    rw [htr_ov]
    by_cases hBA : B = A
    · subst hBA
      simp only [ite_true, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, mul_zero, zero_div, sub_zero, one_pow, le_refl]
    · rw [ite_eq_right hBA]
      obtain ⟨h1, h2⟩ := corollary71_upperTri_distance (Ne.symm hBA)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hr1 : (2 : ℝ) ^ n ≤ 4 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) := by
        exact_mod_cast h1
      have hr2 : 4 * ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) ≤ 3 * (2 : ℝ) ^ n := by
        exact_mod_cast h2
      have hfrac1 : (1 / 4 : ℝ) ≤ ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) / (2 : ℝ) ^ n := by
        rw [le_div_iff₀ h2pos]; linarith
      have hfrac2 : ((Finset.univ.filter fun x : Reg n => quadForm A x ≠ quadForm B x).card : ℝ) / (2 : ℝ) ^ n ≤ 3 / 4 := by
        rw [div_le_iff₀ h2pos]; linarith
      rw [mul_div_assoc]
      nlinarith
  -- Cardinality lower bound `8 ≤ Fintype.card (UpperTri n)` for `n ≥ 2`:
  have hcard_ge8 : (8 : ℝ) ≤ (Fintype.card (UpperTri n) : ℝ) := by
    have hidx3 : 3 ≤ Fintype.card (UpperIdx n) := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let p00 : UpperIdx n := ⟨(i0, i0), le_rfl⟩
      let p01 : UpperIdx n := ⟨(i0, i1), by simp [i0, i1]⟩
      let p11 : UpperIdx n := ⟨(i1, i1), le_rfl⟩
      have hne1 : p00 ≠ p01 := fun h => by
        have := congrArg (fun p : UpperIdx n => p.1.2.1) h; simp [p00, p01, i0, i1] at this
      have hne2 : p00 ≠ p11 := fun h => by
        have := congrArg (fun p : UpperIdx n => p.1.1.1) h; simp [p00, p11, i0, i1] at this
      have hne3 : p01 ≠ p11 := fun h => by
        have := congrArg (fun p : UpperIdx n => p.1.1.1) h; simp [p01, p11, i0, i1] at this
      have hsub : ({p00, p01, p11} : Finset (UpperIdx n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne3]
        · simp [hne1, hne2]
      rw [← hsub]
      exact Finset.card_le_univ _
    have hnat : 8 ≤ Fintype.card (UpperTri n) := by
      rw [Fintype.card_fun, ZMod.card]
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ Fintype.card (UpperIdx n) := Nat.pow_le_pow_right (by norm_num) hidx3
    exact_mod_cast hnat
  have hρA_σ : (ρA.M.mat * σ.M.mat).trace.re ≤ 3 / 8 := by
    have htr : (ρA.M.mat * σ.M.mat).trace.re =
        (1 / (Fintype.card (UpperTri n) : ℝ)) *
          ∑ B : UpperTri n, (ρA.M.mat * (choiState (phaseOracle (quadForm B))).M.mat).trace.re := by
      change (ρA.M.mat * (((1 / (Fintype.card (UpperTri n) : ℂ))) •
        ∑ B : UpperTri n, (choiState (phaseOracle (quadForm B))).M.mat)).trace.re = _
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul,
        show (1 / (Fintype.card (UpperTri n) : ℂ)) =
          (((1 / (Fintype.card (UpperTri n) : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]
    rw [htr]
    have hsum_le :
        (∑ B : UpperTri n, (ρA.M.mat * (choiState (phaseOracle (quadForm B))).M.mat).trace.re) ≤
        1 + ((Fintype.card (UpperTri n) : ℝ) - 1) * (1 / 4) := by
      calc
        ∑ B : UpperTri n, (ρA.M.mat * (choiState (phaseOracle (quadForm B))).M.mat).trace.re
            ≤ ∑ B : UpperTri n, if B = A then (1 : ℝ) else 1 / 4 :=
              Finset.sum_le_sum fun B _ => hoverlap B
        _ = 1 + ∑ _B ∈ Finset.univ.erase A, (1 / 4 : ℝ) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ A), ite_eq_left rfl]
              congr 1
              refine Finset.sum_congr rfl fun B hB => ite_eq_right (Finset.mem_erase.mp hB).1
        _ = 1 + ((Fintype.card (UpperTri n) : ℝ) - 1) * (1 / 4) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ A),
                Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hN_pos : (0 : ℝ) < (Fintype.card (UpperTri n) : ℝ) := by linarith
    have hdiv : (1 / (Fintype.card (UpperTri n) : ℝ)) *
        (1 + ((Fintype.card (UpperTri n) : ℝ) - 1) * (1 / 4)) ≤ 3 / 8 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hdiv
  have hdiff : (ρA.M.mat * (ρA.M.mat - σ.M.mat)).trace.re =
      (ρA.M.mat * ρA.M.mat).trace.re - (ρA.M.mat * σ.M.mat).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Theorem 7.1 (Unconditional exponential QSQ lower bound for learning phase oracles,
Eq. (206)): for every `n ≥ 2`, every `τ > 0` and `ε` with `2 * (τ + ε) < 5 / 8`
(in particular `ε = 0.05` and `τ ≤ 0.015`), and every adaptive `q`-query QSQ algorithm
that learns a subset `S ⊆ UpperTri n` of uniform probability at least `1 - δ` to trace
distance `≤ ε` against every valid `τ`-QSQ oracle,
`(1 - δ) * τ² * 2^(n - 1) ≤ (q : ℝ) + 1` (and `(1 - 2 δ) * τ² * 2^(n - 1) ≤ q` whenever
`2 / (2^n * τ²) ≤ δ`). -/
theorem theorem71_phase_oracle_qsq_lower_bound (hn : 2 ≤ n)
    {q : ℕ} (alg : AdaptiveQSQAlg (Reg n × Reg n) q)
    {τ ε δ : ℝ} (hτ : 0 < τ) (hsep_param : 2 * (τ + ε) < 5 / 8)
    (S : Finset (UpperTri n))
    (hS_mass : 1 - δ ≤ (S.card : ℝ) / (Fintype.card (UpperTri n) : ℝ))
    (hS_ok : ∀ A ∈ S, ∀ oracle : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ → ℝ,
      ValidQSQOracle (choiState (phaseOracle (quadForm A))) τ oracle →
      traceDist (choiState (phaseOracle (quadForm A))).M.mat (runAlg alg oracle).2.M.mat ≤ ε) :
    (1 - δ) * τ ^ 2 * (2 : ℝ) ^ (n - 1) ≤ (q : ℝ) + 1 ∧
    (2 / ((2 : ℝ) ^ n * τ ^ 2) ≤ δ → (1 - 2 * δ) * τ ^ 2 * (2 : ℝ) ^ (n - 1) ≤ (q : ℝ)) := by
  let N : ℝ := (Fintype.card (UpperTri n) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let C : UpperTri n → MState (Reg n × Reg n) := fun A => choiState (phaseOracle (quadForm A))
  let μ : UpperTri n → ℝ := fun _ => 1 / N
  let σ : MState (Reg n × Reg n) := phaseOracleAvgState n
  have hμ_nn : ∀ A : UpperTri n, 0 ≤ μ A := fun _ => by positivity
  have hS_sum : 1 - δ ≤ ∑ A ∈ S, μ A := by
    simp only [μ, Finset.sum_const, nsmul_eq_mul]
    rw [mul_one_div]
    exact hS_mass
  have hsep : ∀ A : UpperTri n, 2 * (τ + ε) < traceDist (C A).M.mat σ.M.mat := fun A =>
    hsep_param.trans_le (phase_oracle_avg_traceDist_ge hn A)
  have hpmax : ∀ M : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ, M.IsHermitian → ‖M‖ ≤ 1 →
      (∑ A ∈ Finset.univ.filter (fun A => τ < |(M * ((C A).M.mat - σ.M.mat)).trace.re|), μ A) ≤
        2 / ((2 : ℝ) ^ n * τ ^ 2) := by
    intro M hH hN
    let f : UpperTri n → ℝ := fun A => (M * (C A).M.mat).trace.re
    let m : ℝ := (M * σ.M.mat).trace.re
    have hm_eq : m = (1 / N) * ∑ A : UpperTri n, f A := by
      unfold m σ phaseOracleAvgState f C
      change (M * (((1 / (Fintype.card (UpperTri n) : ℂ))) •
        ∑ B : UpperTri n, (choiState (phaseOracle (quadForm B))).M.mat)).trace.re = _
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul,
        show (1 / (Fintype.card (UpperTri n) : ℂ)) = (((1 / N : ℝ) : ℂ)) by simp [N],
        Complex.re_ofReal_mul, Complex.re_sum]
    have hdiff_eq (A : UpperTri n) : (M * ((C A).M.mat - σ.M.mat)).trace.re = f A - m := by
      unfold f m
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    simp_rw [hdiff_eq]
    have hcheb := lemma73_chebyshev_variance_bound μ hμ_nn f m τ hτ
    have hvar_eq : (∑ A : UpperTri n, μ A * (f A - m) ^ 2) = (1 / N) * ∑ A : UpperTri n, (f A - m) ^ 2 := by
      simp [μ, Finset.mul_sum]
    have hvar := phase_oracle_variance_bound M hH hN
    have hle : (∑ A : UpperTri n, μ A * (f A - m) ^ 2) / τ ^ 2 ≤ (2 / (2 : ℝ) ^ n) / τ ^ 2 :=
      div_le_div_of_nonneg_right (by rw [hvar_eq, hm_eq]; exact hvar) (sq_nonneg τ)
    calc
      (∑ A ∈ Finset.univ.filter (fun A => τ < |f A - m|), μ A)
          ≤ (∑ A : UpperTri n, μ A * (f A - m) ^ 2) / τ ^ 2 := hcheb
      _ ≤ (2 / (2 : ℝ) ^ n) / τ ^ 2 := hle
      _ = 2 / ((2 : ℝ) ^ n * τ ^ 2) := by rw [div_div]
  obtain ⟨h1, h2⟩ := lemma72_qsd_lower_bound C μ hμ_nn σ alg (le_of_lt hτ) hsep hpmax S hS_sum hS_ok
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  have hp_eq : 2 / ((2 : ℝ) ^ n * τ ^ 2) = 1 / (τ ^ 2 * (2 : ℝ) ^ (n - 1)) := by
    rw [h2pow]
    have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hτne : τ ≠ 0 := ne_of_gt hτ
    field_simp [h2ne, hτne]
  have hden_pos : 0 < τ ^ 2 * (2 : ℝ) ^ (n - 1) := by positivity
  rw [hp_eq] at h1 h2
  refine ⟨?_, fun hpd => ?_⟩
  · have h1' : (1 - δ) * (τ ^ 2 * (2 : ℝ) ^ (n - 1)) ≤ ((q : ℝ) + 1) * (1 / (τ ^ 2 * (2 : ℝ) ^ (n - 1))) * (τ ^ 2 * (2 : ℝ) ^ (n - 1)) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hden_pos)
    have hcancel : ((q : ℝ) + 1) * (1 / (τ ^ 2 * (2 : ℝ) ^ (n - 1))) * (τ ^ 2 * (2 : ℝ) ^ (n - 1)) = (q : ℝ) + 1 := by
      field_simp [ne_of_gt hden_pos]
    linarith
  · rw [hp_eq] at hpd
    have h2' := mul_le_mul_of_nonneg_right (h2 hpd) (le_of_lt hden_pos)
    have hcancel : (q : ℝ) * (1 / (τ ^ 2 * (2 : ℝ) ^ (n - 1))) * (τ ^ 2 * (2 : ℝ) ^ (n - 1)) = (q : ℝ) := by
      field_simp [ne_of_gt hden_pos]
    linarith

/-! ### Part 4: Corollary 7.2 and Erratum `e003` (Choi surjectivity gap & unitarity testing) -/

/-- Every CPTP channel `N` has Choi state with maximally mixed input marginal
`(channelChoi N).M.mat.traceRight = 2⁻ⁿ I_n`. -/
theorem channelChoi_traceRight (N : CPTPMap (Reg n) (Reg n)) :
    (channelChoi N).M.mat.traceRight = ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  change (((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).traceRight = _
  have htr : (Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map).traceRight = 1 :=
    (Qatlib.Foundations.ChannelTheory.ChoiKraus.traceRight_eq_one_iff N.map).mpr N.TP
  ext i j
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have h := congrFun (congrFun htr i) j
  simp only [Matrix.traceRight, Matrix.of_apply] at h
  rw [h]

/-- Erratum `e003`: for every `n ≥ 1`, the pure product state `|0^n, 0^n⟩⟨0^n, 0^n|` is
not the normalized Choi state `channelChoi N` of any `n`-qubit CPTP channel `N`,
refuting the literal sentence on p. 31 ("Let ρ be an arbitrary state. By the
Choi–Jamiolkowski isomorphism, there exists a channel N_ρ such that J(N_ρ) = ρ"). -/
theorem choi_not_surjective_counterexample (hn : 1 ≤ n) :
    ∃ ρ : MState (Reg n × Reg n),
      ∀ N : CPTPMap (Reg n) (Reg n), channelChoi N ≠ ρ := by
  let z0 : Reg n := fun _ => false
  let v : Reg n × Reg n → ℂ := fun ij => if ij = (z0, z0) then 1 else 0
  have hv : ∑ ij : Reg n × Reg n, ‖v ij‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (z0, z0)]
    · simp [v]
    · intro ij _ hij; simp [v, hij]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let ρ : MState (Reg n × Reg n) := pureStateOfVec v hv
  refine ⟨ρ, fun N hEq => ?_⟩
  have htr := channelChoi_traceRight N
  rw [hEq] at htr
  have h00 := congrFun (congrFun htr z0) z0
  have hlhs : ρ.M.mat.traceRight z0 z0 = 1 := by
    change ∑ y : Reg n, vecMulVec v (star v) (z0, y) (z0, y) = 1
    rw [Finset.sum_eq_single z0]
    · simp [v, vecMulVec_apply]
    · intro y _ hy
      have hne : (z0, y) ≠ (z0, z0) := fun h => hy (Prod.mk.inj h).2
      simp [v, vecMulVec_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hre := congrArg Complex.re h00
  have hrhs : ((1 / 2 : ℂ) ^ n).re = (1 / 2 : ℝ) ^ n := by
    rw [show (1 / 2 : ℂ) ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [Complex.one_re, hrhs] at hre
  have hle : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 2 := pow_one _
  linarith

/-- Corrected Corollary 7.2 (Eqs. (214)–(215)): on the valid Choi-state domain
`{ρ : MState (Reg n × Reg n) | ρ.M.mat.traceRight = 2⁻ⁿ I_n}` (`n ≥ 1`), there exists a
CPTP channel `N_ρ` with `channelChoi N_ρ = ρ`, and any estimator `uhat` of
`channelUnitarity N_ρ` within additive error `ε` yields `((4^n - 1) / 4^n) * uhat`
estimating the purity `Tr(ρ²)` within `ε + 1 / 4^n` (in particular within `1 / 4`
whenever `ε = 1 / 4 - 1 / 4^n`). -/
theorem unitarity_testing_reduces_choi_purity (hn : 1 ≤ n)
    (ρ : MState (Reg n × Reg n))
    (hvalid : ρ.M.mat.traceRight = ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ)) :
    ∃ N : CPTPMap (Reg n) (Reg n),
      channelChoi N = ρ ∧
      ∀ (uhat ε : ℝ), 0 ≤ ε → |uhat - channelUnitarity N| ≤ ε →
        |(((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) * uhat - (ρ.M.mat * ρ.M.mat).trace.re| ≤
          ε + 1 / (4 : ℝ) ^ n := by
  let J : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ := ((2 : ℂ) ^ n) • ρ.M.mat
  have hJ_pos : J.PosSemidef := by
    have hc : (0 : ℂ) ≤ (2 : ℂ) ^ n := by
      rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (HermitianMat.zero_le_iff.mp ρ.nonneg).smul hc
  have hJ_tr : J.traceRight = 1 := by
    ext i j
    simp only [J, Matrix.traceRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h := congrFun (congrFun hvalid i) j
    simp only [Matrix.traceRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [h, ← mul_assoc]
    have hc : (2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    rw [hc, one_mul]
  let N : CPTPMap (Reg n) (Reg n) := Qatlib.Foundations.ChannelTheory.ChoiKraus.channel J hJ_pos hJ_tr
  have hChoi_eq : channelChoi N = ρ := by
    apply MState.ext
    apply HermitianMat.ext
    change ((1 / 2 : ℂ) ^ n) • Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix N.map = ρ.M.mat
    rw [Qatlib.Foundations.ChannelTheory.ChoiKraus.channel_map,
      Qatlib.Foundations.ChannelTheory.ChoiKraus.matrix_linearMap]
    simp only [J, smul_smul]
    have hc : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [hc, one_smul]
  refine ⟨N, hChoi_eq, fun uhat ε _ herr => ?_⟩
  obtain ⟨hlb, hub⟩ := lemma32_unitarity_choi_purity_bounds hn N
  rw [hChoi_eq] at hlb hub
  have h4ge4 : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by linarith
  have h4m1_pos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by linarith
  let c : ℝ := ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n
  have hc_pos : 0 < c := div_pos h4m1_pos h4pos
  have hc_le1 : c ≤ 1 := by
    unfold c
    rw [div_le_one h4pos]
    linarith
  have hpur_lb : (ρ.M.mat * ρ.M.mat).trace.re - 1 / (4 : ℝ) ^ n ≤ c * channelUnitarity N := by
    have hmul := mul_le_mul_of_nonneg_left hlb (le_of_lt hc_pos)
    have hsimp :
        c * (((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * (ρ.M.mat * ρ.M.mat).trace.re -
          1 / ((4 : ℝ) ^ n - 1)) =
        (ρ.M.mat * ρ.M.mat).trace.re - 1 / (4 : ℝ) ^ n := by
      unfold c
      field_simp [ne_of_gt h4pos, ne_of_gt h4m1_pos]
    linarith
  have hpur_ub : c * channelUnitarity N ≤ (ρ.M.mat * ρ.M.mat).trace.re := by
    have hmul := mul_le_mul_of_nonneg_left hub (le_of_lt hc_pos)
    have hsimp :
        c * (((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * (ρ.M.mat * ρ.M.mat).trace.re) =
        (ρ.M.mat * ρ.M.mat).trace.re := by
      unfold c
      field_simp [ne_of_gt h4pos, ne_of_gt h4m1_pos]
    linarith
  have hc_err : |c * uhat - c * channelUnitarity N| ≤ ε := by
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc
      c * |uhat - channelUnitarity N| ≤ 1 * |uhat - channelUnitarity N| :=
        mul_le_mul_of_nonneg_right hc_le1 (abs_nonneg _)
      _ = |uhat - channelUnitarity N| := one_mul _
      _ ≤ ε := herr
  have h1 := abs_le.mp hc_err
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

