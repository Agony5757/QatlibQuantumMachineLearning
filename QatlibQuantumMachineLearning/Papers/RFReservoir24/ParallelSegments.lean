module

public import QatlibQuantumMachineLearning.Papers.RFReservoir24.ShotReadout

/-!
# Multi-QPU parallel segment acquisition and concatenation for RF-QRC

Formalizes Section V.A and Fig. 10 of Ahmed, Tennie, and Magri (arXiv:2409.01394v1,
pp. 7–8): because RF-QRC has no quantum recurrence across time steps, evaluating disjoint
time segments independently on `M` separate quantum processors and concatenating the
resulting raw shot records produces the exact same joint probability law, mean, and
covariance after classical leaky integration and denoising, while conserving total shots
and reducing per-QPU circuit evaluations to the balanced makespan `⌈N / M⌉ * S`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.RFReservoir24

open Finset
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Foundations.PureStateMath

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Concatenate an earlier segment of length `n₁` with a later segment of length `n₂`
(in `Shots` order, newest batch first). -/
def concatHistory {α : Type*} : {n₁ n₂ : ℕ} → Shots α n₂ → Shots α n₁ → Shots α (n₁ + n₂)
  | _, 0, _, z₁ => z₁
  | _, _ + 1, (b, rest), z₁ => (b, concatHistory rest z₁)

/-- Split a history of length `n₁ + n₂` into its later segment of length `n₂` and
its earlier segment of length `n₁`. -/
def splitHistory {α : Type*} : {n₁ n₂ : ℕ} → Shots α (n₁ + n₂) → Shots α n₂ × Shots α n₁
  | _, 0, z => (PUnit.unit, z)
  | _, _ + 1, (b, rest) =>
    let p := splitHistory rest
    ((b, p.1), p.2)

/-- `concatHistory` and `splitHistory` form an exact bijection between two disjoint
segment histories and the combined sequential history. -/
def splitHistoryEquiv (α : Type*) (n₁ n₂ : ℕ) :
    Shots α (n₁ + n₂) ≃ Shots α n₂ × Shots α n₁ where
  toFun := splitHistory
  invFun p := concatHistory p.1 p.2
  left_inv z := by
    induction n₂ with
    | zero => rfl
    | succ n₂ ih =>
      rcases z with ⟨b, rest⟩
      have hrec : concatHistory (splitHistory rest).1 (splitHistory rest).2 = rest := ih rest
      change (b, concatHistory (splitHistory rest).1 (splitHistory rest).2) = (b, rest)
      rw [hrec]
  right_inv p := by
    rcases p with ⟨z₂, z₁⟩
    induction n₂ with
    | zero =>
      cases z₂
      rfl
    | succ n₂ ih =>
      rcases z₂ with ⟨b, rest⟩
      change ((b, (splitHistory (concatHistory rest z₁)).1),
              (splitHistory (concatHistory rest z₁)).2) = ((b, rest), z₁)
      rw [ih rest]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Two-segment factorization of `historyLaw`: running `[0, n₁)` and `[n₁, n₁ + n₂)` on two
independent QPUs and concatenating yields the exact sequential `historyLaw`. -/
theorem historyLaw_concat (ψ : ℕ → QState Ω) (S n₁ n₂ : ℕ)
    (z₂ : Shots (Shots Ω S) n₂) (z₁ : Shots (Shots Ω S) n₁) :
    historyLaw ψ S (n₁ + n₂) (concatHistory z₂ z₁) =
      historyLaw (fun t => ψ (n₁ + t)) S n₂ z₂ * historyLaw ψ S n₁ z₁ := by
  induction n₂ with
  | zero =>
    cases z₂
    simp [concatHistory, historyLaw]
  | succ n₂ ih =>
    rcases z₂ with ⟨b, rest⟩
    change shotLaw (BornProb (ψ (n₁ + n₂))) S b *
        historyLaw ψ S (n₁ + n₂) (concatHistory rest z₁) =
      (shotLaw (BornProb (ψ (n₁ + n₂))) S b *
        historyLaw (fun t => ψ (n₁ + t)) S n₂ rest) * historyLaw ψ S n₁ z₁
    rw [ih rest, mul_assoc]

omit [DecidableEq Ω] in
/-- Exact two-QPU expectation equivalence: any classical post-processing functional `F`
(including leaky integration, SVD, or temporal filtering) has identical expectation whether
run on concatenated outputs of two independent QPUs or on a single sequential QPU. -/
theorem parallel_two_qpu_mean_eq (ψ : ℕ → QState Ω) (S n₁ n₂ : ℕ)
    (F : Shots (Shots Ω S) (n₁ + n₂) → ℝ) :
    mean (fun p : Shots (Shots Ω S) n₂ × Shots (Shots Ω S) n₁ =>
        historyLaw (fun t => ψ (n₁ + t)) S n₂ p.1 * historyLaw ψ S n₁ p.2)
      (fun p => F (concatHistory p.1 p.2)) =
    mean (historyLaw ψ S (n₁ + n₂)) F := by
  unfold mean
  have heq := Equiv.sum_comp (splitHistoryEquiv (Shots Ω S) n₁ n₂).symm
    (fun z => historyLaw ψ S (n₁ + n₂) z * F z)
  rw [← heq]
  refine Finset.sum_congr rfl fun p _ => ?_
  change historyLaw (fun t => ψ (n₁ + t)) S n₂ p.1 * historyLaw ψ S n₁ p.2 *
      F (concatHistory p.1 p.2) =
    historyLaw ψ S (n₁ + n₂) (concatHistory p.1 p.2) * F (concatHistory p.1 p.2)
  rw [historyLaw_concat]

/-- Total time horizon covered by a list of `M` QPU segment lengths. -/
def totalSteps : List ℕ → ℕ
  | [] => 0
  | l :: ls => totalSteps ls + l

/-- Product sample space for running a list of segments independently on separate QPUs. -/
def MultiSegShots (α : Type*) : List ℕ → Type _
  | [] => PUnit
  | l :: ls => Shots α l × MultiSegShots α ls

instance multiSegShotsFintype (α : Type*) [Fintype α] :
    (ls : List ℕ) → Fintype (MultiSegShots α ls)
  | [] => inferInstanceAs (Fintype PUnit)
  | l :: ls => @instFintypeProd (Shots α l) (MultiSegShots α ls) _ (multiSegShotsFintype α ls)

/-- Independent product probability law across multiple QPUs executing disjoint segments
(head segment executes the newest contiguous block `[totalSteps ls, totalSteps ls + l)`). -/
def multiQpuLaw (ψ : ℕ → QState Ω) (S : ℕ) :
    (ls : List ℕ) → MultiSegShots (Shots Ω S) ls → ℝ
  | [], _ => 1
  | l :: ls, (seg, rest) =>
    historyLaw (fun t => ψ (totalSteps ls + t)) S l seg * multiQpuLaw ψ S ls rest

/-- Classical concatenation of raw shot streams produced in parallel across multiple QPUs. -/
def concatMultiSeg {α : Type*} :
    (ls : List ℕ) → MultiSegShots α ls → Shots α (totalSteps ls)
  | [], _ => PUnit.unit
  | _ :: ls, (seg, rest) => concatHistory seg (concatMultiSeg ls rest)

/-- Inverse bijection splitting a sequential history into disjoint multi-QPU segments. -/
def splitMultiSeg {α : Type*} :
    (ls : List ℕ) → Shots α (totalSteps ls) → MultiSegShots α ls
  | [], _ => PUnit.unit
  | l :: ls, z =>
    let p := splitHistory (n₁ := totalSteps ls) (n₂ := l) z
    (p.1, splitMultiSeg ls p.2)

/-- Exact equivalence between parallel multi-QPU segment outputs and sequential histories. -/
def multiSegEquiv (α : Type*) (ls : List ℕ) :
    MultiSegShots α ls ≃ Shots α (totalSteps ls) where
  toFun := concatMultiSeg ls
  invFun := splitMultiSeg ls
  left_inv s := by
    induction ls with
    | nil => cases s; rfl
    | cons l ls ih =>
      rcases s with ⟨seg, rest⟩
      change ((splitHistory (concatHistory seg (concatMultiSeg ls rest))).1,
        splitMultiSeg ls (splitHistory (concatHistory seg (concatMultiSeg ls rest))).2) =
        (seg, rest)
      have hr := (splitHistoryEquiv α (totalSteps ls) l).right_inv (seg, concatMultiSeg ls rest)
      have h1 : (splitHistory (concatHistory seg (concatMultiSeg ls rest))).1 = seg :=
        congrArg Prod.fst hr
      have h2 : (splitHistory (concatHistory seg (concatMultiSeg ls rest))).2 =
          concatMultiSeg ls rest := congrArg Prod.snd hr
      rw [h1, h2, ih rest]
  right_inv z := by
    induction ls with
    | nil => cases z; rfl
    | cons l ls ih =>
      change concatHistory (splitHistory z).1 (concatMultiSeg ls (splitMultiSeg ls (splitHistory z).2)) = z
      rw [ih (splitHistory z).2]
      exact (splitHistoryEquiv α (totalSteps ls) l).left_inv z

omit [Fintype Ω] [DecidableEq Ω] in
/-- Pointwise distributional identity (Fig. 10): the independent multi-QPU product law
equals the sequential `historyLaw` evaluated on the classically concatenated stream. -/
theorem multiQpuLaw_eq_historyLaw (ψ : ℕ → QState Ω) (S : ℕ) (ls : List ℕ)
    (s : MultiSegShots (Shots Ω S) ls) :
    multiQpuLaw ψ S ls s = historyLaw ψ S (totalSteps ls) (concatMultiSeg ls s) := by
  induction ls with
  | nil =>
    cases s
    rfl
  | cons l ls ih =>
    rcases s with ⟨seg, rest⟩
    simp only [multiQpuLaw, concatMultiSeg, totalSteps]
    rw [historyLaw_concat, ih rest]

omit [DecidableEq Ω] in
/-- General multi-QPU expectation equivalence: for any list of segment lengths `ls` and any
downstream classical post-processing functional `F` (leaky integration, SVD, filtering),
parallel QPU acquisition followed by concatenation has the exact same expectation as
single-QPU sequential acquisition. -/
theorem parallel_multi_qpu_mean_eq (ψ : ℕ → QState Ω) (S : ℕ) (ls : List ℕ)
    (F : Shots (Shots Ω S) (totalSteps ls) → ℝ) :
    mean (multiQpuLaw ψ S ls) (fun s => F (concatMultiSeg ls s)) =
      mean (historyLaw ψ S (totalSteps ls)) F := by
  unfold mean
  have heq := Equiv.sum_comp (multiSegEquiv (Shots Ω S) ls)
    (fun z => historyLaw ψ S (totalSteps ls) z * F z)
  rw [← heq]
  refine Finset.sum_congr rfl fun s _ => ?_
  change multiQpuLaw ψ S ls s * F (concatMultiSeg ls s) =
    historyLaw ψ S (totalSteps ls) (concatMultiSeg ls s) * F (concatMultiSeg ls s)
  rw [multiQpuLaw_eq_historyLaw]

omit [DecidableEq Ω] in
/-- General multi-QPU covariance equivalence for any two classical downstream readouts `F, G`. -/
theorem parallel_multi_qpu_cov_eq (ψ : ℕ → QState Ω) (S : ℕ) (ls : List ℕ)
    (F G : Shots (Shots Ω S) (totalSteps ls) → ℝ) :
    covariance (multiQpuLaw ψ S ls)
        (fun s => F (concatMultiSeg ls s)) (fun s => G (concatMultiSeg ls s)) =
      covariance (historyLaw ψ S (totalSteps ls)) F G := by
  unfold covariance
  rw [parallel_multi_qpu_mean_eq ψ S ls (fun z => F z * G z),
      parallel_multi_qpu_mean_eq ψ S ls F,
      parallel_multi_qpu_mean_eq ψ S ls G]

/-- Post-concatenation leaky integration on multi-QPU outputs achieves the exact same
mean and equal-time covariance as single-QPU execution (Section V.A, Fig. 10). -/
theorem parallel_multi_qpu_readout_moments {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) (ls : List ℕ) (ε r s : ℝ) (i j : Ω) :
    let N := totalSteps ls
    mean (multiQpuLaw ψ S ls) (fun x => readout ε r i S N (concatMultiSeg ls x)) =
        integrate (1 - ε) ε r (fun t => BornProb (ψ t) i) N ∧
      covariance (multiQpuLaw ψ S ls)
        (fun x => readout ε r i S N (concatMultiSeg ls x))
        (fun x => readout ε s j S N (concatMultiSeg ls x)) =
        integrate ((1 - ε) ^ 2) (ε ^ 2) 0 (fun t => multinomial (ψ t) i j / S) N := by
  dsimp only
  rw [parallel_multi_qpu_mean_eq, parallel_multi_qpu_cov_eq,
      readout_mean hψ hS, readout_covariance hψ hS]
  exact ⟨rfl, rfl⟩

/-- Total quantum shot budget across `M` parallel QPUs is strictly conserved:
partitioning `N = totalSteps ls` across disjoint segments uses zero extra shots. -/
theorem parallel_qpu_total_shots_conserved (ls : List ℕ) (S : ℕ) :
    (ls.map (fun l => l * S)).sum = totalSteps ls * S := by
  induction ls with
  | nil => simp [totalSteps]
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, totalSteps, ih]
    ring

/-- Maximum per-QPU shot workload (parallel makespan) for a list of segment lengths. -/
def parallelMakespan (ls : List ℕ) (S : ℕ) : ℕ :=
  ls.foldr (fun l acc => max (l * S) acc) 0

/-- Every individual QPU executes at most `parallelMakespan ls S` shots. -/
theorem le_parallelMakespan (ls : List ℕ) (S : ℕ) :
    ∀ l ∈ ls, l * S ≤ parallelMakespan ls S := by
  induction ls with
  | nil => intro l hl; cases hl
  | cons a ls ih =>
    intro l hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hmem
    · exact le_max_left _ _
    · exact (ih l hmem).trans (le_max_right _ _)

/-- Balanced partition of `N` time steps across `M > 0` parallel QPUs (the first `N % M`
QPUs receive `N / M + 1` steps and the remaining `M - N % M` receive `N / M` steps). -/
def balancedPartition (N M : ℕ) : List ℕ :=
  List.replicate (N % M) (N / M + 1) ++ List.replicate (M - N % M) (N / M)

private theorem totalSteps_append (l₁ l₂ : List ℕ) :
    totalSteps (l₁ ++ l₂) = totalSteps l₁ + totalSteps l₂ := by
  induction l₁ with
  | nil => simp [totalSteps]
  | cons a l₁ ih =>
    simp only [List.cons_append, totalSteps, ih]
    omega

private theorem totalSteps_replicate (k a : ℕ) :
    totalSteps (List.replicate k a) = k * a := by
  induction k with
  | zero => simp [totalSteps]
  | succ k ih =>
    simp only [List.replicate_succ, totalSteps, ih]
    ring

/-- Balanced partitioning across `M > 0` QPUs covers all `N` time steps with `M` segments,
conserves total shots `N * S`, and bounds per-QPU parallel makespan by `((N + M - 1) / M) * S`
(achieving exact linear speedup `M * makespan = N * S` whenever `M ∣ N`). -/
theorem parallel_qpu_balanced_speedup (N M S : ℕ) (hM : 0 < M) :
    (balancedPartition N M).length = M ∧
    totalSteps (balancedPartition N M) = N ∧
    ((balancedPartition N M).map (fun l => l * S)).sum = N * S ∧
    parallelMakespan (balancedPartition N M) S ≤ ((N + M - 1) / M) * S ∧
    (M ∣ N → M * parallelMakespan (balancedPartition N M) S = N * S) := by
  have hmod_lt : N % M < M := Nat.mod_lt N hM
  have hlen : (balancedPartition N M).length = M := by
    simp only [balancedPartition, List.length_append, List.length_replicate]
    omega
  have htot : totalSteps (balancedPartition N M) = N := by
    rw [balancedPartition, totalSteps_append, totalSteps_replicate, totalSteps_replicate]
    have hdiv := Nat.div_add_mod N M
    have h1 : N % M * (N / M + 1) + (M - N % M) * (N / M) = M * (N / M) + N % M := by
      zify [le_of_lt hmod_lt]
      ring
    omega
  have hshots : ((balancedPartition N M).map (fun l => l * S)).sum = N * S := by
    rw [parallel_qpu_total_shots_conserved, htot]
  have hmake_le : ∀ {ls : List ℕ} {B : ℕ}, (∀ l ∈ ls, l ≤ B) →
      parallelMakespan ls S ≤ B * S := by
    intro ls B hB
    induction ls with
    | nil => simp [parallelMakespan]
    | cons a ls ih =>
      simp only [parallelMakespan, List.foldr_cons]
      exact max_le (Nat.mul_le_mul_right S (hB a (by simp)))
        (ih fun l hl => hB l (by simp [hl]))
  have hceil : parallelMakespan (balancedPartition N M) S ≤ ((N + M - 1) / M) * S := by
    apply hmake_le
    intro l hl
    simp only [balancedPartition, List.mem_append, List.mem_replicate] at hl
    rcases hl with ⟨hne, rfl⟩ | ⟨_, rfl⟩
    · have hpos : 0 < N % M := Nat.pos_of_ne_zero hne
      have hdiv := Nat.div_add_mod N M
      have hmul : M * (N / M + 1) = M * (N / M) + M := by ring
      have h1 : M * (N / M + 1) ≤ N + M - 1 := by omega
      exact (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact h1)
    · by_cases hN : N = 0
      · subst hN; simp
      · exact Nat.div_le_div_right (by omega)
  have hdvd : M ∣ N → M * parallelMakespan (balancedPartition N M) S = N * S := by
    intro hMN
    have hmod0 : N % M = 0 := Nat.mod_eq_zero_of_dvd hMN
    have hbp : balancedPartition N M = List.replicate M (N / M) := by
      simp [balancedPartition, hmod0]
    have hfold : ∀ k : ℕ, 0 < k → parallelMakespan (List.replicate k (N / M)) S = (N / M) * S := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp [parallelMakespan]
        | succ k' =>
          simp only [List.replicate_succ, parallelMakespan, List.foldr_cons]
          change max ((N / M) * S) (parallelMakespan (List.replicate (k' + 1) (N / M)) S) = _
          rw [ih (Nat.succ_pos _), max_self]
    rw [hbp, hfold M hM, ← mul_assoc, Nat.mul_div_cancel' hMN]
  exact ⟨hlen, htot, hshots, hceil, hdvd⟩

/-- Concrete Section V.A instantiation: `N = 1200` time steps with `S = 10^4` shots per step
uses `1.2 × 10^7` total shots, and dividing evenly across `M` QPUs (`M ∣ 1200`) gives exact
per-QPU makespan `(1200 / M) * 10000`. -/
theorem sectionVA_1200_parallel_budget (M : ℕ) (hM : 0 < M) (hdvd : M ∣ 1200) :
    totalSteps (balancedPartition 1200 M) = 1200 ∧
    ((balancedPartition 1200 M).map (fun l => l * 10000)).sum = 12000000 ∧
    M * parallelMakespan (balancedPartition 1200 M) 10000 = 12000000 := by
  obtain ⟨_, htot, hshots, _, hlin⟩ := parallel_qpu_balanced_speedup 1200 M 10000 hM
  exact ⟨htot, hshots, hlin hdvd⟩

end QatlibQuantumMachineLearning.Papers.RFReservoir24
