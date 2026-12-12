module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.JuntaFilters
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.QuerySchedule
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.Linarith

/-!
# Algorithm 4 for positive k-juntas: filter invariant, exactness, and Eq. (101) shot bound

Section 4.1, Algorithm 4, and Eq. (101) of arXiv:2309.00561v1:

1. Exact parity homomorphism `monomialParity (symmDiff A B) x = xor (monomialParity A x) (monomialParity B x)`.
2. Level-by-level formalization of Algorithm 4 (`alg4ToUpdate` / `alg4Update`) processing
   measured `errors` and `corrects` by increasing Hamming weight `l = 0, …, n` with mod-2
   toggle accumulation (`symmDiff`) and strict upward active-gate pruning `{g ∈ actives | x ⊂ g}`.
3. Filter invariant (`alg4Update_in_filters`): Algorithm 4 keeps all active gates inside the
   union of upward filters of the target positive junta principals `P` (`Eq. (90)`).
4. Exact classification on all measured inputs (`alg4Update_fixes_measured`): every measured
   input `x ∈ errors ∪ corrects` is classified accurately after one Algorithm 4 step.
5. Layer-by-layer termination in at most `n` updates for any positive `k`-junta (`c ∅ = false`)
   starting from `∅` whenever each phase covers the current minimal-Hamming-weight error layer,
   combining with Proposition 4.4 (`junta_scan_shots`) to yield the Eq. (101) `O(n² · 2^k)`
   measurement-shot budget `≤ n * (n + 3) * 2^k`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset

variable {n : ℕ}

/-! ## Parity homomorphism for symmetric difference of active gate sets -/

/-- Filtering a symmetric difference distributes over `symmDiff`. -/
private theorem filter_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (symmDiff A B).filter p = symmDiff (A.filter p) (B.filter p) := by
  ext x
  simp [Finset.mem_symmDiff]
  tauto

/-- Parity of the cardinality of a symmetric difference equals XOR of the parities. -/
private theorem card_symmDiff_mod_two {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  have h1 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h3 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  omega

/-- Toggling a set of monomial gates `T` (symmetric difference `symmDiff G T`) XORs the
predicted parity with `monomialParity T`. -/
theorem monomialParity_symmDiff (G T : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    monomialParity (symmDiff G T) x = Bool.xor (monomialParity G x) (monomialParity T x) := by
  unfold monomialParity
  rw [filter_symmDiff, card_symmDiff_mod_two]
  have ha : (G.filter fun a => a ⊆ x).card % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : (T.filter fun a => a ⊆ x).card % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize (G.filter fun a => a ⊆ x).card = a at ha ⊢
  generalize (T.filter fun a => a ⊆ x).card = b at hb ⊢
  have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb]

/-! ## Level-by-level formalization of Algorithm 4 -/

/-- Gates triggered at Hamming weight `l` in Algorithm 4 given accumulated `toUpdate` from
strictly lower weights `< l`:
- an `e ∈ errors` of weight `l` triggers iff `monomialParity toUpdate e = false` (even count);
- a `y ∈ corrects` of weight `l` triggers iff `monomialParity toUpdate y = true` (odd count). -/
def alg4Triggers (errors corrects toUpdate : Finset (Finset (Fin n))) (l : ℕ) :
    Finset (Finset (Fin n)) :=
  (errors.filter fun e => e.card = l ∧ monomialParity toUpdate e = false) ∪
  (corrects.filter fun y => y.card = l ∧ monomialParity toUpdate y = true)

/-- Strict upward active gates pruned when a trigger `x` is added: `{g ∈ actives | x ⊂ g}`.
Because every such `g` has strictly larger Hamming weight `l < g.card`, pruning does not
interfere with parity counts at weight `≤ l`. -/
def alg4Pruned (actives triggers : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  actives.filter fun g => ∃ x ∈ triggers, x ⊂ g

/-- One Hamming-weight level of Algorithm 4 (processing weight `l`): XORs the weight-`l`
triggers and their strictly heavier active-gate prunings into `toUpdate`. -/
def alg4Step (actives errors corrects : Finset (Finset (Fin n))) (l : ℕ)
    (toUpdate : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  let tr := alg4Triggers errors corrects toUpdate l
  symmDiff toUpdate (tr ∪ alg4Pruned actives tr)

/-- Run Algorithm 4 through Hamming weights `0, 1, …, m - 1`. -/
def alg4Loop (actives errors corrects : Finset (Finset (Fin n))) :
    ℕ → Finset (Finset (Fin n))
  | 0 => ∅
  | m + 1 => alg4Step actives errors corrects m (alg4Loop actives errors corrects m)

/-- Full `to_update` set computed by Algorithm 4 across all Hamming weights `0 ≤ l ≤ n`. -/
def alg4ToUpdate (actives errors corrects : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  alg4Loop actives errors corrects (n + 1)

/-- Updated active gate set produced by one Algorithm 4 phase (`actives ∆ to_update`). -/
def alg4Update (actives errors corrects : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  symmDiff actives (alg4ToUpdate actives errors corrects)

/-! ## Structural invariants of Algorithm 4 -/

/-- Every element in `alg4Triggers … l` has exact cardinality `l`. -/
private theorem mem_alg4Triggers_card {errors corrects toUpdate : Finset (Finset (Fin n))}
    {l : ℕ} {x : Finset (Fin n)} (hx : x ∈ alg4Triggers errors corrects toUpdate l) :
    x.card = l := by
  rcases mem_union.mp hx with h1 | h2
  · exact (mem_filter.mp h1).2.1
  · exact (mem_filter.mp h2).2.1

/-- Every element in `alg4Pruned actives tr` has cardinality strictly greater than `l` when all
triggers have cardinality `l`. -/
private theorem mem_alg4Pruned_card_gt {actives errors corrects toUpdate : Finset (Finset (Fin n))}
    {l : ℕ} {g : Finset (Fin n)}
    (hg : g ∈ alg4Pruned actives (alg4Triggers errors corrects toUpdate l)) :
    l < g.card := by
  obtain ⟨_, x, hx, hxg⟩ := mem_filter.mp hg
  rw [← mem_alg4Triggers_card hx]
  exact card_lt_card hxg

/-- `alg4Triggers` at weight `l` and `alg4Pruned` are disjoint. -/
private theorem disjoint_triggers_pruned (actives errors corrects toUpdate : Finset (Finset (Fin n)))
    (l : ℕ) :
    Disjoint (alg4Triggers errors corrects toUpdate l)
      (alg4Pruned actives (alg4Triggers errors corrects toUpdate l)) := by
  rw [Finset.disjoint_left]
  intro x hx hpx
  have h1 := mem_alg4Triggers_card hx
  have h2 := mem_alg4Pruned_card_gt hpx
  omega

/-- Adding level `l` does not change `monomialParity` on any input `x` of weight `< l`. -/
private theorem alg4Step_parity_lt (actives errors corrects toUpdate : Finset (Finset (Fin n)))
    (l : ℕ) (x : Finset (Fin n)) (hx : x.card < l) :
    monomialParity (alg4Step actives errors corrects l toUpdate) x =
      monomialParity toUpdate x := by
  unfold alg4Step
  rw [monomialParity_symmDiff]
  have hemp : ((alg4Triggers errors corrects toUpdate l ∪
      alg4Pruned actives (alg4Triggers errors corrects toUpdate l)).filter fun a => a ⊆ x) = ∅ := by
    rw [filter_eq_empty_iff]
    intro a ha hax
    rcases mem_union.mp ha with htr | hpr
    · have := mem_alg4Triggers_card htr
      have := card_le_card hax
      omega
    · have := mem_alg4Pruned_card_gt hpr
      have := card_le_card hax
      omega
  simp [monomialParity, hemp]

/-- At level `l`, for any `x` of weight `l`, `alg4Step` flips `monomialParity toUpdate x`
if and only if `x ∈ alg4Triggers errors corrects toUpdate l`. -/
private theorem alg4Step_parity_eq (actives errors corrects toUpdate : Finset (Finset (Fin n)))
    (l : ℕ) (x : Finset (Fin n)) (hx : x.card = l) :
    monomialParity (alg4Step actives errors corrects l toUpdate) x =
      if x ∈ alg4Triggers errors corrects toUpdate l then
        !(monomialParity toUpdate x)
      else monomialParity toUpdate x := by
  unfold alg4Step
  rw [monomialParity_symmDiff]
  let S := alg4Triggers errors corrects toUpdate l ∪
    alg4Pruned actives (alg4Triggers errors corrects toUpdate l)
  have hfilt : (S.filter fun a => a ⊆ x) =
      if x ∈ alg4Triggers errors corrects toUpdate l then {x} else ∅ := by
    ext a
    simp only [mem_filter, S]
    by_cases hxt : x ∈ alg4Triggers errors corrects toUpdate l
    · rw [ite_eq_left hxt, mem_singleton]
      constructor
      · rintro ⟨ha, hax⟩
        rcases mem_union.mp ha with htr | hpr
        · exact eq_of_subset_of_card_le hax (by rw [mem_alg4Triggers_card htr, hx])
        · have := mem_alg4Pruned_card_gt hpr
          have := card_le_card hax
          omega
      · rintro rfl
        exact ⟨mem_union_left _ hxt, Subset.rfl⟩
    · rw [ite_eq_right hxt]
      simp only [notMem_empty, iff_false, not_and]
      intro ha hax
      rcases mem_union.mp ha with htr | hpr
      · have heq : a = x := eq_of_subset_of_card_le hax (by rw [mem_alg4Triggers_card htr, hx])
        exact hxt (heq ▸ htr)
      · have := mem_alg4Pruned_card_gt hpr
        have := card_le_card hax
        omega
  change Bool.xor (monomialParity toUpdate x) (monomialParity S x) = _
  unfold monomialParity
  rw [hfilt]
  by_cases hxt : x ∈ alg4Triggers errors corrects toUpdate l
  · rw [ite_eq_left hxt, ite_eq_left hxt, card_singleton]
    cases decide ((toUpdate.filter fun a => a ⊆ x).card % 2 = 1) <;> decide
  · rw [ite_eq_right hxt, ite_eq_right hxt, card_empty]
    cases decide ((toUpdate.filter fun a => a ⊆ x).card % 2 = 1) <;> decide

/-- Subsequent levels `> l` never change `monomialParity` on any input `x` of weight `≤ l`. -/
private theorem alg4Loop_parity_stable (actives errors corrects : Finset (Finset (Fin n)))
    (m k : ℕ) (hmk : m ≤ k) (x : Finset (Fin n)) (hx : x.card < m) :
    monomialParity (alg4Loop actives errors corrects k) x =
      monomialParity (alg4Loop actives errors corrects m) x := by
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases heq : m = k + 1
    · subst heq; rfl
    · have hle : m ≤ k := by omega
      rw [alg4Loop, alg4Step_parity_lt _ _ _ _ _ _ (by omega)]
      exact ih hle

/-! ## Main Algorithm 4 theorems (c017 and c018) -/

/-- **Filter invariant for Algorithm 4 (Eq. (90))**:
If all currently active gates lie in `⋃_{u ∈ P} ↑u` and `errors` consists only of genuine
errors of `actives` relative to `P`, then EVERY gate in `alg4ToUpdate` and in
`alg4Update actives errors corrects` remains in `⋃_{u ∈ P} ↑u`. -/
theorem alg4Update_in_filters (P actives errors corrects : Finset (Finset (Fin n)))
    (hact : ∀ g ∈ actives, inFilters P g)
    (herr : ∀ e ∈ errors, monomialParity actives e ≠ monomialParity P e) :
    (∀ u ∈ alg4ToUpdate actives errors corrects, inFilters P u) ∧
      (∀ g ∈ alg4Update actives errors corrects, inFilters P g) := by
  have hloop : ∀ m : ℕ, ∀ u ∈ alg4Loop actives errors corrects m, inFilters P u := by
    intro m
    induction m with
    | zero => simp [alg4Loop]
    | succ m ih =>
      intro u hu
      rw [alg4Loop, alg4Step, Finset.mem_symmDiff] at hu
      rcases hu with ⟨hold, _⟩ | ⟨hnew, _⟩
      · exact ih u hold
      · rcases mem_union.mp hnew with htr | hpr
        · rcases mem_union.mp htr with he | hc
          · have hem : u ∈ errors := (mem_filter.mp he).1
            exact error_in_filters P actives u hact (herr u hem)
          · have hpar : monomialParity (alg4Loop actives errors corrects m) u = true :=
              (mem_filter.mp hc).2.2
            have hne : ((alg4Loop actives errors corrects m).filter fun a => a ⊆ u).Nonempty := by
              by_contra hemp
              rw [monomialParity, not_nonempty_iff_eq_empty.mp hemp] at hpar
              simp at hpar
            obtain ⟨a, ha⟩ := hne
            obtain ⟨ha_mem, hau⟩ := mem_filter.mp ha
            obtain ⟨p, hp, hpa⟩ := ih a ha_mem
            exact ⟨p, hp, hpa.trans hau⟩
        · exact hact u (mem_filter.mp hpr).1
  have hto := hloop (n + 1)
  refine ⟨hto, fun g hg => ?_⟩
  rw [alg4Update, Finset.mem_symmDiff] at hg
  rcases hg with ⟨ha, _⟩ | ⟨ht, _⟩
  · exact hact g ha
  · exact hto g ht

/-- **Exact classification on all measured inputs (Algorithm 4)**:
Whenever `errors` contains only genuine misclassified inputs (`monomialParity actives e ≠ c e`)
and `corrects` contains only genuinely correct inputs (`monomialParity actives y = c y`),
after one Algorithm 4 update EVERY measured input `x ∈ errors ∪ corrects` is classified
accurately (`monomialParity (alg4Update actives errors corrects) x = c x`). -/
theorem alg4Update_fixes_measured (c : Finset (Fin n) → Bool)
    (actives errors corrects : Finset (Finset (Fin n)))
    (herr : ∀ e ∈ errors, monomialParity actives e ≠ c e)
    (hcor : ∀ y ∈ corrects, monomialParity actives y = c y) :
    ∀ x ∈ errors ∪ corrects,
      monomialParity (alg4Update actives errors corrects) x = c x := by
  intro x hx
  have hcard_le : x.card ≤ n := by
    simpa [Fintype.card_fin] using card_le_univ x
  rw [alg4Update, monomialParity_symmDiff, alg4ToUpdate]
  rw [alg4Loop_parity_stable actives errors corrects (x.card + 1) (n + 1) (by omega) x (by omega)]
  rw [alg4Loop, alg4Step_parity_eq actives errors corrects _ x.card x rfl]
  rcases mem_union.mp hx with hxe | hxc
  · have hnotc : x ∉ corrects := fun hc => herr x hxe (hcor x hc)
    have hflip : monomialParity actives x = !(c x) := by
      have := herr x hxe
      cases hm : monomialParity actives x <;> cases hc : c x <;> simp_all
    cases hp : monomialParity (alg4Loop actives errors corrects x.card) x
    · have htr : x ∈ alg4Triggers errors corrects (alg4Loop actives errors corrects x.card) x.card :=
        mem_union_left _ (mem_filter.mpr ⟨hxe, rfl, hp⟩)
      rw [ite_eq_left htr, hflip]
      cases c x <;> decide
    · have hntr : x ∉ alg4Triggers errors corrects (alg4Loop actives errors corrects x.card) x.card := by
        intro hmem
        rcases mem_union.mp hmem with h1 | h2
        · have := (mem_filter.mp h1).2.2
          rw [hp] at this; contradiction
        · exact hnotc (mem_filter.mp h2).1
      rw [ite_eq_right hntr, hflip]
      cases c x <;> decide
  · have hnote : x ∉ errors := fun he => herr x he (hcor x hxc)
    have hok := hcor x hxc
    cases hp : monomialParity (alg4Loop actives errors corrects x.card) x
    · have hntr : x ∉ alg4Triggers errors corrects (alg4Loop actives errors corrects x.card) x.card := by
        intro hmem
        rcases mem_union.mp hmem with h1 | h2
        · exact hnote (mem_filter.mp h1).1
        · have := (mem_filter.mp h2).2.2
          rw [hp] at this; contradiction
      rw [ite_eq_right hntr]
      simp [hok]
    · have htr : x ∈ alg4Triggers errors corrects (alg4Loop actives errors corrects x.card) x.card :=
        mem_union_right _ (mem_filter.mpr ⟨hxc, rfl, hp⟩)
      rw [ite_eq_left htr]
      simp [hok]

/-- If `actives` already agrees with `c` on all inputs of weight `< w` and `errors` consists only
of genuine errors, then Algorithm 4 leaves `alg4Loop … w = ∅` and makes zero parity changes
strictly below weight `w`. -/
theorem alg4Loop_empty_below_layer (c : Finset (Fin n) → Bool)
    (actives errors corrects : Finset (Finset (Fin n))) (w : ℕ)
    (hbelow : ∀ x : Finset (Fin n), x.card < w → monomialParity actives x = c x)
    (herr : ∀ e ∈ errors, monomialParity actives e ≠ c e) :
    ∀ l ≤ w, alg4Loop actives errors corrects l = ∅ := by
  intro l hlw
  induction l with
  | zero => rfl
  | succ l ih =>
    have hprev := ih (by omega)
    rw [alg4Loop, hprev, alg4Step]
    have htr_empty : alg4Triggers errors corrects ∅ l = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_union.mp hx with h1 | h2
      · obtain ⟨he, hcard, _⟩ := mem_filter.mp h1
        exact herr x he (hbelow x (by omega))
      · obtain ⟨_, _, hpar⟩ := mem_filter.mp h2
        simp [monomialParity] at hpar
    have hpr_empty : alg4Pruned actives ∅ = ∅ := by
      simp [alg4Pruned]
    rw [htr_empty, hpr_empty]
    simp

/-- **Strict layer advancement for Algorithm 4**:
If `actives` agrees with `c` on all inputs of weight `< w`, `errors` consists of genuine errors
containing EVERY error of weight `w`, and `corrects` consists of genuine corrects, then
`alg4Update actives errors corrects` agrees with `c` on EVERY input of weight `≤ w`. -/
theorem alg4Update_clears_layer (c : Finset (Fin n) → Bool)
    (actives errors corrects : Finset (Finset (Fin n))) (w : ℕ)
    (hbelow : ∀ x : Finset (Fin n), x.card < w → monomialParity actives x = c x)
    (herr : ∀ e ∈ errors, monomialParity actives e ≠ c e)
    (hcor : ∀ y ∈ corrects, monomialParity actives y = c y)
    (hlayer : ∀ x : Finset (Fin n), x.card = w → monomialParity actives x ≠ c x → x ∈ errors) :
    ∀ x : Finset (Fin n), x.card ≤ w →
      monomialParity (alg4Update actives errors corrects) x = c x := by
  intro x hxw
  have hcard_le : x.card ≤ n := by simpa [Fintype.card_fin] using card_le_univ x
  have hemp := alg4Loop_empty_below_layer c actives errors corrects w hbelow herr
  by_cases hlt : x.card < w
  · rw [alg4Update, monomialParity_symmDiff, alg4ToUpdate]
    rw [alg4Loop_parity_stable actives errors corrects (x.card + 1) (n + 1) (by omega) x (by omega),
      hemp (x.card + 1) (by omega)]
    rw [show monomialParity (∅ : Finset (Finset (Fin n))) x = false by simp [monomialParity]]
    simpa using hbelow x hlt
  · have heq : x.card = w := by omega
    by_cases hmis : monomialParity actives x ≠ c x
    · exact alg4Update_fixes_measured c actives errors corrects herr hcor x
        (mem_union_left _ (hlayer x heq hmis))
    · push Not at hmis
      rw [alg4Update, monomialParity_symmDiff, alg4ToUpdate]
      rw [alg4Loop_parity_stable actives errors corrects (w + 1) (n + 1) (by omega) x (by omega)]
      rw [alg4Loop, hemp w le_rfl, alg4Step_parity_eq actives errors corrects ∅ w x heq]
      have hnot_tr : x ∉ alg4Triggers errors corrects ∅ w := by
        intro hx
        rcases mem_union.mp hx with h1 | h2
        · exact herr x (mem_filter.mp h1).1 hmis
        · have hpar := (mem_filter.mp h2).2.2
          simp [monomialParity] at hpar
      rw [ite_eq_right hnot_tr]
      rw [show monomialParity (∅ : Finset (Finset (Fin n))) x = false by simp [monomialParity]]
      simpa using hmis

/-- **Positive `k`-junta `≤ n`-update convergence (Section 4.1 / c017)**:
Starting from the empty network `G 0 = ∅` on any positive Boolean function (`c ∅ = false`,
in particular every positive `k`-junta), any sequence of Algorithm 4 updates `G 0, G 1, …, G n`
such that phase `t` observes genuine `errors t` covering all current errors of Hamming weight
`t + 1` (and genuine `corrects t`) reaches the exact target `c` in at most `n` updates, while
maintaining the filter invariant `inFilters P` at every step. -/
theorem alg4_positive_junta_converges_in_n_updates (P : Finset (Finset (Fin n)))
    (hp_ne : ∀ u ∈ P, u.Nonempty)
    (errors corrects : ℕ → Finset (Finset (Fin n))) :
    let c := monomialParity P
    let G : ℕ → Finset (Finset (Fin n)) := fun t =>
      Nat.rec ∅ (fun s cur => alg4Update cur (errors s) (corrects s)) t
    (∀ s < n, ∀ e ∈ errors s, monomialParity (G s) e ≠ c e) →
    (∀ s < n, ∀ y ∈ corrects s, monomialParity (G s) y = c y) →
    (∀ s < n, ∀ x : Finset (Fin n), x.card = s + 1 →
      monomialParity (G s) x ≠ c x → x ∈ errors s) →
    (∀ t ≤ n, ∀ g ∈ G t, inFilters P g) ∧ (∀ x : Finset (Fin n), monomialParity (G n) x = c x) := by
  intro c G herr hcor hlayer
  have hc0 : c ∅ = false := by
    have hemp : (P.filter fun a => a ⊆ ∅) = ∅ := by
      rw [filter_eq_empty_iff]
      intro a ha hsub
      exact (hp_ne a ha).ne_empty (subset_empty.mp hsub)
    change monomialParity P ∅ = false
    rw [monomialParity, hemp]
    rfl
  have hinv : ∀ t ≤ n,
      (∀ g ∈ G t, inFilters P g) ∧ (∀ x : Finset (Fin n), x.card ≤ t → monomialParity (G t) x = c x) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [G], fun x hx => ?_⟩
      have hx0 : x = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hx)
      subst hx0
      simp [G, monomialParity, hc0]
    | succ t ih =>
      intro ht
      obtain ⟨hfilt, hbelow⟩ := ih (by omega)
      have hGsucc : G (t + 1) = alg4Update (G t) (errors t) (corrects t) := rfl
      rw [hGsucc]
      refine ⟨(alg4Update_in_filters P (G t) (errors t) (corrects t) hfilt (herr t (by omega))).2, ?_⟩
      exact alg4Update_clears_layer c (G t) (errors t) (corrects t) (t + 1)
        (fun x hx => hbelow x (by omega))
        (herr t (by omega)) (hcor t (by omega)) (hlayer t (by omega))
  refine ⟨fun t ht => (hinv t ht).1, fun x => ?_⟩
  have hcard : x.card ≤ n := by simpa [Fintype.card_fin] using card_le_univ x
  exact (hinv n le_rfl).2 x hcard

/-- **Eq. (101) total measurement-shot bound (`O(n² · 2^k)`, c018)**:
Combining at most `n` update phases with Proposition 4.4's dyadic measurement schedule
(`2^k` shots at each depth of `dyadicRounds (refineCap n)`), total measurement shots satisfy
`n · ⌊n/2⌋ · 2^k ≤ total_shots ≤ n · (n + 3) · 2^k` for every `n ≥ 2` and `k`.
(As recorded in `CopyObstruction.lean` and `QuerySchedule.lean`, this counts measurement shots
as in Eq. (101) rather than coherent reflection replays.) -/
theorem junta_total_shots_eq101 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    let totalShots := n * ∑ _ ∈ dyadicRounds (refineCap n), 2 ^ k
    n * (n / 2 * 2 ^ k) ≤ totalShots ∧ totalShots ≤ n * ((n + 3) * 2 ^ k) := by
  obtain ⟨hlo, hhi⟩ := junta_scan_shots hn k
  exact ⟨Nat.mul_le_mul_left n hlo, Nat.mul_le_mul_left n hhi⟩

end QatlibQuantumMachineLearning.Papers.ExactTNN23
