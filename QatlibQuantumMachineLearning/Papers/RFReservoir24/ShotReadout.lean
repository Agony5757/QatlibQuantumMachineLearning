module

public import Qatlib.Foundations.Information.Statistics.FiniteStats.BornEstimator.IndependentShots
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Independent computational-basis shots in recurrence-free quantum reservoirs

arXiv:2409.01394v1, Eqs. (11)–(17). Throughout, a fixed input trace determines
the prepared states. Time zero labels the first measurement after initialization.
-/

@[expose] public section

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.RFReservoir24

open Finset
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Foundations.PureStateMath

variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]

/-- Covariance of two real-valued readouts of the same finite experiment. -/
def covariance (p f g : Ω → ℝ) : ℝ :=
  mean p (fun x => f x * g x) - mean p f * mean p g

private theorem cov_scale (p f g : Ω → ℝ) (a b : ℝ) :
    covariance p (fun x => a * f x) (fun x => b * g x) = a * b * covariance p f g := by
  unfold covariance
  have h (x : Ω) : a * f x * (b * g x) = a * b * (f x * g x) := by ring
  simp only [h, mean_scale]
  ring

private theorem cov_product (p : Ω → ℝ) (q : Ξ → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) (f g : Ω → ℝ) (u v : Ξ → ℝ) :
    covariance (fun z : Ω × Ξ => p z.1 * q z.2)
        (fun z => f z.1 + u z.2) (fun z => g z.1 + v z.2) =
      covariance p f g + covariance q u v := by
  unfold covariance
  rw [product_mean_add p q hp hq, product_mean_add p q hp hq]
  unfold mean
  rw [Fintype.sum_prod_type]
  have h (x : Ω) (y : Ξ) :
      p x * q y * ((f x + u y) * (g x + v y)) =
        p x * (f x * g x) * q y + (p x * f x) * (q y * v y) +
          (p x * g x) * (q y * u y) + p x * (q y * (u y * v y)) := by ring
  simp only [h, sum_add_distrib, ← mul_sum, hq, mul_one]
  rw [← sum_mul, ← sum_mul, ← sum_mul, hp, one_mul]
  ring

private theorem cov_shot_sum (p f g : Ω → ℝ) (hp : ∑ x, p x = 1) (S : ℕ) :
    covariance (shotLaw p S) (shotSum f S) (shotSum g S) = S * covariance p f g := by
  induction S with
  | zero => simp [covariance, mean, Shots, shotSum, shotLaw]
  | succ S ih =>
    change covariance (fun z : Ω × Shots Ω S => p z.1 * shotLaw p S z.2)
      (fun z => f z.1 + shotSum f S z.2) (fun z => g z.1 + shotSum g S z.2) = _
    rw [cov_product p _ hp (shotLaw_normalized p hp S), ih]
    push_cast
    ring

/-- Two coordinates averaged over the same S iid outcomes have covariance divided by S. -/
theorem shot_covariance (p f g : Ω → ℝ) (hp : ∑ x, p x = 1)
    {S : ℕ} (hS : 0 < S) :
    covariance (shotLaw p S) (shotAverage f S) (shotAverage g S) =
      covariance p f g / S := by
  unfold shotAverage
  rw [cov_scale, cov_shot_sum p f g hp]
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp

variable [DecidableEq Ω]

/-- The indicator for one computational-basis label. -/
def hit (i x : Ω) : ℝ := if x = i then 1 else 0

/-- The frequency of label i among all S measurements of the prepared state. -/
def frequency (i : Ω) (S : ℕ) : Shots Ω S → ℝ := shotAverage (hit i) S

/-- One-shot multinomial covariance, including the negative cross terms. -/
def multinomial (ψ : QState Ω) (i j : Ω) : ℝ :=
  (if i = j then BornProb ψ i else 0) - BornProb ψ i * BornProb ψ j

private theorem mean_hit (p : Ω → ℝ) (i : Ω) : mean p (hit i) = p i := by
  simp [mean, hit]

/-- The expected empirical frequency is the exact probability appearing in Eq. (12). -/
theorem frequency_mean {ψ : QState Ω} (hψ : Normalized ψ) {S : ℕ} (hS : 0 < S)
    (i : Ω) :
    mean (shotLaw (BornProb ψ) S) (frequency i S) = BornProb ψ i := by
  rw [frequency, shotAverage_mean _ _ (bornProb_sum_eq_one hψ) _ hS, mean_hit]

/-- Eqs. (14)–(16) for the unfiltered measured vector, with the same shots for i and j. -/
theorem frequency_covariance {ψ : QState Ω} (hψ : Normalized ψ)
    {S : ℕ} (hS : 0 < S) (i j : Ω) :
    covariance (shotLaw (BornProb ψ) S) (frequency i S) (frequency j S) =
      multinomial ψ i j / S := by
  rw [frequency, frequency, shot_covariance _ _ _ (bornProb_sum_eq_one hψ) hS]
  unfold covariance multinomial
  rw [mean_hit, mean_hit]
  have h (x : Ω) : hit i x * hit j x = if i = j then hit i x else 0 := by
    by_cases hx : x = i
    · subst x
      simp [hit]
    · simp [hit, hx]
  simp only [h]
  split_ifs <;> simp [mean, hit]

/-- Per-time independent shot batches, with the newest batch first. -/
def historyLaw (ψ : ℕ → QState Ω) (S : ℕ) :
    (n : ℕ) → Shots (Shots Ω S) n → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun z => shotLaw (BornProb (ψ n)) S z.1 * historyLaw ψ S n z.2

omit [DecidableEq Ω] in
/-- The history is a probability law even when the prepared state varies across time. -/
theorem history_normalized {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t)) (S n : ℕ) :
    ∑ z, historyLaw ψ S n z = 1 := by
  induction n with
  | zero =>
    change (∑ _ : PUnit, (1 : ℝ)) = 1
    simp
  | succ n ih =>
    exact product_normalized _ _ (shotLaw_normalized _ (bornProb_sum_eq_one (hψ n)) S) ih

omit [Fintype Ω] [DecidableEq Ω] in
/-- Every product history has nonnegative Born weight. -/
theorem history_nonneg (ψ : ℕ → QState Ω) (S n : ℕ) (z : Shots (Shots Ω S) n) :
    0 ≤ historyLaw ψ S n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (shotLaw_nonneg _ (bornProb_nonneg (ψ n)) S z.1) (ih z.2)

/-- Deterministic affine recurrence with retention a and input gain b. -/
def integrate (a b init : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | n + 1 => b * x n + a * integrate a b init x n

/-- Closed form of the recurrence. The latest input has exponent zero. -/
theorem integrate_expansion (a b init : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    integrate a b init x n =
      a ^ n * init + ∑ t ∈ range n, a ^ (n - 1 - t) * (b * x t) := by
  induction n with
  | zero => simp [integrate]
  | succ n ih =>
    rw [integrate, ih, sum_range_succ, pow_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, mul_add, mul_sum]
    have h : ∑ t ∈ range n, a * (a ^ (n - 1 - t) * (b * x t)) =
        ∑ t ∈ range n, a ^ (n - t) * (b * x t) := by
      apply sum_congr rfl
      intro t ht
      have ht' := mem_range.mp ht
      rw [← mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    rw [h]
    ring

/-- Eq. (12) driven by the measured frequency at each step. -/
def readout (ε init : ℝ) (i : Ω) (S : ℕ) :
    (n : ℕ) → Shots (Shots Ω S) n → ℝ
  | 0 => fun _ => init
  | n + 1 => fun z => ε * frequency i S z.1 + (1 - ε) * readout ε init i S n z.2

/-- The mean of a finite-shot leaky neuron agrees exactly with the noiseless Eq. (12). -/
theorem readout_mean {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t)) {S : ℕ}
    (hS : 0 < S) (ε init : ℝ) (i : Ω) (n : ℕ) :
    mean (historyLaw ψ S n) (readout ε init i S n) =
      integrate (1 - ε) ε init (fun t => BornProb (ψ t) i) n := by
  induction n with
  | zero =>
    change mean (fun _ : PUnit => 1) (fun _ => init) = init
    simp [mean]
  | succ n ih =>
    let p := shotLaw (BornProb (ψ n)) S
    change mean (fun z : Shots Ω S × Shots (Shots Ω S) n => p z.1 * historyLaw ψ S n z.2)
      (fun z => ε * frequency i S z.1 + (1 - ε) * readout ε init i S n z.2) = _
    rw [product_mean_add p _ (shotLaw_normalized _ (bornProb_sum_eq_one (hψ n)) S)
          (history_normalized hψ S n) (fun x => ε * frequency i S x)
          (fun x => (1 - ε) * readout ε init i S n x), mean_scale, mean_scale, ih, integrate]
    rw [show mean p (frequency i S) = _ from frequency_mean (hψ n) hS i]

/-- Exact equal-time covariance of the leaky readout. Old noise is retained with a
squared geometric weight, even though fresh batches of measurements are independent. -/
theorem readout_covariance {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) (ε r s : ℝ) (i j : Ω) (n : ℕ) :
    covariance (historyLaw ψ S n) (readout ε r i S n) (readout ε s j S n) =
      integrate ((1 - ε) ^ 2) (ε ^ 2) 0 (fun t => multinomial (ψ t) i j / S) n := by
  induction n with
  | zero =>
    change covariance (fun _ : PUnit => 1) (fun _ => r) (fun _ => s) = 0
    simp [covariance, mean]
  | succ n ih =>
    let p := shotLaw (BornProb (ψ n)) S
    change covariance (fun z : Shots Ω S × Shots (Shots Ω S) n => p z.1 * historyLaw ψ S n z.2)
      (fun z => ε * frequency i S z.1 + (1 - ε) * readout ε r i S n z.2)
      (fun z => ε * frequency j S z.1 + (1 - ε) * readout ε s j S n z.2) = _
    rw [cov_product p _ (shotLaw_normalized _ (bornProb_sum_eq_one (hψ n)) S)
          (history_normalized hψ S n) (fun x => ε * frequency i S x)
          (fun x => ε * frequency j S x) (fun x => (1 - ε) * readout ε r i S n x)
          (fun x => (1 - ε) * readout ε s j S n x), cov_scale, cov_scale, ih, integrate]
    rw [show covariance p (frequency i S) (frequency j S) = _ from
      frequency_covariance (hψ n) hS i j]
    ring


/-- Earlier activation on the same probability space as a later measurement. -/
def earlier (ε init : ℝ) (i : Ω) (S n : ℕ) :
    (lag : ℕ) → Shots (Shots Ω S) (n + lag) → ℝ
  | 0 => readout ε init i S n
  | lag + 1 => fun z => earlier ε init i S n lag z.2

/-- Raw shots at different steps are independent, but the postprocessed records
retain the older covariance times one retention factor for each subsequent step. -/
theorem lagged_covariance {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    (S : ℕ) (ε r s : ℝ) (i j : Ω) (n lag : ℕ) :
    covariance (historyLaw ψ S (n + lag)) (readout ε r i S (n + lag))
        (earlier ε s j S n lag) =
      (1 - ε) ^ lag *
        covariance (historyLaw ψ S n) (readout ε r i S n) (readout ε s j S n) := by
  induction lag with
  | zero => simp [earlier]
  | succ lag ih =>
    let p := shotLaw (BornProb (ψ (n + lag))) S
    have h := cov_product p _ (shotLaw_normalized _ (bornProb_sum_eq_one (hψ (n + lag))) S)
      (history_normalized hψ S (n + lag))
      (fun x => ε * frequency i S x) (fun _ => 0)
      (fun x => (1 - ε) * readout ε r i S (n + lag) x)
      (fun x => 1 * earlier ε s j S n lag x)
    have hz : covariance p (fun x => ε * frequency i S x) (fun _ => 0) = 0 := by
      simp [covariance, mean]
    rw [hz, zero_add, cov_scale, ih] at h
    simp only [one_mul, mul_one, zero_add] at h
    rw [pow_succ', mul_assoc]
    exact h

/-- Exact change in a mean readout when a single input's Born probability changes. -/
theorem single_input_effect {ψ φ : ℕ → QState Ω} (hψ : ∀ u, Normalized (ψ u))
    (hφ : ∀ u, Normalized (φ u)) {S : ℕ} (hS : 0 < S) (ε init : ℝ)
    (i : Ω) {t n : ℕ} (ht : t < n)
    (same : ∀ u < n, u ≠ t → BornProb (ψ u) i = BornProb (φ u) i) :
    mean (historyLaw ψ S n) (readout ε init i S n) -
      mean (historyLaw φ S n) (readout ε init i S n) =
      (1 - ε) ^ (n - 1 - t) * ε * (BornProb (ψ t) i - BornProb (φ t) i) := by
  rw [readout_mean hψ hS, readout_mean hφ hS, integrate_expansion,
    integrate_expansion, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    sum_eq_single_of_mem t (mem_range.mpr ht)]
  · ring
  · intro u hu hne
    rw [same u (mem_range.mp hu) hne, sub_self]

/-- A strictly earlier input affects the mean exactly when both the input gain
and the retention are nonzero and the measured probability actually differs. -/
theorem temporal_memory_iff {ψ φ : ℕ → QState Ω} (hψ : ∀ u, Normalized (ψ u))
    (hφ : ∀ u, Normalized (φ u)) {S : ℕ} (hS : 0 < S) (ε init : ℝ)
    (i : Ω) {t n : ℕ} (ht : t + 1 < n)
    (same : ∀ u < n, u ≠ t → BornProb (ψ u) i = BornProb (φ u) i) :
    mean (historyLaw ψ S n) (readout ε init i S n) ≠
      mean (historyLaw φ S n) (readout ε init i S n) ↔
      ε ≠ 0 ∧ ε ≠ 1 ∧ BornProb (ψ t) i ≠ BornProb (φ t) i := by
  rw [← sub_ne_zero, single_input_effect hψ hφ hS ε init i (t := t) (by omega) same]
  by_cases he : ε = 1
  · subst ε
    simp [zero_pow (show n - 1 - t ≠ 0 by omega)]
  · have hn := pow_ne_zero (n - 1 - t) (sub_ne_zero.mpr (Ne.symm he))
    simp [he, hn, mul_eq_zero, sub_eq_zero]

/-- Eq. (17) for the raw columns, averaged over times and scaled by S as in Eq. (14).
The diagonal term and the product term use the same training length. -/
theorem averaged_raw_covariance {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) (i j : Ω) (n : ℕ) :
    (∑ t ∈ range n, S * covariance (shotLaw (BornProb (ψ t)) S)
      (frequency i S) (frequency j S)) / n =
    (if i = j then (∑ t ∈ range n, BornProb (ψ t) i) / n else 0) -
      (∑ t ∈ range n, BornProb (ψ t) i * BornProb (ψ t) j) / n := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have h (t : ℕ) : S * covariance (shotLaw (BornProb (ψ t)) S)
      (frequency i S) (frequency j S) = multinomial (ψ t) i j := by
    rw [frequency_covariance (hψ t) hS]
    field_simp
  simp_rw [h, multinomial]
  rw [sum_sub_distrib, sub_div]
  split_ifs <;> simp

/-- Two repeated deterministic columns contradict the unnormalized product
term in a literal reading of Eq. (17): the raw variance is zero, not negative. -/
theorem two_columns_check (i : Ω) {S : ℕ} (hS : 0 < S) :
    let p := BornProb (Ket i) i
    (∑ _t ∈ range 2, S * covariance (shotLaw (BornProb (Ket i)) S)
        (frequency i S) (frequency i S)) / (2 : ℝ) ≠
      (p + p) / 2 - (p * p + p * p) := by
  dsimp only
  rw [frequency_covariance (normalized_ket i) hS]
  norm_num [multinomial, bornProb_ket]


/-- Eq. (11). A fixed reservoir gate follows each data-dependent encoder on a fresh ket. -/
def prepared (zero : Ω) (reservoir : Matrix Ω Ω ℂ) (encoder : ℕ → Matrix Ω Ω ℂ)
    (t : ℕ) : QState Ω :=
  ApplyGate reservoir (ApplyGate (encoder t) (Ket zero))

/-- Closed-form mean and covariance of any two neurons in the physical protocol. -/
theorem prepared_moments (zero : Ω) {reservoir : Matrix Ω Ω ℂ}
    (hR : reservoir ∈ Matrix.unitaryGroup Ω ℂ) {encoder : ℕ → Matrix Ω Ω ℂ}
    (hU : ∀ t, encoder t ∈ Matrix.unitaryGroup Ω ℂ) {S : ℕ} (hS : 0 < S)
    (ε : ℝ) (init : Ω → ℝ) (i j : Ω) (n : ℕ) :
    let ψ := prepared zero reservoir encoder
    let law := historyLaw ψ S n
    let neuron := fun k => readout ε (init k) k S n
    mean law (neuron i) =
        (1 - ε) ^ n * init i +
          ∑ t ∈ range n, (1 - ε) ^ (n - 1 - t) * (ε * BornProb (ψ t) i) ∧
      covariance law (neuron i) (neuron j) =
        ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * (ε ^ 2 * (multinomial (ψ t) i j / S)) := by
  have hψ : ∀ t, Normalized (prepared zero reservoir encoder t) :=
    fun t => normalized_applyGate hR (normalized_applyGate (hU t) (normalized_ket zero))
  dsimp only
  rw [readout_mean hψ hS, readout_covariance hψ hS, integrate_expansion, integrate_expansion,
    mul_zero, zero_add]
  exact ⟨rfl, rfl⟩

private theorem plus_half : BornProb Plus false = 1 / 2 := by
  have h := bornProb_sum_eq_one normalized_plus
  rw [Fintype.sum_bool, show BornProb Plus true = BornProb Plus false by rfl] at h
  linarith

/-- The two measured raw draws are fresh, but with half retention the two resulting
readouts of a Hadamard qubit have covariance 1/32 at consecutive times. -/
theorem retained_shot_noise :
    covariance (historyLaw (fun _ => Plus) 1 (1 + 1))
      (readout (1 / 2) 0 false 1 (1 + 1)) (earlier (1 / 2) 0 false 1 1 1) = 1 / 32 := by
  rw [lagged_covariance (fun _ => normalized_plus),
    readout_covariance (fun _ => normalized_plus) (by decide)]
  norm_num [integrate, multinomial, plus_half]

/-- Eq. (10) can feed the first observed bit back into the next preparation.
The next draw then equals the first bit, giving raw covariance 1/4 rather than zero. -/
theorem feedback_shot_noise :
    let next := fun b : Bool => if b then ApplyGate PauliX (Ket false) else Ket false
    covariance (BornProb Plus) (hit false) (fun b => BornProb (next b) false) = 1 / 4 := by
  dsimp only
  have h : (fun b : Bool =>
      BornProb (if b then ApplyGate PauliX (Ket false) else Ket false) false) = hit false := by
    funext b
    cases b <;> simp [hit, applyGate_pauliX_ket, bornProb_ket]
  rw [h, covariance, mean_hit]
  have hi : (fun b => hit false b * hit false b) = hit false := by
    funext b
    cases b <;> simp [hit]
  rw [hi, mean_hit, plus_half]
  norm_num

end QatlibQuantumMachineLearning.Papers.RFReservoir24
