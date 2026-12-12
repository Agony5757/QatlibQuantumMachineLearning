module

public import QatlibQuantumMachineLearning.Papers.NonUnitalBP24.LimitSetsAndNIBP
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Appendix H of arXiv:2402.08721v6. The discrete sign model gives the printed
second moment, but its tail at one standard deviation can exceed the proposed bound. -/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NonUnitalBP24

/-- The two possible signs of an unnormalized coordinate. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

private def flipAt {d : ℕ} (i : Fin d) : Equiv.Perm (Fin d → Bool) :=
  let f (b : Fin d → Bool) (j : Fin d) := if j = i then !(b j) else b j
  have hf : Function.Involutive f := by
    intro b
    funext j
    by_cases h : j = i <;> simp [f, h]
  ⟨f, f, hf, hf⟩

private theorem sign_neg (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> simp [signValue]

private theorem flip_cancel {d : ℕ} (i : Fin d) (f : (Fin d → Bool) → ℝ)
    (h : ∀ b, f (flipAt i b) = -f b) : ∑ b, f b = 0 := by
  have he := Equiv.sum_comp (flipAt i) f
  simp_rw [h, Finset.sum_neg_distrib] at he
  linarith

private theorem sign_cross {d : ℕ} (i j : Fin d) :
    (∑ b : Fin d → Bool, signValue (b i) * signValue (b j)) =
      if i = j then (2 : ℝ)^d else 0 := by
  split
  · subst j
    have hs (b : Bool) : signValue b * signValue b = 1 := by cases b <;> norm_num [signValue]
    simp [hs]
  · rename_i h
    apply flip_cancel i
    intro b
    simp [flipAt, Ne.symm h, sign_neg]

/-- The normalized sign direction used in Appendix H. -/
noncomputable def signDirection {d : ℕ} (b : Fin d → Bool) (i : Fin d) : ℝ :=
  signValue (b i) / Real.sqrt d

/-- Under the uniform law on all bit strings, the signed projection has zero mean. -/
theorem sign_projection_mean {d : ℕ} (v : Fin d → ℝ) :
    (∑ b : Fin d → Bool, dotProduct v (signDirection b)) / (2 : ℝ)^d = 0 := by
  unfold dotProduct
  rw [Finset.sum_comm]
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro i _
  apply flip_cancel i
  intro b
  simp [flipAt, signDirection, sign_neg]
  ring

/-- The exact second moment of the normalized projection, valid also for nonunit inputs. -/
theorem sign_projection_second_moment {d : ℕ} (v : Fin d → ℝ) :
    (∑ b : Fin d → Bool, dotProduct v (signDirection b) ^ 2) / (2 : ℝ)^d =
      vecNormSq v / d := by
  have expand (b : Fin d → Bool) :
      dotProduct v (signDirection b) ^ 2 =
      ∑ i, ∑ j, (v i * v j / (d : ℝ)) * (signValue (b i) * signValue (b j)) := by
    rw [dotProduct, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold signDirection
    conv_rhs => rw [← Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  have row (i : Fin d) :
      (∑ b : Fin d → Bool, ∑ j, (v i * v j / (d : ℝ)) * (signValue (b i) * signValue (b j))) =
        v i ^ 2 / d * 2^d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sign_cross]
    simp [mul_ite, pow_two]
  simp_rw [row]
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ (by positivity), vecNormSq]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- With v = (1,1)/√2, the absolute projection exceeds 1/√2 on exactly two
of four equally likely sign pairs. This refutes the Appendix H tail bound
for its stated sign distribution. -/
theorem appendixH_sign_tail :
    let v : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2
    let tail := (∑ a : Bool, ∑ b : Bool,
      if 1 / Real.sqrt 2 < |dotProduct v (signDirection ![a, b])| then (1 : ℝ) else 0) / 4
    vecNormSq v = 1 ∧ tail = 1 / 2 ∧ Real.exp (-1) < tail := by
  intro v tail
  have hs : (1 / Real.sqrt 2 : ℝ)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  have hlt : (1 / Real.sqrt 2 : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])
  have hp : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have pair (a b : Bool) : dotProduct v (signDirection ![a, b]) =
      (signValue a + signValue b) / 2 := by
    simp only [v, dotProduct, signDirection, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat]
    linear_combination (signValue a + signValue b) * hs
  have ht : tail = 1 / 2 := by
    unfold tail
    simp_rw [pair]
    simp only [Fintype.sum_bool]
    generalize 1 / Real.sqrt 2 = t at hlt hp ⊢
    norm_num [signValue, hlt, hp.not_gt]
  refine ⟨?_, ht, ?_⟩
  · simp only [vecNormSq, Fin.sum_univ_two, v, hs]
    norm_num
  · rw [ht, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two

end QatlibQuantumMachineLearning.Papers.NonUnitalBP24
