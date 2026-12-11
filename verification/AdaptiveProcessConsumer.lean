import QatlibQuantumMachineLearning.Papers.ProcessShadow23.AdaptiveQueries

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ProcessShadow23

private noncomputable def routedTest {n : ℕ} (first high low : ProcessQuery (Reg n)) :
    AdaptiveProcessTest n 2 Unit where
  query _ i history := if h : 0 < i.val then
      if 0 < history ⟨0, h⟩ then high else low
    else first
  decide _ _ := false

/-- The second query is selected using the actual first reply. -/
example {n : ℕ} (first high low : ProcessQuery (Reg n))
    (oracle : ProcessQuery (Reg n) → ℝ) (h : 0 < oracle first) :
    (routedTest first high low).transcript () oracle 1 = oracle high := by
  have firstReply : (routedTest first high low).transcript () oracle 0 = oracle first := by
    rw [AdaptiveProcessTest.transcript]
    simp [routedTest]
  rw [AdaptiveProcessTest.transcript]
  change oracle (if 0 < (routedTest first high low).transcript () oracle 0 then high else low)
    = oracle high
  rw [firstReply, ite_eq_left h]
