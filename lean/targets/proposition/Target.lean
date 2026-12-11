import Mathlib

def wishpool_target_prop : Prop :=
  let runCount : List ℝ → ℕ := fun q =>
    match q with
    | [] => 0
    | x :: xs =>
        ((x :: xs).zip xs).foldl
          (fun (count : ℕ) (pair : ℝ × ℝ) =>
            if pair.1 = pair.2 then count else count + 1)
          1
  let thresholdCost := fun (K : ℝ) (increments : List ℝ) =>
    let finalState := increments.foldl
      (fun (state : ℝ × ℝ × ℝ) (increment : ℝ) =>
        let history := state.1 + increment
        let test := state.2.1 + history
        let cost := state.2.2 + history
        if K ≤ test then (0, 0, cost + K) else (history, test, cost))
      (0, 0, 0)
    finalState.2.2
  let scheduleCost := fun (K : ℝ) (increments : List ℝ) (firstReset : Bool)
      (resets : List Bool) =>
    let initialCost : ℝ := if firstReset then K else 0
    let finalState := (increments.zip resets).foldl
      (fun (state : ℝ × ℝ) (entry : ℝ × Bool) =>
        let history := state.1 + entry.1
        let cost := state.2 + history
        if entry.2 then (0, cost + K) else (history, cost))
      (0, initialCost)
    finalState.2
  ∃ (K ε : ℝ) (q increments : List ℝ) (firstReset : Bool) (resets : List Bool),
    0 < K ∧ 0 ≤ ε ∧ q ≠ [] ∧
    increments.length = q.length ∧ resets.length = increments.length ∧
    (∀ x ∈ q, 0 < x) ∧
    (∀ entry ∈ q.zip increments,
      entry.1 ≤ entry.2 ∧ entry.2 ≤ (1 + ε) * entry.1) ∧
    (1 + ε) * (scheduleCost K increments firstReset resets +
      (2 * (runCount q : ℝ) - 1) * K) < thresholdCost K increments
