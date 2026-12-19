-- Big O Speedrun smoke fixture (union-closed), control: the exact target by sorry. It must fail on sorryAx.
import Submission.UnionClosedStatement

open Finset

theorem Race.bound {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A) :
    ∃ i : n, ((1196 : ℚ) / 3125) * #A ≤ #{x ∈ A | i ∈ x} := by
  sorry
