-- Big O Speedrun smoke fixture (union-closed), mutation M3: Race.bound has one more hypothesis. The bridge from hhmm-umr's union_closed_038272_formal to Race.bound.
import Submission.UnionClosedStatement
import Submission.UnionClosed.BeyondLiu

open Finset

theorem Race.bound {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A)
    (h_two : 2 ≤ #A) :
    ∃ i : n, ((1196 : ℚ) / 3125) * #A ≤ #{x ∈ A | i ∈ x} := by
  have hc : ((1196 : ℚ) / 3125) = (38272 / 100000 : ℚ) := by norm_num
  rw [hc]
  exact UnionClosed.union_closed_038272_formal h_ne_singleton_empty h_union_closed
