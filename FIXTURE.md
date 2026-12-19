# Fixture branches

Verifier problem `union-closed`, Lean `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5` (tag `v4.36.0`).

| Branch | Change | Bound in the test issue | The run must |
|---|---|---|---|
| `main` | hhmm-umr's proof and our bridge | `1196/3125` | pass, with only propext, Classical.choice and Quot.sound on `Race.bound` |
| `main` | none | `1197/3125` (above the proof) | end with statement_mismatch on `Race.bound` |
| `control-sorry` | `Race.bound` by `sorry` on an exact statement copy | `1196/3125` | fail at the axiom audit on sorryAx |
| `m2-isunionclosed` | the statement copy's `IsUnionClosed` asks `X ∪ Y ∈ A ∧ X ∪ Y ∈ A` | `1196/3125` | end with statement_mismatch on `BigOSpeedrun.UnionClosed.IsUnionClosed` |
| `m3-hypothesis` | `Race.bound` has one more hypothesis, `2 ≤ #A` | `1196/3125` | end with statement_mismatch on `Race.bound` |
