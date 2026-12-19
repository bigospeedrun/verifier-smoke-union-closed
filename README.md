# Big O Speedrun verifier smoke: union-closed sets

This repository is a test fixture of the Big O Speedrun verifier (https://github.com/bigospeedrun/verifier), for the
board https://bigospeedrun.com/other/union-closed. It is not a submission and gives no row on the board.

## The proof is by hhmm-umr

All of the mathematics and all of the Lean proof here is the work of **hhmm-umr**, from
https://github.com/hhmm-umr/union-closed-lean at commit `14fbe6293e109b1c5dbff9781966aad99ae0993e`
(Apache License 2.0, see `LICENSE`). Their theorem `UnionClosed.union_closed_038272_formal` proves that every
union-closed family other than `{∅}` has an element in at least `0.38272` of its sets.

We use it under its license to test that the verifier route accepts a correct proof. The ten files under
`Submission/UnionClosed/` are their files `UnionClosed/*.lean` that `BeyondLiu.lean` needs. Each starts with one added
comment line, and its imports `UnionClosed.*` are renamed to `Submission.UnionClosed.*`. Nothing else is changed. See
`FIXTURE.md`.

## Our files

- `Submission/UnionClosedStatement.lean`: the verifier's trusted statement
  (`challenges/other-union-closed/Statement.lean`), byte for byte.
- `Submission.lean`: a short bridge from their theorem to the verifier's target `Race.bound` at `c = 1196/3125`
  (`= 38272/100000`).
- `FIXTURE.md`: the branches and what each run must show.
