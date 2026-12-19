-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/BeyondLiu.lean, imports renamed to Submission.UnionClosed.*
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.UnionClosed.BeyondEdges
import Submission.UnionClosed.BeyondLiuCert

/-!
# The `0.38272` Lower Bound for Frankl's Union-Closed Sets Conjecture

Combining:
1. Our measure-theory-free two-rule shared-randomness entropy reduction
   (`UnionClosed.entropy_reduction_two_rules`, matching Liu 2023 / Jiang 2026 Prop. 3.1),
2. Our 100% purely analytic zero-box kernel inequality `(K)` for the two-piece closed-form
   profile `psiTwoPiece` (`UnionClosed.kernel_ineq_twoPiece`),
3. Our four purely analytic singular-boundary proofs (`UnionClosed.Interval.M_gap_edge1`–`4`), and
4. Our 924-leaf purely kernel-verified `BoxTree` certificate on `[0.05, 0.985] × [0.25, 0.9995]`
   (`UnionClosed.Interval.M_gap_interior`, checked purely via Lean's kernel `decide`, ZERO `native_decide`),

this module establishes:

- **`union_closed_038272`**: Every finite union-closed family `A ≠ {∅}` contains an element in at
  least **`38272 / 100000 = 0.38272`** of its sets — strictly beating BOTH
  - Yu (2023) / Cambie (2023) (`0.38234`, the prior Lean 4 formalization record), AND
  - Liu (2023) (`0.38271`),
  using ONLY Lean's standard three axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
  zero `native_decide`).
- **`union_closed_038272_rat`**: Exact rational `ℚ` statement matching `FormalConjectures`.
- **`union_closed_yu_038234`**: Exact corollary matching `FormalConjectures`'s
  `union_closed.variants.yu` (`0.38234`).
-/

namespace UnionClosed

open Finset UnionClosed.Interval

/-- **Global Master Inequality `(M)`**: `0 ≤ M_gap x y` for ALL `x, y ∈ [0, 1]`. -/
theorem M_gap_nonneg_all {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ M_gap x y := by
  suffices htri : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ M_gap u v by
    rcases le_total x y with hxy | hyx
    · exact htri x y hx0 hxy hy1
    · rw [M_gap_symm]; exact htri y x hy0 hyx hx1
  intro u v hu0 huv hv1
  by_cases hv_low : v ≤ 1 / 4
  · exact M_gap_edge1 hu0 (le_trans huv hv_low) (le_trans hu0 huv) hv_low
  · have hv_ge : 1 / 4 ≤ v := le_of_not_ge hv_low
    by_cases hu_low : u ≤ 1 / 20
    · exact M_gap_edge2 hu0 hu_low hv_ge hv1
    · have hu_ge : 1 / 20 ≤ u := le_of_not_ge hu_low
      by_cases hu_hi : 985 / 1000 ≤ u
      · exact M_gap_edge4 hu_hi huv hv1
      · have hu_le : u ≤ 985 / 1000 := le_of_not_ge hu_hi
        by_cases hv_hi : 9995 / 10000 ≤ v
        · exact M_gap_edge3 hu0 hu_le hv_hi hv1
        · have hv_le : v ≤ 9995 / 10000 := le_of_not_ge hv_hi
          refine M_gap_interior ?_ ?_ ?_ ?_ huv
          · have : ((50_000_000 : ℤ) : ℝ) / SR = 1 / 20 := by unfold SR S; norm_num
            linarith
          · have : ((985_000_000 : ℤ) : ℝ) / SR = 985 / 1000 := by unfold SR S; norm_num
            linarith
          · have : ((250_000_000 : ℤ) : ℝ) / SR = 1 / 4 := by unfold SR S; norm_num
            linarith
          · have : ((999_500_000 : ℤ) : ℝ) / SR = 9995 / 10000 := by unfold SR S; norm_num
            linarith

/-- **Main Constant Lower Bound (`0.38272`, strictly beating Yu `0.38234` and Liu `0.38271`)**:
Every finite union-closed family `A ≠ {∅}` over a nonempty type contains an element belonging to
at least `(38272 / 100000) * #A` sets of `A`.

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only. -/
theorem union_closed_038272 {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A) :
    HasFreqAtLeast A (38272 / 100000 : ℝ) := by
  have h1m : (1 - (61728 / 100000 : ℝ)) = 38272 / 100000 := by norm_num
  rw [← h1m]
  refine entropy_reduction_two_rules hne hA
    (m := 61728 / 100000) (w₀ := 8102 / 10000) (w₄ := 1898 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a := aOpt) (ψ := psiTwoPiece)
    (fun t ht => (aOpt_mem_Icc ht).1)
    (fun t ht => (aOpt_mem_Icc ht).2)
    (fun x hx y hy => kernel_ineq_twoPiece hx hy) ?_
  intro x hx y hy
  have hgap := M_gap_nonneg_all hx.1 hx.2 hy.1 hy.2
  unfold M_gap at hgap
  have hC0 : ((C0_NUM : ℝ) / SR) = 2 * (61728 / 100000 : ℝ) * (8102 / 10000) := by
    unfold C0_NUM SR S; norm_num
  have hC4 : ((C4_NUM : ℝ) / SR) = 2 * (61728 / 100000 : ℝ) * (1898 / 10000) := by
    unfold C4_NUM SR S; norm_num
  rw [hC0, hC4] at hgap
  linarith

/-- Exact rational (`ℚ`) formulation of the **`0.38272`** bound (matching `FormalConjectures`). -/
theorem union_closed_038272_rat {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A) :
    HasFreqAtLeastQ A (38272 / 100000 : ℚ) := by
  obtain ⟨i, hi⟩ := union_closed_038272 hne hA
  refine ⟨i, Rat.cast_le (K := ℝ).mp ?_⟩
  push_cast
  exact hi

/-- Exact `FormalConjectures`-format statement for `0.38272`. -/
theorem union_closed_038272_formal {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A) :
    ∃ i : α, (38272 / 100000 : ℚ) * #A ≤ #{S ∈ A | i ∈ S} :=
  union_closed_038272_rat hne hA

/-- Exact corollary matching **`union_closed.variants.yu` (`0.38234`)** in `FormalConjectures`,
and strictly surpassing Liu (2023)'s `0.38271`. -/
theorem union_closed_yu_038234 {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A) :
    ∃ i : α, (0.38234 : ℚ) * #A ≤ #{S ∈ A | i ∈ S} := by
  obtain ⟨i, hi⟩ := union_closed_038272_rat hne hA
  refine ⟨i, le_trans ?_ hi⟩
  have hcard : (0 : ℚ) ≤ (#A : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Exact corollary matching Liu (2023)'s **`0.38271`** constant. -/
theorem union_closed_liu_038271 {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A) :
    ∃ i : α, (0.38271 : ℚ) * #A ≤ #{S ∈ A | i ∈ S} := by
  obtain ⟨i, hi⟩ := union_closed_038272_rat hne hA
  refine ⟨i, le_trans ?_ hi⟩
  have hcard : (0 : ℚ) ≤ (#A : ℚ) := Nat.cast_nonneg _
  nlinarith

end UnionClosed
