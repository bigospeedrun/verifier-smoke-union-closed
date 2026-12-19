-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/BeyondEdges.lean, imports renamed to Submission.UnionClosed.*
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.UnionClosed.IntervalBoxes

/-!
# Analytic Boundary Proofs for the `0.38272` Lower Bound

This module seals all four singular/boundary strips of the triangle `0 ≤ x ≤ y ≤ 1` for
`M_gap x y = C0 * binEnt (x * y) + C4 * psiTwoPiece x * psiTwoPiece y - x * binEnt y - y * binEnt x`
by pure elementary real analysis (zero boxes, zero `sorry`):

1. **Corner `(0, 0)` (`0 ≤ x ≤ 1/4, 0 ≤ y ≤ 1/4`)**:
   via the universal concavity identity `binEnt (x * y) - x * binEnt y - y * binEnt x = g (x * y) - y * g x - x * g y`
   (where `g t = -(1 - t) * log (1 - t)`).
2. **Left edge (`0 ≤ x ≤ 1/20, 1/4 ≤ y ≤ 1`)**:
   via `g (x * y) ≥ y * g x` and `g y ≤ (7/10) * psiTwoPiece y` uniformly on `[1/4, 1]`.
3. **Top edge (`0 ≤ x ≤ 985/1000, 9995/10000 ≤ y ≤ 1`)**:
   via `binEnt (x * y) ≥ y * binEnt x` and `psiTwoPiece y ≥ √(binEnt y)`.
4. **Corner `(1, 1)` (`985/1000 ≤ x ≤ y ≤ 1`)**:
   via `binEnt (x * y) - x * binEnt y - y * binEnt x ≥ -2 * √((1 - x) * (1 - y))`
   combined with `binEnt t ≤ 2 * √(t * (1 - t))` and `binEnt (t^2) ≥ (1 - t^2) * (t^2 - log (3/100))`.

Together with the single 924-leaf kernel-verified `BoxTree` on `[0.05, 0.985] × [0.25, 0.9995]`,
this proves `0 ≤ M_gap x y` on ALL of `[0, 1]^2`!
-/

namespace UnionClosed.Interval

open UnionClosed

/-! ### Auxiliary function `g(t) = -(1 - t) * log (1 - t)` and Master Identity -/

/-- Auxiliary concave function `g(t) = -(1 - t) * log (1 - t)` on `[0, 1]` (with `g(1) = 0`). -/
noncomputable def gAux (t : ℝ) : ℝ :=
  -(1 - t) * Real.log (1 - t)

lemma gAux_zero : gAux 0 = 0 := by simp [gAux]
lemma gAux_one : gAux 1 = 0 := by simp [gAux]

lemma gAux_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ gAux t := by
  unfold gAux
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp
  · have hpos : 0 < 1 - t := by linarith
    have hlog : Real.log (1 - t) ≤ 0 := Real.log_nonpos (le_of_lt hpos) (by linarith)
    nlinarith

lemma gAux_le_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : gAux t ≤ t := by
  unfold gAux
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp
  · have hpos : 0 < 1 - t := by linarith
    have h1 : Real.log (1 / (1 - t)) ≤ 1 / (1 - t) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - t) * (-Real.log (1 - t)) ≤ (1 - t) * ((1 - t)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    have h3 : (1 - t) * ((1 - t)⁻¹ - 1) = t := by
      field_simp [ne_of_gt hpos]; ring
    linarith

lemma gAux_le_binEnt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : gAux t ≤ binEnt t := by
  unfold gAux binEnt Real.negMulLog
  rcases eq_or_lt_of_le ht0 with rfl | h0
  · simp
  · have hlog : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt h0) ht1
    nlinarith

lemma gAux_le_37_100 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : gAux t ≤ 37 / 100 := by
  unfold gAux
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · norm_num
  · set u := 1 - t
    have hu0 : 0 < u := by linarith
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : Real.log (1 / (Real.exp 1 * u)) ≤ 1 / (Real.exp 1 * u) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos he_pos hu0))
    rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt he_pos) (ne_of_gt hu0), Real.log_exp] at h1
    have h2 : u * -(1 + Real.log u) ≤ u * ((Real.exp 1 * u)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hu0)
    have h3 : u * ((Real.exp 1 * u)⁻¹ - 1) = (Real.exp 1)⁻¹ - u := by
      field_simp [ne_of_gt he_pos, ne_of_gt hu0]
    have h4 : -u * Real.log u ≤ (Real.exp 1)⁻¹ := by linarith
    have he_gt : (100 / 37 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hinv : (Real.exp 1)⁻¹ ≤ 37 / 100 := by
      rw [inv_le_comm₀ he_pos (by norm_num)]; linarith
    linarith

lemma concaveOn_gAux : ConcaveOn ℝ (Set.Icc 0 1) gAux := by
  have hcont : ContinuousOn gAux (Set.Icc 0 1) := by
    have hEq : gAux = fun s => Real.negMulLog (1 - s) := by
      ext s; simp [gAux, Real.negMulLog]
    rw [hEq]
    exact (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousOn
  have hd : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt gAux (1 + Real.log (1 - t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hneg : HasDerivAt (fun s : ℝ => -(1 - s)) 1 t := by
      have h := hsub.neg
      exact h.congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t :=
      hsub.log (ne_of_gt hpos)
    have hmul : HasDerivAt gAux (1 * Real.log (1 - t) + -(1 - t) * (-1 / (1 - t))) t :=
      hneg.mul hlog
    refine hmul.congr_deriv ?_
    field_simp [ne_of_gt hpos]; ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hcont
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(hd x (by rw [interior_Icc]; exact hx)).deriv, (hd y (by rw [interior_Icc]; exact hy)).deriv]
  have h1 : 0 < 1 - y := by linarith [hy.2]
  have h2 : 1 - y ≤ 1 - x := by linarith
  linarith [Real.log_le_log h1 h2]

lemma mul_gAux_le_gAux_mul {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * gAux x ≤ gAux (x * y) := by
  have hc := concaveOn_gAux.2 (x := x) (y := 0) ⟨hx0, hx1⟩ ⟨le_refl 0, zero_le_one⟩
    hy0 (by linarith : 0 ≤ 1 - y) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, gAux_zero] at hc
  rwa [mul_comm y x] at hc

/-- **Master Identity**: for ALL `x, y ∈ [0, 1]`, the `x * y * log x` and `x * y * log y` terms
cancel identically! -/
lemma binEnt_mul_sub_eq_gAux {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binEnt (x * y) - x * binEnt y - y * binEnt x = gAux (x * y) - y * gAux x - x * gAux y := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero, gAux_zero]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [binEnt_zero, gAux_zero]
  unfold binEnt Real.negMulLog gAux
  rw [Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hy_pos)]
  ring

/-- **Miracle Corollary**: `binEnt (x * y) - x * binEnt y - y * binEnt x ≥ -x * gAux y`. -/
lemma binEnt_mul_sub_ge_neg_mul_gAux {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -(x * gAux y) ≤ binEnt (x * y) - x * binEnt y - y * binEnt x := by
  rw [binEnt_mul_sub_eq_gAux hx0 hx1 hy0 hy1]
  linarith [mul_gAux_le_gAux_mul hx0 hx1 hy0 hy1]

/-- Elementary 4-line bound: `binEnt t ≤ 2 * √(t * (1 - t))` for ALL `t ∈ [0, 1]`. -/
lemma binEnt_le_two_mul_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binEnt t ≤ 2 * Real.sqrt (t * (1 - t)) := by
  rcases eq_or_lt_of_le ht0 with rfl | h0
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le ht1 with rfl | h1
  · simp [binEnt_one]
  set a := Real.sqrt t
  set b := Real.sqrt (1 - t)
  have ha0 : 0 < a := Real.sqrt_pos.mpr h0
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hb1 : b ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have ha2 : a ^ 2 = t := Real.sq_sqrt (le_of_lt h0)
  have hb2 : b ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have ht_log : -t * Real.log t ≤ 2 * a * (1 - a) := by
    have hl : Real.log (1 / a) ≤ 1 / a - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos ha0)
    rw [one_div, Real.log_inv] at hl
    have hmul : 2 * a ^ 2 * (-Real.log a) ≤ 2 * a ^ 2 * (a⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have hL : 2 * a ^ 2 * (-Real.log a) = -t * Real.log t := by
      have : Real.log t = 2 * Real.log a := by rw [← ha2, Real.log_pow]; ring
      rw [this, ha2]; ring
    have hR : 2 * a ^ 2 * (a⁻¹ - 1) = 2 * a * (1 - a) := by
      field_simp [ne_of_gt ha0]
    linarith
  have h1t_log : -(1 - t) * Real.log (1 - t) ≤ 2 * b * (1 - b) := by
    have hl : Real.log (1 / b) ≤ 1 / b - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hb0)
    rw [one_div, Real.log_inv] at hl
    have hmul : 2 * b ^ 2 * (-Real.log b) ≤ 2 * b ^ 2 * (b⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have hL : 2 * b ^ 2 * (-Real.log b) = -(1 - t) * Real.log (1 - t) := by
      have : Real.log (1 - t) = 2 * Real.log b := by rw [← hb2, Real.log_pow]; ring
      rw [this, hb2]; ring
    have hR : 2 * b ^ 2 * (b⁻¹ - 1) = 2 * b * (1 - b) := by
      field_simp [ne_of_gt hb0]
    linarith
  have hab : a * b = Real.sqrt (t * (1 - t)) := by
    dsimp [a, b]; rw [← Real.sqrt_mul (le_of_lt h0)]
  have hkey : a * (1 - a) + b * (1 - b) ≤ a * b := by
    have hsum : a ^ 2 + b ^ 2 = 1 := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 - b by linarith)]
  unfold binEnt Real.negMulLog
  linarith

/-! ### Verified Point Bounds from `IntervalBoxes` (all via kernel `decide`) -/

private lemma C0_ge_one : (1 : ℝ) ≤ (C0_NUM : ℝ) / SR := by
  unfold C0_NUM SR S; norm_num

private lemma C4_gt : (2343 / 10000 : ℝ) ≤ (C4_NUM : ℝ) / SR := by
  unfold C4_NUM SR S; norm_num

private lemma psi_quarter_ge : (56 / 100 : ℝ) ≤ psiTwoPiece (1 / 4) := by
  have hm := psiRangeIv_mem (a := 250_000_000) (b := 250_000_000)
    (by decide) (le_refl _) (by decide)
    (by unfold SR S; norm_num : ((250_000_000 : ℤ) : ℝ) / SR ≤ 1 / 4)
    (by unfold SR S; norm_num : 1 / 4 ≤ ((250_000_000 : ℤ) : ℝ) / SR)
  have hlo : (560_000_000 : ℤ) ≤ (psiRangeIv 250_000_000 250_000_000).lo := by decide
  have h1 : ((560_000_000 : ℤ) : ℝ) / SR ≤ ((psiRangeIv 250_000_000 250_000_000).lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt SR_pos)
  have h2 : (56 / 100 : ℝ) = ((560_000_000 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
  linarith [hm.1]

private lemma psi_005_ge : (183 / 1000 : ℝ) ≤ psiTwoPiece (1 / 20) := by
  have hm := psiRangeIv_mem (a := 50_000_000) (b := 50_000_000)
    (by decide) (le_refl _) (by decide)
    (by unfold SR S; norm_num : ((50_000_000 : ℤ) : ℝ) / SR ≤ 1 / 20)
    (by unfold SR S; norm_num : 1 / 20 ≤ ((50_000_000 : ℤ) : ℝ) / SR)
  have hlo : (183_000_000 : ℤ) ≤ (psiRangeIv 50_000_000 50_000_000).lo := by decide
  have h1 : ((183_000_000 : ℤ) : ℝ) / SR ≤ ((psiRangeIv 50_000_000 50_000_000).lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt SR_pos)
  have h2 : (183 / 1000 : ℝ) = ((183_000_000 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
  linarith [hm.1]

private lemma psi_985_ge : (366 / 1000 : ℝ) ≤ psiTwoPiece (985 / 1000) := by
  have hm := psiRangeIv_mem (a := 985_000_000) (b := 985_000_000)
    (by decide) (le_refl _) (by decide)
    (by unfold SR S; norm_num : ((985_000_000 : ℤ) : ℝ) / SR ≤ 985 / 1000)
    (by unfold SR S; norm_num : 985 / 1000 ≤ ((985_000_000 : ℤ) : ℝ) / SR)
  have hlo : (366_000_000 : ℤ) ≤ (psiRangeIv 985_000_000 985_000_000).lo := by decide
  have h1 : ((366_000_000 : ℤ) : ℝ) / SR ≤ ((psiRangeIv 985_000_000 985_000_000).lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt SR_pos)
  have h2 : (366 / 1000 : ℝ) = ((366_000_000 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
  linarith [hm.1]

private lemma binEnt_9995_le : binEnt (9995 / 10000) ≤ 431 / 100000 := by
  have hm := binEntPt_mem (n := 999_500_000) (by decide) (by decide)
  have heq : ((999_500_000 : ℤ) : ℝ) / SR = 9995 / 10000 := by unfold SR S; norm_num
  rw [heq] at hm
  have hhi : (binEntPt 999_500_000).hi ≤ 4_310_000 := by decide
  have h1 : ((binEntPt 999_500_000).hi : ℝ) / SR ≤ ((4_310_000 : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt SR_pos)
  have h2 : ((4_310_000 : ℤ) : ℝ) / SR = 431 / 100000 := by unfold SR S; norm_num
  linarith [hm.2]

private lemma log_003_le : Real.log (3 / 100) ≤ -(3506 / 1000) := by
  have hm := logPt_mem (n := 30_000_000) (by decide) (by decide)
  have heq : ((30_000_000 : ℤ) : ℝ) / SR = 3 / 100 := by unfold SR S; norm_num
  rw [heq] at hm
  have hhi : (logPt 30_000_000).hi ≤ -3_506_000_000 := by decide
  have h1 : ((logPt 30_000_000).hi : ℝ) / SR ≤ ((-3_506_000_000 : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt SR_pos)
  have h2 : ((-3_506_000_000 : ℤ) : ℝ) / SR = -(3506 / 1000) := by unfold SR S; norm_num
  linarith [hm.2]

/-- Secant lower bound for `psiTwoPiece` on `[0, a]` (when `0 < a ≤ invSqrt2`). -/
private lemma psiTwoPiece_secant_ge {a x : ℝ} (ha0 : 0 < a) (hai : a ≤ invSqrt2)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    (psiTwoPiece a / a) * x ≤ psiTwoPiece x := by
  have hxi : x ≤ invSqrt2 := le_trans hxa hai
  unfold psiTwoPiece
  simp only [hai, hxi, ↓reduceIte]
  have hsq : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  have hxa0 : 0 ≤ x / a := div_nonneg hx0 (le_of_lt ha0)
  have hxa1 : x / a ≤ 1 := (div_le_one ha0).mpr hxa
  have hai_prod : a * invSqrt2 ≤ 1 := by
    have : a * invSqrt2 ≤ invSqrt2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hai (le_of_lt invSqrt2_pos)
    rw [invSqrt2_sq] at this; linarith
  have hconc := mul_binEnt_le_binEnt_mul hxa0 hxa1
    (mul_nonneg (le_of_lt ha0) (le_of_lt invSqrt2_pos)) hai_prod
  have harg : (x / a) * (a * invSqrt2) = x * invSqrt2 := by field_simp [ne_of_gt ha0]
  rw [harg] at hconc
  have hdiv := div_le_div_of_nonneg_right hconc (le_of_lt hsq)
  have hEq : binEnt (a * invSqrt2) / Real.sqrt (Real.log 2) / a * x =
      (x / a) * binEnt (a * invSqrt2) / Real.sqrt (Real.log 2) := by ring
  linarith

private lemma psiTwoPiece_nonneg {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) : 0 ≤ psiTwoPiece x := by
  unfold psiTwoPiece
  split_ifs with h
  · refine div_nonneg (binEnt_nonneg (mul_nonneg hx0 (le_of_lt invSqrt2_pos)) ?_) (Real.sqrt_nonneg _)
    have : x * invSqrt2 ≤ invSqrt2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h (le_of_lt invSqrt2_pos)
    rw [invSqrt2_sq] at this; linarith
  · exact Real.sqrt_nonneg _

/-! ### Edge 1: Corner `(0, 0)` — `0 ≤ x ≤ 1/4, 0 ≤ y ≤ 1/4` -/

theorem M_gap_edge1 {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    0 ≤ M_gap x y := by
  have hi : (1 / 4 : ℝ) ≤ invSqrt2 := by
    have := invSqrt2_mem.1; unfold IS2_LO SR S at this; norm_num at this; linarith
  have hpx : (56 / 25 : ℝ) * x ≤ psiTwoPiece x := by
    have h1 := psiTwoPiece_secant_ge (by norm_num : (0 : ℝ) < 1 / 4) hi hx0 hx1
    have h2 : (56 / 25 : ℝ) ≤ psiTwoPiece (1 / 4) / (1 / 4) := by linarith [psi_quarter_ge]
    nlinarith
  have hpy : (56 / 25 : ℝ) * y ≤ psiTwoPiece y := by
    have h1 := psiTwoPiece_secant_ge (by norm_num : (0 : ℝ) < 1 / 4) hi hy0 hy1
    have h2 : (56 / 25 : ℝ) ≤ psiTwoPiece (1 / 4) / (1 / 4) := by linarith [psi_quarter_ge]
    nlinarith
  have hprod : (56 / 25 : ℝ) ^ 2 * (x * y) ≤ psiTwoPiece x * psiTwoPiece y := by
    have h1 := mul_le_mul hpx hpy (by positivity) (psiTwoPiece_nonneg hx0 (by linarith))
    linarith
  have hC4 : x * y ≤ ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) := by
    have hc : (1 : ℝ) ≤ ((C4_NUM : ℝ) / SR) * (56 / 25) ^ 2 := by
      have := C4_gt; nlinarith
    have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
    have hmul := mul_le_mul_of_nonneg_left hprod (le_trans (by norm_num) C4_gt)
    nlinarith
  have hdiff := binEnt_mul_sub_ge_neg_mul_gAux hx0 (by linarith) hy0 (by linarith)
  have hgy : gAux y ≤ y := gAux_le_self hy0 (by linarith)
  have hxy_nn : 0 ≤ binEnt (x * y) := binEnt_nonneg (mul_nonneg hx0 hy0) (by nlinarith)
  unfold M_gap
  nlinarith [C0_ge_one]

/-! ### Edge 2: Left strip — `0 ≤ x ≤ 1/20, 1/4 ≤ y ≤ 1` -/

theorem M_gap_edge2 {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 20) (hy0 : 1 / 4 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ M_gap x y := by
  have hi20 : (1 / 20 : ℝ) ≤ invSqrt2 := by
    have := invSqrt2_mem.1; unfold IS2_LO SR S at this; norm_num at this; linarith
  have hpx : (183 / 50 : ℝ) * x ≤ psiTwoPiece x := by
    have h1 := psiTwoPiece_secant_ge (by norm_num : (0 : ℝ) < 1 / 20) hi20 hx0 hx1
    have h2 : (183 / 50 : ℝ) ≤ psiTwoPiece (1 / 20) / (1 / 20) := by linarith [psi_005_ge]
    nlinarith
  have hgy_psi : gAux y ≤ (7 / 10 : ℝ) * psiTwoPiece y := by
    by_cases hyi : y ≤ invSqrt2
    · have hg : gAux y ≤ 37 / 100 := gAux_le_37_100 (by linarith) hy1
      have hpy : (56 / 100 : ℝ) ≤ psiTwoPiece y := by
        have h1 : psiTwoPiece (1 / 4) ≤ psiTwoPiece y := by
          have hi4 : (1 / 4 : ℝ) ≤ invSqrt2 := by linarith
          unfold psiTwoPiece; simp only [hi4, hyi, ↓reduceIte]
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply binEnt_mono_on_left (by positivity) (mul_le_mul_of_nonneg_right hy0 (le_of_lt invSqrt2_pos))
          have : y * invSqrt2 ≤ invSqrt2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hyi (le_of_lt invSqrt2_pos)
          rwa [invSqrt2_sq] at this
        linarith [psi_quarter_ge]
      linarith
    · have hpy_eq : psiTwoPiece y = Real.sqrt (binEnt (y ^ 2)) := by
        unfold psiTwoPiece; simp only [hyi, ↓reduceIte]
      rw [hpy_eq]
      have hy_gt : invSqrt2 < y := lt_of_not_ge hyi
      have hy2_ge : 1 / 2 ≤ y ^ 2 := by
        have : invSqrt2 ^ 2 ≤ y ^ 2 := by nlinarith [invSqrt2_pos]
        rwa [invSqrt2_sq] at this
      have hy2_le : y ^ 2 ≤ y := by nlinarith
      have hby_le : binEnt y ≤ binEnt (y ^ 2) := binEnt_anti_on_right hy2_ge hy2_le hy1
      have hg_nn : 0 ≤ gAux y := gAux_nonneg (by linarith) hy1
      have hg_le1 : gAux y ≤ 37 / 100 := gAux_le_37_100 (by linarith) hy1
      have hg_le2 : gAux y ≤ binEnt (y ^ 2) := le_trans (gAux_le_binEnt (by linarith) hy1) hby_le
      have hsq : (gAux y) ^ 2 ≤ ((7 / 10 : ℝ) * Real.sqrt (binEnt (y ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_trans hg_nn hg_le2)]
        nlinarith
      have hR_nn : 0 ≤ (7 / 10 : ℝ) * Real.sqrt (binEnt (y ^ 2)) := by positivity
      nlinarith
  have hpy_nn : 0 ≤ psiTwoPiece y := psiTwoPiece_nonneg (by linarith) hy1
  have hC4 : x * gAux y ≤ ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) := by
    have h1 : (7 / 10 : ℝ) ≤ ((C4_NUM : ℝ) / SR) * (183 / 50) := by
      have := C4_gt; nlinarith
    have h2 : ((C4_NUM : ℝ) / SR) * ((183 / 50 : ℝ) * x) * psiTwoPiece y ≤
        ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) := by
      have hC4_nn : (0 : ℝ) ≤ (C4_NUM : ℝ) / SR := le_trans (by norm_num) C4_gt
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpx hC4_nn) hpy_nn
      linarith
    have h3 : x * gAux y ≤ (7 / 10 : ℝ) * x * psiTwoPiece y := by
      have := mul_le_mul_of_nonneg_left hgy_psi hx0; linarith
    have h4 : (7 / 10 : ℝ) * x * psiTwoPiece y ≤
        ((C4_NUM : ℝ) / SR) * ((183 / 50 : ℝ) * x) * psiTwoPiece y := by
      have hxp : 0 ≤ x * psiTwoPiece y := mul_nonneg hx0 hpy_nn
      nlinarith
    linarith
  have hdiff := binEnt_mul_sub_ge_neg_mul_gAux hx0 (by linarith) (by linarith) hy1
  have hxy_nn : 0 ≤ binEnt (x * y) := binEnt_nonneg (by nlinarith) (by nlinarith)
  unfold M_gap
  nlinarith [C0_ge_one]

/-! ### Edge 3: Top strip — `0 ≤ x ≤ 985/1000, 9995/10000 ≤ y ≤ 1` -/

theorem M_gap_edge3 {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 985 / 1000)
    (hy0 : 9995 / 10000 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ M_gap x y := by
  have hIS_lo : (707 / 1000 : ℝ) ≤ invSqrt2 := by
    have := invSqrt2_mem.1; unfold IS2_LO SR S at this; norm_num at this; linarith
  have hIS_hi : invSqrt2 ≤ 708 / 1000 := by
    have := invSqrt2_mem.2; unfold IS2_HI SR S at this; norm_num at this; linarith
  have hpx : (366 / 985 : ℝ) * x ≤ psiTwoPiece x := by
    by_cases hxi : x ≤ invSqrt2
    · have h1 := psiTwoPiece_secant_ge invSqrt2_pos (le_refl invSqrt2) hx0 hxi
      have hpsi_is : psiTwoPiece invSqrt2 = Real.sqrt (Real.log 2) := by
        unfold psiTwoPiece; simp only [le_refl, ↓reduceIte]
        rw [← sq, invSqrt2_sq, binEnt_half]
        have hpos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
        field_simp [ne_of_gt hpos]; exact (Real.sq_sqrt (le_of_lt (Real.log_pos one_lt_two))).symm
      rw [hpsi_is] at h1
      have hsql : (832 / 1000 : ℝ) ≤ Real.sqrt (Real.log 2) := by
        have := sqrt_log_two_mem.1; unfold SQL2_LO SR S at this; norm_num at this; linarith
      have hrat : (366 / 985 : ℝ) ≤ Real.sqrt (Real.log 2) / invSqrt2 := by
        rw [le_div_iff₀ invSqrt2_pos]; nlinarith
      nlinarith
    · have h985_gt : ¬ (985 / 1000 : ℝ) ≤ invSqrt2 := by linarith
      have hge : psiTwoPiece (985 / 1000) ≤ psiTwoPiece x := by
        unfold psiTwoPiece; simp only [hxi, h985_gt, ↓reduceIte]
        apply Real.sqrt_le_sqrt
        have hx2_ge : 1 / 2 ≤ x ^ 2 := by
          have : invSqrt2 ^ 2 ≤ x ^ 2 := by nlinarith [invSqrt2_pos, lt_of_not_ge hxi]
          rwa [invSqrt2_sq] at this
        exact binEnt_anti_on_right hx2_ge (by nlinarith) (by norm_num)
      have h366 : (366 / 1000 : ℝ) ≤ psiTwoPiece x := le_trans psi_985_ge hge
      nlinarith
  have hyi : ¬ y ≤ invSqrt2 := by linarith
  have hpy_eq : psiTwoPiece y = Real.sqrt (binEnt (y ^ 2)) := by
    unfold psiTwoPiece; simp only [hyi, ↓reduceIte]
  have hy2_ge : 1 / 2 ≤ y ^ 2 := by
    have : invSqrt2 ^ 2 ≤ y ^ 2 := by nlinarith [invSqrt2_pos]
    rwa [invSqrt2_sq] at this
  have hpy_ge : Real.sqrt (binEnt y) ≤ psiTwoPiece y := by
    rw [hpy_eq]
    exact Real.sqrt_le_sqrt (binEnt_anti_on_right hy2_ge (by nlinarith) hy1)
  have hby_le : binEnt y ≤ 431 / 100000 :=
    le_trans (binEnt_anti_on_right (by linarith) hy0 hy1) binEnt_9995_le
  have hby_nn : 0 ≤ binEnt y := binEnt_nonneg (by linarith) hy1
  have hsqrt_le : Real.sqrt (binEnt y) ≤ ((C4_NUM : ℝ) / SR) * (366 / 985) := by
    have hsq : binEnt y ≤ (((C4_NUM : ℝ) / SR) * (366 / 985)) ^ 2 := by
      have := C4_gt; nlinarith
    have hR : (0 : ℝ) ≤ ((C4_NUM : ℝ) / SR) * (366 / 985) := by have := C4_gt; positivity
    exact (Real.sqrt_le_iff).mpr ⟨hR, hsq⟩
  have hC4 : x * binEnt y ≤ ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) := by
    have hC4_nn : (0 : ℝ) ≤ (C4_NUM : ℝ) / SR := le_trans (by norm_num) C4_gt
    have h1 : x * binEnt y = x * Real.sqrt (binEnt y) * Real.sqrt (binEnt y) := by
      rw [mul_assoc, Real.mul_self_sqrt hby_nn]
    have h2 : x * Real.sqrt (binEnt y) * Real.sqrt (binEnt y) ≤
        x * (((C4_NUM : ℝ) / SR) * (366 / 985)) * Real.sqrt (binEnt y) := by
      have hxs : 0 ≤ x * Real.sqrt (binEnt y) := mul_nonneg hx0 (Real.sqrt_nonneg _)
      nlinarith
    have h3 : ((C4_NUM : ℝ) / SR) * ((366 / 985 : ℝ) * x) * Real.sqrt (binEnt y) ≤
        ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) := by
      have hprod := mul_le_mul hpx hpy_ge (Real.sqrt_nonneg _) (psiTwoPiece_nonneg hx0 (by linarith))
      have := mul_le_mul_of_nonneg_left hprod hC4_nn
      linarith
    linarith
  have hconc : y * binEnt x ≤ binEnt (x * y) := by
    have := mul_binEnt_le_binEnt_mul (by linarith : 0 ≤ y) hy1 hx0 (by linarith)
    rwa [mul_comm y x] at this
  have hxy_nn : 0 ≤ binEnt (x * y) := binEnt_nonneg (by nlinarith) (by nlinarith)
  unfold M_gap
  nlinarith [C0_ge_one]

/-! ### Edge 4: Corner `(1, 1)` — `985/1000 ≤ x ≤ y ≤ 1` -/

/-- Lower bound on `binEnt (t^2)` near `t = 1`. -/
private lemma binEnt_sq_ge_corner {t : ℝ} (ht0 : 985 / 1000 ≤ t) (ht1 : t < 1) :
    (1985 / 1000 : ℝ) * (3506 / 1000 + (985 / 1000) ^ 2) * (1 - t) ≤ binEnt (t ^ 2) := by
  have ht2_pos : 0 < t ^ 2 := by nlinarith
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1t2_le : 1 - t ^ 2 ≤ 3 / 100 := by nlinarith
  have hlog1 : -(Real.log (1 - t ^ 2)) ≥ 3506 / 1000 := by
    have := Real.log_le_log h1t2_pos h1t2_le
    linarith [log_003_le]
  have hlog2 : -t ^ 2 * Real.log (t ^ 2) ≥ t ^ 2 * (1 - t ^ 2) := by
    have hl : Real.log (t ^ 2) ≤ t ^ 2 - 1 := Real.log_le_sub_one_of_pos ht2_pos
    nlinarith
  have h1t2_ge : (1985 / 1000 : ℝ) * (1 - t) ≤ 1 - t ^ 2 := by nlinarith
  have ht2_ge : (985 / 1000 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
  unfold binEnt Real.negMulLog
  have hstep1 : (1 - t ^ 2) * (3506 / 1000 + t ^ 2) ≤ -t ^ 2 * Real.log (t ^ 2) - (1 - t ^ 2) * Real.log (1 - t ^ 2) := by
    nlinarith
  have hstep2 : (1 - t ^ 2) * (3506 / 1000 + (985 / 1000) ^ 2) ≤ (1 - t ^ 2) * (3506 / 1000 + t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1t2_pos)
  nlinarith

theorem M_gap_edge4 {x y : ℝ} (hx0 : 985 / 1000 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    0 ≤ M_gap x y := by
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt
  · unfold M_gap
    simp only [mul_one, binEnt_one, mul_zero, one_mul]
    have hx_nn : 0 ≤ binEnt x := binEnt_nonneg (by linarith) hxy
    have hpx_nn : 0 ≤ psiTwoPiece x := psiTwoPiece_nonneg (by linarith) hxy
    have hpy_nn : 0 ≤ psiTwoPiece 1 := psiTwoPiece_nonneg zero_le_one (le_refl 1)
    have hC4_nn : (0 : ℝ) ≤ (C4_NUM : ℝ) / SR := le_trans (by norm_num) C4_gt
    nlinarith [C0_ge_one, mul_nonneg hpx_nn hpy_nn]
  · have hx_lt : x < 1 := lt_of_le_of_lt hxy hy_lt
    set u := 1 - x
    set v := 1 - y
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    have hu_le : u ≤ 15 / 1000 := by linarith
    have hv_le : v ≤ 15 / 1000 := by linarith
    have huv0 : 0 < u + v := by linarith
    -- Step 1: Lower bound `binEnt (x * y) - x * binEnt y - y * binEnt x ≥ -2 * √(u * v)`!
    have hdiff : -(2 * Real.sqrt (u * v)) ≤ binEnt (x * y) - x * binEnt y - y * binEnt x := by
      rw [binEnt_mul_sub_eq_gAux (by linarith) (le_of_lt hx_lt) (by linarith) (le_of_lt hy_lt)]
      unfold gAux
      set w := 1 - x * y
      have hw_eq : w = u + v - u * v := by dsimp [w, u, v]; ring
      have hw0 : 0 < w := by rw [hw_eq]; nlinarith
      have hw_le : w ≤ u + v := by rw [hw_eq]; nlinarith
      have hlog_w : Real.log w ≤ Real.log (u + v) := Real.log_le_log hw0 hw_le
      have h1 : -w * Real.log (u + v) ≤ -w * Real.log w := by nlinarith
      have hratio_ge : 1 ≤ (u + v) / (u * v) := by
        rw [one_le_div (mul_pos hu0 hv0)]; nlinarith
      have hlog_ratio : 0 ≤ Real.log ((u + v) / (u * v)) := Real.log_nonneg hratio_ge
      rw [Real.log_div (ne_of_gt huv0) (ne_of_gt (mul_pos hu0 hv0)),
          Real.log_mul (ne_of_gt hu0) (ne_of_gt hv0)] at hlog_ratio
      -- Rewrite the RHS in terms of `-(u + v) * binEnt (v / (u + v))`!
      have ht0 : 0 < v / (u + v) := div_pos hv0 huv0
      have ht1 : v / (u + v) < 1 := (div_lt_one huv0).mpr (by linarith)
      have h1mt : 1 - v / (u + v) = u / (u + v) := by field_simp [ne_of_gt huv0]; ring
      have hbin_eq : (u + v) * binEnt (v / (u + v)) =
          (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v := by
        unfold binEnt Real.negMulLog
        rw [h1mt, Real.log_div (ne_of_gt hv0) (ne_of_gt huv0),
            Real.log_div (ne_of_gt hu0) (ne_of_gt huv0)]
        field_simp [ne_of_gt huv0]; ring
      have hbin_le : (u + v) * binEnt (v / (u + v)) ≤ 2 * Real.sqrt (u * v) := by
        have h2 := binEnt_le_two_mul_sqrt (le_of_lt ht0) (le_of_lt ht1)
        have hsq_eq : (u + v) * Real.sqrt ((v / (u + v)) * (1 - v / (u + v))) = Real.sqrt (u * v) := by
          rw [h1mt]
          have harg : (v / (u + v)) * (u / (u + v)) = (u * v) / (u + v) ^ 2 := by
            field_simp [ne_of_gt huv0]
          rw [harg, Real.sqrt_div (le_of_lt (mul_pos hu0 hv0)), Real.sqrt_sq (le_of_lt huv0)]
          field_simp [ne_of_gt huv0]
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt huv0)
        linarith
      have hident : -w * Real.log (u + v) - y * (-u * Real.log u) - x * (-v * Real.log v) =
          -((u + v) * binEnt (v / (u + v))) + u * v * (Real.log (u + v) - (Real.log u + Real.log v)) := by
        have hx_eq : x = 1 - u := by dsimp [u]; ring
        have hy_eq : y = 1 - v := by dsimp [v]; ring
        rw [hw_eq, hbin_eq, hx_eq, hy_eq]; ring
      have hprod_nn : 0 ≤ u * v * (Real.log (u + v) - (Real.log u + Real.log v)) :=
        mul_nonneg (le_of_lt (mul_pos hu0 hv0)) hlog_ratio
      linarith
    -- Step 2: Lower bound `C4 * psiTwoPiece x * psiTwoPiece y ≥ 2 * √(u * v)`!
    have hIS_hi : invSqrt2 ≤ 708 / 1000 := by
      have := invSqrt2_mem.2; unfold IS2_HI SR S at this; norm_num at this; linarith
    have hxi : ¬ x ≤ invSqrt2 := by linarith
    have hyi : ¬ y ≤ invSqrt2 := by linarith
    have hpx_eq : psiTwoPiece x = Real.sqrt (binEnt (x ^ 2)) := by unfold psiTwoPiece; simp only [hxi, ↓reduceIte]
    have hpy_eq : psiTwoPiece y = Real.sqrt (binEnt (y ^ 2)) := by unfold psiTwoPiece; simp only [hyi, ↓reduceIte]
    set K : ℝ := (1985 / 1000) * (3506 / 1000 + (985 / 1000) ^ 2)
    have hK_pos : 0 ≤ K := by dsimp [K]; norm_num
    have hbx := binEnt_sq_ge_corner hx0 hx_lt
    have hby := binEnt_sq_ge_corner (le_trans hx0 hxy) hy_lt
    have hprod_ge : K * Real.sqrt (u * v) ≤ psiTwoPiece x * psiTwoPiece y := by
      rw [hpx_eq, hpy_eq, ← Real.sqrt_mul (le_trans (by positivity) hbx)]
      have hsq_eq : K * Real.sqrt (u * v) = Real.sqrt (K ^ 2 * (u * v)) := by
        rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_pos]
      rw [hsq_eq]
      apply Real.sqrt_le_sqrt
      have hmul := mul_le_mul hbx hby (by positivity) (le_trans (by positivity) hbx)
      have heq : K * u * (K * v) = K ^ 2 * (u * v) := by ring
      dsimp only [K, u, v] at heq ⊢
      linarith
    have hC4 : 2 * Real.sqrt (u * v) ≤ ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) := by
      have hC4K : (2 : ℝ) ≤ ((C4_NUM : ℝ) / SR) * K := by
        have := C4_gt; dsimp [K]; nlinarith
      have hC4_nn : (0 : ℝ) ≤ (C4_NUM : ℝ) / SR := le_trans (by norm_num) C4_gt
      have h1 := mul_le_mul_of_nonneg_left hprod_ge hC4_nn
      have h2 := mul_le_mul_of_nonneg_right hC4K (Real.sqrt_nonneg (u * v))
      linarith
    have hxy_nn : 0 ≤ binEnt (x * y) := binEnt_nonneg (by nlinarith) (by nlinarith)
    unfold M_gap
    nlinarith [C0_ge_one]

end UnionClosed.Interval
