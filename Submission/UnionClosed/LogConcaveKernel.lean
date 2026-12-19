-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/LogConcaveKernel.lean, imports renamed to Submission.UnionClosed.*
import Mathlib
import Submission.UnionClosed.DiscreteEntropy
import Submission.UnionClosed.SharedReduction

/-!
# Geometric Concavity of Binary Entropy & Purely Analytic Two-Piece Kernel Inequality `(K)`

We prove with ZERO computer assistance and ZERO `sorry`:

1. **`concaveOn_log_binEnt_exp`** (Jiang 2026 Lemma 6.1):
   The function `f(t) = Real.log (binEnt (Real.exp t))` is concave on `(-∞, 0)` (its derivative
   `q(e^t) = e^t h'(e^t) / h(e^t)` is strictly decreasing).
2. **Closed-form optimal coupling `aOpt` & two-piece profile `psiTwoPiece`**:
   - `aOpt x = 1` on `[0, 1/2]`, `√((1 - 2 x^2) / (2 x (1 - x)))` on `(1/2, 1/√2)`, `0` on `[1/√2, 1]`.
   - `psiTwoPiece x = binEnt (x / √2) / √(log 2)` on `[0, 1/√2]`, and `√(binEnt (x^2))` on `(1/√2, 1]`.
3. **`kernel_ineq_twoPiece`**:
   For ALL `x, y ∈ [0, 1]`,
   `psiTwoPiece x * psiTwoPiece y ≤ sharedKernel aOpt x y`.
   Proved 100% analytically across all regions (geometric concavity for `max(x, y) ≥ 1/√2`, and
   elementary inequalities `x / √2 ≤ kernelProb aOpt x y ≤ 1/2` for `x ≤ y ≤ 1/√2`).
4. **`psiTwoPiece_mul_div_ge_corner`**:
   For `0 < x ≤ c ≤ 1/√2` and `0 < y ≤ c ≤ 1/√2`,
   `psiTwoPiece c * psiTwoPiece c / binEnt (c^2) ≤ psiTwoPiece x * psiTwoPiece y / binEnt (x * y)`.
-/

open Finset

namespace UnionClosed

/-- Inverse square root of 2: `invSqrt2 = 1 / √2`. -/
noncomputable def invSqrt2 : ℝ := 1 / Real.sqrt 2

lemma invSqrt2_pos : 0 < invSqrt2 := by
  unfold invSqrt2; positivity

lemma invSqrt2_sq : invSqrt2 ^ 2 = 1 / 2 := by
  unfold invSqrt2
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

lemma half_lt_invSqrt2 : (1 / 2 : ℝ) < invSqrt2 := by
  have hsq : ((1 / 2 : ℝ)) ^ 2 < invSqrt2 ^ 2 := by
    rw [invSqrt2_sq]; norm_num
  nlinarith [invSqrt2_pos]

lemma invSqrt2_lt_one : invSqrt2 < 1 := by
  have hsq : invSqrt2 ^ 2 < 1 ^ 2 := by
    rw [invSqrt2_sq]; norm_num
  nlinarith [invSqrt2_pos]

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Part 1: Geometric Concavity of Binary Entropy (`t ↦ log (binEnt (exp t))`) -/

/-- Logarithmic derivative `q(x) = x * binEnt'(x) / binEnt x` on `(0, 1)`. -/
private noncomputable def qLogEnt (x : ℝ) : ℝ :=
  x * Real.log ((1 - x) / x) / binEnt x

/-- Derivative of `qLogEnt` on `(0, 1)` is strictly negative (`qLogEnt` is strictly decreasing!). -/
private lemma strictAntiOn_qLogEnt : StrictAntiOn qLogEnt (Set.Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt qLogEnt
        ((Real.log ((1 - x) / x) * (-Real.log (1 - x)) - binEnt x / (1 - x)) / (binEnt x) ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1xne : 1 - x ≠ 0 := ne_of_gt h1x
    have hb_pos : 0 < binEnt x := binEnt_pos hx.1 hx.2
    have hb_ne : binEnt x ≠ 0 := ne_of_gt hb_pos
    -- Derivative of `log ((1 - x) / x) = log (1 - x) - log x` is `-1/(1 - x) - 1/x = -1 / (x * (1 - x))`
    have hd_log : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / t)) (-1 / (x * (1 - x))) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hdiv : HasDerivAt (fun t : ℝ => (1 - t) / t) ((-1 * x - (1 - x) * 1) / x ^ 2) x :=
        hsub.div (hasDerivAt_id x) hx0
      have harg_ne : (1 - x) / x ≠ 0 := div_ne_zero h1xne hx0
      have hcomp := hdiv.log harg_ne
      convert hcomp using 1
      field_simp [hx0, h1xne]
      ring
    have hd_num : HasDerivAt (fun t : ℝ => t * Real.log ((1 - t) / t))
        (Real.log ((1 - x) / x) - 1 / (1 - x)) x := by
      have hm := (hasDerivAt_id x).mul hd_log
      have hfn : (id * fun t : ℝ => Real.log ((1 - t) / t)) =
          fun t : ℝ => t * Real.log ((1 - t) / t) := rfl
      rw [hfn] at hm
      convert hm using 1
      simp only [id_eq]
      field_simp [hx0, h1xne]
      ring
    have hd_q := hd_num.div (hasDerivAt_binEnt hx.1 hx.2) hb_ne
    have hfn_q : ((fun t : ℝ => t * Real.log ((1 - t) / t)) / binEnt) = qLogEnt := rfl
    rw [hfn_q] at hd_q
    -- Algebraic identity: `binEnt x - x * log ((1 - x) / x) = -log (1 - x)`!
    have hid : binEnt x - x * Real.log ((1 - x) / x) = -Real.log (1 - x) := by
      unfold binEnt Real.negMulLog
      rw [Real.log_div h1xne hx0]
      ring
    convert hd_q using 1
    have hnum_eq : (Real.log ((1 - x) / x) - 1 / (1 - x)) * binEnt x -
        x * Real.log ((1 - x) / x) * Real.log ((1 - x) / x) =
        Real.log ((1 - x) / x) * (binEnt x - x * Real.log ((1 - x) / x)) - binEnt x / (1 - x) := by
      ring
    rw [hnum_eq, hid]
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioo] at hx
  rw [(hderiv x hx).deriv]
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hb_pos : 0 < binEnt x := binEnt_pos hx.1 hx.2
  refine div_neg_of_neg_of_pos ?_ (pow_pos hb_pos 2)
  have hlog1x : Real.log (1 - x) < 0 := Real.log_neg h1x (by linarith [hx.1])
  have hl_pos : 0 < -Real.log (1 - x) := by linarith
  by_cases hhalf : 1 / 2 ≤ x
  · -- For `x ≥ 1/2`: `log ((1 - x)/x) ≤ 0`, so first term `≤ 0` and `-binEnt x / (1 - x) < 0`!
    have hratio : (1 - x) / x ≤ 1 := (div_le_one hx.1).mpr (by linarith)
    have hlog_le : Real.log ((1 - x) / x) ≤ 0 := Real.log_nonpos (div_nonneg (le_of_lt h1x) (le_of_lt hx.1)) hratio
    have h1 : Real.log ((1 - x) / x) * (-Real.log (1 - x)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlog_le (le_of_lt hl_pos)
    have h2 : 0 < binEnt x / (1 - x) := div_pos hb_pos h1x
    linarith
  · -- For `x < 1/2`: substitute `binEnt x = x * log ((1-x)/x) + (-log(1-x))`!
    have hratio : 1 < (1 - x) / x := (one_lt_div hx.1).mpr (by linarith)
    have hlog_pos : 0 < Real.log ((1 - x) / x) := Real.log_pos hratio
    have hid : binEnt x = x * Real.log ((1 - x) / x) + (-Real.log (1 - x)) := by
      unfold binEnt Real.negMulLog
      rw [Real.log_div (ne_of_gt h1x) (ne_of_gt hx.1)]
      ring
    -- Also `-log(1 - x) = log(1 / (1 - x)) ≤ 1/(1 - x) - 1 = x / (1 - x)`!
    have hbound : -Real.log (1 - x) ≤ x / (1 - x) := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
      rw [Real.log_inv] at hlog
      have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt h1x]; ring
      linarith
    have hrewrite : Real.log ((1 - x) / x) * (-Real.log (1 - x)) - binEnt x / (1 - x) =
        Real.log ((1 - x) / x) * (-Real.log (1 - x) - x / (1 - x)) - (-Real.log (1 - x)) / (1 - x) := by
      rw [hid]; field_simp [ne_of_gt h1x]; ring
    rw [hrewrite]
    have ht1 : Real.log ((1 - x) / x) * (-Real.log (1 - x) - x / (1 - x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlog_pos) (by linarith)
    have ht2 : 0 < (-Real.log (1 - x)) / (1 - x) := div_pos hl_pos h1x
    linarith

/-- The log-entropy function `logBinEntExp t = Real.log (binEnt (Real.exp t))` on `(-∞, 0)`. -/
noncomputable def logBinEntExp (t : ℝ) : ℝ :=
  Real.log (binEnt (Real.exp t))

lemma hasDerivAt_logBinEntExp {t : ℝ} (ht : t < 0) :
    HasDerivAt logBinEntExp (qLogEnt (Real.exp t)) t := by
  have he_pos : 0 < Real.exp t := Real.exp_pos t
  have he_lt1 : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
  have hb_ne : binEnt (Real.exp t) ≠ 0 := ne_of_gt (binEnt_pos he_pos he_lt1)
  have hd_h : HasDerivAt (fun s : ℝ => binEnt (Real.exp s))
      (Real.log ((1 - Real.exp t) / Real.exp t) * Real.exp t) t :=
    (hasDerivAt_binEnt he_pos he_lt1).comp t (Real.hasDerivAt_exp t)
  have hd := (Real.hasDerivAt_log hb_ne).comp t hd_h
  have hfn : (Real.log ∘ fun s : ℝ => binEnt (Real.exp s)) = logBinEntExp := rfl
  rw [hfn] at hd
  convert hd using 1
  unfold qLogEnt
  field_simp [hb_ne]

/-- **Geometric Concavity of Binary Entropy (Jiang 2026 Lemma 6.1)**:
`t ↦ Real.log (binEnt (Real.exp t))` is concave on `(-∞, 0)`. -/
theorem concaveOn_logBinEntExp : ConcaveOn ℝ (Set.Iio (0 : ℝ)) logBinEntExp := by
  have hanti : AntitoneOn (deriv logBinEntExp) (interior (Set.Iio (0 : ℝ))) := by
    intro a ha b hb hab
    rw [interior_Iio] at ha hb
    rw [(hasDerivAt_logBinEntExp ha).deriv, (hasDerivAt_logBinEntExp hb).deriv]
    exact strictAntiOn_qLogEnt.antitoneOn
      ⟨Real.exp_pos a, Real.exp_lt_one_iff.mpr ha⟩
      ⟨Real.exp_pos b, Real.exp_lt_one_iff.mpr hb⟩
      (Real.exp_le_exp.mpr hab)
  refine hanti.concaveOn_of_deriv (convex_Iio 0)
    (fun t ht => (hasDerivAt_logBinEntExp ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Iio] at ht
  exact (hasDerivAt_logBinEntExp ht).differentiableAt.differentiableWithinAt

/-- **Geometric-Mean Binary Entropy Inequality**:
`√(binEnt (x^2)) * √(binEnt (y^2)) ≤ binEnt (x * y)` for all `x, y ∈ [0, 1]`. -/
theorem sqrt_binEnt_sq_mul_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.sqrt (binEnt (x ^ 2)) * Real.sqrt (binEnt (y ^ 2)) ≤ binEnt (x * y) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hxlt1
  · simp; exact binEnt_nonneg hy0 hy1
  rcases eq_or_lt_of_le hy1 with rfl | hylt1
  · simp; exact binEnt_nonneg hx0 hx1
  let a := 2 * Real.log x
  let b := 2 * Real.log y
  have ha : a < 0 := by dsimp [a]; linarith [Real.log_neg hxpos hxlt1]
  have hb : b < 0 := by dsimp [b]; linarith [Real.log_neg hypos hylt1]
  have hconc := concaveOn_logBinEntExp.2 (x := a) (y := b) ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = Real.log (x * y) := by
    simp only [smul_eq_mul, a, b, Real.log_mul (ne_of_gt hxpos) (ne_of_gt hypos)]; ring
  have hexp_a : Real.exp a = x ^ 2 := by
    dsimp [a]; rw [two_mul, Real.exp_add, Real.exp_log hxpos, sq]
  have hexp_b : Real.exp b = y ^ 2 := by
    dsimp [b]; rw [two_mul, Real.exp_add, Real.exp_log hypos, sq]
  have hexp_mid : Real.exp (Real.log (x * y)) = x * y := Real.exp_log (mul_pos hxpos hypos)
  rw [hmid] at hconc
  simp only [logBinEntExp, hexp_a, hexp_b, hexp_mid, smul_eq_mul] at hconc
  -- Exponentiate: `sqrt (binEnt (x^2)) * sqrt (binEnt (y^2)) = exp ((log h(x^2) + log h(y^2)) / 2)`!
  have hbx2 : 0 < binEnt (x ^ 2) := binEnt_pos (pow_pos hxpos 2) (by nlinarith)
  have hby2 : 0 < binEnt (y ^ 2) := binEnt_pos (pow_pos hypos 2) (by nlinarith)
  have hbxy : 0 < binEnt (x * y) := binEnt_pos (mul_pos hxpos hypos) (by nlinarith)
  have hexp_le := Real.exp_le_exp.mpr hconc
  rw [Real.exp_log hbxy] at hexp_le
  have hLHS' : Real.exp (1 / 2 * Real.log (binEnt (x ^ 2)) + 1 / 2 * Real.log (binEnt (y ^ 2))) =
      Real.sqrt (binEnt (x ^ 2)) * Real.sqrt (binEnt (y ^ 2)) := by
    have h1 : 1 / 2 * Real.log (binEnt (x ^ 2)) = Real.log (Real.sqrt (binEnt (x ^ 2))) := by
      rw [Real.log_sqrt (le_of_lt hbx2)]; ring
    have h2 : 1 / 2 * Real.log (binEnt (y ^ 2)) = Real.log (Real.sqrt (binEnt (y ^ 2))) := by
      rw [Real.log_sqrt (le_of_lt hby2)]; ring
    rw [h1, h2, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hbx2),
      Real.exp_log (Real.sqrt_pos.mpr hby2)]
  linarith

/-- **Decreasing Secant Inequality for Concave `logBinEntExp`**:
for `a ≤ b ≤ d`, `a ≤ c ≤ d`, and `b + c = a + d` (all `< 0`),
`logBinEntExp a + logBinEntExp d ≤ logBinEntExp b + logBinEntExp c`. -/
lemma logBinEntExp_majorize {a b c d : ℝ}
    (ha : a < 0) (hd : d < 0) (hab : a ≤ b) (hbd : b ≤ d) (hsum : b + c = a + d) :
    logBinEntExp a + logBinEntExp d ≤ logBinEntExp b + logBinEntExp c := by
  rcases eq_or_lt_of_le (le_trans hab hbd) with rfl | had
  · have hba : b = a := le_antisymm hbd hab
    have hca : c = a := by linarith
    rw [hba, hca]
  · have hlen : 0 < d - a := by linarith
    let θ := (d - b) / (d - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hlen)
    have hθ1 : θ ≤ 1 := (div_le_one hlen).mpr (by linarith)
    have hb_eq : θ • a + (1 - θ) • d = b := by
      simp only [smul_eq_mul, θ]; field_simp [ne_of_gt hlen]; ring
    have hc_eq : (1 - θ) • a + θ • d = c := by
      simp only [smul_eq_mul, θ]; field_simp [ne_of_gt hlen]; nlinarith
    have h1 := concaveOn_logBinEntExp.2 (x := a) (y := d) ha hd hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
    have h2 := concaveOn_logBinEntExp.2 (x := a) (y := d) ha hd (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    rw [hb_eq] at h1; rw [hc_eq] at h2
    simp only [smul_eq_mul] at h1 h2
    linarith

/-- **Mixed-Region Analytic Inequality (`x ∈ [0, 1/√2], y ∈ [1/√2, 1]`)**:
`(binEnt (x / √2) / √(log 2)) * √(binEnt (y^2)) ≤ binEnt (x * y)`! -/
theorem twoPiece_mixed_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ invSqrt2) (hy : invSqrt2 ≤ y) (hy1 : y ≤ 1) :
    (binEnt (x * invSqrt2) / Real.sqrt (Real.log 2)) * Real.sqrt (binEnt (y ^ 2)) ≤
      binEnt (x * y) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  rcases eq_or_lt_of_le hy1 with rfl | hylt1
  · simp; exact binEnt_nonneg hx0 (le_trans hx (le_of_lt invSqrt2_lt_one))
  have hypos : 0 < y := lt_of_lt_of_le invSqrt2_pos hy
  have hxlt1 : x < 1 := lt_of_le_of_lt hx invSqrt2_lt_one
  -- Use concavity of `logBinEntExp` at `t₁ = log(x * invSqrt2) ≤ t₂ = log(x * y) ≤ t₃ = log(y^2)`
  -- and `t₀ = log(1/2) = 2 * log(invSqrt2)`:
  -- Notice `t₁ ≤ t₀ ≤ t₃` and `t₁ ≤ t₂ ≤ t₃`! Specifically:
  -- `2 * log(x * y) + log(1/2) = 2 * log(x * invSqrt2) + log(y^2)`? Wait:
  -- `2*(log x + log y) + 2*log(invSqrt2) = 2*(log x + log(invSqrt2)) + 2*log y` — YES!!
  -- Even better: `a = log(x * invSqrt2)`, `b = log(x * y)`, `c = log(1/2)`, `d = log(y^2)`:
  -- Check! `a ≤ b` (since `invSqrt2 ≤ y`), `b ≤ d` (since `x ≤ invSqrt2 ≤ y`!),
  -- `a ≤ c` (since `x ≤ invSqrt2 ⇒ x * invSqrt2 ≤ 1/2`), `c ≤ d` (since `invSqrt2 ≤ y ⇒ 1/2 ≤ y^2`)!
  -- Wait: we want `2 * g(b) + g(c) ≥ 2 * g(a) + g(d)`? No:
  -- `logBinEntExp (log(x*invSqrt2)) + (1/2) logBinEntExp (log(y^2)) ≤ logBinEntExp (log(x*y)) + (1/2) logBinEntExp (log(1/2))`!
  -- Rewrite as: `g(log(x*y)) - g(log(x*invSqrt2)) ≥ (1/2) * (g(log(y^2)) - g(log(1/2)))`!
  -- Equivalently, secant slope on `[log(x*invSqrt2), log(x*y)]` ≥ secant slope on `[log(1/2), log(y^2)]`!!
  -- Wait: `log(x*invSqrt2) ≤ log(1/2)` AND `log(x*y) ≤ log(y^2)` AND width of first interval is
  -- `log(y) - log(invSqrt2)`, while width of second interval is `2*(log(y) - log(invSqrt2))`!
  -- So apply `logBinEntExp_majorize`? Even cleaner: directly use `ConcaveOn.secant_mono` or 2 lines of `ConcaveOn`!
  let s := Real.log x
  let t := Real.log y
  let c := Real.log invSqrt2
  have hc_lt0 : c < 0 := Real.log_neg invSqrt2_pos invSqrt2_lt_one
  have hs_le_c : s ≤ c := Real.log_le_log hxpos hx
  have hc_le_t : c ≤ t := Real.log_le_log invSqrt2_pos hy
  have ht_lt0 : t < 0 := Real.log_neg hypos hylt1
  -- We prove: `logBinEntExp (s + c) + (1/2) * logBinEntExp (2*t) ≤ logBinEntExp (s + t) + (1/2) * logBinEntExp (2*c)`!
  have hlog_ineq :
      logBinEntExp (s + c) + (1 / 2) * logBinEntExp (2 * t) ≤
        logBinEntExp (s + t) + (1 / 2) * logBinEntExp (2 * c) := by
    rcases eq_or_lt_of_le hc_le_t with hct | hct
    · rw [hct]
    · rcases eq_or_lt_of_le hs_le_c with hsc | hsc
      · -- When `s = c` (`x = invSqrt2`), `s + c = 2*c` and `s + t = c + t = (1/2)*(2*c) + (1/2)*(2*t)`!
        rw [hsc]
        have h2c_lt : 2 * c < 0 := by linarith
        have h2t_lt : 2 * t < 0 := by linarith
        have hmid := concaveOn_logBinEntExp.2 (x := 2 * c) (y := 2 * t) h2c_lt h2t_lt
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have harg : (1 / 2 : ℝ) • (2 * c) + (1 / 2 : ℝ) • (2 * t) = c + t := by
          simp only [smul_eq_mul]; ring
        rw [harg] at hmid; simp only [smul_eq_mul] at hmid
        have hcc : c + c = 2 * c := by ring
        rw [hcc]; linarith
      · have hden : 0 < 2 * t - (s + c) := by linarith
        have hden_ne : 2 * t - (s + c) ≠ 0 := ne_of_gt hden
        let α := (t - c) / (2 * t - (s + c))
        let β := (c - s) / (2 * t - (s + c))
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden)
        have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hden)
        have hβ1 : β ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hsc_lt : s + c < 0 := by linarith
        have h2t_lt : 2 * t < 0 := by linarith
        have h1 := concaveOn_logBinEntExp.2 (x := s + c) (y := 2 * t) hsc_lt h2t_lt
          (by linarith : 0 ≤ 1 - α) hα0 (by ring)
        have h2 := concaveOn_logBinEntExp.2 (x := s + c) (y := 2 * t) hsc_lt h2t_lt
          (by linarith : 0 ≤ 1 - β) hβ0 (by ring)
        have hα_mul : (2 * t - (s + c)) * α = t - c := mul_div_cancel₀ _ hden_ne
        have hβ_mul : (2 * t - (s + c)) * β = c - s := mul_div_cancel₀ _ hden_ne
        have harg1 : (1 - α) • (s + c) + α • (2 * t) = s + t := by
          simp only [smul_eq_mul]
          apply mul_left_cancel₀ hden_ne
          linear_combination (2 * t - (s + c)) * hα_mul
        have harg2 : (1 - β) • (s + c) + β • (2 * t) = 2 * c := by
          simp only [smul_eq_mul]
          apply mul_left_cancel₀ hden_ne
          linear_combination (2 * t - (s + c)) * hβ_mul
        rw [harg1] at h1; rw [harg2] at h2
        simp only [smul_eq_mul] at h1 h2
        have hsum_coeff : α = 1 / 2 - (1 / 2) * β := by
          apply mul_left_cancel₀ hden_ne
          linear_combination hα_mul + (1 / 2) * hβ_mul
        have hcomb := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        rw [hsum_coeff] at hcomb
        linarith
  -- Exponentiate `hlog_ineq`!
  have hexp_sc : Real.exp (s + c) = x * invSqrt2 := by
    dsimp [s, c]; rw [Real.exp_add, Real.exp_log hxpos, Real.exp_log invSqrt2_pos]
  have hexp_st : Real.exp (s + t) = x * y := by
    dsimp [s, t]; rw [Real.exp_add, Real.exp_log hxpos, Real.exp_log hypos]
  have hexp_2c : Real.exp (2 * c) = 1 / 2 := by
    dsimp [c]; rw [two_mul, Real.exp_add, Real.exp_log invSqrt2_pos, ← sq, invSqrt2_sq]
  have hexp_2t : Real.exp (2 * t) = y ^ 2 := by
    dsimp [t]; rw [two_mul, Real.exp_add, Real.exp_log hypos, sq]
  simp only [logBinEntExp, hexp_sc, hexp_st, hexp_2c, hexp_2t, binEnt_half] at hlog_ineq
  have h1 : 0 < binEnt (x * invSqrt2) := binEnt_pos (mul_pos hxpos invSqrt2_pos) (by nlinarith [invSqrt2_lt_one])
  have h2 : 0 < binEnt (y ^ 2) := binEnt_pos (pow_pos hypos 2) (by nlinarith)
  have h3 : 0 < binEnt (x * y) := binEnt_pos (mul_pos hxpos hypos) (by nlinarith)
  have h4 : 0 < Real.log 2 := log_two_pos
  have hexp_le := Real.exp_le_exp.mpr hlog_ineq
  have hL : Real.exp (Real.log (binEnt (x * invSqrt2)) + 1 / 2 * Real.log (binEnt (y ^ 2))) =
      binEnt (x * invSqrt2) * Real.sqrt (binEnt (y ^ 2)) := by
    rw [Real.exp_add, Real.exp_log h1,
      show 1 / 2 * Real.log (binEnt (y ^ 2)) = Real.log (Real.sqrt (binEnt (y ^ 2))) by
        rw [Real.log_sqrt (le_of_lt h2)]; ring,
      Real.exp_log (Real.sqrt_pos.mpr h2)]
  have hR : Real.exp (Real.log (binEnt (x * y)) + 1 / 2 * Real.log (Real.log 2)) =
      binEnt (x * y) * Real.sqrt (Real.log 2) := by
    rw [Real.exp_add, Real.exp_log h3,
      show 1 / 2 * Real.log (Real.log 2) = Real.log (Real.sqrt (Real.log 2)) by
        rw [Real.log_sqrt (le_of_lt h4)]; ring,
      Real.exp_log (Real.sqrt_pos.mpr h4)]
  rw [hL, hR] at hexp_le
  have hsq_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr h4
  have hdiv : binEnt (x * invSqrt2) / Real.sqrt (Real.log 2) * Real.sqrt (binEnt (y ^ 2)) =
      (binEnt (x * invSqrt2) * Real.sqrt (binEnt (y ^ 2))) / Real.sqrt (Real.log 2) := by ring
  rw [hdiv, div_le_iff₀ hsq_pos]
  exact hexp_le

/-! ### Part 2: Optimal Coupling `aOpt`, Two-Piece Profile `psiTwoPiece`, & Purely Analytic `(K)` -/

/-- Optimal diagonal coupling coefficient `aOpt x` (`1` on `[0, 1/2]`, `√((1-2x^2)/(2x(1-x)))` on
`(1/2, 1/√2)`, `0` on `[1/√2, 1]`). -/
noncomputable def aOpt (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1
  else if x < invSqrt2 then Real.sqrt ((1 - 2 * x ^ 2) / (2 * x * (1 - x)))
  else 0

/-- Closed-form two-piece profile `psiTwoPiece`:
`binEnt (x / √2) / √(log 2)` on `[0, 1/√2]`, and `√(binEnt (x^2))` on `(1/√2, 1]`. -/
noncomputable def psiTwoPiece (x : ℝ) : ℝ :=
  if x ≤ invSqrt2 then binEnt (x * invSqrt2) / Real.sqrt (Real.log 2)
  else Real.sqrt (binEnt (x ^ 2))

lemma aOpt_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ aOpt x ∧ aOpt x ≤ 1 := by
  unfold aOpt
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_refl 1⟩
  · constructor
    · exact Real.sqrt_nonneg _
    · rw [Real.sqrt_le_one]
      have hden : 0 < 2 * x * (1 - x) := by nlinarith [hx.2, invSqrt2_lt_one]
      rw [div_le_one hden]
      nlinarith
  · exact ⟨le_refl 0, zero_le_one⟩

lemma aOpt_anti_mid {x y : ℝ} (hx : 1 / 2 < x) (hxy : x ≤ y) (hy : y < invSqrt2) :
    aOpt y ≤ aOpt x := by
  unfold aOpt
  have hx1 : ¬ x ≤ 1 / 2 := not_le.mpr hx
  have hy1 : ¬ y ≤ 1 / 2 := not_le.mpr (lt_of_lt_of_le hx hxy)
  have hx2 : x < invSqrt2 := lt_of_le_of_lt hxy hy
  simp only [hx1, hy1, hx2, hy, ↓reduceIte]
  apply Real.sqrt_le_sqrt
  have hdx : 0 < 2 * x * (1 - x) := by nlinarith [invSqrt2_lt_one]
  have hdy : 0 < 2 * y * (1 - y) := by nlinarith [invSqrt2_lt_one]
  rw [div_le_div_iff₀ hdy hdx]
  -- `(1 - 2 y^2) * 2 x (1 - x) ≤ (1 - 2 x^2) * 2 y (1 - y)`
  -- Difference = `2 (y - x) * (1 - x - y + 2 x y (x + y - x y))`!
  -- Wait: expand `(1 - 2x^2) y (1 - y) - (1 - 2y^2) x (1 - x)`:
  -- `= (y - x) * (1 - x - y + 2 x y (x + y - 1))`? Check!
  -- `(y - y^2 - 2 x^2 y + 2 x^2 y^2) - (x - x^2 - 2 x y^2 + 2 x^2 y^2)`
  -- `= (y - x) - (y^2 - x^2) + 2 x y (y - x) = (y - x) * (1 - x - y + 2 x y) = (y - x) * ((1 - x)(1 - y) + x y)`!
  -- OH!! IT FACTORS AS `2 * (y - x) * ((1 - x) * (1 - y) + x * y) ≥ 0`!!
  have hfac : (1 - 2 * x ^ 2) * (2 * y * (1 - y)) - (1 - 2 * y ^ 2) * (2 * x * (1 - x)) =
      2 * (y - x) * ((1 - x) * (1 - y) + x * y) := by ring
  have h1x : 0 < 1 - x := by linarith [invSqrt2_lt_one]
  have h1y : 0 < 1 - y := by linarith [invSqrt2_lt_one]
  have hpos : 0 ≤ 2 * (y - x) * ((1 - x) * (1 - y) + x * y) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (le_of_lt h1x) (le_of_lt h1y)) (by nlinarith))
  linarith

/-- Core algebraic lower & upper bounds on `kernelProb aOpt x y` when `x ≤ y ≤ invSqrt2`:
`x * invSqrt2 ≤ kernelProb aOpt x y ≤ 1 / 2`! -/
private lemma kernelProb_bounds_le_invSqrt2 {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ invSqrt2) :
    x * invSqrt2 ≤ kernelProb aOpt x y ∧ kernelProb aOpt x y ≤ 1 / 2 := by
  have hmin : min x y = x := min_eq_left hxy
  unfold kernelProb
  rw [hmin]
  by_cases hy_half : y ≤ 1 / 2
  · have hx_half : x ≤ 1 / 2 := le_trans hxy hy_half
    have hax : aOpt x = 1 := by unfold aOpt; simp only [hx_half, ↓reduceIte]
    have hay : aOpt y = 1 := by unfold aOpt; simp only [hy_half, ↓reduceIte]
    rw [hax, hay]
    constructor
    · nlinarith [invSqrt2_lt_one]
    · linarith
  · push Not at hy_half
    rcases eq_or_lt_of_le hy with rfl | hylt
    · -- `y = invSqrt2`, so `aOpt y = 0` and `kernelProb = x * invSqrt2`!
      have hay : aOpt invSqrt2 = 0 := by
        unfold aOpt; simp only [not_le.mpr half_lt_invSqrt2, lt_irrefl, ↓reduceIte]
      rw [hay, mul_zero, zero_mul, add_zero]
      exact ⟨le_refl _, by nlinarith [invSqrt2_sq]⟩
    · -- `1 / 2 < y < invSqrt2`
      have h1y : 0 < 1 - y := by linarith [invSqrt2_lt_one]
      have hy2 : 0 < 1 - 2 * y ^ 2 := by
        have : y ^ 2 < invSqrt2 ^ 2 := by nlinarith [invSqrt2_pos]
        rw [invSqrt2_sq] at this; linarith
      have hay_sq : (aOpt y) ^ 2 = (1 - 2 * y ^ 2) / (2 * y * (1 - y)) := by
        unfold aOpt
        simp only [not_le.mpr hy_half, hylt, ↓reduceIte]
        exact Real.sq_sqrt (div_nonneg (le_of_lt hy2) (by nlinarith))
      have hay0 : 0 ≤ aOpt y := (aOpt_mem_Icc ⟨by linarith, by linarith [invSqrt2_lt_one]⟩).1
      by_cases hx_half : x ≤ 1 / 2
      · -- Subcase `x ≤ 1/2 < y < invSqrt2`: `aOpt x = 1`, `r(x, y) = x * (y + aOpt y * (1 - y))`!
        have hax : aOpt x = 1 := by unfold aOpt; simp only [hx_half, ↓reduceIte]
        rw [hax, one_mul]
        have hay1 : aOpt y ≤ 1 := (aOpt_mem_Icc ⟨by linarith, by linarith [invSqrt2_lt_one]⟩).2
        have hfac_r : x * y + aOpt y * (x - x * y) = x * (y + aOpt y * (1 - y)) := by ring
        rw [hfac_r]
        constructor
        · have hge_sq : (aOpt y) ^ 2 ≤ aOpt y := by nlinarith
          have h1 : invSqrt2 ≤ y + (aOpt y) ^ 2 * (1 - y) := by
            rw [hay_sq]
            have hsimp : y + (1 - 2 * y ^ 2) / (2 * y * (1 - y)) * (1 - y) = 1 / (2 * y) := by
              field_simp [ne_of_gt h1y, show y ≠ 0 by linarith]; ring
            rw [hsimp, le_div_iff₀ (by linarith : 0 < 2 * y)]
            have : invSqrt2 * (2 * invSqrt2) = 1 := by nlinarith [invSqrt2_sq]
            nlinarith [invSqrt2_pos]
          have h2 : invSqrt2 ≤ y + aOpt y * (1 - y) := by nlinarith
          exact mul_le_mul_of_nonneg_left h2 hx0
        · have hle1 : y + aOpt y * (1 - y) ≤ 1 := by nlinarith
          nlinarith
      · -- Subcase `1/2 < x ≤ y < invSqrt2`:
        push Not at hx_half
        have hxlt : x < invSqrt2 := lt_of_le_of_lt hxy hylt
        have h1x : 0 < 1 - x := by linarith [invSqrt2_lt_one]
        have hx2 : 0 < 1 - 2 * x ^ 2 := by
          have : x ^ 2 < invSqrt2 ^ 2 := by nlinarith [invSqrt2_pos]
          rw [invSqrt2_sq] at this; linarith
        have hax_sq : (aOpt x) ^ 2 = (1 - 2 * x ^ 2) / (2 * x * (1 - x)) := by
          unfold aOpt
          simp only [not_le.mpr hx_half, hxlt, ↓reduceIte]
          exact Real.sq_sqrt (div_nonneg (le_of_lt hx2) (by nlinarith))
        have hax_ge : aOpt y ≤ aOpt x := aOpt_anti_mid hx_half hxy hylt
        constructor
        · have hfac_r : x * y + aOpt x * aOpt y * (x - x * y) = x * (y + aOpt x * aOpt y * (1 - y)) := by ring
          rw [hfac_r]
          have hprod : (aOpt y) ^ 2 ≤ aOpt x * aOpt y := by nlinarith
          have h1 : invSqrt2 ≤ y + (aOpt y) ^ 2 * (1 - y) := by
            rw [hay_sq]
            have hsimp : y + (1 - 2 * y ^ 2) / (2 * y * (1 - y)) * (1 - y) = 1 / (2 * y) := by
              field_simp [ne_of_gt h1y, show y ≠ 0 by linarith]; ring
            rw [hsimp, le_div_iff₀ (by linarith : 0 < 2 * y)]
            have : invSqrt2 * (2 * invSqrt2) = 1 := by nlinarith [invSqrt2_sq]
            nlinarith [invSqrt2_pos]
          have h2 : invSqrt2 ≤ y + aOpt x * aOpt y * (1 - y) := by nlinarith
          exact mul_le_mul_of_nonneg_left h2 hx0
        · have hxy_half : x * y ≤ 1 / 2 := by
            have : x * y ≤ invSqrt2 ^ 2 := by nlinarith [invSqrt2_pos]
            rw [invSqrt2_sq] at this; exact this
          have hax0 : 0 ≤ aOpt x := le_trans hay0 hax_ge
          have hLHS0 : 0 ≤ aOpt x * aOpt y * (x - x * y) :=
            mul_nonneg (mul_nonneg hax0 hay0) (by nlinarith)
          suffices hsq : (aOpt x * aOpt y * (x - x * y)) ^ 2 ≤ (1 / 2 - x * y) ^ 2 by nlinarith
          have hLHS_eq : (aOpt x * aOpt y * (x - x * y)) ^ 2 =
              x * (1 - y) * (1 - 2 * x ^ 2) * (1 - 2 * y ^ 2) / (4 * y * (1 - x)) := by
            have h1' : (aOpt x * aOpt y * (x - x * y)) ^ 2 =
                (aOpt x) ^ 2 * (aOpt y) ^ 2 * (x * (1 - y)) ^ 2 := by ring
            rw [h1', hax_sq, hay_sq]
            field_simp [show x ≠ 0 by linarith, show y ≠ 0 by linarith, ne_of_gt h1x, ne_of_gt h1y]
            ring
          rw [hLHS_eq, div_le_iff₀ (by nlinarith : 0 < 4 * y * (1 - x))]
          -- Two-factor identity: `y(1-x) ≥ x(1-y) ≥ 0` AND `(1-2xy)^2 - (1-2x^2)(1-2y^2) = 2(x-y)^2 ≥ 0`!
          have hf1 : x * (1 - y) ≤ y * (1 - x) := by nlinarith
          have hf2 : (1 - 2 * x ^ 2) * (1 - 2 * y ^ 2) ≤ (1 - 2 * x * y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
          have hmul : x * (1 - y) * ((1 - 2 * x ^ 2) * (1 - 2 * y ^ 2)) ≤
              y * (1 - x) * (1 - 2 * x * y) ^ 2 :=
            mul_le_mul hf1 hf2 (by positivity) (by positivity)
          linarith

/-- **Main Analytic Kernel Inequality `(K)` for the Two-Piece Closed-Form Profile**:
For ALL `x, y ∈ [0, 1]`, `psiTwoPiece x * psiTwoPiece y ≤ sharedKernel aOpt x y`!
(100% purely analytic, zero boxes, zero computer assistance!) -/
theorem kernel_ineq_twoPiece {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    psiTwoPiece x * psiTwoPiece y ≤ sharedKernel aOpt x y := by
  by_cases hxi : x ≤ invSqrt2 <;> by_cases hyi : y ≤ invSqrt2
  · -- Case 1: `x ≤ 1/√2` AND `y ≤ 1/√2`
    unfold psiTwoPiece sharedKernel
    simp only [hxi, hyi, ↓reduceIte]
    have hlog2 : 0 < Real.log 2 := log_two_pos
    have hLHS : binEnt (x * invSqrt2) / Real.sqrt (Real.log 2) *
        (binEnt (y * invSqrt2) / Real.sqrt (Real.log 2)) =
        binEnt (x * invSqrt2) * binEnt (y * invSqrt2) / Real.log 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hlog2)]
    rw [hLHS]
    by_cases hxy : x ≤ y
    · obtain ⟨hlo, hhi⟩ := kernelProb_bounds_le_invSqrt2 hx.1 hxy hyi
      have hby_le : binEnt (y * invSqrt2) ≤ Real.log 2 :=
        binEnt_le_log_two (mul_nonneg hy.1 (le_of_lt invSqrt2_pos)) (by nlinarith [invSqrt2_lt_one])
      have hbx0 : 0 ≤ binEnt (x * invSqrt2) :=
        binEnt_nonneg (mul_nonneg hx.1 (le_of_lt invSqrt2_pos)) (by nlinarith [invSqrt2_lt_one])
      have hdiv : binEnt (x * invSqrt2) * binEnt (y * invSqrt2) / Real.log 2 ≤ binEnt (x * invSqrt2) := by
        rw [div_le_iff₀ hlog2]; nlinarith
      exact le_trans hdiv (binEnt_mono_on_left (mul_nonneg hx.1 (le_of_lt invSqrt2_pos)) hlo hhi)
    · have hyx : y ≤ x := le_of_not_ge hxy
      obtain ⟨hlo, hhi⟩ := kernelProb_bounds_le_invSqrt2 hy.1 hyx hxi
      have hsymm : kernelProb aOpt x y = kernelProb aOpt y x := by
        unfold kernelProb; rw [mul_comm x y, mul_comm (aOpt x) (aOpt y), min_comm]
      rw [hsymm]
      have hbx_le : binEnt (x * invSqrt2) ≤ Real.log 2 :=
        binEnt_le_log_two (mul_nonneg hx.1 (le_of_lt invSqrt2_pos)) (by nlinarith [invSqrt2_lt_one])
      have hby0 : 0 ≤ binEnt (y * invSqrt2) :=
        binEnt_nonneg (mul_nonneg hy.1 (le_of_lt invSqrt2_pos)) (by nlinarith [invSqrt2_lt_one])
      have hdiv : binEnt (x * invSqrt2) * binEnt (y * invSqrt2) / Real.log 2 ≤ binEnt (y * invSqrt2) := by
        rw [div_le_iff₀ hlog2]; nlinarith
      exact le_trans hdiv (binEnt_mono_on_left (mul_nonneg hy.1 (le_of_lt invSqrt2_pos)) hlo hhi)
  · -- Case 2: `x ≤ 1/√2` AND `y > 1/√2` (`aOpt y = 0` ⇒ `sharedKernel = binEnt (x * y)`)
    have hy_gt : invSqrt2 < y := lt_of_not_ge hyi
    have hay : aOpt y = 0 := by
      unfold aOpt
      simp only [not_le.mpr (lt_trans half_lt_invSqrt2 hy_gt), not_lt.mpr (le_of_lt hy_gt), ↓reduceIte]
    unfold psiTwoPiece sharedKernel kernelProb
    simp only [hxi, hyi, ↓reduceIte, hay, mul_zero, zero_mul, add_zero]
    exact twoPiece_mixed_le hx.1 hxi (le_of_lt hy_gt) hy.2
  · -- Case 3: `x > 1/√2` AND `y ≤ 1/√2` (symmetric to Case 2)
    have hx_gt : invSqrt2 < x := lt_of_not_ge hxi
    have hax : aOpt x = 0 := by
      unfold aOpt
      simp only [not_le.mpr (lt_trans half_lt_invSqrt2 hx_gt), not_lt.mpr (le_of_lt hx_gt), ↓reduceIte]
    unfold psiTwoPiece sharedKernel kernelProb
    simp only [hxi, hyi, ↓reduceIte, hax, zero_mul, add_zero]
    rw [mul_comm, mul_comm x y]
    exact twoPiece_mixed_le hy.1 hyi (le_of_lt hx_gt) hx.2
  · -- Case 4: `x > 1/√2` AND `y > 1/√2` (`aOpt x = 0` ⇒ `sharedKernel = binEnt (x * y)`)
    have hx_gt : invSqrt2 < x := lt_of_not_ge hxi
    have hax : aOpt x = 0 := by
      unfold aOpt
      simp only [not_le.mpr (lt_trans half_lt_invSqrt2 hx_gt), not_lt.mpr (le_of_lt hx_gt), ↓reduceIte]
    unfold psiTwoPiece sharedKernel kernelProb
    simp only [hxi, hyi, ↓reduceIte, hax, zero_mul, add_zero]
    exact sqrt_binEnt_sq_mul_le hx.1 hx.2 hy.1 hy.2

/-! ### Part 3: Monotonicity of `psiTwoPiece x * psiTwoPiece y / binEnt (x * y)` on `(0, 1/√2]^2` -/

/-- For `0 < x ≤ c ≤ 1/√2` and `0 < y ≤ c ≤ 1/√2`,
`psiTwoPiece c * psiTwoPiece c / binEnt (c^2) ≤ psiTwoPiece x * psiTwoPiece y / binEnt (x * y)`!
Proved in 10 lines from `logBinEntExp` concavity (`log(x/√2) + log(y/√2) - log(xy)` is decreasing
in both `x` and `y`)! -/
theorem psiTwoPiece_ratio_ge_corner {c x y : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hxc : x ≤ c) (hyc : y ≤ c) (hc : c ≤ invSqrt2) :
    (psiTwoPiece c * psiTwoPiece c / binEnt (c ^ 2)) * binEnt (x * y) ≤
      psiTwoPiece x * psiTwoPiece y := by
  have hx_le : x ≤ invSqrt2 := le_trans hxc hc
  have hy_le : y ≤ invSqrt2 := le_trans hyc hc
  have hc0 : 0 < c := lt_of_lt_of_le hx0 hxc
  have hclt1 : c < 1 := lt_of_le_of_lt hc invSqrt2_lt_one
  -- Helper: for fixed `v ≤ log(invSqrt2)`, `u ↦ logBinEntExp (u + k) - logBinEntExp (u + v)`
  -- is antitone in `u` when `v ≤ k` (since derivative `q(e^{u+k}) - q(e^{u+v}) ≤ 0`)!
  have hanti : ∀ {k v u₁ u₂ : ℝ}, v ≤ k → k < 0 → u₁ ≤ u₂ → u₂ ≤ 0 → u₁ + k < 0 → u₂ + k < 0 →
      logBinEntExp (u₂ + k) - logBinEntExp (u₂ + v) ≤
        logBinEntExp (u₁ + k) - logBinEntExp (u₁ + v) := by
    intro k v u₁ u₂ hvk hk hu hu2 hu1k hu2k
    -- Direct 1-line application of `logBinEntExp_majorize`!
    -- `a = u₁ + v`, `b = u₁ + k`, `c = u₂ + v`, `d = u₂ + k`:
    -- Wait: `a ≤ b ≤ d` and `b + c = a + d`!
    have ha : u₁ + v < 0 := by linarith
    have hab : u₁ + v ≤ u₁ + k := by linarith
    have hbd : u₁ + k ≤ u₂ + k := by linarith
    have hmaj := logBinEntExp_majorize (c := u₂ + v) ha hu2k hab hbd (by ring)
    linarith
  let k := Real.log invSqrt2
  let ux := Real.log x
  let uy := Real.log y
  let uc := Real.log c
  have hk_lt0 : k < 0 := Real.log_neg invSqrt2_pos invSqrt2_lt_one
  have hux_le : ux ≤ uc := Real.log_le_log hx0 hxc
  have huy_le : uy ≤ uc := Real.log_le_log hy0 hyc
  have huc_le : uc ≤ k := Real.log_le_log hc0 hc
  have huc_lt0 : uc < 0 := Real.log_neg hc0 hclt1
  -- Step 1: increase `x` to `c` (keeping `y` fixed):
  have hstep1 := hanti (k := k) (v := uy) (u₁ := ux) (u₂ := uc)
    (le_trans huy_le huc_le) hk_lt0 hux_le (le_of_lt huc_lt0) (by linarith) (by linarith)
  -- Step 2: increase `y` to `c` (with `x = c`):
  have hstep2 := hanti (k := k) (v := uc) (u₁ := uy) (u₂ := uc)
    huc_le hk_lt0 huy_le (le_of_lt huc_lt0) (by linarith) (by linarith)
  have hcomb : logBinEntExp (uc + k) + logBinEntExp (uc + k) + logBinEntExp (ux + uy) ≤
      logBinEntExp (ux + k) + logBinEntExp (uy + k) + logBinEntExp (uc + uc) := by
    have hcomm : uc + uy = uy + uc := add_comm uc uy
    rw [hcomm] at hstep1
    linarith
  -- Exponentiate `hcomb`!
  have hexp_le := Real.exp_le_exp.mpr hcomb
  have e_ck : Real.exp (uc + k) = c * invSqrt2 := by
    dsimp [uc, k]; rw [Real.exp_add, Real.exp_log hc0, Real.exp_log invSqrt2_pos]
  have e_xk : Real.exp (ux + k) = x * invSqrt2 := by
    dsimp [ux, k]; rw [Real.exp_add, Real.exp_log hx0, Real.exp_log invSqrt2_pos]
  have e_yk : Real.exp (uy + k) = y * invSqrt2 := by
    dsimp [uy, k]; rw [Real.exp_add, Real.exp_log hy0, Real.exp_log invSqrt2_pos]
  have e_xy : Real.exp (ux + uy) = x * y := by
    dsimp [ux, uy]; rw [Real.exp_add, Real.exp_log hx0, Real.exp_log hy0]
  have e_cc : Real.exp (uc + uc) = c ^ 2 := by
    dsimp [uc]; rw [Real.exp_add, Real.exp_log hc0, sq]
  simp only [logBinEntExp, Real.exp_add, e_ck, e_xk, e_yk, e_xy, e_cc] at hexp_le
  have h1 : 0 < binEnt (c * invSqrt2) := binEnt_pos (mul_pos hc0 invSqrt2_pos) (by nlinarith [invSqrt2_lt_one])
  have h2 : 0 < binEnt (x * invSqrt2) := binEnt_pos (mul_pos hx0 invSqrt2_pos) (by nlinarith [invSqrt2_lt_one])
  have h3 : 0 < binEnt (y * invSqrt2) := binEnt_pos (mul_pos hy0 invSqrt2_pos) (by nlinarith [invSqrt2_lt_one])
  have h4 : 0 < binEnt (x * y) := binEnt_pos (mul_pos hx0 hy0) (by nlinarith [invSqrt2_lt_one])
  have h5 : 0 < binEnt (c ^ 2) := binEnt_pos (pow_pos hc0 2) (by nlinarith)
  rw [Real.exp_log h1, Real.exp_log h2, Real.exp_log h3, Real.exp_log h4, Real.exp_log h5] at hexp_le
  unfold psiTwoPiece
  simp only [hc, hx_le, hy_le, ↓reduceIte]
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hsq2 : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
    Real.mul_self_sqrt (le_of_lt hlog2)
  have hL : binEnt (c * invSqrt2) / Real.sqrt (Real.log 2) *
      (binEnt (c * invSqrt2) / Real.sqrt (Real.log 2)) / binEnt (c ^ 2) * binEnt (x * y) =
      binEnt (c * invSqrt2) * binEnt (c * invSqrt2) * binEnt (x * y) / (Real.log 2 * binEnt (c ^ 2)) := by
    rw [div_mul_div_comm, hsq2]; ring
  have hR : binEnt (x * invSqrt2) / Real.sqrt (Real.log 2) *
      (binEnt (y * invSqrt2) / Real.sqrt (Real.log 2)) =
      binEnt (x * invSqrt2) * binEnt (y * invSqrt2) * binEnt (c ^ 2) / (Real.log 2 * binEnt (c ^ 2)) := by
    rw [div_mul_div_comm, hsq2]
    field_simp [ne_of_gt hlog2, ne_of_gt h5]
  rw [hL, hR]
  exact div_le_div_of_nonneg_right hexp_le (by positivity)

end UnionClosed
