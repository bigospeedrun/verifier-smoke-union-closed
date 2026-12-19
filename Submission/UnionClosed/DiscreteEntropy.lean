-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/DiscreteEntropy.lean, imports renamed to Submission.UnionClosed.*
import Mathlib

/-!
# Discrete Shannon Entropy & Binary Entropy Toolkit

Self-contained, zero-measure-theory discrete entropy library (using natural logarithms `Real.log`
so calculus has no `log 2` scale factors):

1. **Binary entropy `binEnt x = -x log x - (1 - x) log (1 - x)`**:
   - Nonnegativity, symmetry `binEnt (1 - x) = binEnt x`, `binEnt (1/2) = log 2`,
   - Upper bound `binEnt x ≤ log 2`, concavity on `[0, 1]`, monotonicity on `[0, 1/2]` and `[1/2, 1]`,
   - Scaling `c * binEnt x ≤ binEnt (c * x)`, AND-inequality `binEnt (x^2) ≤ 2 * binEnt x`,
   - Explicit derivative `HasDerivAt binEnt (log ((1 - x) / x)) x` on `(0, 1)`.
2. **Discrete Shannon entropy `finEnt s p = ∑ x ∈ s, Real.negMulLog (p x)`**:
   - Maximum entropy `finEnt s p ≤ log (#s)` and uniform equality `finEnt s (1/#s) = log (#s)`,
   - Data processing (`finEnt_pushforward_le`),
   - Chain rule (`finEnt_pair_eq_add_cond`),
   - Conditioning reduces binary entropy (`condBitEnt_le_of_coarsen`),
   - Coordinatewise chain rule on `Fin n → Bool` (`finEnt_boolVec_eq_sum_cond`).
-/

open Finset

namespace UnionClosed

/-! ### Part 1: Binary Entropy `binEnt` -/

/-- Natural-log binary entropy `h(x) = -x log x - (1 - x) log (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

@[simp] lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt, Real.negMulLog]

@[simp] lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt, Real.negMulLog]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt
  rw [sub_sub_cancel, add_comm]

lemma binEnt_half : binEnt (1 / 2 : ℝ) = Real.log 2 := by
  unfold binEnt Real.negMulLog
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  ring

lemma negMulLog_nonneg_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Real.negMulLog x := by
  unfold Real.negMulLog
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos h0 h1
    nlinarith

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (negMulLog_nonneg_of_mem_Icc h0 h1)
    (negMulLog_nonneg_of_mem_Icc (by linarith) (by linarith))

lemma binEnt_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < binEnt x := by
  unfold binEnt Real.negMulLog
  have hlog1 : Real.log x < 0 := Real.log_neg h0 h1
  have hlog2 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

/-- Concavity of `binEnt` on `[0, 1]`. -/
lemma concaveOn_binEnt : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
        _ = a * (1 - x) + b * (1 - y) := by ring
    simpa [smul_eq_mul, hlin] using Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
  exact h1.add h2

/-- Maximum binary entropy: `binEnt x ≤ log 2` for all `x ∈ [0, 1]`. -/
lemma binEnt_le_log_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binEnt x ≤ Real.log 2 := by
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hconc := concaveOn_binEnt.2 hx h1x (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (1 - x) = 1 / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid, binEnt_half, binEnt_symm] at hconc
  simp only [smul_eq_mul] at hconc
  linarith

/-- Concavity scaling: `c * binEnt x ≤ binEnt (c * x)` for `c, x ∈ [0, 1]`. -/
lemma mul_binEnt_le_binEnt_mul {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : c * binEnt x ≤ binEnt (c * x) := by
  have hconc := concaveOn_binEnt.2 (⟨hx0, hx1⟩ : x ∈ Set.Icc (0 : ℝ) 1)
    (⟨le_refl 0, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    hc0 (by linarith : 0 ≤ 1 - c) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, binEnt_zero] at hconc
  exact hconc

/-- Explicit derivative `binEnt'(x) = log ((1 - x) / x)` on `(0, 1)`. -/
lemma hasDerivAt_binEnt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt binEnt (Real.log ((1 - x) / x)) x := by
  have hx0 : x ≠ 0 := ne_of_gt h0
  have h1x0 : 1 - x ≠ 0 := ne_of_gt (by linarith)
  have hd1 : HasDerivAt (fun t => -(t * Real.log t)) (-(Real.log x + 1)) x := by
    have hmul := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hsimp : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
      rw [one_mul, mul_inv_cancel₀ hx0]
    exact (hsimp ▸ hmul).neg
  have hd2 : HasDerivAt (fun t => -((1 - t) * Real.log (1 - t))) (Real.log (1 - x) + 1) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1x0).comp x hsub
    have hmul := hsub.mul hlog
    have hneg := hmul.neg
    have hsimp : -((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) =
        Real.log (1 - x) + 1 := by
      have : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x0
      calc -((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)))
          = Real.log (1 - x) + (1 - x) * (1 - x)⁻¹ := by ring
        _ = Real.log (1 - x) + 1 := by rw [this]
    exact hsimp ▸ hneg
  have hsum := hd1.add hd2
  have hEq : ((fun t => -(t * Real.log t)) + (fun t => -((1 - t) * Real.log (1 - t)))) = binEnt := by
    ext t; simp [binEnt, Real.negMulLog]; ring
  have hderiv : -(Real.log x + 1) + (Real.log (1 - x) + 1) = Real.log ((1 - x) / x) := by
    rw [Real.log_div h1x0 hx0]; ring
  rw [hEq, hderiv] at hsum
  exact hsum

/-- `binEnt` is continuous on `ℝ`. -/
lemma continuous_binEnt : Continuous binEnt := by
  unfold binEnt
  exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

/-- `binEnt` is monotone increasing on `[0, 1/2]`. -/
lemma binEnt_mono_on_left {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  · have hmono : MonotoneOn binEnt (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        continuous_binEnt.continuousOn ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_binEnt ht.1 (by linarith [ht.2])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_binEnt ht.1 (by linarith [ht.2])).deriv]
        apply Real.log_nonneg
        rw [one_le_div ht.1]
        linarith [ht.2]
    exact hmono ⟨hx0, by linarith⟩ ⟨by linarith, hy⟩ hxy

/-- `binEnt` is monotone decreasing on `[1/2, 1]`. -/
lemma binEnt_anti_on_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    binEnt y ≤ binEnt x := by
  rw [← binEnt_symm x, ← binEnt_symm y]
  exact binEnt_mono_on_left (by linarith) (by linarith) (by linarith)

/-- Elementary AND-inequality: `binEnt (x^2) ≤ 2 * binEnt x` for all `x ∈ [0, 1]`. -/
lemma binEnt_sq_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binEnt (x ^ 2) ≤ 2 * binEnt x := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le h1 with rfl | hlt1
    · simp
    · -- Direct algebraic identity:
      -- `2 * binEnt x - binEnt (x^2) = 2 x (1-x) log (1 / (1-x)) + (1-x)^2 log (...) ≥ 0`!
      -- Even simpler: let `a = x^2`, `b = 1 - x^2 = (1 - x) * (1 + x)`.
      -- `-x^2 log(x^2) = -2 x^2 log x ≤ -2 x log x` since `x^2 ≤ x` and `log x < 0`!
      -- AND `-(1 - x^2) log (1 - x^2) = -(1 - x)(1 + x) (log(1 - x) + log(1 + x))`
      -- Compare directly using `2 * binEnt x - binEnt (x^2) ≥ 0`:
      -- Expand:
      -- `-(1 - x^2) log (1 - x^2) = -(1 - x)(1 + x) log(1 - x) - (1 - x^2) log(1 + x)`
      -- `2 * binEnt x - binEnt (x^2)`
      -- `= 2 x (1 - x) (-log x) + (1 - x)^2 (-log (1 - x)) + (1 - x^2) log (1 + x)`!
      -- EVERY SINGLE ONE OF THE THREE TERMS IS STRICTLY POSITIVE!!
      unfold binEnt Real.negMulLog
      have h1x : 0 < 1 - x := by linarith
      have h1px : 0 < 1 + x := by linarith
      have hlogx : Real.log x < 0 := Real.log_neg hpos hlt1
      have hlog1x : Real.log (1 - x) < 0 := Real.log_neg h1x (by linarith)
      have hlog1px : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
      have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [Real.log_pow, hfac, Real.log_mul (ne_of_gt h1x) (ne_of_gt h1px)]
      have hdiff :
          2 * (-(x * Real.log x) + -((1 - x) * Real.log (1 - x))) -
            (-(x ^ 2 * (↑(2 : ℕ) * Real.log x)) +
              -((1 - x) * (1 + x) * (Real.log (1 - x) + Real.log (1 + x)))) =
          2 * x * (1 - x) * (-Real.log x) + (1 - x) ^ 2 * (-Real.log (1 - x)) +
            (1 - x) * (1 + x) * Real.log (1 + x) := by
        push_cast; ring
      have ht1 : 0 ≤ 2 * x * (1 - x) * (-Real.log x) := by
        have h1' : 0 ≤ -Real.log x := by linarith
        positivity
      have ht2 : 0 ≤ (1 - x) ^ 2 * (-Real.log (1 - x)) := by
        have h2' : 0 ≤ -Real.log (1 - x) := by linarith
        positivity
      have ht3 : 0 ≤ (1 - x) * (1 + x) * Real.log (1 + x) := by positivity
      linarith

/-! ### Part 2: Discrete Shannon Entropy `finEnt` -/

/-- Discrete Shannon entropy `H(p) = ∑ x ∈ s, -p(x) log p(x)` (natural log). -/
noncomputable def finEnt {ι : Type*} (s : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ x ∈ s, Real.negMulLog (p x)

lemma finEnt_nonneg {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hp1 : ∀ x ∈ s, p x ≤ 1) :
    0 ≤ finEnt s p :=
  sum_nonneg fun x hx => negMulLog_nonneg_of_mem_Icc (hp0 x hx) (hp1 x hx)

/-- **Maximum Entropy Bound (Gibbs Inequality)**:
For any probability distribution `p` on a nonempty finite set `s`, `finEnt s p ≤ log (#s)`. -/
theorem finEnt_le_log_card {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hne : s.Nonempty) (hp0 : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1) :
    finEnt s p ≤ Real.log (#s : ℝ) := by
  have hcard_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (#s : ℝ) ≠ 0 := ne_of_gt hcard_pos
  -- Pointwise bound: `-p x * log (p x) - p x * log (#s) ≤ 1 / #s - p x`
  have hpt : ∀ x ∈ s, Real.negMulLog (p x) - p x * Real.log (#s : ℝ) ≤ 1 / (#s : ℝ) - p x := by
    intro x hx
    rcases eq_or_lt_of_le (hp0 x hx) with hzero | hpos
    · rw [← hzero]; simp only [Real.negMulLog, neg_zero, zero_mul, sub_zero]
      exact div_nonneg zero_le_one (le_of_lt hcard_pos)
    · have harg : 0 < 1 / ((#s : ℝ) * p x) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hLHS : p x * Real.log (1 / ((#s : ℝ) * p x)) =
          Real.negMulLog (p x) - p x * Real.log (#s : ℝ) := by
        unfold Real.negMulLog
        rw [one_div, Real.log_inv, Real.log_mul hcard_ne (ne_of_gt hpos)]
        ring
      have hRHS : p x * (1 / ((#s : ℝ) * p x) - 1) = 1 / (#s : ℝ) - p x := by
        field_simp [ne_of_gt hpos, hcard_ne]
      linarith
  have hsum_le := sum_le_sum hpt
  rw [sum_sub_distrib, ← sum_mul, hsum, one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum,
    mul_one_div_cancel hcard_ne, sub_self] at hsum_le
  exact sub_nonpos.mp hsum_le

/-- Entropy of the uniform distribution on a nonempty `Finset` equals `log (#s)`. -/
lemma finEnt_uniform {ι : Type*} {s : Finset ι} (hne : s.Nonempty) :
    finEnt s (fun _ => (1 : ℝ) / (#s : ℝ)) = Real.log (#s : ℝ) := by
  have hcard_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (#s : ℝ) ≠ 0 := ne_of_gt hcard_pos
  unfold finEnt Real.negMulLog
  rw [sum_const, nsmul_eq_mul, one_div, Real.log_inv]
  field_simp [hcard_ne]

/-- **Data Processing Inequality for Deterministic Maps**:
pushing a distribution forward through `f : ι → κ` cannot increase Shannon entropy. -/
theorem finEnt_pushforward_le {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} {p : ι → ℝ} (f : ι → κ)
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hmaps : ∀ x ∈ s, f x ∈ t) :
    finEnt t (fun y => ∑ x ∈ s with f x = y, p x) ≤ finEnt s p := by
  unfold finEnt
  -- Partition `s` into fibers over `t`
  have hpart : ∑ x ∈ s, Real.negMulLog (p x) =
      ∑ y ∈ t, ∑ x ∈ s with f x = y, Real.negMulLog (p x) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => Real.negMulLog (p x))]
  rw [hpart]
  refine sum_le_sum fun y _ => ?_
  -- Fiber inequality: `negMulLog (∑ a_i) ≤ ∑ negMulLog a_i` for `a_i ≥ 0`!
  let F := {x ∈ s | f x = y}
  let S := ∑ x ∈ F, p x
  have hF0 : ∀ x ∈ F, 0 ≤ p x := fun x hx => hp0 x (mem_filter.mp hx).1
  have hS0 : 0 ≤ S := sum_nonneg hF0
  unfold Real.negMulLog
  change -S * Real.log S ≤ ∑ x ∈ F, -p x * Real.log (p x)
  calc
    -S * Real.log S = ∑ x ∈ F, -p x * Real.log S := by
      simp_rw [neg_mul]
      rw [sum_neg_distrib, ← sum_mul]
    _ ≤ ∑ x ∈ F, -p x * Real.log (p x) := by
      refine sum_le_sum fun x hx => ?_
      rcases eq_or_lt_of_le (hF0 x hx) with hzero | hpos
      · rw [← hzero]; simp
      · have hle : p x ≤ S := single_le_sum hF0 hx
        have hlog : Real.log (p x) ≤ Real.log S := Real.log_le_log hpos hle
        nlinarith

/-- **Chain Rule for Joint Distributions**:
`H(X, Y) = H(X) + ∑ x ∈ s, pX(x) * H(Y | X = x)`. -/
theorem finEnt_pair_eq_add_cond {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (p : ι × κ → ℝ)
    (hp0 : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ p (x, y)) :
    let pX : ι → ℝ := fun x => ∑ y ∈ t, p (x, y)
    finEnt (s ×ˢ t) p =
      finEnt s pX + ∑ x ∈ s, pX x * finEnt t (fun y => p (x, y) / pX x) := by
  intro pX
  unfold finEnt
  rw [sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hpX0 : 0 ≤ pX x := sum_nonneg fun y hy => hp0 x hx y hy
  rcases eq_or_lt_of_le hpX0 with hzero | hpos
  · -- If `pX x = 0`, every `p (x, y) = 0` for `y ∈ t`!
    have hall : ∀ y ∈ t, p (x, y) = 0 := by
      intro y hy
      have hle : p (x, y) ≤ pX x := single_le_sum (fun z hz => hp0 x hx z hz) hy
      linarith [hp0 x hx y hy]
    rw [← hzero, Real.negMulLog, neg_zero, zero_mul, zero_mul, add_zero]
    exact sum_eq_zero fun y hy => by rw [hall y hy, Real.negMulLog, neg_zero, zero_mul]
  · -- When `pX x > 0`, expand `p (x, y) = pX x * (p (x, y) / pX x)`!
    have hpXne : pX x ≠ 0 := ne_of_gt hpos
    rw [mul_sum]
    have hsplit : ∑ y ∈ t, pX x * Real.negMulLog (p (x, y) / pX x) =
        ∑ y ∈ t, (Real.negMulLog (p (x, y)) + p (x, y) * Real.log (pX x)) := by
      refine sum_congr rfl fun y hy => ?_
      rcases eq_or_lt_of_le (hp0 x hx y hy) with hy0 | hypos
      · rw [← hy0]; simp [Real.negMulLog]
      · unfold Real.negMulLog
        rw [Real.log_div (ne_of_gt hypos) hpXne]
        field_simp [hpXne]
        ring
    rw [hsplit, sum_add_distrib, ← sum_mul]
    unfold Real.negMulLog
    ring

/-- **Conditioning Reduces Binary Entropy**:
Coarsening the conditioning variable `a ↦ g a` can only increase expected binary entropy. -/
theorem condBitEnt_le_of_coarsen {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} (g : ι → κ) (p q : ι → ℝ)
    (hmaps : ∀ a ∈ s, g a ∈ t)
    (hp0 : ∀ a ∈ s, 0 ≤ p a)
    (hq0 : ∀ a ∈ s, 0 ≤ q a) (hq1 : ∀ a ∈ s, q a ≤ 1) :
    ∑ a ∈ s, p a * binEnt (q a) ≤
      ∑ b ∈ t, (∑ a ∈ s with g a = b, p a) *
        binEnt ((∑ a ∈ s with g a = b, p a * q a) / (∑ a ∈ s with g a = b, p a)) := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun a => p a * binEnt (q a))]
  refine sum_le_sum fun b _ => ?_
  let F := {a ∈ s | g a = b}
  let W := ∑ a ∈ F, p a
  have hF0 : ∀ a ∈ F, 0 ≤ p a := fun a ha => hp0 a (mem_filter.mp ha).1
  have hW0 : 0 ≤ W := sum_nonneg hF0
  rcases eq_or_lt_of_le hW0 with hzero | hpos
  · have hall : ∀ a ∈ F, p a = 0 := fun a ha => by
      have hle : p a ≤ W := single_le_sum hF0 ha
      linarith [hF0 a ha]
    change ∑ a ∈ F, p a * binEnt (q a) ≤ W * binEnt ((∑ a ∈ F, p a * q a) / W)
    rw [← hzero, zero_mul]
    exact le_of_eq (sum_eq_zero fun a ha => by rw [hall a ha, zero_mul])
  · -- Apply `concaveOn_binEnt.le_map_sum` with normalized weights `w a = p a / W`!
    have hWne : W ≠ 0 := ne_of_gt hpos
    have hw_nonneg : ∀ a ∈ F, 0 ≤ p a / W := fun a ha => div_nonneg (hF0 a ha) (le_of_lt hpos)
    have hw_sum : ∑ a ∈ F, p a / W = 1 := by
      rw [← sum_div, div_self hWne]
    have hq_mem : ∀ a ∈ F, q a ∈ Set.Icc (0 : ℝ) 1 := fun a ha =>
      ⟨hq0 a (mem_filter.mp ha).1, hq1 a (mem_filter.mp ha).1⟩
    have hj := concaveOn_binEnt.le_map_sum hw_nonneg hw_sum hq_mem
    simp only [smul_eq_mul] at hj
    have hLHS : ∑ a ∈ F, (p a / W) * binEnt (q a) = (∑ a ∈ F, p a * binEnt (q a)) / W := by
      rw [sum_div]
      refine sum_congr rfl fun a _ => by ring
    have hARG : ∑ a ∈ F, (p a / W) * q a = (∑ a ∈ F, p a * q a) / W := by
      rw [sum_div]
      refine sum_congr rfl fun a _ => by ring
    rw [hLHS, hARG] at hj
    exact (div_le_iff₀ hpos).mp hj |>.trans_eq (mul_comm _ _)

/-! ### Part 3: Coordinatewise Chain Rule on `Fin n → Bool` -/

/-- Prefix restriction of a boolean vector `x : Fin n → Bool` to its first `k ≤ n` coordinates. -/
def vecPrefix {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool) : Fin k → Bool :=
  fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Prefix probability `P(X_{<k} = α)` for a distribution `P` on `Fin n → Bool`. -/
noncomputable def prefProb {n : ℕ} (P : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (α : Fin k → Bool) : ℝ :=
  ∑ x : Fin n → Bool with vecPrefix hk x = α, P x

/-- Conditional probability `P(X_i = false | X_{<i} = α)` (with `0` when `prefProb = 0`). -/
noncomputable def zeroProb {n : ℕ} (P : (Fin n → Bool) → ℝ) (i : Fin n)
    (α : Fin i.1 → Bool) : ℝ :=
  (∑ x : Fin n → Bool with vecPrefix (le_of_lt i.2) x = α ∧ x i = false, P x) /
    prefProb P i.1 (le_of_lt i.2) α

lemma prefProb_nonneg {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (k : ℕ) (hk : k ≤ n) (α : Fin k → Bool) :
    0 ≤ prefProb P k hk α :=
  sum_nonneg fun x _ => hP0 x

lemma prefProb_sum {n : ℕ} {P : (Fin n → Bool) → ℝ} (hPsum : ∑ x : Fin n → Bool, P x = 1)
    (k : ℕ) (hk : k ≤ n) :
    ∑ α : Fin k → Bool, prefProb P k hk α = 1 := by
  unfold prefProb
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) P, hPsum]

lemma zeroProb_mem_Icc {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (i : Fin n) (α : Fin i.1 → Bool) :
    0 ≤ zeroProb P i α ∧ zeroProb P i α ≤ 1 := by
  unfold zeroProb prefProb
  have hnum0 : 0 ≤ ∑ x : Fin n → Bool with vecPrefix (le_of_lt i.2) x = α ∧ x i = false, P x :=
    sum_nonneg fun x _ => hP0 x
  have hden0 : 0 ≤ ∑ x : Fin n → Bool with vecPrefix (le_of_lt i.2) x = α, P x :=
    sum_nonneg fun x _ => hP0 x
  constructor
  · exact div_nonneg hnum0 hden0
  · rcases eq_or_lt_of_le hden0 with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · rw [div_le_one hpos]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hP0 x)
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.1

/-- Expected value of `zeroProb P i` equals the marginal probability `P(X_i = false)`. -/
lemma sum_prefProb_mul_zeroProb {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (i : Fin n) :
    ∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * zeroProb P i α =
      ∑ x : Fin n → Bool with x i = false, P x := by
  have hterm : ∀ α : Fin i.1 → Bool,
      prefProb P i.1 (le_of_lt i.2) α * zeroProb P i α =
        ∑ x : Fin n → Bool with vecPrefix (le_of_lt i.2) x = α ∧ x i = false, P x := by
    intro α
    unfold zeroProb
    rcases eq_or_lt_of_le (prefProb_nonneg hP0 i.1 (le_of_lt i.2) α) with h0 | hpos
    · rw [← h0, zero_mul]
      symm
      refine sum_eq_zero fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      have hle : P x ≤ prefProb P i.1 (le_of_lt i.2) α := by
        unfold prefProb
        exact single_le_sum (fun y _ => hP0 y) (mem_filter.mpr ⟨mem_univ x, hx.1⟩)
      linarith [hP0 x]
    · exact mul_div_cancel₀ _ (ne_of_gt hpos)
  simp_rw [hterm]
  have hfib : ∑ α : Fin i.1 → Bool,
      ∑ x ∈ {x : Fin n → Bool | x i = false} with vecPrefix (le_of_lt i.2) x = α, P x =
      ∑ x ∈ {x : Fin n → Bool | x i = false}, P x :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) P
  rw [← hfib]
  refine sum_congr rfl fun α _ => sum_congr ?_ (fun _ _ => rfl)
  ext x; simp [and_comm]

/-- Helper equivalence splitting `Fin (n + 1) → Bool` into `(Fin n → Bool) × Bool`. -/
def vecSnocEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun x := (vecPrefix (Nat.le_succ n) x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc]
    · intro k; simp [Fin.snoc, vecPrefix]; rfl
  right_inv p := by
    ext j
    · simp [vecPrefix, Fin.snoc]
    · simp [Fin.snoc]

/-- **Coordinatewise Chain Rule on `Fin n → Bool`**:
For any probability distribution `P` on `Fin n → Bool`,
`H(X) = ∑ i : Fin n, ∑ α : Fin i → Bool, P(X_{<i} = α) * h(P(X_i = false | X_{<i} = α))`. -/
theorem finEnt_boolVec_eq_sum_cond :
    ∀ (n : ℕ) (P : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      finEnt univ P =
        ∑ i : Fin n, ∑ α : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) := by
  intro n
  induction n with
  | zero =>
    intro P _ hsum
    rw [Fintype.sum_unique] at hsum
    unfold finEnt
    rw [Fintype.sum_unique, hsum]
    simp [Real.negMulLog]
  | succ m ih =>
    intro P hP0 hPsum
    let e := vecSnocEquiv m
    let Q : (Fin m → Bool) × Bool → ℝ := fun p => P (e.symm p)
    have hQ0 : ∀ α ∈ (univ : Finset (Fin m → Bool)), ∀ b ∈ (univ : Finset Bool), 0 ≤ Q (α, b) :=
      fun _ _ _ _ => hP0 _
    -- Reindex `finEnt univ P = finEnt (univ ×ˢ univ) Q`
    have hreidx : finEnt univ P = finEnt (univ ×ˢ univ) Q := by
      unfold finEnt
      rw [univ_product_univ]
      exact Fintype.sum_equiv e _ _ (fun x => by simp [Q])
    rw [hreidx, finEnt_pair_eq_add_cond univ univ Q hQ0]
    -- Identify the marginal `P_m(α) = ∑ b : Bool, Q (α, b) = prefProb P m (le_succ m) α`
    let Pm : (Fin m → Bool) → ℝ := fun α => ∑ b : Bool, Q (α, b)
    have hPm_eq : ∀ α : Fin m → Bool, Pm α = prefProb P m (Nat.le_succ m) α := by
      intro α
      unfold Pm prefProb
      refine Finset.sum_bij (fun b _ => e.symm (α, b)) ?_ ?_ ?_ ?_
      · intro b _
        simp only [mem_filter, mem_univ, true_and]
        have := e.apply_symm_apply (α, b)
        exact congrArg Prod.fst this
      · intro b₁ _ b₂ _ hEq
        have := congrArg (fun x => (e x).2) hEq
        simpa using this
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        refine ⟨x (Fin.last m), mem_univ _, ?_⟩
        have hpair : e x = (α, x (Fin.last m)) := Prod.ext hx rfl
        rw [← hpair, e.symm_apply_apply]
      · intro b _; rfl
    have hPm0 : ∀ α, 0 ≤ Pm α := fun α => sum_nonneg fun b _ => hP0 _
    have hPmsum : ∑ α : Fin m → Bool, Pm α = 1 := by
      simp_rw [hPm_eq]
      exact prefProb_sum hPsum m (Nat.le_succ m)
    -- Apply IH to `Pm`
    have hIH := ih Pm hPm0 hPmsum
    -- Match each `i : Fin m` term of `Pm` with `i.castSucc : Fin (m + 1)` of `P`!
    have hpref_cast : ∀ (i : Fin m) (β : Fin i.1 → Bool),
        prefProb Pm i.1 (le_of_lt i.2) β =
          prefProb P i.castSucc.1 (le_of_lt i.castSucc.2) β := by
      intro i β
      unfold prefProb
      simp_rw [hPm_eq]
      unfold prefProb
      -- Sum over `α : Fin m → Bool` with `vecPrefix α = β` of sum over `x` with `vecPrefix x = α`
      have hfib : ∑ α ∈ {α : Fin m → Bool | vecPrefix (le_of_lt i.2) α = β},
          ∑ x ∈ {x : Fin (m + 1) → Bool | vecPrefix (le_of_lt i.castSucc.2) x = β} with
            vecPrefix (Nat.le_succ m) x = α, P x =
          ∑ x ∈ {x : Fin (m + 1) → Bool | vecPrefix (le_of_lt i.castSucc.2) x = β}, P x := by
        refine Finset.sum_fiberwise_of_maps_to ?_ P
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        ext j; exact congrFun hx j
      rw [← hfib]
      refine sum_congr rfl fun α hα => sum_congr ?_ (fun _ _ => rfl)
      simp only [mem_filter, mem_univ, true_and] at hα
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_and_self]
      intro hx
      ext j
      calc x ⟨j.1, _⟩ = vecPrefix (Nat.le_succ m) x ⟨j.1, lt_trans j.2 i.2⟩ := rfl
        _ = α ⟨j.1, lt_trans j.2 i.2⟩ := congrFun hx _
        _ = β j := congrFun hα j
    have hzero_cast : ∀ (i : Fin m) (β : Fin i.1 → Bool),
        zeroProb Pm i β = zeroProb P i.castSucc β := by
      intro i β
      unfold zeroProb
      rw [hpref_cast i β]
      congr 1
      simp_rw [hPm_eq]
      unfold prefProb
      have hfib : ∑ α ∈ {α : Fin m → Bool | vecPrefix (le_of_lt i.2) α = β ∧ α i = false},
          ∑ x ∈ {x : Fin (m + 1) → Bool |
            vecPrefix (le_of_lt i.castSucc.2) x = β ∧ x i.castSucc = false} with
            vecPrefix (Nat.le_succ m) x = α, P x =
          ∑ x ∈ {x : Fin (m + 1) → Bool |
            vecPrefix (le_of_lt i.castSucc.2) x = β ∧ x i.castSucc = false}, P x := by
        refine Finset.sum_fiberwise_of_maps_to ?_ P
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨by ext j; exact congrFun hx.1 j, hx.2⟩
      rw [← hfib]
      refine sum_congr rfl fun α hα => sum_congr ?_ (fun _ _ => rfl)
      simp only [mem_filter, mem_univ, true_and] at hα
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_and_self]
      intro hx
      refine ⟨?_, ?_⟩
      · ext j
        calc x ⟨j.1, _⟩ = vecPrefix (Nat.le_succ m) x ⟨j.1, lt_trans j.2 i.2⟩ := rfl
          _ = α ⟨j.1, lt_trans j.2 i.2⟩ := congrFun hx _
          _ = β j := congrFun hα.1 j
      · calc x i.castSucc = vecPrefix (Nat.le_succ m) x i := rfl
          _ = α i := congrFun hx i
          _ = false := hα.2
    -- Match the last coordinate `Fin.last m`!
    have hlast : ∑ α : Fin m → Bool, Pm α * finEnt univ (fun b : Bool => Q (α, b) / Pm α) =
        ∑ α : Fin m → Bool,
          prefProb P (Fin.last m).1 (le_of_lt (Fin.last m).2) α * binEnt (zeroProb P (Fin.last m) α) := by
      refine sum_congr rfl fun α _ => ?_
      rw [hPm_eq α]
      rcases eq_or_lt_of_le (prefProb_nonneg hP0 m (Nat.le_succ m) α) with h0 | hpos
      · change prefProb P m (Nat.le_succ m) α * _ = prefProb P m (Nat.le_succ m) α * _
        rw [← h0, zero_mul, zero_mul]
      · congr 1
        unfold finEnt binEnt
        rw [Fintype.sum_bool]
        have hfalse : Q (α, false) / prefProb P m (Nat.le_succ m) α = zeroProb P (Fin.last m) α := by
          unfold zeroProb
          congr 1
          have hsum_eq : (∑ x with vecPrefix (le_of_lt (Fin.last m).2) x = α ∧
              x (Fin.last m) = false, P x) = P (e.symm (α, false)) := by
            refine Finset.sum_eq_single (e.symm (α, false)) ?_ ?_
            · intro x hx hne
              exfalso
              simp only [mem_filter, mem_univ, true_and] at hx
              have hpair : e x = (α, false) := Prod.ext hx.1 hx.2
              exact hne (by rw [← hpair, e.symm_apply_apply])
            · intro hnot
              exfalso
              apply hnot
              simp only [mem_filter, mem_univ, true_and]
              have hpair := e.apply_symm_apply (α, false)
              exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
          exact hsum_eq.symm
        have htrue : Q (α, true) / prefProb P m (Nat.le_succ m) α =
            1 - zeroProb P (Fin.last m) α := by
          rw [← hfalse]
          have hsum2 : Q (α, true) + Q (α, false) = prefProb P m (Nat.le_succ m) α := by
            rw [← hPm_eq α]; unfold Pm; rw [Fintype.sum_bool]
          have hne : prefProb P m (Nat.le_succ m) α ≠ 0 := ne_of_gt hpos
          field_simp [hne]
          linarith
        dsimp only
        rw [htrue, hfalse, add_comm]
    have hIH' : finEnt univ Pm = ∑ i : Fin m, ∑ α : Fin i.castSucc.1 → Bool,
        prefProb P i.castSucc.1 (le_of_lt i.castSucc.2) α * binEnt (zeroProb P i.castSucc α) := by
      rw [hIH]
      refine sum_congr rfl fun i _ => sum_congr rfl fun α _ => ?_
      rw [hpref_cast i α, hzero_cast i α]
    change finEnt univ Pm + (∑ α : Fin m → Bool, Pm α * finEnt univ (fun b : Bool => Q (α, b) / Pm α)) = _
    rw [Fin.sum_univ_castSucc, hIH', hlast]
    congr 1

end UnionClosed
