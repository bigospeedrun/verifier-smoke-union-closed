-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/IntervalBoxes.lean, imports renamed to Submission.UnionClosed.*
import Mathlib
import Submission.UnionClosed.IntervalArith

/-!
# Sound 2D Box Verification Engine (`checkBoxMono`, `checkBoxMVT`, & `BoxTree`)

Builds on `UnionClosed.IntervalArith` (`S = 10^9`) to provide a 100% kernel-verified (standard
axioms only, zero `native_decide`) box verifier for the target mixture inequality at
`1 - m = 38272 / 100000 = 0.38272` (`m = 61728 / 100000`, `w₀ = 8102 / 10000`, `w₄ = 1898 / 10000`):

`M_gap x y = (C0_NUM / S) * binEnt (x * y) + (C4_NUM / S) * (psiTwoPiece x * psiTwoPiece y) - x * binEnt y - y * binEnt x ≥ 0`.
-/

namespace UnionClosed.Interval

/-- Exact rational numerators at scale `S = 10^9` for `m = 61728/100000`, `w₀ = 8102/10000`, `w₄ = 1898/10000`:
`2 * m * w₀ = C0_NUM / S` and `2 * m * w₄ = C4_NUM / S`! -/
def C0_NUM : ℤ := 1000240512
def C4_NUM : ℤ := 234319488

/-- Target mixture gap `M_gap x y ≥ 0` corresponding to `(M)` at `1 - m = 0.38272`. -/
noncomputable def M_gap (x y : ℝ) : ℝ :=
  ((C0_NUM : ℝ) / SR) * binEnt (x * y) + ((C4_NUM : ℝ) / SR) * (psiTwoPiece x * psiTwoPiece y) -
    x * binEnt y - y * binEnt x

lemma M_gap_symm (x y : ℝ) : M_gap x y = M_gap y x := by
  unfold M_gap; rw [mul_comm x y, mul_comm (psiTwoPiece x) (psiTwoPiece y)]; ring

lemma M_gap_eq_target (x y : ℝ) :
    0 ≤ M_gap x y ↔
      x * binEnt y + y * binEnt x ≤
        2 * (61728 / 100000 : ℝ) *
          ((8102 / 10000 : ℝ) * binEnt (x * y) +
            (1898 / 10000 : ℝ) * (psiTwoPiece x * psiTwoPiece y)) := by
  unfold M_gap C0_NUM C4_NUM SR S
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-! ### Sound Range Enclosures on `[a / S, b / S]` -/

/-- Exact outward-rounded range of `binEnt` on `[a / S, b / S]` (`1 ≤ a ≤ b ≤ S - 1`). -/
def hRangeIv (a b : ℤ) : Iv :=
  let ha := binEntPt a
  let hb := binEntPt b
  let lo := min ha.lo hb.lo
  let hi := if a ≤ S / 2 ∧ S / 2 ≤ b then LOG2_HI else max ha.hi hb.hi
  ⟨lo, hi⟩

lemma hRangeIv_mem {a b : ℤ} (ha : 0 < a) (hab : a ≤ b) (hb : b < S)
    {x : ℝ} (hx0 : (a : ℝ) / SR ≤ x) (hx1 : x ≤ (b : ℝ) / SR) :
    (hRangeIv a b).Mem (binEnt x) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / SR := div_nonneg (by exact_mod_cast le_of_lt ha) (le_of_lt SR_pos)
  have hb1 : (b : ℝ) / SR ≤ 1 := (div_le_one SR_pos).mpr (by exact_mod_cast le_of_lt hb)
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hx0, le_trans hx1 hb1⟩
  have hba := binEntPt_mem ha (lt_of_le_of_lt hab hb)
  have hbb := binEntPt_mem (lt_of_lt_of_le ha hab) hb
  have hmin_le : min (binEnt ((a : ℝ) / SR)) (binEnt ((b : ℝ) / SR)) ≤ binEnt x := by
    rcases eq_or_lt_of_le (le_trans hx0 hx1) with heq | hlt
    · have hxa : x = (a : ℝ) / SR := le_antisymm (heq ▸ hx1) hx0
      rw [hxa]; exact min_le_left _ _
    · have hlen : 0 < (b : ℝ) / SR - (a : ℝ) / SR := by linarith
      let θ := ((b : ℝ) / SR - x) / ((b : ℝ) / SR - (a : ℝ) / SR)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hlen)
      have hθ1 : θ ≤ 1 := (div_le_one hlen).mpr (by linarith)
      have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 := by
        have hlt' : (a : ℝ) < (b : ℝ) := (div_lt_div_iff_of_pos_right SR_pos).mp hlt
        linarith
      have hcomb : θ • ((a : ℝ) / SR) + (1 - θ) • ((b : ℝ) / SR) = x := by
        simp only [smul_eq_mul, θ]; field_simp [ne_of_gt hlen, ne_of_gt SR_pos, hba_ne]; ring
      have hc := concaveOn_binEnt.2
        (x := (a : ℝ) / SR) (y := (b : ℝ) / SR)
        ⟨ha0, le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt SR_pos)) hb1⟩
        ⟨le_trans ha0 (div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt SR_pos)), hb1⟩
        hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
      rw [hcomb] at hc; simp only [smul_eq_mul] at hc
      have hm1 : min (binEnt ((a : ℝ) / SR)) (binEnt ((b : ℝ) / SR)) ≤ binEnt ((a : ℝ) / SR) := min_le_left _ _
      have hm2 : min (binEnt ((a : ℝ) / SR)) (binEnt ((b : ℝ) / SR)) ≤ binEnt ((b : ℝ) / SR) := min_le_right _ _
      nlinarith
  unfold hRangeIv Iv.Mem
  dsimp only
  constructor
  · have h1 : ((min (binEntPt a).lo (binEntPt b).lo : ℤ) : ℝ) / SR ≤ binEnt ((a : ℝ) / SR) :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (le_of_lt SR_pos)) hba.1
    have h2 : ((min (binEntPt a).lo (binEntPt b).lo : ℤ) : ℝ) / SR ≤ binEnt ((b : ℝ) / SR) :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (le_of_lt SR_pos)) hbb.1
    exact le_trans (le_min h1 h2) hmin_le
  · split_ifs with hmid
    · exact le_trans (binEnt_le_log_two hx_mem.1 hx_mem.2) log_two_mem.2
    · have hcase : b < S / 2 ∨ S / 2 < a := by omega
      rcases hcase with hlt | hgt
      · have hb_half : (b : ℝ) / SR ≤ 1 / 2 := by
          have : (b : ℝ) ≤ (S / 2 : ℤ) := by exact_mod_cast le_of_lt hlt
          have hhalf : ((S / 2 : ℤ) : ℝ) / SR = 1 / 2 := by unfold SR S; norm_num
          rw [← hhalf]; exact div_le_div_of_nonneg_right this (le_of_lt SR_pos)
        have hle := binEnt_mono_on_left hx_mem.1 hx1 hb_half
        exact le_trans hle (le_trans hbb.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (le_of_lt SR_pos)))
      · have ha_half : 1 / 2 ≤ (a : ℝ) / SR := by
          have : ((S / 2 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_of_lt hgt
          have hhalf : ((S / 2 : ℤ) : ℝ) / SR = 1 / 2 := by unfold SR S; norm_num
          rw [← hhalf]; exact div_le_div_of_nonneg_right this (le_of_lt SR_pos)
        have hle := binEnt_anti_on_right ha_half hx0 hx_mem.2
        exact le_trans hle (le_trans hba.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (le_of_lt SR_pos)))

/-- Exact outward-rounded range of `binEnt'(x) = log ((1 - x) / x)` on `[a / S, b / S]`. -/
def hpRangeIv (a b : ℤ) : Iv :=
  ⟨(hpPt b).lo, (hpPt a).hi⟩

lemma hpRangeIv_mem {a b : ℤ} (ha : 0 < a) (hab : a ≤ b) (hb : b < S)
    {x : ℝ} (hx0 : (a : ℝ) / SR ≤ x) (hx1 : x ≤ (b : ℝ) / SR) :
    (hpRangeIv a b).Mem (Real.log ((1 - x) / x)) := by
  have ha_pos : 0 < (a : ℝ) / SR := div_pos (Int.cast_pos.mpr ha) SR_pos
  have hb_lt1 : (b : ℝ) / SR < 1 := (div_lt_one SR_pos).mpr (by exact_mod_cast hb)
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx0
  have hx_lt1 : x < 1 := lt_of_le_of_lt hx1 hb_lt1
  have h1 : (1 - (b : ℝ) / SR) / ((b : ℝ) / SR) ≤ (1 - x) / x := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le hx_pos hx1) hx_pos]; nlinarith
  have h2 : (1 - x) / x ≤ (1 - (a : ℝ) / SR) / ((a : ℝ) / SR) := by
    rw [div_le_div_iff₀ hx_pos ha_pos]; nlinarith
  have hlo := hpPt_mem (lt_of_lt_of_le ha hab) hb
  have hhi := hpPt_mem ha (lt_of_le_of_lt hab hb)
  unfold hpRangeIv Iv.Mem
  dsimp only
  constructor
  · exact le_trans hlo.1 (Real.log_le_log (div_pos (by linarith) (lt_of_lt_of_le hx_pos hx1)) h1)
  · exact le_trans (Real.log_le_log (div_pos (by linarith) hx_pos) h2) hhi.2

/-- Sound range enclosure of `psiTwoPiece` on `[a / S, b / S]` (`10 ≤ a ≤ b ≤ S - 10`). -/
def psiRangeIv (a b : ℤ) : Iv :=
  if b ≤ IS2_LO then
    let uLo := fdiv (a * IS2_LO) S
    let uHi := min (S / 2) (cdiv (b * IS2_HI) S)
    let numLo := (binEntPt uLo).lo
    let numHi := if S / 2 ≤ uHi then LOG2_HI else (binEntPt uHi).hi
    ivDivPos ⟨numLo, numHi⟩ ⟨SQL2_LO, SQL2_HI⟩
  else if IS2_HI ≤ a then
    let sqLo := max (S / 2) (fdiv (a * a) S)
    let sqHi := min (S - 1) (cdiv (b * b) S)
    let hLo := max 0 (binEntPt sqHi).lo
    let hHi := if sqLo ≤ S / 2 then LOG2_HI else (binEntPt sqLo).hi
    ivSqrt ⟨hLo, hHi⟩
  else
    let uLo := fdiv (a * IS2_LO) S
    let leftLo := (ivDivPos ⟨(binEntPt uLo).lo, LOG2_HI⟩ ⟨SQL2_LO, SQL2_HI⟩).lo
    let sqHi := min (S - 1) (cdiv (b * b) S)
    let rightLo := (ivSqrt ⟨max 0 (binEntPt sqHi).lo, LOG2_HI⟩).lo
    ⟨min leftLo rightLo, SQL2_HI⟩

private lemma fdiv_mul_le {a c : ℤ} {x y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : (a : ℝ) / SR ≤ x) (hy : (c : ℝ) / SR ≤ y) :
    ((fdiv (a * c) S : ℤ) : ℝ) / SR ≤ x * y := by
  have haR : (0 : ℝ) ≤ (a : ℝ) / SR := div_nonneg (by exact_mod_cast ha) (le_of_lt SR_pos)
  have hcR : (0 : ℝ) ≤ (c : ℝ) / SR := div_nonneg (by exact_mod_cast hc) (le_of_lt SR_pos)
  calc ((fdiv (a * c) S : ℤ) : ℝ) / SR
      ≤ (((a * c : ℤ) : ℝ) / SR) / SR := div_le_div_of_nonneg_right (fdiv_le_div S_pos) (le_of_lt SR_pos)
    _ = ((a : ℝ) / SR) * ((c : ℝ) / SR) := by push_cast; ring
    _ ≤ x * y := mul_le_mul hx hy hcR (le_trans haR hx)

private lemma le_cdiv_mul {b c : ℤ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (b : ℝ) / SR) (hy : y ≤ (c : ℝ) / SR) :
    x * y ≤ ((cdiv (b * c) S : ℤ) : ℝ) / SR := by
  calc x * y
      ≤ ((b : ℝ) / SR) * ((c : ℝ) / SR) := mul_le_mul hx hy hy0 (le_trans hx0 hx)
    _ = (((b * c : ℤ) : ℝ) / SR) / SR := by push_cast; ring
    _ ≤ ((cdiv (b * c) S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv S_pos) (le_of_lt SR_pos)

private lemma uLo_pos {a : ℤ} (ha : 10 ≤ a) : 0 < fdiv (a * IS2_LO) S := by
  unfold fdiv IS2_LO S; omega

private lemma uLo_lt_S {a : ℤ} (ha : a ≤ S) : fdiv (a * IS2_LO) S < S := by
  unfold fdiv IS2_LO S at *; omega

private lemma sqHi_bounds {b : ℤ} (hb0 : 10 ≤ b) (_hb : b ≤ S - 10) :
    0 < min (S - 1) (cdiv (b * b) S) ∧ min (S - 1) (cdiv (b * b) S) < S := by
  have hc : 0 < cdiv (b * b) S := by
    unfold cdiv S
    have hbb : 100 ≤ b * b := by nlinarith
    omega
  constructor
  · exact lt_min (by unfold S; omega) hc
  · exact lt_of_le_of_lt (min_le_left _ _) (by unfold S; omega)

lemma psiRangeIv_mem {a b : ℤ} (ha : 10 ≤ a) (hab : a ≤ b) (hb : b ≤ S - 10)
    {x : ℝ} (hx0 : (a : ℝ) / SR ≤ x) (hx1 : x ≤ (b : ℝ) / SR) :
    (psiRangeIv a b).Mem (psiTwoPiece x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < a by omega)) SR_pos) hx0
  have hx_lt1 : x < 1 := lt_of_le_of_lt hx1 ((div_lt_one SR_pos).mpr (by exact_mod_cast (show b < S by omega)))
  have hS2 : ((S / 2 : ℤ) : ℝ) / SR = 1 / 2 := by unfold SR S; norm_num
  have hIS := invSqrt2_mem
  have hSQL := sqrt_log_two_mem
  have hSQL_pos : (0 : ℤ) < SQL2_LO := by decide
  unfold psiRangeIv
  split_ifs with hL hR
  · -- Case 1: `b ≤ IS2_LO` ⇒ `x ≤ invSqrt2`, left piece!
    have hxi : x ≤ invSqrt2 := le_trans hx1 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hL) (le_of_lt SR_pos)) hIS.1)
    have hpsi : psiTwoPiece x = binEnt (x * invSqrt2) / Real.sqrt (Real.log 2) := by
      unfold psiTwoPiece; simp only [hxi, ↓reduceIte]
    rw [hpsi]
    set uLo := fdiv (a * IS2_LO) S
    set uHi := min (S / 2) (cdiv (b * IS2_HI) S)
    have huLo_pos : 0 < uLo := uLo_pos ha
    have huLo_lt : uLo < S := uLo_lt_S (by omega)
    have huLo_le : (uLo : ℝ) / SR ≤ x * invSqrt2 :=
      fdiv_mul_le (by omega) (by decide) hx0 hIS.1
    have hprod_le_half : x * invSqrt2 ≤ 1 / 2 := by
      have : x * invSqrt2 ≤ invSqrt2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hxi (le_of_lt invSqrt2_pos)
      rwa [invSqrt2_sq] at this
    refine ivDivPos_mem hSQL_pos ?_ hSQL
    constructor
    · dsimp only
      exact le_trans (binEntPt_mem huLo_pos huLo_lt).1
        (binEnt_mono_on_left (div_nonneg (by exact_mod_cast le_of_lt huLo_pos) (le_of_lt SR_pos)) huLo_le hprod_le_half)
    · dsimp only
      split_ifs with htop
      · exact le_trans (binEnt_le_log_two (mul_nonneg (le_of_lt hx_pos) (le_of_lt invSqrt2_pos)) (by linarith)) log_two_mem.2
      · have huHi_lt : uHi < S / 2 := lt_of_not_ge htop
        have huHi_pos : 0 < uHi := lt_of_lt_of_le huLo_pos (le_min (by
          dsimp only [uLo]; unfold fdiv IS2_LO S at *; omega) (by
          have : a * IS2_LO ≤ b * IS2_HI := by
            have : IS2_LO ≤ IS2_HI := by decide
            have : 0 ≤ IS2_HI := by decide
            nlinarith
          have h1 : fdiv (a * IS2_LO) S ≤ fdiv (b * IS2_HI) S := Int.ediv_le_ediv S_pos this
          have h2 : fdiv (b * IS2_HI) S ≤ cdiv (b * IS2_HI) S := by
            have hfl := fdiv_le_div (a := b * IS2_HI) S_pos
            have hcl := div_le_cdiv (a := b * IS2_HI) S_pos
            exact_mod_cast le_trans hfl hcl
          exact le_trans h1 h2))
        have huHi_ltS : uHi < S := lt_trans huHi_lt (by unfold S; omega)
        have hle_uHi : x * invSqrt2 ≤ (uHi : ℝ) / SR := by
          have h1 : x * invSqrt2 ≤ ((cdiv (b * IS2_HI) S : ℤ) : ℝ) / SR :=
            le_cdiv_mul (le_of_lt hx_pos) (le_of_lt invSqrt2_pos) hx1 hIS.2
          have hEq : uHi = cdiv (b * IS2_HI) S := by
            dsimp only [uHi]; exact min_eq_right (le_of_lt (lt_of_not_ge (fun h => htop (le_min (le_refl _) h))))
          rw [hEq]; exact h1
        have huHi_half : (uHi : ℝ) / SR ≤ 1 / 2 := by
          rw [← hS2]; exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt huHi_lt) (le_of_lt SR_pos)
        exact le_trans (binEnt_mono_on_left (mul_nonneg (le_of_lt hx_pos) (le_of_lt invSqrt2_pos)) hle_uHi huHi_half)
          (binEntPt_mem huHi_pos huHi_ltS).2
  · -- Case 2: `IS2_HI ≤ a` ⇒ `invSqrt2 < x`, right piece!
    have hIS_lt : invSqrt2 < (IS2_HI : ℝ) / SR := by
      have hsq : invSqrt2 ^ 2 < ((IS2_HI : ℝ) / SR) ^ 2 := by
        rw [invSqrt2_sq]; unfold IS2_HI SR S; norm_num
      have hpos : (0 : ℝ) ≤ (IS2_HI : ℝ) / SR := by unfold IS2_HI SR S; norm_num
      nlinarith [invSqrt2_pos, hpos]
    have hxi : ¬ x ≤ invSqrt2 := not_le.mpr (lt_of_lt_of_le hIS_lt
      (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hR) (le_of_lt SR_pos)) hx0))
    have hpsi : psiTwoPiece x = Real.sqrt (binEnt (x ^ 2)) := by
      unfold psiTwoPiece; simp only [hxi, ↓reduceIte]
    rw [hpsi]
    have hx2_ge : 1 / 2 ≤ x ^ 2 := by
      have : invSqrt2 ^ 2 ≤ x ^ 2 := by nlinarith [invSqrt2_pos, lt_of_not_ge hxi]
      rwa [invSqrt2_sq] at this
    have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
    have hbx2_nn : 0 ≤ binEnt (x ^ 2) := binEnt_nonneg (by linarith) hx2_le1
    have hbx2_le100 : binEnt (x ^ 2) ≤ 100 := le_trans (binEnt_le_log_two (by linarith) hx2_le1) (by
      have := log_two_mem.2; unfold LOG2_HI SR S at this; norm_num at this; linarith)
    set sqLo := max (S / 2) (fdiv (a * a) S)
    set sqHi := min (S - 1) (cdiv (b * b) S)
    refine ivSqrt_mem hbx2_nn ?_ hbx2_le100
    constructor
    · dsimp only
      have hsqHi_b := sqHi_bounds (by omega) hb
      have hx2_le_sqHi : x ^ 2 ≤ (sqHi : ℝ) / SR := by
        have h1 : x ^ 2 ≤ ((cdiv (b * b) S : ℤ) : ℝ) / SR := by
          rw [sq]; exact le_cdiv_mul (le_of_lt hx_pos) (le_of_lt hx_pos) hx1 hx1
        have h2 : x ^ 2 ≤ ((S - 1 : ℤ) : ℝ) / SR := by
          have hb9 : x ≤ ((S - 10 : ℤ) : ℝ) / SR :=
            le_trans hx1 (div_le_div_of_nonneg_right (by exact_mod_cast hb) (le_of_lt SR_pos))
          have hsq : (((S - 10 : ℤ) : ℝ) / SR) ^ 2 ≤ ((S - 1 : ℤ) : ℝ) / SR := by
            unfold SR S; norm_num
          nlinarith
        dsimp only [sqHi]
        rcases le_total (S - 1) (cdiv (b * b) S) with h | h
        · rw [min_eq_left h]; exact h2
        · rw [min_eq_right h]; exact h1
      have hsqHi_le1 : (sqHi : ℝ) / SR ≤ 1 := (div_le_one SR_pos).mpr (by exact_mod_cast le_of_lt hsqHi_b.2)
      have hanti := binEnt_anti_on_right hx2_ge hx2_le_sqHi hsqHi_le1
      rcases le_total (0 : ℤ) (binEntPt sqHi).lo with h | h
      · rw [max_eq_right h]; exact le_trans (binEntPt_mem hsqHi_b.1 hsqHi_b.2).1 hanti
      · rw [max_eq_left h]; simp only [Int.cast_zero, zero_div]; exact hbx2_nn
    · dsimp only
      split_ifs with hbot
      · exact le_trans (binEnt_le_log_two (by linarith) hx2_le1) log_two_mem.2
      · have hsqLo_gt : S / 2 < sqLo := lt_of_not_ge hbot
        have hsqLo_pos : 0 < sqLo := lt_trans (by unfold S; omega) hsqLo_gt
        have hsqLo_ltS : sqLo < S := by
          have h1 : fdiv (a * a) S < S := by
            have haS : a < S := by omega
            have hprod : a * a < S * S := by nlinarith
            unfold fdiv S at *; omega
          exact max_lt (by unfold S; omega) h1
        have hsqLo_le_x2 : (sqLo : ℝ) / SR ≤ x ^ 2 := by
          have hEq : sqLo = fdiv (a * a) S := by
            dsimp only [sqLo]; exact max_eq_right (le_of_lt (lt_of_not_ge fun h => hbot (max_le (le_refl _) h)))
          rw [hEq, sq]
          exact fdiv_mul_le (by omega) (by omega) hx0 hx0
        have hsqLo_ge_half : 1 / 2 ≤ (sqLo : ℝ) / SR := by
          rw [← hS2]; exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hsqLo_gt) (le_of_lt SR_pos)
        exact le_trans (binEnt_anti_on_right hsqLo_ge_half hsqLo_le_x2 hx2_le1)
          (binEntPt_mem hsqLo_pos hsqLo_ltS).2
  · -- Case 3: straddling `invSqrt2`: split on `x ≤ invSqrt2` vs `invSqrt2 < x`!
    set uLo := fdiv (a * IS2_LO) S
    set sqHi := min (S - 1) (cdiv (b * b) S)
    set leftLo := (ivDivPos ⟨(binEntPt uLo).lo, LOG2_HI⟩ ⟨SQL2_LO, SQL2_HI⟩).lo
    set rightLo := (ivSqrt ⟨max 0 (binEntPt sqHi).lo, LOG2_HI⟩).lo
    unfold Iv.Mem; dsimp only
    by_cases hxi : x ≤ invSqrt2
    · have hpsi : psiTwoPiece x = binEnt (x * invSqrt2) / Real.sqrt (Real.log 2) := by
        unfold psiTwoPiece; simp only [hxi, ↓reduceIte]
      rw [hpsi]
      have hprod_le_half : x * invSqrt2 ≤ 1 / 2 := by
        have : x * invSqrt2 ≤ invSqrt2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hxi (le_of_lt invSqrt2_pos)
        rwa [invSqrt2_sq] at this
      have hprod_nn : 0 ≤ x * invSqrt2 := mul_nonneg (le_of_lt hx_pos) (le_of_lt invSqrt2_pos)
      have huLo_pos : 0 < uLo := uLo_pos ha
      have huLo_lt : uLo < S := uLo_lt_S (by omega)
      have huLo_le : (uLo : ℝ) / SR ≤ x * invSqrt2 := fdiv_mul_le (by omega) (by decide) hx0 hIS.1
      have hdiv := ivDivPos_mem (A := ⟨(binEntPt uLo).lo, LOG2_HI⟩) (B := ⟨SQL2_LO, SQL2_HI⟩) hSQL_pos
        ⟨le_trans (binEntPt_mem huLo_pos huLo_lt).1
          (binEnt_mono_on_left (div_nonneg (by exact_mod_cast le_of_lt huLo_pos) (le_of_lt SR_pos)) huLo_le hprod_le_half),
         le_trans (binEnt_le_log_two hprod_nn (by linarith)) log_two_mem.2⟩ hSQL
      constructor
      · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left leftLo rightLo) (le_of_lt SR_pos)) hdiv.1
      · have hle_sq : binEnt (x * invSqrt2) / Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log 2) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr log_two_pos), Real.mul_self_sqrt (le_of_lt log_two_pos)]
          exact binEnt_le_log_two hprod_nn (by linarith)
        exact le_trans hle_sq hSQL.2
    · have hpsi : psiTwoPiece x = Real.sqrt (binEnt (x ^ 2)) := by
        unfold psiTwoPiece; simp only [hxi, ↓reduceIte]
      rw [hpsi]
      have hx2_ge : 1 / 2 ≤ x ^ 2 := by
        have : invSqrt2 ^ 2 ≤ x ^ 2 := by nlinarith [invSqrt2_pos, lt_of_not_ge hxi]
        rwa [invSqrt2_sq] at this
      have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
      have hbx2_nn : 0 ≤ binEnt (x ^ 2) := binEnt_nonneg (by linarith) hx2_le1
      have hbx2_le100 : binEnt (x ^ 2) ≤ 100 := le_trans (binEnt_le_log_two (by linarith) hx2_le1) (by
        have := log_two_mem.2; unfold LOG2_HI SR S at this; norm_num at this; linarith)
      have hsqHi_b := sqHi_bounds (by omega) hb
      have hx2_le_sqHi : x ^ 2 ≤ (sqHi : ℝ) / SR := by
        have h1 : x ^ 2 ≤ ((cdiv (b * b) S : ℤ) : ℝ) / SR := by
          rw [sq]; exact le_cdiv_mul (le_of_lt hx_pos) (le_of_lt hx_pos) hx1 hx1
        have h2 : x ^ 2 ≤ ((S - 1 : ℤ) : ℝ) / SR := by
          have hb9 : x ≤ ((S - 10 : ℤ) : ℝ) / SR :=
            le_trans hx1 (div_le_div_of_nonneg_right (by exact_mod_cast hb) (le_of_lt SR_pos))
          have hsq : (((S - 10 : ℤ) : ℝ) / SR) ^ 2 ≤ ((S - 1 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
          nlinarith
        dsimp only [sqHi]
        rcases le_total (S - 1) (cdiv (b * b) S) with h | h
        · rw [min_eq_left h]; exact h2
        · rw [min_eq_right h]; exact h1
      have hsqHi_le1 : (sqHi : ℝ) / SR ≤ 1 := (div_le_one SR_pos).mpr (by exact_mod_cast le_of_lt hsqHi_b.2)
      have hanti := binEnt_anti_on_right hx2_ge hx2_le_sqHi hsqHi_le1
      have hrt := ivSqrt_mem (A := ⟨max 0 (binEntPt sqHi).lo, LOG2_HI⟩) hbx2_nn
        ⟨by dsimp only
            rcases le_total (0 : ℤ) (binEntPt sqHi).lo with h | h
            · rw [max_eq_right h]; exact le_trans (binEntPt_mem hsqHi_b.1 hsqHi_b.2).1 hanti
            · rw [max_eq_left h]; simp only [Int.cast_zero, zero_div]; exact hbx2_nn,
         le_trans (binEnt_le_log_two (by linarith) hx2_le1) log_two_mem.2⟩ hbx2_le100
      constructor
      · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right leftLo rightLo) (le_of_lt SR_pos)) hrt.1
      · exact le_trans (Real.sqrt_le_sqrt (binEnt_le_log_two (by linarith) hx2_le1)) hSQL.2

/-! ### Derivative of `psiTwoPiece` & Partial Derivatives of `M_gap` (Away from `invSqrt2`) -/

/-- Exact derivative of `psiTwoPiece` on `(0, 1/√2)` and `(1/√2, 1)`. -/
noncomputable def psiDeriv (x : ℝ) : ℝ :=
  if x ≤ invSqrt2 then
    invSqrt2 * Real.log ((1 - x * invSqrt2) / (x * invSqrt2)) / Real.sqrt (Real.log 2)
  else
    x * Real.log ((1 - x ^ 2) / x ^ 2) / Real.sqrt (binEnt (x ^ 2))

lemma hasDerivAt_psiTwoPiece_left {x : ℝ} (hx0 : 0 < x) (hxi : x < invSqrt2) :
    HasDerivAt psiTwoPiece (psiDeriv x) x := by
  have hmem : Set.Iio invSqrt2 ∈ nhds x := Iio_mem_nhds hxi
  have heq : psiTwoPiece =ᶠ[nhds x] fun t => binEnt (t * invSqrt2) / Real.sqrt (Real.log 2) := by
    filter_upwards [hmem] with t ht
    unfold psiTwoPiece; simp only [le_of_lt (Set.mem_Iio.mp ht), ↓reduceIte]
  have hprod0 : 0 < x * invSqrt2 := mul_pos hx0 invSqrt2_pos
  have hprod1 : x * invSqrt2 < 1 := by
    have : x * invSqrt2 < invSqrt2 ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right hxi invSqrt2_pos
    rw [invSqrt2_sq] at this; linarith
  have hlin : HasDerivAt (fun t : ℝ => t * invSqrt2) invSqrt2 x := by
    simpa using (hasDerivAt_id x).mul_const invSqrt2
  have hd : HasDerivAt (fun t => binEnt (t * invSqrt2) / Real.sqrt (Real.log 2))
      (Real.log ((1 - x * invSqrt2) / (x * invSqrt2)) * invSqrt2 / Real.sqrt (Real.log 2)) x := by
    simpa [Function.comp_def] using ((hasDerivAt_binEnt hprod0 hprod1).comp x hlin).div_const (Real.sqrt (Real.log 2))
  have hd' : HasDerivAt (fun t => binEnt (t * invSqrt2) / Real.sqrt (Real.log 2)) (psiDeriv x) x := by
    unfold psiDeriv; simp only [le_of_lt hxi, ↓reduceIte]
    exact hd.congr_deriv (by ring)
  exact hd'.congr_of_eventuallyEq heq

lemma hasDerivAt_psiTwoPiece_right {x : ℝ} (hxi : invSqrt2 < x) (hx1 : x < 1) :
    HasDerivAt psiTwoPiece (psiDeriv x) x := by
  have hmem : Set.Ioi invSqrt2 ∈ nhds x := Ioi_mem_nhds hxi
  have heq : psiTwoPiece =ᶠ[nhds x] fun t => Real.sqrt (binEnt (t ^ 2)) := by
    filter_upwards [hmem] with t ht
    unfold psiTwoPiece; simp only [not_le.mpr (Set.mem_Ioi.mp ht), ↓reduceIte]
  have hx0 : 0 < x := lt_trans invSqrt2_pos hxi
  have hx2_0 : 0 < x ^ 2 := pow_pos hx0 2
  have hx2_1 : x ^ 2 < 1 := by nlinarith
  have hbx2 : 0 < binEnt (x ^ 2) := binEnt_pos hx2_0 hx2_1
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hbh : HasDerivAt (fun t : ℝ => binEnt (t ^ 2))
      (Real.log ((1 - x ^ 2) / x ^ 2) * (2 * x)) x := by
    simpa [Function.comp_def] using (hasDerivAt_binEnt hx2_0 hx2_1).comp x hsq
  have hd := hbh.sqrt (ne_of_gt hbx2)
  have hd' : HasDerivAt (fun t => Real.sqrt (binEnt (t ^ 2))) (psiDeriv x) x := by
    unfold psiDeriv; simp only [not_le.mpr hxi, ↓reduceIte]
    refine hd.congr_deriv ?_
    have hne : Real.sqrt (binEnt (x ^ 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbx2)
    field_simp [hne]
  exact hd'.congr_of_eventuallyEq heq

/-- Sound interval enclosure of `psiDeriv` on `[a / S, b / S]` when NOT straddling `invSqrt2`. -/
def psiDerivIv (a b : ℤ) : Iv :=
  if b ≤ IS2_LO then
    let uLo := fdiv (a * IS2_LO) S
    let uHi := min (S / 2) (cdiv (b * IS2_HI) S)
    let hpLo := if S / 2 ≤ uHi then 0 else max 0 (hpPt uHi).lo
    let hpHi := (hpPt uLo).hi
    ivDivPos (ivMul ⟨IS2_LO, IS2_HI⟩ ⟨hpLo, hpHi⟩) ⟨SQL2_LO, SQL2_HI⟩
  else
    let sqLo := max (S / 2) (fdiv (a * a) S)
    let sqHi := min (S - 1) (cdiv (b * b) S)
    let hpLo := (hpPt sqHi).lo
    let hpHi := if sqLo ≤ S / 2 then 0 else min 0 (hpPt sqLo).hi
    let pr := psiRangeIv a b
    ivDivPos (ivMul ⟨a, b⟩ ⟨hpLo, hpHi⟩) pr

lemma psiDerivIv_mem {a b : ℤ} (ha : 10 ≤ a) (hab : a ≤ b) (hb : b ≤ S - 10)
    (hsplit : b ≤ IS2_LO ∨ IS2_HI ≤ a) (hpr_pos : ¬ b ≤ IS2_LO → 0 < (psiRangeIv a b).lo)
    {x : ℝ} (hx0 : (a : ℝ) / SR ≤ x) (hx1 : x ≤ (b : ℝ) / SR) :
    (psiDerivIv a b).Mem (psiDeriv x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < a by omega)) SR_pos) hx0
  have hx_lt1 : x < 1 := lt_of_le_of_lt hx1 ((div_lt_one SR_pos).mpr (by exact_mod_cast (show b < S by omega)))
  have hS2 : ((S / 2 : ℤ) : ℝ) / SR = 1 / 2 := by unfold SR S; norm_num
  have hIS := invSqrt2_mem
  have hSQL := sqrt_log_two_mem
  have hSQL_pos : (0 : ℤ) < SQL2_LO := by decide
  unfold psiDerivIv
  split_ifs with hL
  · -- Left piece: `b ≤ IS2_LO`
    have hxi : x ≤ invSqrt2 := le_trans hx1 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hL) (le_of_lt SR_pos)) hIS.1)
    unfold psiDeriv; simp only [hxi, ↓reduceIte]
    set uLo := fdiv (a * IS2_LO) S
    set uHi := min (S / 2) (cdiv (b * IS2_HI) S)
    have huLo_pos : 0 < uLo := uLo_pos ha
    have huLo_lt : uLo < S := uLo_lt_S (by omega)
    have huLo_le : (uLo : ℝ) / SR ≤ x * invSqrt2 := fdiv_mul_le (by omega) (by decide) hx0 hIS.1
    have hprod_pos : 0 < x * invSqrt2 := mul_pos hx_pos invSqrt2_pos
    have hprod_le_half : x * invSqrt2 ≤ 1 / 2 := by
      have : x * invSqrt2 ≤ invSqrt2 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hxi (le_of_lt invSqrt2_pos)
      rwa [invSqrt2_sq] at this
    have hlog_nn : 0 ≤ Real.log ((1 - x * invSqrt2) / (x * invSqrt2)) := by
      apply Real.log_nonneg; rw [one_le_div hprod_pos]; linarith
    refine ivDivPos_mem hSQL_pos (ivMul_mem hIS ?_) hSQL
    constructor
    · dsimp only
      split_ifs with htop
      · simp only [Int.cast_zero, zero_div]; exact hlog_nn
      · have huHi_lt : uHi < S / 2 := lt_of_not_ge htop
        have huHi_pos : 0 < uHi := lt_of_lt_of_le huLo_pos (le_min (by
          dsimp only [uLo]; unfold fdiv IS2_LO S at *; omega) (by
          have : a * IS2_LO ≤ b * IS2_HI := by
            have : IS2_LO ≤ IS2_HI := by decide
            have : 0 ≤ IS2_HI := by decide
            nlinarith
          have h1 : fdiv (a * IS2_LO) S ≤ fdiv (b * IS2_HI) S := Int.ediv_le_ediv S_pos this
          have h2 : fdiv (b * IS2_HI) S ≤ cdiv (b * IS2_HI) S := by
            exact_mod_cast le_trans (fdiv_le_div (a := b * IS2_HI) S_pos) (div_le_cdiv (a := b * IS2_HI) S_pos)
          exact le_trans h1 h2))
        have huHi_ltS : uHi < S := lt_trans huHi_lt (by unfold S; omega)
        have hle_uHi : x * invSqrt2 ≤ (uHi : ℝ) / SR := by
          have hEq : uHi = cdiv (b * IS2_HI) S := by
            dsimp only [uHi]; exact min_eq_right (le_of_lt (lt_of_not_ge fun h => htop (le_min (le_refl _) h)))
          rw [hEq]; exact le_cdiv_mul (le_of_lt hx_pos) (le_of_lt invSqrt2_pos) hx1 hIS.2
        have huHi_posR : 0 < (uHi : ℝ) / SR := div_pos (Int.cast_pos.mpr huHi_pos) SR_pos
        have huHi_lt1 : (uHi : ℝ) / SR < 1 := (div_lt_one SR_pos).mpr (by exact_mod_cast huHi_ltS)
        have hratio : (1 - (uHi : ℝ) / SR) / ((uHi : ℝ) / SR) ≤ (1 - x * invSqrt2) / (x * invSqrt2) := by
          rw [div_le_div_iff₀ huHi_posR hprod_pos]; nlinarith
        have hlog_le := Real.log_le_log (div_pos (by linarith) huHi_posR) hratio
        rcases le_total (0 : ℤ) (hpPt uHi).lo with h | h
        · rw [max_eq_right h]; exact le_trans (hpPt_mem huHi_pos huHi_ltS).1 hlog_le
        · rw [max_eq_left h]; simp only [Int.cast_zero, zero_div]; exact hlog_nn
    · dsimp only
      have huLo_posR : 0 < (uLo : ℝ) / SR := div_pos (Int.cast_pos.mpr huLo_pos) SR_pos
      have hratio : (1 - x * invSqrt2) / (x * invSqrt2) ≤ (1 - (uLo : ℝ) / SR) / ((uLo : ℝ) / SR) := by
        rw [div_le_div_iff₀ hprod_pos huLo_posR]; nlinarith
      exact le_trans (Real.log_le_log (div_pos (by linarith) hprod_pos) hratio) (hpPt_mem huLo_pos huLo_lt).2
  · -- Right piece: `IS2_HI ≤ a`
    have hR : IS2_HI ≤ a := hsplit.resolve_left hL
    have hIS_lt : invSqrt2 < (IS2_HI : ℝ) / SR := by
      have hsq : invSqrt2 ^ 2 < ((IS2_HI : ℝ) / SR) ^ 2 := by
        rw [invSqrt2_sq]; unfold IS2_HI SR S; norm_num
      have hpos : (0 : ℝ) ≤ (IS2_HI : ℝ) / SR := by unfold IS2_HI SR S; norm_num
      nlinarith [invSqrt2_pos, hpos]
    have hxi : ¬ x ≤ invSqrt2 := not_le.mpr (lt_of_lt_of_le hIS_lt
      (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hR) (le_of_lt SR_pos)) hx0))
    unfold psiDeriv; simp only [hxi, ↓reduceIte]
    have hpr_mem : (psiRangeIv a b).Mem (Real.sqrt (binEnt (x ^ 2))) := by
      have h := psiRangeIv_mem ha hab hb hx0 hx1
      unfold psiTwoPiece at h; simp only [hxi, ↓reduceIte] at h; exact h
    have hx2_ge : 1 / 2 ≤ x ^ 2 := by
      have : invSqrt2 ^ 2 ≤ x ^ 2 := by nlinarith [invSqrt2_pos, lt_of_not_ge hxi]
      rwa [invSqrt2_sq] at this
    have hx2_lt1 : x ^ 2 < 1 := by nlinarith
    have hx2_pos : 0 < x ^ 2 := by linarith
    have hlog_np : Real.log ((1 - x ^ 2) / x ^ 2) ≤ 0 := by
      apply Real.log_nonpos (div_nonneg (by linarith) (le_of_lt hx2_pos))
      rw [div_le_one hx2_pos]; linarith
    set sqLo := max (S / 2) (fdiv (a * a) S)
    set sqHi := min (S - 1) (cdiv (b * b) S)
    refine ivDivPos_mem (hpr_pos hL) (ivMul_mem ⟨hx0, hx1⟩ ?_) hpr_mem
    constructor
    · dsimp only
      have hsqHi_b := sqHi_bounds (by omega) hb
      have hx2_le_sqHi : x ^ 2 ≤ (sqHi : ℝ) / SR := by
        have h1 : x ^ 2 ≤ ((cdiv (b * b) S : ℤ) : ℝ) / SR := by
          rw [sq]; exact le_cdiv_mul (le_of_lt hx_pos) (le_of_lt hx_pos) hx1 hx1
        have h2 : x ^ 2 ≤ ((S - 1 : ℤ) : ℝ) / SR := by
          have hb9 : x ≤ ((S - 10 : ℤ) : ℝ) / SR :=
            le_trans hx1 (div_le_div_of_nonneg_right (by exact_mod_cast hb) (le_of_lt SR_pos))
          have hsq : (((S - 10 : ℤ) : ℝ) / SR) ^ 2 ≤ ((S - 1 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
          nlinarith
        dsimp only [sqHi]
        rcases le_total (S - 1) (cdiv (b * b) S) with h | h
        · rw [min_eq_left h]; exact h2
        · rw [min_eq_right h]; exact h1
      have hsqHi_posR : 0 < (sqHi : ℝ) / SR := div_pos (Int.cast_pos.mpr hsqHi_b.1) SR_pos
      have hsqHi_lt1 : (sqHi : ℝ) / SR < 1 := (div_lt_one SR_pos).mpr (by exact_mod_cast hsqHi_b.2)
      have hratio : (1 - (sqHi : ℝ) / SR) / ((sqHi : ℝ) / SR) ≤ (1 - x ^ 2) / x ^ 2 := by
        rw [div_le_div_iff₀ hsqHi_posR hx2_pos]; nlinarith
      exact le_trans (hpPt_mem hsqHi_b.1 hsqHi_b.2).1 (Real.log_le_log (div_pos (by linarith) hsqHi_posR) hratio)
    · dsimp only
      split_ifs with hbot
      · simp only [Int.cast_zero, zero_div]; exact hlog_np
      · have hsqLo_gt : S / 2 < sqLo := lt_of_not_ge hbot
        have hsqLo_pos : 0 < sqLo := lt_trans (by unfold S; omega) hsqLo_gt
        have hsqLo_ltS : sqLo < S := by
          have h1 : fdiv (a * a) S < S := by
            have haS : a < S := by omega
            have hprod : a * a < S * S := by nlinarith
            unfold fdiv S at *; omega
          exact max_lt (by unfold S; omega) h1
        have hsqLo_le_x2 : (sqLo : ℝ) / SR ≤ x ^ 2 := by
          have hEq : sqLo = fdiv (a * a) S := by
            dsimp only [sqLo]; exact max_eq_right (le_of_lt (lt_of_not_ge fun h => hbot (max_le (le_refl _) h)))
          rw [hEq, sq]; exact fdiv_mul_le (by omega) (by omega) hx0 hx0
        have hsqLo_posR : 0 < (sqLo : ℝ) / SR := div_pos (Int.cast_pos.mpr hsqLo_pos) SR_pos
        have hratio : (1 - x ^ 2) / x ^ 2 ≤ (1 - (sqLo : ℝ) / SR) / ((sqLo : ℝ) / SR) := by
          rw [div_le_div_iff₀ hx2_pos hsqLo_posR]; nlinarith
        have hlog_le := Real.log_le_log (div_pos (by linarith) hx2_pos) hratio
        rcases le_total (hpPt sqLo).hi (0 : ℤ) with h | h
        · rw [min_eq_right h]; exact le_trans hlog_le (hpPt_mem hsqLo_pos hsqLo_ltS).2
        · rw [min_eq_left h]; simp only [Int.cast_zero, zero_div]; exact hlog_np

/-- Partial derivative of `M_gap` with respect to `x` (away from `invSqrt2`). -/
noncomputable def dM_dx (x y : ℝ) : ℝ :=
  ((C0_NUM : ℝ) / SR) * (y * Real.log ((1 - x * y) / (x * y))) +
  ((C4_NUM : ℝ) / SR) * (psiDeriv x * psiTwoPiece y) -
  binEnt y - y * Real.log ((1 - x) / x)

lemma hasDerivAt_M_gap_x {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hxi : x ≠ invSqrt2) :
    HasDerivAt (fun t => M_gap t y) (dM_dx x y) x := by
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have hxy1 : x * y < 1 := by nlinarith
  have hd_xy : HasDerivAt (fun t : ℝ => binEnt (t * y))
      (Real.log ((1 - x * y) / (x * y)) * y) x := by
    simpa [Function.comp_def] using (hasDerivAt_binEnt hxy0 hxy1).comp x (by simpa using (hasDerivAt_id x).mul_const y)
  have hd_psi : HasDerivAt psiTwoPiece (psiDeriv x) x := by
    rcases lt_or_gt_of_ne hxi with h | h
    · exact hasDerivAt_psiTwoPiece_left hx0 h
    · exact hasDerivAt_psiTwoPiece_right h hx1
  have h1 := hd_xy.const_mul ((C0_NUM : ℝ) / SR)
  have h2 := (hd_psi.mul_const (psiTwoPiece y)).const_mul ((C4_NUM : ℝ) / SR)
  have h3 := (hasDerivAt_id x).mul_const (binEnt y)
  have h4 := (hasDerivAt_binEnt hx0 hx1).const_mul y
  have h := ((h1.add h2).sub h3).sub h4
  have hfn : ((((fun t => ((C0_NUM : ℝ) / SR) * binEnt (t * y)) +
      fun t => ((C4_NUM : ℝ) / SR) * (psiTwoPiece t * psiTwoPiece y)) -
      fun t => id t * binEnt y) - fun t => y * binEnt t) = fun t => M_gap t y := by
    ext t; simp [M_gap]
  rw [hfn] at h
  convert h using 1
  unfold dM_dx; ring

/-! ### Sound Box Checkers (`checkBoxMono`, `checkBoxMVT`) & `BoxTree` -/

/-- Pure monotonicity box check (works even when straddling `invSqrt2`!). -/
def checkBoxMono (x0 x1 y0 y1 : ℤ) : Bool :=
  if 10 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ S - 10 ∧ 10 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ S - 10 then
    let xyLo := fdiv (x0 * y0) S
    let xyHi := min (S - 1) (cdiv (x1 * y1) S)
    if 0 < xyLo ∧ xyLo ≤ xyHi ∧ xyHi < S then
      let hxy := hRangeIv xyLo xyHi
      let px := psiRangeIv x0 x1
      let py := psiRangeIv y0 y1
      let hx := hRangeIv x0 x1
      let hy := hRangeIv y0 y1
      let lhs := ivAdd (ivScaleRat C0_NUM S hxy) (ivScaleRat C4_NUM S (ivMul px py))
      let rhs := ivAdd (ivMul ⟨x0, x1⟩ hy) (ivMul ⟨y0, y1⟩ hx)
      decide (rhs.hi ≤ lhs.lo)
    else false
  else false

/-- Interval enclosure of `M_gap (cx/S) (cy/S)`. -/
def MmidIv (cx cy cxyLo cxyHi : ℤ) : Iv :=
  ivSub
    (ivAdd (ivScaleRat C0_NUM S (hRangeIv cxyLo cxyHi))
      (ivScaleRat C4_NUM S (ivMul (psiRangeIv cx cx) (psiRangeIv cy cy))))
    (ivAdd (ivMul ⟨cx, cx⟩ (binEntPt cy)) (ivMul ⟨cy, cy⟩ (binEntPt cx)))

/-- Interval enclosure of `dM_dx u v` on `[x0/S, x1/S] × [y0/S, y1/S]` given `[xyLo/S, xyHi/S] ∋ u * v`. -/
def dMIv (x0 x1 y0 y1 xyLo xyHi : ℤ) : Iv :=
  ivSub
    (ivAdd (ivScaleRat C0_NUM S (ivMul ⟨y0, y1⟩ (hpRangeIv xyLo xyHi)))
      (ivScaleRat C4_NUM S (ivMul (psiDerivIv x0 x1) (psiRangeIv y0 y1))))
    (ivAdd (hRangeIv y0 y1) (ivMul ⟨y0, y1⟩ (hpRangeIv x0 x1)))

/-- First-order mean-value box check around `(cx, cy)` (when neither side straddles `invSqrt2`). -/
def checkBoxMVT (x0 x1 y0 y1 : ℤ) : Bool :=
  if 10 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ S - 10 ∧ 10 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ S - 10 then
    if (x1 ≤ IS2_LO ∨ IS2_HI ≤ x0) ∧ (y1 ≤ IS2_LO ∨ IS2_HI ≤ y0) then
      let cx := (x0 + x1) / 2
      let cy := (y0 + y1) / 2
      let rx := max (cx - x0) (x1 - cx)
      let ry := max (cy - y0) (y1 - cy)
      let cxyLo := fdiv (cx * cy) S
      let cxyHi := min (S - 1) (cdiv (cx * cy) S)
      let xyLo := fdiv (x0 * y0) S
      let xyHi := min (S - 1) (cdiv (x1 * y1) S)
      if 0 < cxyLo ∧ cxyLo ≤ cxyHi ∧ cxyHi < S ∧ 0 < xyLo ∧ xyLo ≤ xyHi ∧ xyHi < S then
        let px := psiRangeIv x0 x1
        let py := psiRangeIv y0 y1
        if 0 < px.lo ∧ 0 < py.lo then
          let Mmid := MmidIv cx cy cxyLo cxyHi
          let dMx := dMIv x0 x1 y0 y1 xyLo xyHi
          let dMy := dMIv y0 y1 x0 x1 xyLo xyHi
          let Mx := max (|dMx.lo|) (|dMx.hi|)
          let My := max (|dMy.lo|) (|dMy.hi|)
          let err := cdiv (Mx * rx + My * ry) S
          decide (err ≤ Mmid.lo)
        else false
      else false
    else false
  else false

private lemma xy_prod_mem {x0 x1 y0 y1 : ℤ} {x y : ℝ}
    (hx0 : 10 ≤ x0) (hx1 : x1 ≤ S - 10) (hy0 : 10 ≤ y0) (hy1 : y1 ≤ S - 10)
    (hx_lo : (x0 : ℝ) / SR ≤ x) (hx_hi : x ≤ (x1 : ℝ) / SR)
    (hy_lo : (y0 : ℝ) / SR ≤ y) (hy_hi : y ≤ (y1 : ℝ) / SR) :
    ((fdiv (x0 * y0) S : ℤ) : ℝ) / SR ≤ x * y ∧
    x * y ≤ ((min (S - 1) (cdiv (x1 * y1) S) : ℤ) : ℝ) / SR := by
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < x0 by omega)) SR_pos) hx_lo
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < y0 by omega)) SR_pos) hy_lo
  constructor
  · exact fdiv_mul_le (by omega) (by omega) hx_lo hy_lo
  · have h1 : x * y ≤ ((cdiv (x1 * y1) S : ℤ) : ℝ) / SR :=
      le_cdiv_mul (le_of_lt hx_pos) (le_of_lt hy_pos) hx_hi hy_hi
    have h2 : x * y ≤ ((S - 1 : ℤ) : ℝ) / SR := by
      have hxb : x ≤ ((S - 10 : ℤ) : ℝ) / SR :=
        le_trans hx_hi (div_le_div_of_nonneg_right (by exact_mod_cast hx1) (le_of_lt SR_pos))
      have hyb : y ≤ ((S - 10 : ℤ) : ℝ) / SR :=
        le_trans hy_hi (div_le_div_of_nonneg_right (by exact_mod_cast hy1) (le_of_lt SR_pos))
      have hsq : (((S - 10 : ℤ) : ℝ) / SR) * (((S - 10 : ℤ) : ℝ) / SR) ≤ ((S - 1 : ℤ) : ℝ) / SR := by
        unfold SR S; norm_num
      nlinarith
    rcases le_total (S - 1) (cdiv (x1 * y1) S) with h | h
    · rw [min_eq_left h]; exact h2
    · rw [min_eq_right h]; exact h1

private lemma ite_false_eq_true {p : Prop} [Decidable p] {b : Bool}
    (h : (if p then b else false) = true) : p ∧ b = true := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte, Bool.false_eq_true] at h

lemma checkBoxMono_sound {x0 x1 y0 y1 : ℤ} (h : checkBoxMono x0 x1 y0 y1 = true)
    {x y : ℝ} (hx_lo : (x0 : ℝ) / SR ≤ x) (hx_hi : x ≤ (x1 : ℝ) / SR)
    (hy_lo : (y0 : ℝ) / SR ≤ y) (hy_hi : y ≤ (y1 : ℝ) / SR) :
    0 ≤ M_gap x y := by
  unfold checkBoxMono at h
  obtain ⟨h1, h⟩ := ite_false_eq_true h
  obtain ⟨hx0, hxle, hx1, hy0, hyle, hy1⟩ := h1
  set xyLo := fdiv (x0 * y0) S
  set xyHi := min (S - 1) (cdiv (x1 * y1) S)
  obtain ⟨h2, h⟩ := ite_false_eq_true h
  obtain ⟨hxyLo0, hxyLe, hxyHiS⟩ := h2
  set hxy := hRangeIv xyLo xyHi
  set px := psiRangeIv x0 x1
  set py := psiRangeIv y0 y1
  set hx := hRangeIv x0 x1
  set hy := hRangeIv y0 y1
  set lhs := ivAdd (ivScaleRat C0_NUM S hxy) (ivScaleRat C4_NUM S (ivMul px py))
  set rhs := ivAdd (ivMul ⟨x0, x1⟩ hy) (ivMul ⟨y0, y1⟩ hx)
  have hleZ : rhs.hi ≤ lhs.lo := of_decide_eq_true h
  have hxy_m := xy_prod_mem hx0 hx1 hy0 hy1 hx_lo hx_hi hy_lo hy_hi
  have hhxy := hRangeIv_mem hxyLo0 hxyLe hxyHiS hxy_m.1 hxy_m.2
  have hpx := psiRangeIv_mem hx0 hxle hx1 hx_lo hx_hi
  have hpy := psiRangeIv_mem hy0 hyle hy1 hy_lo hy_hi
  have hhx := hRangeIv_mem (by omega) hxle (by omega) hx_lo hx_hi
  have hhy := hRangeIv_mem (by omega) hyle (by omega) hy_lo hy_hi
  have hlhs : lhs.Mem (((C0_NUM : ℝ) / (S : ℝ)) * binEnt (x * y) +
      ((C4_NUM : ℝ) / (S : ℝ)) * (psiTwoPiece x * psiTwoPiece y)) :=
    ivAdd_mem (ivScaleRat_mem (p := C0_NUM) (q := S) (by decide) S_pos hhxy)
      (ivScaleRat_mem (p := C4_NUM) (q := S) (by decide) S_pos (ivMul_mem hpx hpy))
  have hrhs : rhs.Mem (x * binEnt y + y * binEnt x) :=
    ivAdd_mem (ivMul_mem ⟨hx_lo, hx_hi⟩ hhy) (ivMul_mem ⟨hy_lo, hy_hi⟩ hhx)
  have hle : (rhs.hi : ℝ) / SR ≤ (lhs.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hleZ) (le_of_lt SR_pos)
  have h1' := hlhs.1
  have h2' := hrhs.2
  unfold M_gap SR at h1' h2' hle ⊢
  linarith

/-- 1D Lipschitz bound from `HasDerivAt` via MVT (`exists_hasDerivAt_eq_slope`). -/
private lemma abs_sub_le_of_deriv_bound {f f' : ℝ → ℝ} {a b M : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hbnd : ∀ t ∈ Set.Icc a b, |f' t| ≤ M)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    |f v - f u| ≤ M * |v - u| := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hd t ⟨le_trans hu.1 ht.1, le_trans ht.2 hv.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨le_trans hu.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hv.2⟩)
    have hsub : 0 < v - u := by linarith
    have hEq : f v - f u = f' c * (v - u) := by
      rw [hslope]; field_simp [ne_of_gt hsub]
    rw [hEq, abs_mul, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (hbnd c ⟨le_trans hu.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩) (le_of_lt hsub)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun t ht => (hd t ⟨le_trans hv.1 ht.1, le_trans ht.2 hu.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨le_trans hv.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hu.2⟩)
    have hsub : 0 < u - v := by linarith
    have hEq : f v - f u = -(f' c * (u - v)) := by
      have : f u - f v = f' c * (u - v) := by rw [hslope]; field_simp [ne_of_gt hsub]
      linarith
    rw [hEq, abs_neg, abs_mul, abs_of_pos hsub, show |v - u| = u - v by rw [abs_of_neg (by linarith)]; ring]
    exact mul_le_mul_of_nonneg_right (hbnd c ⟨le_trans hv.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hu.2⟩) (le_of_lt hsub)

private lemma abs_le_max_iv {iv : Iv} {v : ℝ} (h : iv.Mem v) :
    |v| ≤ ((max (|iv.lo|) (|iv.hi|) : ℤ) : ℝ) / SR := by
  set M := max (|iv.lo|) (|iv.hi|)
  rw [abs_le]
  have hlo : -((M : ℝ) / SR) ≤ (iv.lo : ℝ) / SR := by
    rw [← neg_div]; apply div_le_div_of_nonneg_right _ (le_of_lt SR_pos)
    have : -M ≤ iv.lo := by dsimp [M]; linarith [neg_abs_le iv.lo, le_max_left |iv.lo| |iv.hi|]
    exact_mod_cast this
  have hhi : (iv.hi : ℝ) / SR ≤ (M : ℝ) / SR := by
    apply div_le_div_of_nonneg_right _ (le_of_lt SR_pos)
    have : iv.hi ≤ M := by dsimp [M]; exact le_trans (le_abs_self iv.hi) (le_max_right _ _)
    exact_mod_cast this
  exact ⟨le_trans hlo h.1, le_trans h.2 hhi⟩

private lemma max_abs_iv_nonneg (iv : Iv) :
    (0 : ℝ) ≤ ((max (|iv.lo|) (|iv.hi|) : ℤ) : ℝ) / SR :=
  div_nonneg (by exact_mod_cast le_trans (abs_nonneg iv.lo) (le_max_left _ _)) (le_of_lt SR_pos)

private lemma MmidIv_mem {cx cy cxyLo cxyHi : ℤ}
    (hcx0 : 10 ≤ cx) (hcx1 : cx ≤ S - 10) (hcy0 : 10 ≤ cy) (hcy1 : cy ≤ S - 10)
    (h0 : 0 < cxyLo) (hle : cxyLo ≤ cxyHi) (hS : cxyHi < S)
    (hlo : (cxyLo : ℝ) / SR ≤ ((cx : ℝ) / SR) * ((cy : ℝ) / SR))
    (hhi : ((cx : ℝ) / SR) * ((cy : ℝ) / SR) ≤ (cxyHi : ℝ) / SR) :
    (MmidIv cx cy cxyLo cxyHi).Mem (M_gap ((cx : ℝ) / SR) ((cy : ℝ) / SR)) := by
  have h1 := hRangeIv_mem h0 hle hS hlo hhi
  have h2 := psiRangeIv_mem hcx0 (le_refl cx) hcx1 (le_refl _) (le_refl _)
  have h3 := psiRangeIv_mem hcy0 (le_refl cy) hcy1 (le_refl _) (le_refl _)
  have h4 := binEntPt_mem (n := cy) (by omega) (by omega)
  have h5 := binEntPt_mem (n := cx) (by omega) (by omega)
  have hsub := ivSub_mem
    (ivAdd_mem (ivScaleRat_mem (p := C0_NUM) (q := S) (by decide) S_pos h1)
      (ivScaleRat_mem (p := C4_NUM) (q := S) (by decide) S_pos (ivMul_mem h2 h3)))
    (ivAdd_mem (ivMul_mem (Iv.mem_pt cx) h4) (ivMul_mem (Iv.mem_pt cy) h5))
  have hEq : ((C0_NUM : ℝ) / (S : ℝ)) * binEnt ((cx : ℝ) / SR * ((cy : ℝ) / SR)) +
      ((C4_NUM : ℝ) / (S : ℝ)) * (psiTwoPiece ((cx : ℝ) / SR) * psiTwoPiece ((cy : ℝ) / SR)) -
      ((cx : ℝ) / SR * binEnt ((cy : ℝ) / SR) + (cy : ℝ) / SR * binEnt ((cx : ℝ) / SR)) =
      M_gap ((cx : ℝ) / SR) ((cy : ℝ) / SR) := by
    unfold M_gap SR; ring
  rw [hEq] at hsub
  exact hsub

private lemma dMIv_mem {x0 x1 y0 y1 xyLo xyHi : ℤ}
    (hx0 : 10 ≤ x0) (hxle : x0 ≤ x1) (hx1 : x1 ≤ S - 10)
    (hy0 : 10 ≤ y0) (hyle : y0 ≤ y1) (hy1 : y1 ≤ S - 10)
    (hsplit : x1 ≤ IS2_LO ∨ IS2_HI ≤ x0) (hpx0 : 0 < (psiRangeIv x0 x1).lo)
    (h0 : 0 < xyLo) (hle : xyLo ≤ xyHi) (hS : xyHi < S)
    {u v : ℝ} (hu0 : (x0 : ℝ) / SR ≤ u) (hu1 : u ≤ (x1 : ℝ) / SR)
    (hv0 : (y0 : ℝ) / SR ≤ v) (hv1 : v ≤ (y1 : ℝ) / SR)
    (huv0 : (xyLo : ℝ) / SR ≤ u * v) (huv1 : u * v ≤ (xyHi : ℝ) / SR) :
    (dMIv x0 x1 y0 y1 xyLo xyHi).Mem (dM_dx u v) := by
  have hv_iv : (⟨y0, y1⟩ : Iv).Mem v := ⟨hv0, hv1⟩
  have h1 := ivScaleRat_mem (p := C0_NUM) (q := S) (by decide) S_pos
    (ivMul_mem hv_iv (hpRangeIv_mem h0 hle hS huv0 huv1))
  have h2 := ivScaleRat_mem (p := C4_NUM) (q := S) (by decide) S_pos
    (ivMul_mem (psiDerivIv_mem hx0 hxle hx1 hsplit (fun _ => hpx0) hu0 hu1)
      (psiRangeIv_mem hy0 hyle hy1 hv0 hv1))
  have h3 := hRangeIv_mem (by omega) hyle (by omega) hv0 hv1
  have h4 := ivMul_mem hv_iv (hpRangeIv_mem (by omega) hxle (by omega) hu0 hu1)
  have hsub := ivSub_mem (ivAdd_mem h1 h2) (ivAdd_mem h3 h4)
  have hEq : ((C0_NUM : ℝ) / (S : ℝ)) * (v * Real.log ((1 - u * v) / (u * v))) +
      ((C4_NUM : ℝ) / (S : ℝ)) * (psiDeriv u * psiTwoPiece v) -
      (binEnt v + v * Real.log ((1 - u) / u)) = dM_dx u v := by
    unfold dM_dx SR; ring
  rw [hEq] at hsub
  exact hsub

lemma checkBoxMVT_sound {x0 x1 y0 y1 : ℤ} (h : checkBoxMVT x0 x1 y0 y1 = true)
    {x y : ℝ} (hx_lo : (x0 : ℝ) / SR ≤ x) (hx_hi : x ≤ (x1 : ℝ) / SR)
    (hy_lo : (y0 : ℝ) / SR ≤ y) (hy_hi : y ≤ (y1 : ℝ) / SR) :
    0 ≤ M_gap x y := by
  unfold checkBoxMVT at h
  obtain ⟨h1, h⟩ := ite_false_eq_true h
  obtain ⟨hx0, hxle, hx1, hy0, hyle, hy1⟩ := h1
  obtain ⟨h2, h⟩ := ite_false_eq_true h
  obtain ⟨hxsplit, hysplit⟩ := h2
  set cx := (x0 + x1) / 2
  set cy := (y0 + y1) / 2
  set rx := max (cx - x0) (x1 - cx)
  set ry := max (cy - y0) (y1 - cy)
  set cxyLo := fdiv (cx * cy) S
  set cxyHi := min (S - 1) (cdiv (cx * cy) S)
  set xyLo := fdiv (x0 * y0) S
  set xyHi := min (S - 1) (cdiv (x1 * y1) S)
  obtain ⟨h3, h⟩ := ite_false_eq_true h
  obtain ⟨hcxyLo0, hcxyLe, hcxyHiS, hxyLo0, hxyLe, hxyHiS⟩ := h3
  obtain ⟨h4, h⟩ := ite_false_eq_true h
  obtain ⟨hpx0, hpy0⟩ := h4
  set Mmid := MmidIv cx cy cxyLo cxyHi
  set dMx := dMIv x0 x1 y0 y1 xyLo xyHi
  set dMy := dMIv y0 y1 x0 x1 xyLo xyHi
  set Mx := max (|dMx.lo|) (|dMx.hi|)
  set My := max (|dMy.lo|) (|dMy.hi|)
  set err := cdiv (Mx * rx + My * ry) S
  have hleZ : err ≤ Mmid.lo := of_decide_eq_true h
  have hcx_lo : x0 ≤ cx := by dsimp [cx]; omega
  have hcx_hi : cx ≤ x1 := by dsimp [cx]; omega
  have hcy_lo : y0 ≤ cy := by dsimp [cy]; omega
  have hcy_hi : cy ≤ y1 := by dsimp [cy]; omega
  -- Step 1: Lower bound `M_gap (cx/S) (cy/S)` via `Mmid`!
  have hMmid : (Mmid.lo : ℝ) / SR ≤ M_gap ((cx : ℝ) / SR) ((cy : ℝ) / SR) := by
    have hcxy := xy_prod_mem (by omega) (by omega) (by omega) (by omega)
      (le_refl ((cx : ℝ) / SR)) (le_refl _) (le_refl ((cy : ℝ) / SR)) (le_refl _)
    exact (MmidIv_mem (by omega) (by omega) (by omega) (by omega) hcxyLo0 hcxyLe hcxyHiS hcxy.1 hcxy.2).1
  -- Step 2: Uniform derivative bounds `|dM_dx t v| ≤ Mx/S` and `|dM_dx v t| ≤ My/S` on the box!
  have hMx_nn : (0 : ℝ) ≤ (Mx : ℝ) / SR := max_abs_iv_nonneg dMx
  have hMy_nn : (0 : ℝ) ≤ (My : ℝ) / SR := max_abs_iv_nonneg dMy
  have hdMx_bnd : ∀ u v : ℝ,
      u ∈ Set.Icc ((x0 : ℝ) / SR) ((x1 : ℝ) / SR) →
      v ∈ Set.Icc ((y0 : ℝ) / SR) ((y1 : ℝ) / SR) →
      |dM_dx u v| ≤ (Mx : ℝ) / SR := by
    intro u v hu hv
    have huv := xy_prod_mem hx0 hx1 hy0 hy1 hu.1 hu.2 hv.1 hv.2
    exact abs_le_max_iv (dMIv_mem hx0 hxle hx1 hy0 hyle hy1 hxsplit hpx0 hxyLo0 hxyLe hxyHiS
      hu.1 hu.2 hv.1 hv.2 huv.1 huv.2)
  have hdMy_bnd : ∀ u v : ℝ,
      u ∈ Set.Icc ((x0 : ℝ) / SR) ((x1 : ℝ) / SR) →
      v ∈ Set.Icc ((y0 : ℝ) / SR) ((y1 : ℝ) / SR) →
      |dM_dx v u| ≤ (My : ℝ) / SR := by
    intro u v hu hv
    have huv := xy_prod_mem hx0 hx1 hy0 hy1 hu.1 hu.2 hv.1 hv.2
    rw [mul_comm u v] at huv
    exact abs_le_max_iv (dMIv_mem hy0 hyle hy1 hx0 hxle hx1 hysplit hpy0 hxyLo0 hxyLe hxyHiS
      hv.1 hv.2 hu.1 hu.2 huv.1 huv.2)
  have herr_le : ((Mx : ℝ) / SR) * ((rx : ℝ) / SR) + ((My : ℝ) / SR) * ((ry : ℝ) / SR) ≤
      (err : ℝ) / SR := by
    calc ((Mx : ℝ) / SR) * ((rx : ℝ) / SR) + ((My : ℝ) / SR) * ((ry : ℝ) / SR)
        = (((Mx * rx + My * ry : ℤ) : ℝ) / SR) / SR := by push_cast; ring
      _ ≤ (err : ℝ) / SR :=
          div_le_div_of_nonneg_right (div_le_cdiv S_pos) (le_of_lt SR_pos)
  clear h hpx0 hpy0
  clear_value Mmid dMx dMy Mx My err
  -- Neither `[x0/S, x1/S]` nor `[y0/S, y1/S]` contains `invSqrt2`!
  have hIS_strict : (IS2_LO : ℝ) / SR < invSqrt2 ∧ invSqrt2 < (IS2_HI : ℝ) / SR := by
    constructor
    · have hsq : ((IS2_LO : ℝ) / SR) ^ 2 < invSqrt2 ^ 2 := by
        rw [invSqrt2_sq]; unfold IS2_LO SR S; norm_num
      have hpos : (0 : ℝ) ≤ (IS2_LO : ℝ) / SR := by unfold IS2_LO SR S; norm_num
      nlinarith [invSqrt2_pos, hpos]
    · have hsq : invSqrt2 ^ 2 < ((IS2_HI : ℝ) / SR) ^ 2 := by
        rw [invSqrt2_sq]; unfold IS2_HI SR S; norm_num
      have hpos : (0 : ℝ) ≤ (IS2_HI : ℝ) / SR := by unfold IS2_HI SR S; norm_num
      nlinarith [invSqrt2_pos, hpos]
  have hx_ne : ∀ t ∈ Set.Icc ((x0 : ℝ) / SR) ((x1 : ℝ) / SR), t ≠ invSqrt2 := by
    intro t ht
    rcases hxsplit with hL | hR
    · exact ne_of_lt (lt_of_le_of_lt (le_trans ht.2 (div_le_div_of_nonneg_right (by exact_mod_cast hL) (le_of_lt SR_pos))) hIS_strict.1)
    · exact ne_of_gt (lt_of_lt_of_le hIS_strict.2 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hR) (le_of_lt SR_pos)) ht.1))
  have hy_ne : ∀ t ∈ Set.Icc ((y0 : ℝ) / SR) ((y1 : ℝ) / SR), t ≠ invSqrt2 := by
    intro t ht
    rcases hysplit with hL | hR
    · exact ne_of_lt (lt_of_le_of_lt (le_trans ht.2 (div_le_div_of_nonneg_right (by exact_mod_cast hL) (le_of_lt SR_pos))) hIS_strict.1)
    · exact ne_of_gt (lt_of_lt_of_le hIS_strict.2 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hR) (le_of_lt SR_pos)) ht.1))
  -- Step 3: Apply 1D MVT along `(cx/S, cy/S) → (x, cy/S) → (x, y)`!
  have hcy_mem : (cy : ℝ) / SR ∈ Set.Icc ((y0 : ℝ) / SR) ((y1 : ℝ) / SR) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hcy_lo) (le_of_lt SR_pos),
     div_le_div_of_nonneg_right (by exact_mod_cast hcy_hi) (le_of_lt SR_pos)⟩
  have hcx_mem : (cx : ℝ) / SR ∈ Set.Icc ((x0 : ℝ) / SR) ((x1 : ℝ) / SR) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hcx_lo) (le_of_lt SR_pos),
     div_le_div_of_nonneg_right (by exact_mod_cast hcx_hi) (le_of_lt SR_pos)⟩
  have hleg1 : |M_gap x ((cy : ℝ) / SR) - M_gap ((cx : ℝ) / SR) ((cy : ℝ) / SR)| ≤
      ((Mx : ℝ) / SR) * |x - (cx : ℝ) / SR| :=
    abs_sub_le_of_deriv_bound
      (fun t ht => hasDerivAt_M_gap_x
        (lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < x0 by omega)) SR_pos) ht.1)
        (lt_of_le_of_lt ht.2 ((div_lt_one SR_pos).mpr (by exact_mod_cast (show x1 < S by omega))))
        (div_pos (by exact_mod_cast (show 0 < cy by omega)) SR_pos)
        ((div_lt_one SR_pos).mpr (by exact_mod_cast (show cy < S by omega)))
        (hx_ne t ht))
      (fun t ht => hdMx_bnd t ((cy : ℝ) / SR) ht hcy_mem) hcx_mem ⟨hx_lo, hx_hi⟩
  have hleg2 : |M_gap x y - M_gap x ((cy : ℝ) / SR)| ≤
      ((My : ℝ) / SR) * |y - (cy : ℝ) / SR| := by
    rw [M_gap_symm x y, M_gap_symm x ((cy : ℝ) / SR)]
    exact abs_sub_le_of_deriv_bound
      (fun t ht => hasDerivAt_M_gap_x
        (lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < y0 by omega)) SR_pos) ht.1)
        (lt_of_le_of_lt ht.2 ((div_lt_one SR_pos).mpr (by exact_mod_cast (show y1 < S by omega))))
        (lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0 < x0 by omega)) SR_pos) hx_lo)
        (lt_of_le_of_lt hx_hi ((div_lt_one SR_pos).mpr (by exact_mod_cast (show x1 < S by omega))))
        (hy_ne t ht))
      (fun t ht => hdMy_bnd x t ⟨hx_lo, hx_hi⟩ ht) hcy_mem ⟨hy_lo, hy_hi⟩
  have hdx : |x - (cx : ℝ) / SR| ≤ (rx : ℝ) / SR := by
    rw [abs_le]
    have h1 : (cx - rx : ℤ) ≤ x0 := by dsimp [rx]; omega
    have h2 : x1 ≤ cx + rx := by dsimp [rx]; omega
    constructor
    · have : ((cx - rx : ℤ) : ℝ) / SR ≤ (x0 : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt SR_pos)
      push_cast at this; rw [sub_div] at this; linarith
    · have : (x1 : ℝ) / SR ≤ ((cx + rx : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt SR_pos)
      push_cast at this; rw [add_div] at this; linarith
  have hdy : |y - (cy : ℝ) / SR| ≤ (ry : ℝ) / SR := by
    rw [abs_le]
    have h1 : (cy - ry : ℤ) ≤ y0 := by dsimp [ry]; omega
    have h2 : y1 ≤ cy + ry := by dsimp [ry]; omega
    constructor
    · have : ((cy - ry : ℤ) : ℝ) / SR ≤ (y0 : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt SR_pos)
      push_cast at this; rw [sub_div] at this; linarith
    · have : (y1 : ℝ) / SR ≤ ((cy + ry : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt SR_pos)
      push_cast at this; rw [add_div] at this; linarith
  have hcert : (err : ℝ) / SR ≤ M_gap ((cx : ℝ) / SR) ((cy : ℝ) / SR) :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hleZ) (le_of_lt SR_pos)) hMmid
  have htri1 : ((Mx : ℝ) / SR) * |x - (cx : ℝ) / SR| ≤ ((Mx : ℝ) / SR) * ((rx : ℝ) / SR) :=
    mul_le_mul_of_nonneg_left hdx hMx_nn
  have htri2 : ((My : ℝ) / SR) * |y - (cy : ℝ) / SR| ≤ ((My : ℝ) / SR) * ((ry : ℝ) / SR) :=
    mul_le_mul_of_nonneg_left hdy hMy_nn
  have habs1 := (abs_le.mp hleg1).1
  have habs2 := (abs_le.mp hleg2).1
  linarith

/-! ### Binary Space Partition Tree `BoxTree` & 5-Line Coverage Soundness -/

/-- Binary space partition tree of a 2D rectangle (with `skip` for sub-boxes strictly below `x = y`). -/
inductive BoxTree where
  | skip : BoxTree
  | leaf : BoxTree
  | splitX (xm : ℤ) (left right : BoxTree) : BoxTree
  | splitY (ym : ℤ) (bot top : BoxTree) : BoxTree
  deriving DecidableEq, Repr

/-- Kernel-decidable verification of a `BoxTree` covering `{ (x, y) ∈ [x0/S, x1/S] × [y0/S, y1/S] | x ≤ y }`. -/
def BoxTree.check : BoxTree → ℤ → ℤ → ℤ → ℤ → Bool
  | .skip, x0, _, _, y1 => decide (y1 < x0)
  | .leaf, x0, x1, y0, y1 => checkBoxMono x0 x1 y0 y1 || checkBoxMVT x0 x1 y0 y1
  | .splitX xm l r, x0, x1, y0, y1 =>
      decide (x0 ≤ xm ∧ xm ≤ x1) && l.check x0 xm y0 y1 && r.check xm x1 y0 y1
  | .splitY ym b t, x0, x1, y0, y1 =>
      decide (y0 ≤ ym ∧ ym ≤ y1) && b.check x0 x1 y0 ym && t.check x0 x1 ym y1

/-- **Soundness of `BoxTree.check`** (5-line structural induction!):
if `t.check x0 x1 y0 y1 = true`, then `0 ≤ M_gap x y` for EVERY `(x, y)` in `[x0/S, x1/S] × [y0/S, y1/S]`
with `x ≤ y`! -/
theorem BoxTree.check_sound :
    ∀ (t : BoxTree) (x0 x1 y0 y1 : ℤ), t.check x0 x1 y0 y1 = true →
      ∀ {x y : ℝ}, (x0 : ℝ) / SR ≤ x → x ≤ (x1 : ℝ) / SR →
        (y0 : ℝ) / SR ≤ y → y ≤ (y1 : ℝ) / SR → x ≤ y → 0 ≤ M_gap x y
  | .skip, x0, _, _, y1, h, x, y, hx0, _, _, hy1, hxy => by
      simp only [BoxTree.check, decide_eq_true_eq] at h
      have hlt : (y1 : ℝ) / SR < (x0 : ℝ) / SR :=
        div_lt_div_of_pos_right (by exact_mod_cast h) SR_pos
      linarith
  | .leaf, x0, x1, y0, y1, h, x, y, hx0, hx1, hy0, hy1, _ => by
      simp only [BoxTree.check, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact checkBoxMono_sound h1 hx0 hx1 hy0 hy1
      · exact checkBoxMVT_sound h2 hx0 hx1 hy0 hy1
  | .splitX xm l r, x0, x1, y0, y1, h, x, y, hx0, hx1, hy0, hy1, hxy => by
      simp only [BoxTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hx : x ≤ (xm : ℝ) / SR
      · exact l.check_sound x0 xm y0 y1 h.1.2 hx0 hx hy0 hy1 hxy
      · exact r.check_sound xm x1 y0 y1 h.2 (le_of_not_ge hx) hx1 hy0 hy1 hxy
  | .splitY ym b t, x0, x1, y0, y1, h, x, y, hx0, hx1, hy0, hy1, hxy => by
      simp only [BoxTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hy : y ≤ (ym : ℝ) / SR
      · exact b.check_sound x0 x1 y0 ym h.1.2 hx0 hx1 hy0 hy hxy
      · exact t.check_sound x0 x1 ym y1 h.2 hx0 hx1 (le_of_not_ge hy) hy1 hxy

end UnionClosed.Interval

