-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/IntervalArith.lean, imports renamed to Submission.UnionClosed.*
import Mathlib
import Submission.UnionClosed.DiscreteEntropy
import Submission.UnionClosed.LogConcaveKernel

/-!
# Sound Integer-Scaled Interval Arithmetic (`S = 10^9`) for Binary Entropy

Pure standard-axiom (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`) interval
arithmetic scaled by `S = 10^9`, providing proved-sound outward-rounded enclosures for:
- Basic arithmetic (`ivAdd`, `ivSub`, `ivNeg`, `ivMul`, `ivScaleRat`, `ivDivPos`),
- Square root (`ivSqrt`, using fuel-bounded Newton steps + explicit square-bracket check),
- Natural logarithm (`logPt`, using the proved 6/7-term alternating Taylor bounds for `log(1 + u)`
  and kernel-verified enclosures for `log(17/16)`, `log 2`, `1/√2`, and `√(log 2)`),
- Binary entropy `binEntPt` and its derivative `hpPt`.
-/

namespace UnionClosed.Interval

/-- Fixed integer scale `S = 10^9`. -/
def S : ℤ := 1000000000

/-- Real cast of `S`. -/
abbrev SR : ℝ := (S : ℝ)

lemma S_pos : (0 : ℤ) < S := by decide
lemma SR_pos : (0 : ℝ) < SR := by unfold SR S; norm_num
lemma SR_ne : SR ≠ 0 := ne_of_gt SR_pos

/-- Floor division `⌊a / b⌋` for `a : ℤ`, `b > 0`. -/
def fdiv (a b : ℤ) : ℤ := a / b

/-- Ceiling division `⌈a / b⌉` for `a : ℤ`, `b > 0`. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

lemma fdiv_le_div {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold fdiv
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h : (a / b) * b ≤ a := by
    have hmod := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast h

lemma div_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  unfold cdiv
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ -((-a) / b) * b := by
    have hmod := Int.emod_nonneg (-a) (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod (-a) b
    linarith
  exact_mod_cast h

/-- An outward-rounded interval `[lo / S, hi / S]`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Soundness predicate: `x` lies in `[I.lo / S, I.hi / S]`. -/
def Iv.Mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SR ≤ x ∧ x ≤ (I.hi : ℝ) / SR

lemma Iv.mem_pt (n : ℤ) : (⟨n, n⟩ : Iv).Mem ((n : ℝ) / SR) :=
  ⟨le_refl _, le_refl _⟩

lemma Iv.mem_mono {I J : Iv} {x : ℝ} (h : I.Mem x) (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) :
    J.Mem x := by
  refine ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt SR_pos)) h.1,
          le_trans h.2 (div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt SR_pos))⟩

/-! ### Basic Sound Interval Operations -/

def ivAdd (A B : Iv) : Iv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def ivSub (A B : Iv) : Iv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def ivNeg (A : Iv) : Iv := ⟨-A.hi, -A.lo⟩

def ivMul (A B : Iv) : Iv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) S, cdiv (max (max p1 p2) (max p3 p4)) S⟩

def ivScaleRat (p q : ℤ) (A : Iv) : Iv :=
  ⟨fdiv (p * A.lo) q, cdiv (p * A.hi) q⟩

def ivDivPos (A B : Iv) : Iv :=
  if 0 < B.lo then
    let lo := if 0 ≤ A.lo then fdiv (A.lo * S) B.hi else fdiv (A.lo * S) B.lo
    let hi := if 0 ≤ A.hi then cdiv (A.hi * S) B.lo else cdiv (A.hi * S) B.hi
    ⟨lo, hi⟩
  else ⟨-S * 100, S * 100⟩

lemma ivAdd_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (ivAdd A B).Mem (x + y) := by
  unfold Iv.Mem ivAdd; push_cast
  constructor <;> { rw [add_div]; linarith [hx.1, hx.2, hy.1, hy.2] }

lemma ivSub_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (ivSub A B).Mem (x - y) := by
  unfold Iv.Mem ivSub; push_cast
  constructor <;> { rw [sub_div]; linarith [hx.1, hx.2, hy.1, hy.2] }

lemma ivNeg_mem {A : Iv} {x : ℝ} (hx : A.Mem x) :
    (ivNeg A).Mem (-x) := by
  unfold Iv.Mem ivNeg; push_cast
  constructor <;> { rw [neg_div]; linarith [hx.1, hx.2] }

lemma ivMul_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (ivMul A B).Mem (x * y) := by
  unfold Iv.Mem ivMul
  have hSR : (0 : ℝ) < SR := SR_pos
  have hlo1 : (A.lo : ℝ) ≤ x * SR := (div_le_iff₀ hSR).mp hx.1
  have hhi1 : x * SR ≤ (A.hi : ℝ) := (le_div_iff₀ hSR).mp hx.2
  have hlo2 : (B.lo : ℝ) ≤ y * SR := (div_le_iff₀ hSR).mp hy.1
  have hhi2 : y * SR ≤ (B.hi : ℝ) := (le_div_iff₀ hSR).mp hy.2
  set m := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  set M := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  have hm1 : (m : ℝ) ≤ (A.lo : ℝ) * (B.lo : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : (m : ℝ) ≤ (A.lo : ℝ) * (B.hi : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : (m : ℝ) ≤ (A.hi : ℝ) * (B.lo : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
  have hm4 : (m : ℝ) ≤ (A.hi : ℝ) * (B.hi : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
  have hM1 : (A.lo : ℝ) * (B.lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : (A.lo : ℝ) * (B.hi : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : (A.hi : ℝ) * (B.lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hM4 : (A.hi : ℝ) * (B.hi : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  have hprod_lo : (m : ℝ) ≤ (x * SR) * (y * SR) := by
    by_cases hy0 : 0 ≤ y * SR
    · have : (A.lo : ℝ) * (y * SR) ≤ (x * SR) * (y * SR) := mul_le_mul_of_nonneg_right hlo1 hy0
      by_cases ha0 : 0 ≤ (A.lo : ℝ)
      · exact le_trans hm1 (le_trans (mul_le_mul_of_nonneg_left hlo2 ha0) this)
      · exact le_trans hm2 (le_trans (mul_le_mul_of_nonpos_left hhi2 (le_of_not_ge ha0)) this)
    · have : (A.hi : ℝ) * (y * SR) ≤ (x * SR) * (y * SR) := mul_le_mul_of_nonpos_right hhi1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (A.hi : ℝ)
      · exact le_trans hm3 (le_trans (mul_le_mul_of_nonneg_left hlo2 ha0) this)
      · exact le_trans hm4 (le_trans (mul_le_mul_of_nonpos_left hhi2 (le_of_not_ge ha0)) this)
  have hprod_hi : (x * SR) * (y * SR) ≤ (M : ℝ) := by
    by_cases hy0 : 0 ≤ y * SR
    · have : (x * SR) * (y * SR) ≤ (A.hi : ℝ) * (y * SR) := mul_le_mul_of_nonneg_right hhi1 hy0
      by_cases ha0 : 0 ≤ (A.hi : ℝ)
      · exact le_trans this (le_trans (mul_le_mul_of_nonneg_left hhi2 ha0) hM4)
      · exact le_trans this (le_trans (mul_le_mul_of_nonpos_left hlo2 (le_of_not_ge ha0)) hM3)
    · have : (x * SR) * (y * SR) ≤ (A.lo : ℝ) * (y * SR) := mul_le_mul_of_nonpos_right hlo1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (A.lo : ℝ)
      · exact le_trans this (le_trans (mul_le_mul_of_nonneg_left hhi2 ha0) hM2)
      · exact le_trans this (le_trans (mul_le_mul_of_nonpos_left hlo2 (le_of_not_ge ha0)) hM1)
  have hSR2 : (0 : ℝ) < SR * SR := mul_pos hSR hSR
  constructor
  · calc ((fdiv m S : ℤ) : ℝ) / SR
        ≤ ((m : ℝ) / SR) / SR := div_le_div_of_nonneg_right (fdiv_le_div S_pos) (le_of_lt hSR)
      _ = (m : ℝ) / (SR * SR) := by rw [div_div]
      _ ≤ (x * SR) * (y * SR) / (SR * SR) := div_le_div_of_nonneg_right hprod_lo (le_of_lt hSR2)
      _ = x * y := by field_simp [SR_ne]
  · calc x * y = (x * SR) * (y * SR) / (SR * SR) := by field_simp [SR_ne]
      _ ≤ (M : ℝ) / (SR * SR) := div_le_div_of_nonneg_right hprod_hi (le_of_lt hSR2)
      _ = ((M : ℝ) / SR) / SR := by rw [div_div]
      _ ≤ ((cdiv M S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv S_pos) (le_of_lt hSR)

lemma ivScaleRat_mem {p q : ℤ} (hp : 0 ≤ p) (hq : 0 < q) {A : Iv} {x : ℝ} (hx : A.Mem x) :
    (ivScaleRat p q A).Mem (((p : ℝ) / (q : ℝ)) * x) := by
  unfold Iv.Mem ivScaleRat
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  constructor
  · calc ((fdiv (p * A.lo) q : ℤ) : ℝ) / SR
        ≤ (((p * A.lo : ℤ) : ℝ) / (q : ℝ)) / SR := div_le_div_of_nonneg_right (fdiv_le_div hq) (le_of_lt SR_pos)
      _ = ((p : ℝ) / (q : ℝ)) * ((A.lo : ℝ) / SR) := by push_cast; ring
      _ ≤ ((p : ℝ) / (q : ℝ)) * x := mul_le_mul_of_nonneg_left hx.1 (div_nonneg hpR (le_of_lt hqR))
  · calc ((p : ℝ) / (q : ℝ)) * x
        ≤ ((p : ℝ) / (q : ℝ)) * ((A.hi : ℝ) / SR) := mul_le_mul_of_nonneg_left hx.2 (div_nonneg hpR (le_of_lt hqR))
      _ = (((p * A.hi : ℤ) : ℝ) / (q : ℝ)) / SR := by push_cast; ring
      _ ≤ ((cdiv (p * A.hi) q : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv hq) (le_of_lt SR_pos)

lemma ivDivPos_mem {A B : Iv} {x y : ℝ} (hBlo : 0 < B.lo) (hx : A.Mem x) (hy : B.Mem y) :
    (ivDivPos A B).Mem (x / y) := by
  unfold Iv.Mem ivDivPos
  simp only [hBlo, ↓reduceIte]
  have hBloR : (0 : ℝ) < (B.lo : ℝ) := Int.cast_pos.mpr hBlo
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hBloR SR_pos) hy.1
  have hBhi : 0 < B.hi := by
    have : (B.lo : ℝ) / SR ≤ (B.hi : ℝ) / SR := le_trans hy.1 hy.2
    have hle : (B.lo : ℝ) ≤ (B.hi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp this
    exact_mod_cast lt_of_lt_of_le hBloR hle
  have hBhiR : (0 : ℝ) < (B.hi : ℝ) := Int.cast_pos.mpr hBhi
  constructor
  · split_ifs with hA0
    · have hA0R : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hA0
      calc ((fdiv (A.lo * S) B.hi : ℤ) : ℝ) / SR
          ≤ (((A.lo * S : ℤ) : ℝ) / (B.hi : ℝ)) / SR :=
            div_le_div_of_nonneg_right (fdiv_le_div hBhi) (le_of_lt SR_pos)
        _ = ((A.lo : ℝ) / SR) / ((B.hi : ℝ) / SR) := by push_cast; field_simp [SR_ne, ne_of_gt hBhiR]
        _ ≤ x / ((B.hi : ℝ) / SR) := div_le_div_of_nonneg_right hx.1 (div_nonneg (le_of_lt hBhiR) (le_of_lt SR_pos))
        _ ≤ x / y := div_le_div_of_nonneg_left (le_trans (div_nonneg hA0R (le_of_lt SR_pos)) hx.1) hy_pos hy.2
    · have hA0R : (A.lo : ℝ) ≤ 0 := le_of_lt (Int.cast_lt.mpr (lt_of_not_ge hA0))
      calc ((fdiv (A.lo * S) B.lo : ℤ) : ℝ) / SR
          ≤ (((A.lo * S : ℤ) : ℝ) / (B.lo : ℝ)) / SR :=
            div_le_div_of_nonneg_right (fdiv_le_div hBlo) (le_of_lt SR_pos)
        _ = ((A.lo : ℝ) / SR) / ((B.lo : ℝ) / SR) := by push_cast; field_simp [SR_ne, ne_of_gt hBloR]
        _ ≤ ((A.lo : ℝ) / SR) / y := by
            rw [div_le_div_iff₀ (div_pos hBloR SR_pos) hy_pos]
            exact mul_le_mul_of_nonpos_left hy.1 (div_nonpos_of_nonpos_of_nonneg hA0R (le_of_lt SR_pos))
        _ ≤ x / y := div_le_div_of_nonneg_right hx.1 (le_of_lt hy_pos)
  · split_ifs with hA1
    · have hA1R : (0 : ℝ) ≤ (A.hi : ℝ) := by exact_mod_cast hA1
      calc x / y
          ≤ ((A.hi : ℝ) / SR) / y := div_le_div_of_nonneg_right hx.2 (le_of_lt hy_pos)
        _ ≤ ((A.hi : ℝ) / SR) / ((B.lo : ℝ) / SR) :=
            div_le_div_of_nonneg_left (div_nonneg hA1R (le_of_lt SR_pos)) (div_pos hBloR SR_pos) hy.1
        _ = (((A.hi * S : ℤ) : ℝ) / (B.lo : ℝ)) / SR := by push_cast; field_simp [SR_ne, ne_of_gt hBloR]
        _ ≤ ((cdiv (A.hi * S) B.lo : ℤ) : ℝ) / SR :=
            div_le_div_of_nonneg_right (div_le_cdiv hBlo) (le_of_lt SR_pos)
    · have hA1R : (A.hi : ℝ) ≤ 0 := le_of_lt (Int.cast_lt.mpr (lt_of_not_ge hA1))
      calc x / y
          ≤ ((A.hi : ℝ) / SR) / y := div_le_div_of_nonneg_right hx.2 (le_of_lt hy_pos)
        _ ≤ ((A.hi : ℝ) / SR) / ((B.hi : ℝ) / SR) := by
            rw [div_le_div_iff₀ hy_pos (div_pos hBhiR SR_pos)]
            exact mul_le_mul_of_nonpos_left hy.2 (div_nonpos_of_nonpos_of_nonneg hA1R (le_of_lt SR_pos))
        _ = (((A.hi * S : ℤ) : ℝ) / (B.hi : ℝ)) / SR := by push_cast; field_simp [SR_ne, ne_of_gt hBhiR]
        _ ≤ ((cdiv (A.hi * S) B.hi : ℤ) : ℝ) / SR :=
            div_le_div_of_nonneg_right (div_le_cdiv hBhi) (le_of_lt SR_pos)

/-! ### Fast Verified Square Root (`ivSqrt`) -/

/-- Unrolled 6-step Newton integer square root starting from `2^(log2 n / 2 + 1)` (zero recursion!). -/
def fastISqrt (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let y0 := 1 <<< (Nat.log2 n / 2 + 1)
    let y1 := (y0 + n / y0) / 2
    let y2 := (y1 + n / y1) / 2
    let y3 := (y2 + n / y2) / 2
    let y4 := (y3 + n / y3) / 2
    let y5 := (y4 + n / y4) / 2
    let y6 := (y5 + n / y5) / 2
    if y6 * y6 > n then y6 - 1 else y6

def ivSqrtFrom (a b rlo rhi : ℕ) : Iv :=
  if rlo * rlo ≤ a ∧ b ≤ rhi * rhi then ⟨(rlo : ℤ), (rhi : ℤ)⟩ else ⟨0, S * 100⟩

def fastISqrtHi (n : ℕ) : ℕ :=
  let r := fastISqrt n
  if r * r == n then r else r + 1

def ivSqrt (A : Iv) : Iv :=
  ivSqrtFrom ((max 0 A.lo).toNat * 1000000000) ((max 0 A.hi).toNat * 1000000000)
    (fastISqrt ((max 0 A.lo).toNat * 1000000000))
    (fastISqrtHi ((max 0 A.hi).toNat * 1000000000))

private lemma ivSqrtFrom_mem {A : Iv} {x : ℝ} (hx0 : 0 ≤ x) (hx : A.Mem x) (hx_hi : x ≤ 100)
    (rlo rhi : ℕ) :
    (ivSqrtFrom ((max 0 A.lo).toNat * 1000000000) ((max 0 A.hi).toNat * 1000000000) rlo rhi).Mem
      (Real.sqrt x) := by
  set a : ℕ := (max 0 A.lo).toNat * 1000000000
  set b : ℕ := (max 0 A.hi).toNat * 1000000000
  unfold ivSqrtFrom Iv.Mem
  split_ifs with hchk
  · have hlo_le : ((rlo : ℝ) / SR) ^ 2 ≤ x := by
      have ha_le : (a : ℝ) / (SR * SR) ≤ x := by
        have h1 : ((max 0 A.lo : ℤ) : ℝ) / SR ≤ x := by
          rcases le_total (0 : ℤ) A.lo with h | h
          · rw [max_eq_right h]; exact hx.1
          · rw [max_eq_left h]; simpa using hx0
        have ha_eq : (a : ℝ) = ((max 0 A.lo : ℤ) : ℝ) * SR := by
          dsimp only [a, SR, S]
          have hnn : 0 ≤ max 0 A.lo := le_max_left 0 A.lo
          have hcast : (((max 0 A.lo).toNat : ℕ) : ℝ) = ((max 0 A.lo : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [Nat.cast_mul, hcast]; norm_num
        rw [ha_eq]
        calc ((max 0 A.lo : ℤ) : ℝ) * SR / (SR * SR) = ((max 0 A.lo : ℤ) : ℝ) / SR := by
              field_simp [SR_ne]
          _ ≤ x := h1
      have hr : ((rlo : ℝ) * (rlo : ℝ)) ≤ (a : ℝ) := by exact_mod_cast hchk.1
      calc ((rlo : ℝ) / SR) ^ 2 = ((rlo : ℝ) * (rlo : ℝ)) / (SR * SR) := by ring
        _ ≤ (a : ℝ) / (SR * SR) := div_le_div_of_nonneg_right hr (mul_nonneg (le_of_lt SR_pos) (le_of_lt SR_pos))
        _ ≤ x := ha_le
    have hhi_ge : x ≤ ((rhi : ℝ) / SR) ^ 2 := by
      have hb_ge : x ≤ (b : ℝ) / (SR * SR) := by
        have hAhi0 : 0 ≤ A.hi := by
          have h1 : (0 : ℝ) ≤ (A.hi : ℝ) / SR := le_trans hx0 hx.2
          have h2 : (0 : ℝ) ≤ (A.hi : ℝ) := by
            have := mul_nonneg h1 (le_of_lt SR_pos)
            rwa [div_mul_cancel₀ _ SR_ne] at this
          exact_mod_cast h2
        have hb_eq : (b : ℝ) = (A.hi : ℝ) * SR := by
          dsimp only [b, SR, S]
          have hcast : ((A.hi.toNat : ℕ) : ℝ) = (A.hi : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hAhi0
          rw [max_eq_right hAhi0, Nat.cast_mul, hcast]; norm_num
        rw [hb_eq]
        calc x ≤ (A.hi : ℝ) / SR := hx.2
          _ = (A.hi : ℝ) * SR / (SR * SR) := by field_simp [SR_ne]
      have hr : (b : ℝ) ≤ ((rhi : ℝ) * (rhi : ℝ)) := by exact_mod_cast hchk.2
      calc x ≤ (b : ℝ) / (SR * SR) := hb_ge
        _ ≤ ((rhi : ℝ) * (rhi : ℝ)) / (SR * SR) :=
            div_le_div_of_nonneg_right hr (mul_nonneg (le_of_lt SR_pos) (le_of_lt SR_pos))
        _ = ((rhi : ℝ) / SR) ^ 2 := by ring
    dsimp only
    rw [Int.cast_natCast, Int.cast_natCast]
    constructor
    · rw [← Real.sqrt_sq (div_nonneg (Nat.cast_nonneg rlo) (le_of_lt SR_pos))]
      exact Real.sqrt_le_sqrt hlo_le
    · rw [← Real.sqrt_sq (div_nonneg (Nat.cast_nonneg rhi) (le_of_lt SR_pos))]
      exact Real.sqrt_le_sqrt hhi_ge
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact Real.sqrt_nonneg x
    · have h100 : (((S * 100 : ℤ) : ℝ) / SR) = 100 := by unfold SR S; norm_num
      rw [h100]
      have hsq : x ≤ 100 ^ 2 := by nlinarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
      exact Real.sqrt_le_sqrt hsq

lemma ivSqrt_mem {A : Iv} {x : ℝ} (hx0 : 0 ≤ x) (hx : A.Mem x) (hx_hi : x ≤ 100) :
    (ivSqrt A).Mem (Real.sqrt x) :=
  ivSqrtFrom_mem hx0 hx hx_hi _ _

/-! ### 6/7-Term Alternating Taylor Bounds for `Real.log (1 + u)` & Verified Constants -/

/-- Exact 6/7-term alternating Taylor bounds for `Real.log (1 + u)` on `[0, ∞)`:
`u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 ≤ Real.log (1 + u) ≤ ... + u^7/7`! -/
theorem log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 ≤ Real.log (1 + u) ∧
    Real.log (1 + u) ≤
      u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 + u ^ 7 / 7 := by
  let P6 : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6
  let P7 : ℝ → ℝ := fun t => P6 t + t ^ 7 / 7
  have hP6_d : ∀ t : ℝ, HasDerivAt P6 (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) t := by
    intro t
    have h := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)).add
      ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 6 t).div_const 6)
    have hfn : (((((id - fun y => y ^ 2 / 2) + fun y => y ^ 3 / 3) - fun y => y ^ 4 / 4) +
        fun y => y ^ 5 / 5) - fun y => y ^ 6 / 6) = P6 := by ext s; simp [P6]
    rw [hfn] at h
    convert h using 1
    push_cast; ring
  have hP7_d : ∀ t : ℝ, HasDerivAt P7 (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6) t := by
    intro t
    have h := (hP6_d t).add ((hasDerivAt_pow 7 t).div_const 7)
    have hfn : (P6 + fun y => y ^ 7 / 7) = P7 := rfl
    rw [hfn] at h
    convert h using 1
    push_cast; ring
  have hlog_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := ne_of_gt (by linarith [Set.mem_Ici.mp ht])
    have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have h := hadd.log h1t
    convert h using 1
  constructor
  · have hmono : MonotoneOn (fun t => Real.log (1 + t) - P6 t) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => ((hlog_d t ht).sub (hP6_d t)).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
          exact ((hlog_d t ht0).sub (hP6_d t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          have ht_pos : 0 < t := Set.mem_Ioi.mp ht
          have h1t : 0 < 1 + t := by linarith
          have hd : HasDerivAt (fun s => Real.log (1 + s) - P6 s)
              (1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5)) t :=
            (hlog_d t (le_of_lt ht_pos)).sub (hP6_d t)
          rw [hd.deriv]
          have hid : 1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) = t ^ 6 / (1 + t) := by
            field_simp [ne_of_gt h1t]; ring
          rw [hid]
          exact div_nonneg (pow_nonneg (le_of_lt ht_pos) 6) (le_of_lt h1t))
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    simp only [P6] at h0; norm_num at h0; linarith
  · have hmono : MonotoneOn (fun t => P7 t - Real.log (1 + t)) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => ((hP7_d t).sub (hlog_d t ht)).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
          exact ((hP7_d t).sub (hlog_d t ht0)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          have ht_pos : 0 < t := Set.mem_Ioi.mp ht
          have h1t : 0 < 1 + t := by linarith
          have hd : HasDerivAt (fun s => P7 s - Real.log (1 + s))
              ((1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6) - 1 / (1 + t)) t :=
            (hP7_d t).sub (hlog_d t (le_of_lt ht_pos))
          rw [hd.deriv]
          have hid : (1 - t + t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5 + t ^ 6) - 1 / (1 + t) =
              t ^ 7 / (1 + t) := by
            field_simp [ne_of_gt h1t]; ring
          rw [hid]
          exact div_nonneg (pow_nonneg (le_of_lt ht_pos) 7) (le_of_lt h1t))
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    simp only [P7, P6] at h0; norm_num at h0; linarith

/-! ### Kernel-Verified Constant Enclosures at Scale `S = 10^9` -/

def L17_LO : ℤ := 60624621
def L17_HI : ℤ := 60624622
def LOG2_LO : ℤ := 693147180
def LOG2_HI : ℤ := 693147181
def IS2_LO : ℤ := 707106781
def IS2_HI : ℤ := 707106782
def SQL2_LO : ℤ := 832554610
def SQL2_HI : ℤ := 832554612

theorem log_17_16_mem : (⟨L17_LO, L17_HI⟩ : Iv).Mem (Real.log (17 / 16 : ℝ)) := by
  have hb := log_one_add_bounds (u := (1 / 16 : ℝ)) (by norm_num)
  have h1 : (1 : ℝ) + 1 / 16 = 17 / 16 := by norm_num
  rw [h1] at hb
  unfold Iv.Mem L17_LO L17_HI SR S
  constructor <;> norm_num at hb ⊢ <;> linarith

theorem log_two_mem : (⟨LOG2_LO, LOG2_HI⟩ : Iv).Mem (Real.log 2) := by
  -- Exact prime-factor identity: `2 = (32/31)^7 * (31/30)^7 * (25/24)^5 * (81/80)^3`!
  -- Every term is `1 + 1/k` with `k ∈ {31, 30, 24, 80}`, giving instant `norm_num` accuracy `< 3e-10`!
  have hprod : (2 : ℝ) = (1 + 1 / 31 : ℝ) ^ 7 * (1 + 1 / 30 : ℝ) ^ 7 *
      (1 + 1 / 24 : ℝ) ^ 5 * (1 + 1 / 80 : ℝ) ^ 3 := by norm_num
  have hlog : Real.log 2 = 7 * Real.log (1 + 1 / 31 : ℝ) + 7 * Real.log (1 + 1 / 30 : ℝ) +
      5 * Real.log (1 + 1 / 24 : ℝ) + 3 * Real.log (1 + 1 / 80 : ℝ) := by
    conv_lhs => rw [hprod]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h31 := log_one_add_bounds (u := (1 / 31 : ℝ)) (by norm_num)
  have h30 := log_one_add_bounds (u := (1 / 30 : ℝ)) (by norm_num)
  have h24 := log_one_add_bounds (u := (1 / 24 : ℝ)) (by norm_num)
  have h80 := log_one_add_bounds (u := (1 / 80 : ℝ)) (by norm_num)
  unfold Iv.Mem LOG2_LO LOG2_HI SR S
  dsimp only
  rw [hlog]
  constructor <;> norm_num at h31 h30 h24 h80 ⊢ <;> linarith

theorem invSqrt2_mem : (⟨IS2_LO, IS2_HI⟩ : Iv).Mem invSqrt2 := by
  unfold Iv.Mem IS2_LO IS2_HI SR S
  dsimp only
  constructor
  · have hsq : ((707106781 : ℝ) / 1000000000) ^ 2 ≤ invSqrt2 ^ 2 := by
      rw [invSqrt2_sq]; norm_num
    nlinarith [invSqrt2_pos]
  · have hsq : invSqrt2 ^ 2 ≤ ((707106782 : ℝ) / 1000000000) ^ 2 := by
      rw [invSqrt2_sq]; norm_num
    nlinarith [invSqrt2_pos]

theorem sqrt_log_two_mem : (⟨SQL2_LO, SQL2_HI⟩ : Iv).Mem (Real.sqrt (Real.log 2)) := by
  have hl2 := log_two_mem
  unfold Iv.Mem LOG2_LO LOG2_HI SR S at hl2
  unfold Iv.Mem SQL2_LO SQL2_HI SR S
  dsimp only at hl2 ⊢
  push_cast at hl2
  constructor
  · have hsq : ((832554610 : ℝ) / 1000000000) ^ 2 ≤ Real.log 2 := by
      have : ((832554610 : ℝ) / 1000000000) ^ 2 ≤ (693147180 : ℝ) / 1000000000 := by norm_num
      linarith
    have hgoal : (832554610 : ℝ) / 1000000000 ≤ Real.sqrt (Real.log 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 832554610 / 1000000000)]
      exact Real.sqrt_le_sqrt hsq
    simpa using hgoal
  · have hsq : Real.log 2 ≤ ((832554612 : ℝ) / 1000000000) ^ 2 := by
      have : (693147181 : ℝ) / 1000000000 ≤ ((832554612 : ℝ) / 1000000000) ^ 2 := by norm_num
      linarith
    have hgoal : Real.sqrt (Real.log 2) ≤ (832554612 : ℝ) / 1000000000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 832554612 / 1000000000)]
      exact Real.sqrt_le_sqrt hsq
    simpa using hgoal

/-! ### Verified Pointwise Logarithm, Binary Entropy, & Derivative -/

def logOneAddIv (num den : ℤ) : Iv :=
  let u1 : Iv := ⟨fdiv (num * S) den, cdiv (num * S) den⟩
  let u2 := ivMul u1 u1
  let u3 := ivMul u2 u1
  let u4 := ivMul u2 u2
  let u5 := ivMul u4 u1
  let u6 := ivMul u3 u3
  let u7 := ivMul u6 u1
  ⟨u1.lo - cdiv u2.hi 2 + fdiv u3.lo 3 - cdiv u4.hi 4 + fdiv u5.lo 5 - cdiv u6.hi 6,
   u1.hi - fdiv u2.lo 2 + cdiv u3.hi 3 - fdiv u4.lo 4 + cdiv u5.hi 5 - fdiv u6.lo 6 + cdiv u7.hi 7⟩

lemma logOneAddIv_mem {num den : ℤ} (hnum : 0 ≤ num) (hden : 0 < den) :
    (logOneAddIv num den).Mem (Real.log (1 + (num : ℝ) / (den : ℝ))) := by
  let u : ℝ := (num : ℝ) / (den : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast hnum) (le_of_lt (Int.cast_pos.mpr hden))
  have h1 : (⟨fdiv (num * S) den, cdiv (num * S) den⟩ : Iv).Mem u := by
    unfold Iv.Mem u
    have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
    have hSR : (S : ℝ) ≠ 0 := SR_ne
    constructor
    · calc ((fdiv (num * S) den : ℤ) : ℝ) / SR
          ≤ (((num * S : ℤ) : ℝ) / (den : ℝ)) / SR := div_le_div_of_nonneg_right (fdiv_le_div hden) (le_of_lt SR_pos)
        _ = (num : ℝ) / (den : ℝ) := by unfold SR; push_cast; field_simp [hSR, ne_of_gt hdenR]
    · calc (num : ℝ) / (den : ℝ)
          = (((num * S : ℤ) : ℝ) / (den : ℝ)) / SR := by unfold SR; push_cast; field_simp [hSR, ne_of_gt hdenR]
        _ ≤ ((cdiv (num * S) den : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv hden) (le_of_lt SR_pos)
  set u1 : Iv := ⟨fdiv (num * S) den, cdiv (num * S) den⟩
  set u2 := ivMul u1 u1
  set u3 := ivMul u2 u1
  set u4 := ivMul u2 u2
  set u5 := ivMul u4 u1
  set u6 := ivMul u3 u3
  set u7 := ivMul u6 u1
  have h2 : u2.Mem (u ^ 2) := by rw [sq]; exact ivMul_mem h1 h1
  have h3 : u3.Mem (u ^ 3) := by rw [show u ^ 3 = u ^ 2 * u by ring]; exact ivMul_mem h2 h1
  have h4 : u4.Mem (u ^ 4) := by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact ivMul_mem h2 h2
  have h5 : u5.Mem (u ^ 5) := by rw [show u ^ 5 = u ^ 4 * u by ring]; exact ivMul_mem h4 h1
  have h6 : u6.Mem (u ^ 6) := by rw [show u ^ 6 = u ^ 3 * u ^ 3 by ring]; exact ivMul_mem h3 h3
  have h7 : u7.Mem (u ^ 7) := by rw [show u ^ 7 = u ^ 6 * u by ring]; exact ivMul_mem h6 h1
  have hdiv_lo : ∀ {I : Iv} {v : ℝ} {d : ℤ} (_ : 0 < d), I.Mem v →
      ((fdiv I.lo d : ℤ) : ℝ) / SR ≤ v / (d : ℝ) := fun {I v d} hd hI => by
    have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
    calc ((fdiv I.lo d : ℤ) : ℝ) / SR
        ≤ ((I.lo : ℝ) / (d : ℝ)) / SR := div_le_div_of_nonneg_right (fdiv_le_div hd) (le_of_lt SR_pos)
      _ = ((I.lo : ℝ) / SR) / (d : ℝ) := by ring
      _ ≤ v / (d : ℝ) := div_le_div_of_nonneg_right hI.1 (le_of_lt hdR)
  have hdiv_hi : ∀ {I : Iv} {v : ℝ} {d : ℤ} (_ : 0 < d), I.Mem v →
      v / (d : ℝ) ≤ ((cdiv I.hi d : ℤ) : ℝ) / SR := fun {I v d} hd hI => by
    have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
    calc v / (d : ℝ)
        ≤ ((I.hi : ℝ) / SR) / (d : ℝ) := div_le_div_of_nonneg_right hI.2 (le_of_lt hdR)
      _ = ((I.hi : ℝ) / (d : ℝ)) / SR := by ring
      _ ≤ ((cdiv I.hi d : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv hd) (le_of_lt SR_pos)
  have htay := log_one_add_bounds hu0
  have hd2_hi := hdiv_hi (d := 2) (by decide) h2
  have hd3_lo := hdiv_lo (d := 3) (by decide) h3
  have hd4_hi := hdiv_hi (d := 4) (by decide) h4
  have hd5_lo := hdiv_lo (d := 5) (by decide) h5
  have hd6_hi := hdiv_hi (d := 6) (by decide) h6
  have hd2_lo := hdiv_lo (d := 2) (by decide) h2
  have hd3_hi := hdiv_hi (d := 3) (by decide) h3
  have hd4_lo := hdiv_lo (d := 4) (by decide) h4
  have hd5_hi := hdiv_hi (d := 5) (by decide) h5
  have hd6_lo := hdiv_lo (d := 6) (by decide) h6
  have hd7_hi := hdiv_hi (d := 7) (by decide) h7
  unfold Iv.Mem logOneAddIv
  push_cast at hd2_hi hd3_lo hd4_hi hd5_lo hd6_hi hd2_lo hd3_hi hd4_lo hd5_hi hd6_lo hd7_hi ⊢
  constructor
  · simp only [add_div, sub_div]
    linarith [h1.1, htay.1]
  · simp only [add_div, sub_div]
    linarith [h1.2, htay.2]

/-- Zero-recursion exponent `k` placing `n * 2^k ∈ [S, 2 * S)` for `1 ≤ n ≤ S`. -/
def logGetK (n : ℤ) : ℕ :=
  if n ≤ 0 then 0
  else
    let k0 := 29 - Nat.log2 n.toNat
    if n * (2 : ℤ) ^ k0 < S then k0 + 1 else k0

/-- Zero-recursion exponent `j ∈ {0..11}` placing `val * (16/17)^j ∈ [S, S * 17/16]` for `val ∈ [S, 2*S)`. -/
def logGetJ (val : ℤ) : ℕ :=
  if val < 1062500000 then 0
  else if val < 1128906250 then 1
  else if val < 1199462891 then 2
  else if val < 1274429322 then 3
  else if val < 1354081154 then 4
  else if val < 1438711226 then 5
  else if val < 1528630678 then 6
  else if val < 1624170095 then 7
  else if val < 1725680726 then 8
  else if val < 1833535771 then 9
  else if val < 1948131757 then 10
  else 11

/-- Sound interval helper for `Real.log (n / S)` given explicit scale parameters `(k, j)`. -/
def logPtFrom (n : ℤ) (k j : ℕ) : Iv :=
  let val := n * (2 : ℤ) ^ k
  let p16 := (16 : ℤ) ^ j
  let p17 := (17 : ℤ) ^ j
  let den := S * p17
  let num := val * p16 - den
  if 0 < n ∧ 0 ≤ num ∧ 0 < den then
    let lu := logOneAddIv num den
    ⟨lu.lo + (j : ℤ) * L17_LO - (k : ℤ) * LOG2_HI,
     lu.hi + (j : ℤ) * L17_HI - (k : ℤ) * LOG2_LO⟩
  else ⟨-100 * S, 100 * S⟩

/-- Sound interval enclosure for `Real.log (n / S)` (`1 ≤ n ≤ S`). -/
def logPt (n : ℤ) : Iv :=
  logPtFrom n (logGetK n) (logGetJ (n * (2 : ℤ) ^ logGetK n))

private lemma logPtFrom_mem {n : ℤ} (hn0 : 0 < n) (hn1 : n ≤ S) (k j : ℕ) :
    (logPtFrom n k j).Mem (Real.log ((n : ℝ) / SR)) := by
  unfold logPtFrom
  set val := n * (2 : ℤ) ^ k
  set p16 := (16 : ℤ) ^ j
  set p17 := (17 : ℤ) ^ j
  set den := S * p17
  set num := val * p16 - den
  dsimp only
  split_ifs with hchk
  · obtain ⟨_, hnum0, hden0⟩ := hchk
    have hlu := logOneAddIv_mem hnum0 hden0
    have hl17 := log_17_16_mem
    have hl2 := log_two_mem
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn0
    have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden0
    have h1u : 1 + (num : ℝ) / (den : ℝ) = ((n : ℝ) / SR) * ((2 : ℝ) ^ k) * ((16 / 17 : ℝ) ^ j) := by
      have h1 : 1 + (num : ℝ) / (den : ℝ) = (val : ℝ) * (p16 : ℝ) / (den : ℝ) := by
        have : (den : ℝ) + (num : ℝ) = (val : ℝ) * (p16 : ℝ) := by dsimp [num]; push_cast; ring
        field_simp [ne_of_gt hdenR]; linarith
      rw [h1]
      have hvR : (val : ℝ) = (n : ℝ) * (2 : ℝ) ^ k := by dsimp [val]; push_cast; rfl
      have h16R : (p16 : ℝ) = (16 : ℝ) ^ j := by dsimp [p16]; push_cast; rfl
      have hdenEq : (den : ℝ) = SR * (17 : ℝ) ^ j := by dsimp [den, p17, SR]; push_cast; rfl
      rw [hvR, h16R, hdenEq, div_pow]
      field_simp [SR_ne, show (17 : ℝ) ^ j ≠ 0 by positivity]
    have hlog_eq : Real.log ((n : ℝ) / SR) =
        Real.log (1 + (num : ℝ) / (den : ℝ)) + (j : ℝ) * Real.log (17 / 16 : ℝ) - (k : ℝ) * Real.log 2 := by
      have hSR_pos : (0 : ℝ) < SR := SR_pos
      have hA : Real.log (1 + (num : ℝ) / (den : ℝ)) =
          Real.log ((n : ℝ) / SR) + (k : ℝ) * Real.log 2 - (j : ℝ) * Real.log (17 / 16 : ℝ) := by
        rw [h1u, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        have hinv : Real.log (16 / 17 : ℝ) = -Real.log (17 / 16 : ℝ) := by
          rw [show (16 / 17 : ℝ) = (17 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv]
        rw [hinv]; ring
      linarith
    unfold Iv.Mem at hlu hl17 hl2 ⊢
    rw [hlog_eq]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    constructor
    · simp only [add_div, sub_div, mul_div_assoc]
      nlinarith [hlu.1, hl17.1, hl2.2]
    · simp only [add_div, sub_div, mul_div_assoc]
      nlinarith [hlu.2, hl17.2, hl2.1]
  · -- Fallback `[-100, 100]` for `n / S ∈ [10^{-9}, 1]` (since `log(10^{-9}) > -21 > -100`!)
    unfold Iv.Mem
    have hSR_pos : (0 : ℝ) < SR := SR_pos
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn0
    have hlo_eq : (((-100 * S : ℤ) : ℝ) / SR) = -100 := by unfold SR S; norm_num
    have hhi_eq : (((100 * S : ℤ) : ℝ) / SR) = 100 := by unfold SR S; norm_num
    rw [hlo_eq, hhi_eq]
    have hge : (1 / SR : ℝ) ≤ (n : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn0) (le_of_lt SR_pos)
    have hle : (n : ℝ) / SR ≤ 1 := (div_le_one SR_pos).mpr (by exact_mod_cast hn1)
    constructor
    · have hl1 : Real.log (1 / SR) ≤ Real.log ((n : ℝ) / SR) :=
        Real.log_le_log (by positivity) hge
      have hl2 : (-100 : ℝ) ≤ Real.log (1 / SR) := by
        rw [one_div, Real.log_inv, neg_le_neg_iff]
        have hexp : SR ≤ Real.exp 100 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          have hpow : (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2 30
          rw [← Real.exp_nat_mul] at hpow
          push_cast at hpow
          have h30 : Real.exp (30 * 1) ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
          have hS : SR ≤ (2 : ℝ) ^ 30 := by unfold SR S; norm_num
          linarith
        exact (Real.log_le_iff_le_exp SR_pos).mpr hexp
      linarith
    · exact le_trans (Real.log_nonpos (by positivity) hle) (by norm_num)

lemma logPt_mem {n : ℤ} (hn0 : 0 < n) (hn1 : n ≤ S) :
    (logPt n).Mem (Real.log ((n : ℝ) / SR)) :=
  logPtFrom_mem hn0 hn1 _ _

/-- Sound interval enclosure for `binEnt (n / S)` (`1 ≤ n ≤ S - 1`). -/
def binEntPt (n : ℤ) : Iv :=
  ivAdd (ivMul ⟨n, n⟩ (ivNeg (logPt n))) (ivMul ⟨S - n, S - n⟩ (ivNeg (logPt (S - n))))

lemma binEntPt_mem {n : ℤ} (hn0 : 0 < n) (hn1 : n < S) :
    (binEntPt n).Mem (binEnt ((n : ℝ) / SR)) := by
  unfold binEntPt binEnt Real.negMulLog
  have h1 := ivMul_mem (Iv.mem_pt n) (ivNeg_mem (logPt_mem hn0 (le_of_lt hn1)))
  have hsubEq : ((S - n : ℤ) : ℝ) / SR = 1 - (n : ℝ) / SR := by
    have hS : (S : ℝ) ≠ 0 := SR_ne
    unfold SR; push_cast; rw [sub_div, div_self hS]
  have h1m : (⟨S - n, S - n⟩ : Iv).Mem (1 - (n : ℝ) / SR) := by
    rw [← hsubEq]; exact Iv.mem_pt (S - n)
  have hl1m : (logPt (S - n)).Mem (Real.log (1 - (n : ℝ) / SR)) := by
    rw [← hsubEq]; exact logPt_mem (by omega) (by omega)
  have h2 := ivMul_mem h1m (ivNeg_mem hl1m)
  have hsum := ivAdd_mem h1 h2
  convert hsum using 1
  ring

/-- Sound interval enclosure for `binEnt'(n / S) = log ((1 - n/S) / (n/S))` (`1 ≤ n ≤ S - 1`). -/
def hpPt (n : ℤ) : Iv :=
  ivSub (logPt (S - n)) (logPt n)

lemma hpPt_mem {n : ℤ} (hn0 : 0 < n) (hn1 : n < S) :
    (hpPt n).Mem (Real.log ((1 - (n : ℝ) / SR) / ((n : ℝ) / SR))) := by
  unfold hpPt
  have hEq : ((S - n : ℤ) : ℝ) / SR = 1 - (n : ℝ) / SR := by
    have hS : (S : ℝ) ≠ 0 := SR_ne
    unfold SR; push_cast; rw [sub_div, div_self hS]
  have h1 := logPt_mem (n := S - n) (by omega) (by omega)
  rw [hEq] at h1
  have h2 := logPt_mem hn0 (le_of_lt hn1)
  have hsub := ivSub_mem h1 h2
  have hne1 : 1 - (n : ℝ) / SR ≠ 0 := ne_of_gt (by
    rw [sub_pos, div_lt_one SR_pos]; exact_mod_cast hn1)
  have hne2 : (n : ℝ) / SR ≠ 0 := ne_of_gt (div_pos (Int.cast_pos.mpr hn0) SR_pos)
  rwa [← Real.log_div hne1 hne2] at hsub

end UnionClosed.Interval
