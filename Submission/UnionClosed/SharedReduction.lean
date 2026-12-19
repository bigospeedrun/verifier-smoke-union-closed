-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/SharedReduction.lean, imports renamed to Submission.UnionClosed.*
import Mathlib
import Submission.UnionClosed.Basic
import Submission.UnionClosed.DiscreteEntropy
import Submission.UnionClosed.IndepReduction

/-!
# Shared-Randomness Conditionally-i.i.d. Coupling & Two-Rule Entropy Reduction

We formalize **Proposition 3.1 (Entropy Reduction)** and **Proposition 4.1 (Limitation of the
Pointwise Method)** of Liu (2023) / Jiang (2026) completely without measure theory, using only
finite discrete quantile couplings (`exists_finite_quantile_coupling`):

1. **`entropy_reduction_two_rules`**:
   Let `a : ℝ → ℝ` satisfy `0 ≤ a x ≤ 1` on `[0, 1]`, `ψ : ℝ → ℝ` satisfy `0 ≤ ψ x` on `[0, 1]`,
   `w₀, w₄ ≥ 0` with `w₀ + w₄ = 1`, and `m > 0`. Suppose for all `x, y ∈ [0, 1]`:
   - `(K)`: `ψ x * ψ y ≤ binEnt (x * y + a x * a y * (min x y - x * y))`
   - `(M)`: `x * binEnt y + y * binEnt x ≤ 2 * m * (w₀ * binEnt (x * y) + w₄ * ψ x * ψ y)`
   Then every finite union-closed family `A ≠ {∅}` over `[Nonempty α]` satisfies
   `HasFreqAtLeast A (1 - m)`!

2. **`pointwise_method_ceiling`**:
   Any `(m, w₀, w₄, a, ψ)` satisfying `(K)` and `(M)` necessarily satisfies
   `1 - m ≤ 1 / 2 - (q * binEnt q - (1 / 2) * binEnt (q ^ 2)) / Real.log 2` for every `q ∈ (0, 1)`.
-/

open Finset

namespace UnionClosed

/-- Coupled bit zero-probability `r(x, y) = x*y + a(x)*a(y)*(min(x, y) - x*y)`. -/
def kernelProb (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * y + a x * a y * (min x y - x * y)

/-- Binary-entropy kernel `K(x, y) = binEnt (r(x, y))`. -/
noncomputable def sharedKernel (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  binEnt (kernelProb a x y)

lemma kernelProb_mem_Icc {a : ℝ → ℝ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hax0 : 0 ≤ a x) (hax1 : a x ≤ 1) (hay0 : 0 ≤ a y) (hay1 : a y ≤ 1) :
    0 ≤ kernelProb a x y ∧ kernelProb a x y ≤ 1 := by
  unfold kernelProb
  have hxy_le_min : x * y ≤ min x y := le_min (by nlinarith) (by nlinarith)
  have hmin_le1 : min x y ≤ 1 := le_trans (min_le_left x y) hx1
  have ha0 : 0 ≤ a x * a y := mul_nonneg hax0 hay0
  have ha1 : a x * a y ≤ 1 := by nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Finite weighted Cauchy–Schwarz inequality:
`(∑ v, μ v * u v)^2 ≤ (∑ v, μ v * (u v)^2)` when `μ v ≥ 0` and `∑ v, μ v = 1`. -/
lemma sq_sum_mul_le_sum_mul_sq {ι : Type*} [Fintype ι] {μ u : ι → ℝ}
    (hμ0 : ∀ v, 0 ≤ μ v) (hμ1 : ∑ v, μ v = 1) :
    (∑ v, μ v * u v) ^ 2 ≤ ∑ v, μ v * (u v) ^ 2 := by
  have hnonneg : 0 ≤ ∑ v : ι, μ v * (u v - ∑ w, μ w * u w) ^ 2 :=
    sum_nonneg fun v _ => mul_nonneg (hμ0 v) (sq_nonneg _)
  let E := ∑ w : ι, μ w * u w
  have hexp : ∑ v : ι, μ v * (u v - E) ^ 2 = (∑ v, μ v * (u v) ^ 2) - E ^ 2 := by
    have hpt : ∀ v : ι, μ v * (u v - E) ^ 2 =
        μ v * (u v) ^ 2 - 2 * E * (μ v * u v) + E ^ 2 * μ v := fun v => by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hμ1]
    dsimp only [E]
    ring
  linarith

/-! ### Finite Recursive Shared-Randomness Coupling -/

/-- State of the shared-randomness conditionally-i.i.d. coupling after `k ≤ n` coordinates. -/
private structure SharedState {n : ℕ} (P : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n) where
  Ω : Type
  fintypeΩ : Fintype Ω
  μ : Ω → ℝ
  hμ0 : ∀ v, 0 ≤ μ v
  hμ1 : ∑ v, μ v = 1
  q : Ω → (Fin k → Bool) → ℝ
  hq0 : ∀ v α, 0 ≤ q v α
  hq1 : ∀ v, ∑ α, q v α = 1
  hmarg : ∀ α, ∑ v, μ v * q v α = prefProb P k hk α

attribute [instance] SharedState.fintypeΩ

/-- Pairwise joint distribution at level `k`: `J_k(α, β) = ∑ v, μ v * q v α * q v β`. -/
private noncomputable def SharedState.joint {n k : ℕ} {P : (Fin n → Bool) → ℝ} {hk : k ≤ n}
    (S : SharedState P k hk) (α β : Fin k → Bool) : ℝ :=
  ∑ v : S.Ω, S.μ v * S.q v α * S.q v β

private lemma SharedState.joint_nonneg {n k : ℕ} {P : (Fin n → Bool) → ℝ} {hk : k ≤ n}
    (S : SharedState P k hk) (α β : Fin k → Bool) : 0 ≤ S.joint α β :=
  sum_nonneg fun v _ => mul_nonneg (mul_nonneg (S.hμ0 v) (S.hq0 v α)) (S.hq0 v β)

private lemma SharedState.joint_sum {n k : ℕ} {P : (Fin n → Bool) → ℝ} {hk : k ≤ n}
    (S : SharedState P k hk) : ∑ α : Fin k → Bool, ∑ β : Fin k → Bool, S.joint α β = 1 := by
  unfold SharedState.joint
  rw [sum_comm]
  have h1 : ∀ β : Fin k → Bool,
      ∑ α : Fin k → Bool, ∑ v : S.Ω, S.μ v * S.q v α * S.q v β =
        ∑ v : S.Ω, S.μ v * S.q v β := by
    intro β
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have hfac : ∑ α : Fin k → Bool, S.μ v * S.q v α * S.q v β =
        S.μ v * S.q v β * ∑ α : Fin k → Bool, S.q v α := by
      rw [mul_sum]; refine sum_congr rfl fun α _ => by ring
    rw [hfac, S.hq1 v, mul_one]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ v : S.Ω, ∑ β : Fin k → Bool, S.μ v * S.q v β = S.μ v := fun v => by
    rw [← mul_sum, S.hq1 v, mul_one]
  simp_rw [h2, S.hμ1]

/-- Base state at `k = 0`: trivial 1-point history `Unit`. -/
private noncomputable def sharedStateZero {n : ℕ} (P : (Fin n → Bool) → ℝ)
    (hPsum : ∑ x, P x = 1) : SharedState P 0 (Nat.zero_le n) where
  Ω := Unit
  fintypeΩ := inferInstance
  μ := fun _ => 1
  hμ0 := fun _ => zero_le_one
  hμ1 := by simp
  q := fun _ _ => 1
  hq0 := fun _ _ => zero_le_one
  hq1 := fun _ => by rw [Fintype.sum_unique]
  hmarg := fun α => by
    simp only [Fintype.sum_unique, one_mul]
    unfold prefProb
    have hfilt : (univ.filter fun x : Fin n → Bool => vecPrefix (Nat.zero_le n) x = α) = univ := by
      ext x; simp [Subsingleton.elim (vecPrefix (Nat.zero_le n) x) α]
    rw [show (∑ x : Fin n → Bool with vecPrefix (Nat.zero_le n) x = α, P x) =
        ∑ x ∈ univ, P x from sum_congr hfilt fun _ _ => rfl, hPsum]

/-- One-coordinate step `k → k + 1` using `exists_finite_quantile_coupling`. -/
private noncomputable def sharedStateStep {n k : ℕ} (hk : k < n)
    {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    {a : ℝ → ℝ} (ha0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t) (ha1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ 1)
    (S : SharedState P k (le_of_lt hk)) :
    { S' : SharedState P (k + 1) hk //
      (∀ α β : Fin k → Bool,
        ∑ γ : Fin (k + 1) → Bool with vecPrefix (Nat.le_succ k) γ = α,
          ∑ δ : Fin (k + 1) → Bool with vecPrefix (Nat.le_succ k) δ = β,
            S'.joint γ δ = S.joint α β) ∧
      (∀ α β : Fin k → Bool,
        ∑ γ : Fin (k + 1) → Bool with vecPrefix (Nat.le_succ k) γ = α ∧ γ (Fin.last k) = false,
          ∑ δ : Fin (k + 1) → Bool with vecPrefix (Nat.le_succ k) δ = β ∧ δ (Fin.last k) = false,
            S'.joint γ δ =
          S.joint α β * kernelProb a (zeroProb P ⟨k, hk⟩ α) (zeroProb P ⟨k, hk⟩ β)) } := by
  let x : (Fin k → Bool) → ℝ := fun α => zeroProb P ⟨k, hk⟩ α
  have hx0 : ∀ α, 0 ≤ x α := fun α => (zeroProb_mem_Icc hP0 ⟨k, hk⟩ α).1
  have hx1 : ∀ α, x α ≤ 1 := fun α => (zeroProb_mem_Icc hP0 ⟨k, hk⟩ α).2
  have hex := exists_finite_quantile_coupling x hx0 hx1
  let M : ℕ := Classical.choose hex
  have h1 := Classical.choose_spec hex
  let w : Fin M → ℝ := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let I : Fin M → (Fin k → Bool) → ℝ := Classical.choose h2
  have hspec := Classical.choose_spec h2
  have hw0 : ∀ j : Fin M, 0 ≤ w j := hspec.1
  have hw1 : ∑ j : Fin M, w j = 1 := hspec.2.1
  have hI01 : ∀ j : Fin M, ∀ α : Fin k → Bool, I j α = 0 ∨ I j α = 1 := hspec.2.2.1
  have hImean : ∀ α : Fin k → Bool, ∑ j : Fin M, w j * I j α = x α := hspec.2.2.2.1
  have hIpair : ∀ α β : Fin k → Bool, ∑ j : Fin M, w j * I j α * I j β = min (x α) (x β) :=
    hspec.2.2.2.2
  let Q : Fin M → (Fin k → Bool) → ℝ := fun j α => x α + a (x α) * (I j α - x α)
  have hQ0 : ∀ j α, 0 ≤ Q j α := by
    intro j α
    dsimp only [Q]
    have ha := ha0 (x α) ⟨hx0 α, hx1 α⟩
    have ha' := ha1 (x α) ⟨hx0 α, hx1 α⟩
    rcases hI01 j α with h0 | h1'
    · rw [h0]; nlinarith [hx0 α]
    · rw [h1']; nlinarith [hx0 α, hx1 α]
  have hQ1 : ∀ j α, Q j α ≤ 1 := by
    intro j α
    dsimp only [Q]
    have ha := ha0 (x α) ⟨hx0 α, hx1 α⟩
    have ha' := ha1 (x α) ⟨hx0 α, hx1 α⟩
    rcases hI01 j α with h0 | h1'
    · rw [h0]; nlinarith [hx0 α, hx1 α]
    · rw [h1']; nlinarith [hx0 α, hx1 α]
  have hQmean : ∀ α, ∑ j : Fin M, w j * Q j α = x α := by
    intro α
    have hpt : ∀ j : Fin M, w j * Q j α =
        (1 - a (x α)) * x α * w j + a (x α) * (w j * I j α) := fun j => by
      dsimp only [Q]; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hw1, hImean α]
    ring
  have hQpair : ∀ α β, ∑ j : Fin M, w j * Q j α * Q j β = kernelProb a (x α) (x β) := by
    intro α β
    have hpt : ∀ j : Fin M, w j * Q j α * Q j β =
        (1 - a (x α)) * (1 - a (x β)) * x α * x β * w j
        + a (x α) * (1 - a (x β)) * x β * (w j * I j α)
        + (1 - a (x α)) * a (x β) * x α * (w j * I j β)
        + a (x α) * a (x β) * (w j * I j α * I j β) := fun j => by
      dsimp only [Q]; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hw1, hImean α, hImean β, hIpair α β]
    unfold kernelProb
    ring
  -- Helper identity linking `prefProb P k α * zeroProb P k α` to `prefProb P (k+1) (snoc α false)`
  have hpref_false : ∀ α : Fin k → Bool,
      prefProb P k (le_of_lt hk) α * x α = prefProb P (k + 1) hk (Fin.snoc α false) := by
    intro α
    have hmul : prefProb P k (le_of_lt hk) α * x α =
        ∑ y : Fin n → Bool with vecPrefix (le_of_lt hk) y = α ∧ y ⟨k, hk⟩ = false, P y := by
      dsimp only [x]; unfold zeroProb
      rcases eq_or_lt_of_le (prefProb_nonneg hP0 k (le_of_lt hk) α) with h0 | hpos
      · rw [← h0, zero_mul]; symm
        refine sum_eq_zero fun y hy => ?_
        simp only [mem_filter, mem_univ, true_and] at hy
        have hle : P y ≤ prefProb P k (le_of_lt hk) α :=
          single_le_sum (fun z _ => hP0 z) (mem_filter.mpr ⟨mem_univ y, hy.1⟩)
        linarith [hP0 y]
      · exact mul_div_cancel₀ _ (ne_of_gt hpos)
    rw [hmul]
    unfold prefProb
    refine sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simpa [vecPrefix, Fin.snoc] using h2
      · intro r
        have hr := congrFun h1 r
        simpa [vecPrefix, Fin.snoc] using hr
    · intro h
      refine ⟨?_, ?_⟩
      · ext r
        have hr := congrFun h r.castSucc
        simpa [vecPrefix, Fin.snoc] using hr
      · have hl := congrFun h (Fin.last k)
        simpa [vecPrefix, Fin.snoc] using hl
  have hpref_true : ∀ α : Fin k → Bool,
      prefProb P k (le_of_lt hk) α * (1 - x α) = prefProb P (k + 1) hk (Fin.snoc α true) := by
    intro α
    have hsum2 : prefProb P (k + 1) hk (Fin.snoc α false) +
        prefProb P (k + 1) hk (Fin.snoc α true) = prefProb P k (le_of_lt hk) α := by
      unfold prefProb
      have hdisj : Disjoint
          (univ.filter fun y : Fin n → Bool => vecPrefix hk y = Fin.snoc α false)
          (univ.filter fun y : Fin n → Bool => vecPrefix hk y = Fin.snoc α true) := by
        rw [disjoint_left]
        intro y h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        have hl := congrFun (h1.symm.trans h2) (Fin.last k)
        simp [Fin.snoc] at hl
      rw [show (∑ y : Fin n → Bool with vecPrefix hk y = Fin.snoc α false, P y) +
            (∑ y : Fin n → Bool with vecPrefix hk y = Fin.snoc α true, P y) =
            ∑ y ∈ ((univ.filter fun y : Fin n → Bool => vecPrefix hk y = Fin.snoc α false) ∪
              (univ.filter fun y : Fin n → Bool => vecPrefix hk y = Fin.snoc α true)), P y
          from (sum_union hdisj).symm]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h | h) <;> { ext r; have hr := congrFun h r.castSucc; simpa [vecPrefix, Fin.snoc] using hr }
      · intro h
        cases hyk : y ⟨k, hk⟩
        · left; ext j; refine Fin.lastCases ?_ ?_ j
          · simpa [vecPrefix, Fin.snoc] using hyk
          · intro r; have hr := congrFun h r; simpa [vecPrefix, Fin.snoc] using hr
        · right; ext j; refine Fin.lastCases ?_ ?_ j
          · simpa [vecPrefix, Fin.snoc] using hyk
          · intro r; have hr := congrFun h r; simpa [vecPrefix, Fin.snoc] using hr
    linarith [hpref_false α]
  -- Define `q'` on `(S.Ω × Fin M) → (Fin (k + 1) → Bool) → ℝ`
  let q' : (S.Ω × Fin M) → (Fin (k + 1) → Bool) → ℝ := fun vj γ =>
    let α := vecPrefix (Nat.le_succ k) γ
    S.q vj.1 α * (if γ (Fin.last k) = false then Q vj.2 α else 1 - Q vj.2 α)
  let S' : SharedState P (k + 1) hk :=
    { Ω := S.Ω × Fin M
      fintypeΩ := inferInstance
      μ := fun vj => S.μ vj.1 * w vj.2
      hμ0 := fun vj => mul_nonneg (S.hμ0 vj.1) (hw0 vj.2)
      hμ1 := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, hw1, mul_one]; exact S.hμ1
      q := q'
      hq0 := fun vj γ => by
        dsimp only [q']
        refine mul_nonneg (S.hq0 vj.1 _) ?_
        split_ifs
        · exact hQ0 vj.2 _
        · linarith [hQ1 vj.2 (vecPrefix (Nat.le_succ k) γ)]
      hq1 := fun vj => by
        let e := vecSnocEquiv k
        have hreidx : ∑ γ : Fin (k + 1) → Bool, q' vj γ =
            ∑ p : (Fin k → Bool) × Bool, q' vj (e.symm p) :=
          Fintype.sum_equiv e _ _ (fun γ => by simp)
        rw [hreidx, Fintype.sum_prod_type]
        have hinner : ∀ α : Fin k → Bool, ∑ b : Bool, q' vj (e.symm (α, b)) = S.q vj.1 α := by
          intro α
          rw [Fintype.sum_bool]
          dsimp only [q', e, vecSnocEquiv, Equiv.coe_fn_symm_mk]
          have hp_t : vecPrefix (Nat.le_succ k) (Fin.snoc α true) = α := by
            ext r; simp [vecPrefix, Fin.snoc]
          have hp_f : vecPrefix (Nat.le_succ k) (Fin.snoc α false) = α := by
            ext r; simp [vecPrefix, Fin.snoc]
          rw [hp_t, hp_f]
          simp only [Fin.snoc_last, Bool.true_eq_false, ↓reduceIte]
          ring
        simp_rw [hinner]
        exact S.hq1 vj.1
      hmarg := fun γ => by
        let α := vecPrefix (Nat.le_succ k) γ
        have hγ_eq : γ = Fin.snoc α (γ (Fin.last k)) := by
          ext j; refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc]
          · intro r; simp [α, vecPrefix, Fin.snoc]; rfl
        rw [Fintype.sum_prod_type]
        have hfac : ∑ v : S.Ω, ∑ j : Fin M, (S.μ v * w j) * q' (v, j) γ =
            (∑ v : S.Ω, S.μ v * S.q v α) *
              (∑ j : Fin M, w j * (if γ (Fin.last k) = false then Q j α else 1 - Q j α)) := by
          rw [sum_mul_sum]
          refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
          dsimp only [q', α]; ring
        rw [hfac, S.hmarg α]
        cases hb : γ (Fin.last k)
        · simp only [↓reduceIte, hQmean α]
          rw [hpref_false α, ← hb, ← hγ_eq]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have h1m : ∑ j : Fin M, w j * (1 - Q j α) = 1 - x α := by
            have hpt : ∀ j : Fin M, w j * (1 - Q j α) = w j - w j * Q j α := fun j => by ring
            simp_rw [hpt, sum_sub_distrib, hw1, hQmean α]
          rw [h1m, hpref_true α, ← hb, ← hγ_eq] }
  -- Helper: sum of `f` over `{γ | vecPrefix γ = α}` equals `f (snoc α false) + f (snoc α true)`
  have hsum_ext : ∀ (α : Fin k → Bool) (f : (Fin (k + 1) → Bool) → ℝ),
      (∑ γ : Fin (k + 1) → Bool with vecPrefix (Nat.le_succ k) γ = α, f γ) =
        f (Fin.snoc (α := fun _ => Bool) α false) + f (Fin.snoc (α := fun _ => Bool) α true) := by
    intro α f
    let gf : Fin (k + 1) → Bool := Fin.snoc α false
    let gt : Fin (k + 1) → Bool := Fin.snoc α true
    have hset : (univ.filter fun γ : Fin (k + 1) → Bool => vecPrefix (Nat.le_succ k) γ = α) =
        ({gf, gt} : Finset (Fin (k + 1) → Bool)) := by
      ext γ
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        cases hb : γ (Fin.last k)
        · left; ext j; refine Fin.lastCases ?_ ?_ j
          · simpa [gf, Fin.snoc] using hb
          · intro r; simp only [gf, Fin.snoc_castSucc]; exact congrFun h r
        · right; ext j; refine Fin.lastCases ?_ ?_ j
          · simpa [gt, Fin.snoc] using hb
          · intro r; simp only [gt, Fin.snoc_castSucc]; exact congrFun h r
      · rintro (rfl | rfl) <;> { ext r; simp [gf, gt, vecPrefix, Fin.snoc] }
    have hne : gf ≠ gt := by
      intro h; have := congrFun h (Fin.last k); simp [gf, gt] at this
    calc (∑ γ with vecPrefix (Nat.le_succ k) γ = α, f γ)
        = ∑ γ ∈ ({gf, gt} : Finset (Fin (k + 1) → Bool)), f γ := sum_congr hset fun _ _ => rfl
      _ = f gf + f gt := sum_pair hne
  have hsum_ext_f : ∀ (α : Fin k → Bool) (f : (Fin (k + 1) → Bool) → ℝ),
      (∑ γ : Fin (k + 1) → Bool with vecPrefix (Nat.le_succ k) γ = α ∧ γ (Fin.last k) = false, f γ) =
        f (Fin.snoc (α := fun _ => Bool) α false) := by
    intro α f
    let gf : Fin (k + 1) → Bool := Fin.snoc α false
    refine Finset.sum_eq_single gf ?_ ?_
    · intro γ hγ hne
      exfalso
      simp only [mem_filter, mem_univ, true_and] at hγ
      apply hne; ext j; refine Fin.lastCases ?_ ?_ j
      · simpa [gf, Fin.snoc] using hγ.2
      · intro r; simp only [gf, Fin.snoc_castSucc]; exact congrFun hγ.1 r
    · intro hnot; exfalso; apply hnot
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by ext r; simp [gf, vecPrefix, Fin.snoc], by simp [gf]⟩
  have hq'_f : ∀ vj α, q' vj (Fin.snoc α false) = S.q vj.1 α * Q vj.2 α := by
    intro vj α
    dsimp only [q']
    have hp : vecPrefix (Nat.le_succ k) (Fin.snoc α false) = α := by ext r; simp [vecPrefix, Fin.snoc]
    rw [hp]; simp [Fin.snoc]
  have hq'_t : ∀ vj α, q' vj (Fin.snoc α true) = S.q vj.1 α * (1 - Q vj.2 α) := by
    intro vj α
    dsimp only [q']
    have hp : vecPrefix (Nat.le_succ k) (Fin.snoc α true) = α := by ext r; simp [vecPrefix, Fin.snoc]
    rw [hp]; simp [Fin.snoc]
  refine ⟨S', ?_, ?_⟩
  · -- Prefix consistency of `S'.joint`
    intro α β
    rw [hsum_ext α, hsum_ext β, hsum_ext β]
    unfold SharedState.joint
    dsimp only [S']
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    have hinner : ∑ j : Fin M,
        (((S.μ v * w j) * q' (v, j) (Fin.snoc α false) * q' (v, j) (Fin.snoc β false) +
          (S.μ v * w j) * q' (v, j) (Fin.snoc α false) * q' (v, j) (Fin.snoc β true)) +
         ((S.μ v * w j) * q' (v, j) (Fin.snoc α true) * q' (v, j) (Fin.snoc β false) +
          (S.μ v * w j) * q' (v, j) (Fin.snoc α true) * q' (v, j) (Fin.snoc β true))) =
        S.μ v * S.q v α * S.q v β * ∑ j : Fin M, w j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by rw [hq'_f, hq'_t, hq'_f, hq'_t]; ring
    rw [hinner, hw1, mul_one]
  · -- Next-bit false joint identity!
    intro α β
    rw [hsum_ext_f α, hsum_ext_f β]
    unfold SharedState.joint
    dsimp only [S']
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    have hinner : ∑ j : Fin M,
        (S.μ v * w j) * q' (v, j) (Fin.snoc α false) * q' (v, j) (Fin.snoc β false) =
        (S.μ v * S.q v α * S.q v β) * ∑ j : Fin M, w j * Q j α * Q j β := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by rw [hq'_f, hq'_f]; ring
    rw [hinner, hQpair α β]

/-- **Shared-Randomness Conditionally-i.i.d. Entropy Lower Bound** (Liu 2023 / Jiang 2026):
If `B ⊆ (Fin n → Bool)` is nonempty and OR-closed, `P` is a probability distribution supported on `B`,
and `a : [0,1] → [0,1]`, `ψ : [0,1] → [0, ∞)` satisfy `(K)`:
`ψ x * ψ y ≤ sharedKernel a x y` for all `x, y ∈ [0, 1]`, then:
`∑ i : Fin n, (∑ α, prefProb P i α * ψ (zeroProb P i α)) ^ 2 ≤ Real.log (#B : ℝ)`. -/
theorem condIid_entropy_lower {n : ℕ} {B : Finset (Fin n → Bool)} (hBne : B.Nonempty)
    (hBor : IsOrClosed B) {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (hPsum : ∑ x, P x = 1) (hsupp : ∀ x, x ∉ B → P x = 0)
    {a ψ : ℝ → ℝ}
    (ha0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t) (ha1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ 1)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ψ x * ψ y ≤ sharedKernel a x y) :
    ∑ i : Fin n, (∑ α : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * ψ (zeroProb P i α)) ^ 2 ≤ Real.log (#B : ℝ) := by
  -- Build the chain of `SharedState`s from `k = 0` to `k = n` by induction on `k`!
  -- Specifically, construct for every `k ≤ n` a `SharedState P k hk` along with the prefix/false
  -- consistency properties relative to the top level `k`.
  suffices hchain : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (S : SharedState P k hk),
        ∀ (i : Fin k),
          (∑ α : Fin i.1 → Bool,
            prefProb P i.1 (le_of_lt (lt_of_lt_of_le i.2 hk)) α *
              ψ (zeroProb P ⟨i.1, lt_of_lt_of_le i.2 hk⟩ α)) ^ 2 ≤
          ∑ γ : Fin i.1 → Bool,
            prefProb (fun z => ∑ x : Fin k → Bool, ∑ y : Fin k → Bool with vecOr x y = z, S.joint x y)
              i.1 (le_of_lt i.2) γ *
            binEnt (zeroProb (fun z => ∑ x : Fin k → Bool, ∑ y : Fin k → Bool with vecOr x y = z, S.joint x y)
              i γ) by
    obtain ⟨Sn, hSn⟩ := hchain n (le_refl n)
    let Z4 : (Fin n → Bool) → ℝ := fun z =>
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool with vecOr x y = z, Sn.joint x y
    have hZ4_nonneg : ∀ z, 0 ≤ Z4 z := fun z =>
      sum_nonneg fun x _ => sum_nonneg fun y _ => Sn.joint_nonneg x y
    have hZ4_sum : ∑ z : Fin n → Bool, Z4 z = 1 := by
      unfold Z4
      rw [sum_comm]
      have h1 : ∀ x : Fin n → Bool,
          ∑ z : Fin n → Bool, ∑ y : Fin n → Bool with vecOr x y = z, Sn.joint x y =
            ∑ y : Fin n → Bool, Sn.joint x y := fun x =>
        Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun y => Sn.joint x y)
      simp_rw [h1]
      exact Sn.joint_sum
    have hZ4_supp : ∀ z, z ∉ B → Z4 z = 0 := by
      intro z hz
      unfold Z4
      refine sum_eq_zero fun x _ => sum_eq_zero fun y hy => ?_
      simp only [mem_filter, mem_univ, true_and] at hy
      by_cases hxB : x ∈ B
      · by_cases hyB : y ∈ B
        · exact absurd (hy ▸ hBor x hxB y hyB) hz
        · -- `Sn.joint x y = 0` because `P y = 0`!
          have hPy0 : prefProb P n (le_refl n) y = 0 := by
            unfold prefProb
            refine sum_eq_zero fun u hu => ?_
            simp only [mem_filter, mem_univ, true_and] at hu
            have huy : u = y := by ext j; exact congrFun hu j
            exact hsupp u (huy.symm ▸ hyB)
          have hmarg := Sn.hmarg y
          rw [hPy0] at hmarg
          unfold SharedState.joint
          refine sum_eq_zero fun v _ => ?_
          have hle : Sn.μ v * Sn.q v y ≤ ∑ w : Sn.Ω, Sn.μ w * Sn.q w y :=
            single_le_sum (fun w _ => mul_nonneg (Sn.hμ0 w) (Sn.hq0 w y)) (mem_univ v)
          have h0 : Sn.μ v * Sn.q v y = 0 := le_antisymm (hmarg ▸ hle) (mul_nonneg (Sn.hμ0 v) (Sn.hq0 v y))
          calc Sn.μ v * Sn.q v x * Sn.q v y = (Sn.μ v * Sn.q v y) * Sn.q v x := by ring
            _ = 0 := by rw [h0, zero_mul]
      · have hPx0 : prefProb P n (le_refl n) x = 0 := by
          unfold prefProb
          refine sum_eq_zero fun u hu => ?_
          simp only [mem_filter, mem_univ, true_and] at hu
          have hux : u = x := by ext j; exact congrFun hu j
          exact hsupp u (hux.symm ▸ hxB)
        have hmarg := Sn.hmarg x
        rw [hPx0] at hmarg
        unfold SharedState.joint
        refine sum_eq_zero fun v _ => ?_
        have hle : Sn.μ v * Sn.q v x ≤ ∑ w : Sn.Ω, Sn.μ w * Sn.q w x :=
          single_le_sum (fun w _ => mul_nonneg (Sn.hμ0 w) (Sn.hq0 w x)) (mem_univ v)
        have h0 : Sn.μ v * Sn.q v x = 0 := le_antisymm (hmarg ▸ hle) (mul_nonneg (Sn.hμ0 v) (Sn.hq0 v x))
        rw [h0, zero_mul]
    have hZ4_le : finEnt univ Z4 ≤ Real.log (#B : ℝ) := by
      have hred : finEnt univ Z4 = finEnt B Z4 := by
        unfold finEnt; symm
        refine sum_subset (subset_univ B) fun z _ hz => by rw [hZ4_supp z hz]; simp [Real.negMulLog]
      have hsumB : ∑ z ∈ B, Z4 z = 1 := by
        rw [← hZ4_sum]; refine sum_subset (subset_univ B) fun z _ hz => hZ4_supp z hz
      rw [hred]
      exact finEnt_le_log_card hBne (fun z _ => hZ4_nonneg z) hsumB
    rw [finEnt_boolVec_eq_sum_cond n Z4 hZ4_nonneg hZ4_sum] at hZ4_le
    exact le_trans (sum_le_sum fun i _ => hSn i) hZ4_le
  -- Prove `hchain` by induction on `k`!
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨sharedStateZero P hPsum, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨Sm, hSm⟩ := ih (le_of_lt hm)
    obtain ⟨S', hprefix_eq, hfalse_eq⟩ := sharedStateStep hm hP0 ha0 ha1 Sm
    refine ⟨S', fun i => ?_⟩
    let Z' : (Fin (m + 1) → Bool) → ℝ := fun z =>
      ∑ x : Fin (m + 1) → Bool, ∑ y : Fin (m + 1) → Bool with vecOr x y = z, S'.joint x y
    let Zm : (Fin m → Bool) → ℝ := fun z =>
      ∑ x : Fin m → Bool, ∑ y : Fin m → Bool with vecOr x y = z, Sm.joint x y
    -- First relate prefix marginal of `Z'` at length `m` to `Zm`!
    have hZm_eq : ∀ u : Fin m → Bool, prefProb Z' m (Nat.le_succ m) u = Zm u := by
      intro u
      unfold prefProb Z' Zm
      -- Group pairs `(x, y)` of length `m + 1` by their length-`m` prefixes `(α, β)`!
      have hL : ∑ z : Fin (m + 1) → Bool with vecPrefix (Nat.le_succ m) z = u,
          ∑ x : Fin (m + 1) → Bool, ∑ y : Fin (m + 1) → Bool with vecOr x y = z, S'.joint x y =
          ∑ xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) with
            vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u, S'.joint xy.1 xy.2 := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
            vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u})
          (t := {z : Fin (m + 1) → Bool | vecPrefix (Nat.le_succ m) z = u})
          (g := fun xy => vecOr xy.1 xy.2) (f := fun xy => S'.joint xy.1 xy.2)
          (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy)
        rw [← hfib]
        refine sum_congr rfl fun z hz => ?_
        simp only [mem_filter, mem_univ, true_and] at hz
        have hprod : ∑ xy ∈ {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
            vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u} with vecOr xy.1 xy.2 = z, S'.joint xy.1 xy.2 =
            ∑ xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) with vecOr xy.1 xy.2 = z, S'.joint xy.1 xy.2 := by
          refine sum_congr ?_ (fun _ _ => rfl)
          ext xy; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          intro h; exact h.symm ▸ hz
        rw [hprod, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => by rw [sum_filter]
      have hR : ∑ xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) with
            vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u, S'.joint xy.1 xy.2 =
          ∑ α : Fin m → Bool, ∑ β : Fin m → Bool with vecOr α β = u, Sm.joint α β := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
            vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u})
          (t := {ab : (Fin m → Bool) × (Fin m → Bool) | vecOr ab.1 ab.2 = u})
          (g := fun xy => (vecPrefix (Nat.le_succ m) xy.1, vecPrefix (Nat.le_succ m) xy.2))
          (f := fun xy => S'.joint xy.1 xy.2)
          (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy)
        rw [← hfib]
        have hsum_ab : ∑ ab : (Fin m → Bool) × (Fin m → Bool) with vecOr ab.1 ab.2 = u,
            ∑ xy ∈ {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u} with
              (vecPrefix (Nat.le_succ m) xy.1, vecPrefix (Nat.le_succ m) xy.2) = ab, S'.joint xy.1 xy.2 =
            ∑ ab : (Fin m → Bool) × (Fin m → Bool) with vecOr ab.1 ab.2 = u, Sm.joint ab.1 ab.2 := by
          refine sum_congr rfl fun ab hab => ?_
          simp only [mem_filter, mem_univ, true_and] at hab
          rw [← hprefix_eq ab.1 ab.2]
          have hprod : ∑ xy ∈ {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = u} with
              (vecPrefix (Nat.le_succ m) xy.1, vecPrefix (Nat.le_succ m) xy.2) = ab, S'.joint xy.1 xy.2 =
              ∑ xy ∈ ((univ.filter fun x : Fin (m + 1) → Bool => vecPrefix (Nat.le_succ m) x = ab.1) ×ˢ
                (univ.filter fun y : Fin (m + 1) → Bool => vecPrefix (Nat.le_succ m) y = ab.2)), S'.joint xy.1 xy.2 := by
            refine sum_congr ?_ (fun _ _ => rfl)
            ext xy; simp only [mem_filter, mem_univ, true_and, mem_product]
            constructor
            · rintro ⟨_, hpair⟩; exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
            · rintro ⟨h1, h2⟩; exact ⟨by rw [vecPrefix_vecOr, h1, h2, hab], Prod.ext h1 h2⟩
          rw [hprod, sum_product]
        rw [hsum_ab, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun α _ => by rw [sum_filter]
      rw [hL, hR]
    refine Fin.lastCases ?_ ?_ i
    · -- Case `i = Fin.last m` (the NEW coordinate `m`!)
      -- Step 1: Lower bound `∑ α, prefProb * ψ` squared by `∑ α β, Sm.joint α β * sharedKernel`
      have hcs : (∑ α : Fin m → Bool, prefProb P m (le_of_lt hm) α * ψ (zeroProb P ⟨m, hm⟩ α)) ^ 2 ≤
          ∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
            Sm.joint α β * sharedKernel a (zeroProb P ⟨m, hm⟩ α) (zeroProb P ⟨m, hm⟩ β) := by
        let u : Sm.Ω → ℝ := fun v => ∑ α : Fin m → Bool, Sm.q v α * ψ (zeroProb P ⟨m, hm⟩ α)
        have hmean : ∑ v : Sm.Ω, Sm.μ v * u v =
            ∑ α : Fin m → Bool, prefProb P m (le_of_lt hm) α * ψ (zeroProb P ⟨m, hm⟩ α) := by
          dsimp only [u]
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun α _ => ?_
          rw [← Sm.hmarg α, sum_mul]
          refine sum_congr rfl fun v _ => by ring
        rw [← hmean]
        calc (∑ v : Sm.Ω, Sm.μ v * u v) ^ 2
            ≤ ∑ v : Sm.Ω, Sm.μ v * (u v) ^ 2 := sq_sum_mul_le_sum_mul_sq Sm.hμ0 Sm.hμ1
          _ = ∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
                Sm.joint α β * (ψ (zeroProb P ⟨m, hm⟩ α) * ψ (zeroProb P ⟨m, hm⟩ β)) := by
            have hexp : ∀ v : Sm.Ω, Sm.μ v * (u v) ^ 2 =
                ∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
                  (Sm.μ v * Sm.q v α * Sm.q v β) *
                    (ψ (zeroProb P ⟨m, hm⟩ α) * ψ (zeroProb P ⟨m, hm⟩ β)) := fun v => by
              dsimp only [u]
              rw [sq, sum_mul_sum, mul_sum]
              refine sum_congr rfl fun α _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun β _ => by ring
            simp_rw [hexp]
            rw [sum_comm]
            refine sum_congr rfl fun α _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun β _ => ?_
            unfold SharedState.joint; rw [sum_mul]
          _ ≤ ∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
                Sm.joint α β * sharedKernel a (zeroProb P ⟨m, hm⟩ α) (zeroProb P ⟨m, hm⟩ β) := by
            refine sum_le_sum fun α _ => sum_le_sum fun β _ => ?_
            exact mul_le_mul_of_nonneg_left
              (hK _ (zeroProb_mem_Icc hP0 ⟨m, hm⟩ α) _ (zeroProb_mem_Icc hP0 ⟨m, hm⟩ β))
              (Sm.joint_nonneg α β)
      -- Step 2: Apply `condBitEnt_le_of_coarsen` with `g (α, β) = vecOr α β`!
      let g : (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) := fun ab => vecOr ab.1 ab.2
      let p : (Fin m → Bool) × (Fin m → Bool) → ℝ := fun ab => Sm.joint ab.1 ab.2
      let r : (Fin m → Bool) × (Fin m → Bool) → ℝ :=
        fun ab => kernelProb a (zeroProb P ⟨m, hm⟩ ab.1) (zeroProb P ⟨m, hm⟩ ab.2)
      have hr_mem : ∀ ab, 0 ≤ r ab ∧ r ab ≤ 1 := fun ab =>
        kernelProb_mem_Icc
          (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.1).1 (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.1).2
          (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.2).1 (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.2).2
          (ha0 _ (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.1)) (ha1 _ (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.1))
          (ha0 _ (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.2)) (ha1 _ (zeroProb_mem_Icc hP0 ⟨m, hm⟩ ab.2))
      have hcoarsen := condBitEnt_le_of_coarsen (s := univ) (t := univ) g p r
        (fun _ _ => mem_univ _) (fun ab _ => Sm.joint_nonneg ab.1 ab.2)
        (fun ab _ => (hr_mem ab).1) (fun ab _ => (hr_mem ab).2)
      rw [Fintype.sum_prod_type] at hcoarsen
      refine le_trans hcs (le_trans hcoarsen (le_of_eq (sum_congr rfl fun γ _ => ?_)))
      -- Match denominator = `prefProb Z' m _ γ` and numerator = `∑ z with prefix=γ ∧ z_m=false, Z' z`!
      have hden : (∑ ab : (Fin m → Bool) × (Fin m → Bool) with g ab = γ, p ab) =
          prefProb Z' (Fin.last m).1 (le_of_lt (Fin.last m).2) γ := by
        change (∑ ab : (Fin m → Bool) × (Fin m → Bool) with vecOr ab.1 ab.2 = γ, Sm.joint ab.1 ab.2) =
          prefProb Z' m (Nat.le_succ m) γ
        rw [hZm_eq γ]
        unfold Zm
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun α _ => by rw [sum_filter]
      have hnum : (∑ ab : (Fin m → Bool) × (Fin m → Bool) with g ab = γ, p ab * r ab) =
          ∑ z : Fin (m + 1) → Bool with
            vecPrefix (le_of_lt (Fin.last m).2) z = γ ∧ z (Fin.last m) = false, Z' z := by
        have hL : (∑ ab : (Fin m → Bool) × (Fin m → Bool) with vecOr ab.1 ab.2 = γ, p ab * r ab) =
            ∑ xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) with
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 (Fin.last m) = false,
              S'.joint xy.1 xy.2 := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 (Fin.last m) = false})
            (t := {ab : (Fin m → Bool) × (Fin m → Bool) | vecOr ab.1 ab.2 = γ})
            (g := fun xy => (vecPrefix (Nat.le_succ m) xy.1, vecPrefix (Nat.le_succ m) xy.2))
            (f := fun xy => S'.joint xy.1 xy.2)
            (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy.1)
          rw [← hfib]
          refine sum_congr rfl fun ab hab => ?_
          simp only [mem_filter, mem_univ, true_and] at hab
          dsimp only [p, r]
          rw [← hfalse_eq ab.1 ab.2]
          have hprod : ∑ xy ∈ {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 (Fin.last m) = false} with
              (vecPrefix (Nat.le_succ m) xy.1, vecPrefix (Nat.le_succ m) xy.2) = ab, S'.joint xy.1 xy.2 =
              ∑ xy ∈ ((univ.filter fun x : Fin (m + 1) → Bool => vecPrefix (Nat.le_succ m) x = ab.1 ∧ x (Fin.last m) = false) ×ˢ
                (univ.filter fun y : Fin (m + 1) → Bool => vecPrefix (Nat.le_succ m) y = ab.2 ∧ y (Fin.last m) = false)),
                S'.joint xy.1 xy.2 := by
            refine sum_congr ?_ (fun _ _ => rfl)
            ext xy
            simp only [mem_filter, mem_univ, true_and, mem_product, vecOr, Bool.or_eq_false_iff]
            constructor
            · rintro ⟨⟨_, h2, h4⟩, hpair⟩
              exact ⟨⟨congrArg Prod.fst hpair, h2⟩, ⟨congrArg Prod.snd hpair, h4⟩⟩
            · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
              exact ⟨⟨by rw [vecPrefix_vecOr, h1, h3, hab], h2, h4⟩, Prod.ext h1 h3⟩
          rw [hprod, sum_product]
        have hR : (∑ z : Fin (m + 1) → Bool with
            vecPrefix (Nat.le_succ m) z = γ ∧ z (Fin.last m) = false, Z' z) =
            ∑ xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) with
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 (Fin.last m) = false,
              S'.joint xy.1 xy.2 := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 (Fin.last m) = false})
            (t := {z : Fin (m + 1) → Bool | vecPrefix (Nat.le_succ m) z = γ ∧ z (Fin.last m) = false})
            (g := fun xy => vecOr xy.1 xy.2) (f := fun xy => S'.joint xy.1 xy.2)
            (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy)
          rw [← hfib]
          refine sum_congr rfl fun z hz => ?_
          simp only [mem_filter, mem_univ, true_and] at hz
          have hprod : ∑ xy ∈ {xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) |
              vecPrefix (Nat.le_succ m) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 (Fin.last m) = false} with
              vecOr xy.1 xy.2 = z, S'.joint xy.1 xy.2 =
              ∑ xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) with vecOr xy.1 xy.2 = z, S'.joint xy.1 xy.2 := by
            refine sum_congr ?_ (fun _ _ => rfl)
            ext xy; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
            intro h; exact h.symm ▸ hz
          rw [hprod]; unfold Z'
          rw [sum_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun x _ => by rw [sum_filter]
        rw [hL, hR]
      rw [hden, hnum]
      rfl
    · -- Case `i = j.castSucc` (`j : Fin m`): inherited directly from `hSm j` via `hZm_eq`!
      intro j
      have hpref_j : ∀ γ : Fin j.1 → Bool,
          prefProb Zm j.1 (le_of_lt j.2) γ =
            prefProb Z' j.castSucc.1 (le_of_lt j.castSucc.2) γ := by
        intro γ
        unfold prefProb
        simp_rw [← hZm_eq]
        unfold prefProb
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := {z : Fin (m + 1) → Bool | vecPrefix (le_of_lt j.castSucc.2) z = γ})
          (t := {u : Fin m → Bool | vecPrefix (le_of_lt j.2) u = γ})
          (g := vecPrefix (Nat.le_succ m)) (f := Z')
          (fun z hz => by
            simp only [mem_filter, mem_univ, true_and] at hz ⊢
            ext r; exact congrFun hz r)
        rw [← hfib]
        refine sum_congr rfl fun u hu => sum_congr ?_ (fun _ _ => rfl)
        simp only [mem_filter, mem_univ, true_and] at hu
        ext z; simp only [mem_filter, mem_univ, true_and, iff_and_self]
        intro hz; ext r
        calc z ⟨r.1, _⟩ = vecPrefix (Nat.le_succ m) z ⟨r.1, lt_trans r.2 j.2⟩ := rfl
          _ = u ⟨r.1, lt_trans r.2 j.2⟩ := congrFun hz _
          _ = γ r := congrFun hu r
      have hzero_j : ∀ γ : Fin j.1 → Bool,
          zeroProb Zm j γ = zeroProb Z' j.castSucc γ := by
        intro γ
        unfold zeroProb
        rw [hpref_j γ]
        congr 1
        simp_rw [← hZm_eq]
        unfold prefProb
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := {z : Fin (m + 1) → Bool |
            vecPrefix (le_of_lt j.castSucc.2) z = γ ∧ z j.castSucc = false})
          (t := {u : Fin m → Bool | vecPrefix (le_of_lt j.2) u = γ ∧ u j = false})
          (g := vecPrefix (Nat.le_succ m)) (f := Z')
          (fun z hz => by
            simp only [mem_filter, mem_univ, true_and] at hz ⊢
            exact ⟨by ext r; exact congrFun hz.1 r, hz.2⟩)
        rw [← hfib]
        refine sum_congr rfl fun u hu => sum_congr ?_ (fun _ _ => rfl)
        simp only [mem_filter, mem_univ, true_and] at hu
        ext z; simp only [mem_filter, mem_univ, true_and, iff_and_self]
        intro hz
        exact ⟨by ext r; calc z ⟨r.1, _⟩ = vecPrefix (Nat.le_succ m) z ⟨r.1, lt_trans r.2 j.2⟩ := rfl
            _ = u ⟨r.1, lt_trans r.2 j.2⟩ := congrFun hz _
            _ = γ r := congrFun hu.1 r,
          by calc z j.castSucc = vecPrefix (Nat.le_succ m) z j := rfl
            _ = u j := congrFun hz j
            _ = false := hu.2⟩
      have hgoal_eq : ∑ γ : Fin j.1 → Bool, prefProb Zm j.1 (le_of_lt j.2) γ * binEnt (zeroProb Zm j γ) =
          ∑ γ : Fin j.castSucc.1 → Bool,
            prefProb Z' j.castSucc.1 (le_of_lt j.castSucc.2) γ * binEnt (zeroProb Z' j.castSucc γ) := by
        refine sum_congr rfl fun γ _ => by rw [hpref_j γ, hzero_j γ]
      rw [← hgoal_eq]
      exact hSm j

/-! ### Master Two-Rule Entropy Reduction Theorem & Method Ceiling -/

/-- **Master Two-Rule Entropy Reduction Theorem (Liu 2023 / Jiang 2026 Proposition 3.1)**:
Suppose `m > 0`, `w₀, w₄ ≥ 0` with `w₀ + w₄ = 1`, `a : [0, 1] → [0, 1]`, and `ψ : [0, 1] → ℝ`
satisfy for all `x, y ∈ [0, 1]`:
- `(K)`: `ψ x * ψ y ≤ sharedKernel a x y`,
- `(M)`: `x * binEnt y + y * binEnt x ≤ 2 * m * (w₀ * binEnt (x * y) + w₄ * ψ x * ψ y)`.
Then every finite union-closed family `A ≠ {∅}` over `[Nonempty α]` satisfies
`HasFreqAtLeast A (1 - m)`! -/
theorem entropy_reduction_two_rules {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A)
    {m w₀ w₄ : ℝ} (hm : 0 < m) (hw0 : 0 ≤ w₀) (hw4 : 0 ≤ w₄) (hwsum : w₀ + w₄ = 1)
    {a ψ : ℝ → ℝ}
    (ha0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t) (ha1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ 1)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ψ x * ψ y ≤ sharedKernel a x y)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x * binEnt y + y * binEnt x ≤ 2 * m * (w₀ * binEnt (x * y) + w₄ * (ψ x * ψ y))) :
    HasFreqAtLeast A (1 - m) := by
  by_cases hAempty : A = ∅
  · subst hAempty; exact hasFreqAtLeast_empty (1 - m)
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hAempty
  by_cases hcard1 : #A = 1
  · obtain ⟨S, hSA, u, huS⟩ := exists_nonempty_mem hAne hne
    refine ⟨u, ?_⟩
    have hEq : A = {S} := by
      obtain ⟨T, rfl⟩ := card_eq_one.mp hcard1
      rw [mem_singleton.mp hSA]
    have hfu : freq A u = 1 := by
      unfold freq; rw [hEq, filter_singleton]; simp [huS]
    rw [hcard1, hfu]; push_cast; linarith
  have hcard2 : 2 ≤ #A := by have := hAne.card_pos; omega
  obtain ⟨n, e, B, hBor, hBcard, hBfreq⟩ := exists_orClosed_encoding hA
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hlog_pos : 0 < Real.log (#B : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast (show 2 ≤ #B by omega)
    linarith
  by_contra hnot
  unfold HasFreqAtLeast at hnot
  push Not at hnot
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hpi : ∀ i : Fin n, m < 1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ) := by
    intro i
    have hi := hnot (e i).1
    rw [← hBfreq i, ← hBcard] at hi
    have hdiv : (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ) < 1 - m :=
      (div_lt_iff₀ hBpos).mpr (by linarith)
    linarith
  let P := unifVecDist B
  have hP0 : ∀ x, 0 ≤ P x := unifVecDist_nonneg B
  have hPsum : ∑ x, P x = 1 := unifVecDist_sum hBne
  have hsupp : ∀ x, x ∉ B → P x = 0 := fun x hx => by simp [P, unifVecDist, hx]
  -- Independent rule bound: `I_0 ≤ log #B`
  have hZ0 : ∑ i : Fin n, ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
      prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
        binEnt (zeroProb P i α * zeroProb P i β) ≤ Real.log (#B : ℝ) :=
    le_trans (indOr_entropy_lower hP0 hPsum)
      (finEnt_indOrDist_le_log_card hBne hBor hP0 hPsum hsupp)
  -- Shared-randomness rule bound: `I_4 ≤ log #B`
  have hZ4 : ∑ i : Fin n, (∑ α : Fin i.1 → Bool,
      prefProb P i.1 (le_of_lt i.2) α * ψ (zeroProb P i α)) ^ 2 ≤ Real.log (#B : ℝ) :=
    condIid_entropy_lower hBne hBor hP0 hPsum hsupp ha0 ha1 hK
  -- Coordinatewise integration of `(M)` against `P_i ⊗ P_i`!
  have hcoord : ∀ i : Fin n,
      (1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ)) *
        (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α)) ≤
      m * (w₀ * (∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
            binEnt (zeroProb P i α * zeroProb P i β)) +
        w₄ * (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * ψ (zeroProb P i α)) ^ 2) := by
    intro i
    have h2 : ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          (zeroProb P i α * binEnt (zeroProb P i β) + zeroProb P i β * binEnt (zeroProb P i α)) ≤
        ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
            (2 * m * (w₀ * binEnt (zeroProb P i α * zeroProb P i β) +
              w₄ * (ψ (zeroProb P i α) * ψ (zeroProb P i β)))) := by
      refine sum_le_sum fun α _ => sum_le_sum fun β _ => ?_
      exact mul_le_mul_of_nonneg_left
        (hM _ (zeroProb_mem_Icc hP0 i α) _ (zeroProb_mem_Icc hP0 i β))
        (mul_nonneg (prefProb_nonneg hP0 _ _ α) (prefProb_nonneg hP0 _ _ β))
    have hLHS_eq : ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          (zeroProb P i α * binEnt (zeroProb P i β) + zeroProb P i β * binEnt (zeroProb P i α)) =
        2 * (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * zeroProb P i α) *
          (∑ β : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) β * binEnt (zeroProb P i β)) := by
      have hsplit : ∀ α : Fin i.1 → Bool,
          ∑ β : Fin i.1 → Bool,
            prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
              (zeroProb P i α * binEnt (zeroProb P i β) + zeroProb P i β * binEnt (zeroProb P i α)) =
          (prefProb P i.1 (le_of_lt i.2) α * zeroProb P i α) *
            (∑ β : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) β * binEnt (zeroProb P i β)) +
          (prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α)) *
            (∑ β : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) β * zeroProb P i β) := by
        intro α
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun β _ => by ring
      simp_rw [hsplit, sum_add_distrib, ← sum_mul]
      ring
    have hRHS_eq : ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          (2 * m * (w₀ * binEnt (zeroProb P i α * zeroProb P i β) +
            w₄ * (ψ (zeroProb P i α) * ψ (zeroProb P i β)))) =
        2 * (m * (w₀ * (∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
            prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
              binEnt (zeroProb P i α * zeroProb P i β)) +
          w₄ * (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * ψ (zeroProb P i α)) ^ 2)) := by
      rw [sq, sum_mul_sum, mul_add, mul_add]
      have h1 : ∀ α β : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
            (2 * m * (w₀ * binEnt (zeroProb P i α * zeroProb P i β) +
              w₄ * (ψ (zeroProb P i α) * ψ (zeroProb P i β)))) =
          (2 * (m * w₀)) * (prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
            binEnt (zeroProb P i α * zeroProb P i β)) +
          (2 * (m * w₄)) * ((prefProb P i.1 (le_of_lt i.2) α * ψ (zeroProb P i α)) *
            (prefProb P i.1 (le_of_lt i.2) β * ψ (zeroProb P i β))) := fun α β => by ring
      simp_rw [h1, sum_add_distrib, ← mul_sum]
      ring
    rw [hLHS_eq, hRHS_eq, sum_prefProb_mul_zeroProb hP0 i, sum_unifVecDist_false hBne i] at h2
    linarith
  have hH_eq : ∑ i : Fin n, ∑ α : Fin i.1 → Bool,
      prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) = Real.log (#B : ℝ) := by
    rw [← finEnt_boolVec_eq_sum_cond n P hP0 hPsum, finEnt_unifVecDist hBne]
  have hstrict : m * Real.log (#B : ℝ) <
      ∑ i : Fin n, (1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ)) *
        (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α)) := by
    rw [← hH_eq, mul_sum]
    have hex_pos : ∃ i : Fin n, 0 < ∑ α : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) := by
      by_contra hno; push Not at hno
      have hle0 : ∑ i : Fin n, ∑ α : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) ≤ 0 :=
        sum_nonpos fun i _ => hno i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    refine sum_lt_sum (fun i _ => ?_) ⟨i₀, mem_univ i₀, ?_⟩
    · have hterm0 : 0 ≤ ∑ α : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) :=
        sum_nonneg fun α _ => mul_nonneg (prefProb_nonneg hP0 _ _ α)
          (binEnt_nonneg (zeroProb_mem_Icc hP0 i α).1 (zeroProb_mem_Icc hP0 i α).2)
      exact mul_le_mul_of_nonneg_right (le_of_lt (hpi i)) hterm0
    · exact mul_lt_mul_of_pos_right (hpi i₀) hi₀
  have hsum_coord := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hcoord i
  simp_rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum_coord
  have hweighted : w₀ * (∑ i : Fin n, ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          binEnt (zeroProb P i α * zeroProb P i β)) +
      w₄ * (∑ i : Fin n, (∑ α : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * ψ (zeroProb P i α)) ^ 2) ≤ Real.log (#B : ℝ) := by
    calc _ ≤ w₀ * Real.log (#B : ℝ) + w₄ * Real.log (#B : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hZ0 hw0) (mul_le_mul_of_nonneg_left hZ4 hw4)
      _ = (w₀ + w₄) * Real.log (#B : ℝ) := by ring
      _ = Real.log (#B : ℝ) := by rw [hwsum, one_mul]
  have hcomb : m * Real.log (#B : ℝ) < m * Real.log (#B : ℝ) :=
    calc m * Real.log (#B : ℝ)
        < _ := hstrict
      _ ≤ _ := hsum_coord
      _ ≤ m * Real.log (#B : ℝ) := mul_le_mul_of_nonneg_left hweighted (le_of_lt hm)
  exact lt_irrefl _ hcomb

/-- **Limitation of the Pointwise Two-Rule Method (Jiang 2026 Proposition 4.1)**:
Any `(m, w₀, w₄, a, ψ)` satisfying `(K)` and `(M)` necessarily satisfies
`1 - m ≤ 1 / 2 - (q * binEnt q - (1 / 2) * binEnt (q ^ 2)) / Real.log 2` for every `q ∈ (0, 1)`. -/
theorem pointwise_method_ceiling {m w₀ w₄ : ℝ} (hm : 0 < m) (hw4 : 0 ≤ w₄) (hwsum : w₀ + w₄ = 1)
    {a ψ : ℝ → ℝ}
    (ha0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t) (ha1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ 1)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ψ x * ψ y ≤ sharedKernel a x y)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x * binEnt y + y * binEnt x ≤ 2 * m * (w₀ * binEnt (x * y) + w₄ * (ψ x * ψ y)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 - m ≤ 1 / 2 - (q * binEnt q - (1 / 2) * binEnt (q ^ 2)) / Real.log 2 := by
  -- Step 1: `K(1, 1) = 0` forces `ψ(1) = 0`!
  have hpsi1 : ψ 1 = 0 := by
    have hK11 := hK 1 ⟨zero_le_one, le_refl 1⟩ 1 ⟨zero_le_one, le_refl 1⟩
    unfold sharedKernel kernelProb at hK11
    simp only [mul_one, min_self, sub_self, mul_zero, add_zero, binEnt_one] at hK11
    have hsq : (ψ 1) ^ 2 ≤ 0 := by rwa [sq]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  -- Step 2: Plugging `(x, y) = (1/2, 1)` into `(M)` gives `1 / 2 ≤ m * w₀`!
  have hmw0 : 1 / 2 ≤ m * w₀ := by
    have hM1 := hM (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_refl 1⟩
    rw [hpsi1, mul_zero, mul_zero, add_zero, mul_one, binEnt_one, mul_zero, zero_add, one_mul,
      binEnt_half] at hM1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  -- Step 3: Plugging `(x, y) = (q, q)` into `(M)` and using `ψ(q)^2 ≤ K(q, q) ≤ log 2`!
  have hMq := hM q ⟨le_of_lt hq0, le_of_lt hq1⟩ q ⟨le_of_lt hq0, le_of_lt hq1⟩
  have hKq := hK q ⟨le_of_lt hq0, le_of_lt hq1⟩ q ⟨le_of_lt hq0, le_of_lt hq1⟩
  have hrq := kernelProb_mem_Icc (le_of_lt hq0) (le_of_lt hq1) (le_of_lt hq0) (le_of_lt hq1)
    (ha0 q ⟨le_of_lt hq0, le_of_lt hq1⟩) (ha1 q ⟨le_of_lt hq0, le_of_lt hq1⟩)
    (ha0 q ⟨le_of_lt hq0, le_of_lt hq1⟩) (ha1 q ⟨le_of_lt hq0, le_of_lt hq1⟩)
  have hK_le : sharedKernel a q q ≤ Real.log 2 := binEnt_le_log_two hrq.1 hrq.2
  have hpsi_le : ψ q * ψ q ≤ Real.log 2 := le_trans hKq hK_le
  have hhq2_le : binEnt (q ^ 2) ≤ Real.log 2 := binEnt_le_log_two (sq_nonneg q) (by nlinarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : q * binEnt q ≤ m * Real.log 2 - (1 / 2) * (Real.log 2 - binEnt (q ^ 2)) := by
    have h1 : 2 * (q * binEnt q) ≤ 2 * m * (w₀ * binEnt (q ^ 2) + w₄ * Real.log 2) := by
      have hsq : q * q = q ^ 2 := (sq q).symm
      rw [hsq] at hMq
      have hmw4 : 0 ≤ 2 * m * w₄ := by positivity
      nlinarith
    have h2 : m * (w₀ * binEnt (q ^ 2) + w₄ * Real.log 2) =
        m * Real.log 2 - (m * w₀) * (Real.log 2 - binEnt (q ^ 2)) := by
      have hw4eq : w₄ = 1 - w₀ := by linarith
      rw [hw4eq]; ring
    nlinarith
  have hdiv : (q * binEnt q - (1 / 2) * binEnt (q ^ 2)) / Real.log 2 ≤ m - 1 / 2 :=
    (div_le_iff₀ hlog2_pos).mpr (by linarith)
  linarith

end UnionClosed
