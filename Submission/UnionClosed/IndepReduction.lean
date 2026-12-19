-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/IndepReduction.lean, imports renamed to Submission.UnionClosed.*
import Mathlib
import Submission.UnionClosed.Basic
import Submission.UnionClosed.DiscreteEntropy

/-!
# Bitvector Encoding, Independent OR Entropy Bound, & Finite Quantile Coupling

1. Encodes any finite union-closed family `A : Finset (Finset α)` on `U = A.biUnion id` as an
   OR-closed family `B : Finset (Fin n → Bool)` preserving cardinality and element frequencies.
2. Proves the independent-sampling OR lower bound (`indOr_entropy_lower`) and the single-rule
   reduction (`entropy_reduction_independent`, Gilmer 2022 / AHS / Chase–Lovett / Sawin).
3. Proves the measure-theory-free finite quantile coupling lemma (`exists_finite_quantile_coupling`),
   used in `SharedReduction.lean` to construct Liu (2023) / Jiang (2026)'s conditionally i.i.d.
   shared-randomness coupling using only finite sums.
-/

open Finset

namespace UnionClosed

/-- Coordinatewise boolean OR on `Fin n → Bool`. -/
def vecOr {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => x i || y i

/-- A finite family of boolean vectors is OR-closed if `x ∨ y ∈ B` whenever `x, y ∈ B`. -/
def IsOrClosed {n : ℕ} (B : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, vecOr x y ∈ B

lemma vecPrefix_vecOr {n k : ℕ} (hk : k ≤ n) (x y : Fin n → Bool) :
    vecPrefix hk (vecOr x y) = vecOr (vecPrefix hk x) (vecPrefix hk y) := rfl

/-- Uniform distribution on a nonempty `Finset` of boolean vectors. -/
noncomputable def unifVecDist {n : ℕ} (B : Finset (Fin n → Bool)) (x : Fin n → Bool) : ℝ :=
  if x ∈ B then 1 / (#B : ℝ) else 0

lemma unifVecDist_nonneg {n : ℕ} (B : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    0 ≤ unifVecDist B x := by
  unfold unifVecDist; split_ifs <;> positivity

lemma unifVecDist_sum {n : ℕ} {B : Finset (Fin n → Bool)} (hne : B.Nonempty) :
    ∑ x : Fin n → Bool, unifVecDist B x = 1 := by
  unfold unifVecDist
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have hne0 : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hne.card_pos)
  exact mul_one_div_cancel hne0

lemma finEnt_unifVecDist {n : ℕ} {B : Finset (Fin n → Bool)} (hne : B.Nonempty) :
    finEnt univ (unifVecDist B) = Real.log (#B : ℝ) := by
  unfold finEnt unifVecDist
  have hzero : ∀ x ∈ (univ : Finset (Fin n → Bool)), x ∉ B →
      Real.negMulLog (if x ∈ B then 1 / (#B : ℝ) else 0) = 0 := by
    intro x _ hx; simp [hx, Real.negMulLog]
  rw [← sum_subset (subset_univ B) hzero]
  have hcong : ∑ x ∈ B, Real.negMulLog (if x ∈ B then 1 / (#B : ℝ) else 0) =
      finEnt B (fun _ => 1 / (#B : ℝ)) := by
    unfold finEnt
    refine sum_congr rfl fun x hx => by simp [hx]
  rw [hcong, finEnt_uniform hne]

lemma sum_unifVecDist_false {n : ℕ} {B : Finset (Fin n → Bool)} (hB : B.Nonempty) (i : Fin n) :
    ∑ x : Fin n → Bool with x i = false, unifVecDist B x =
      1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ) := by
  have hcard : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB.card_pos)
  have hsum : ∑ x : Fin n → Bool with x i = false, unifVecDist B x =
      (#{x ∈ B | x i = false} : ℝ) / (#B : ℝ) := by
    unfold unifVecDist
    have h1 : ∑ x : Fin n → Bool with x i = false,
        (if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) =
        ∑ _x ∈ {x ∈ B | x i = false}, (1 : ℝ) / (#B : ℝ) := by
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [and_comm]
    rw [h1, sum_const, nsmul_eq_mul, mul_one_div]
  have hpart : #{x ∈ B | x i = true} + #{x ∈ B | x i = false} = #B := by
    have hEq : {x ∈ B | x i = false} = {x ∈ B | ¬ x i = true} := by
      ext x; simp only [mem_filter]; cases x i <;> simp
    rw [hEq]
    exact card_filter_add_card_filter_not _
  have hpartR : (#{x ∈ B | x i = true} : ℝ) + (#{x ∈ B | x i = false} : ℝ) = (#B : ℝ) := by
    exact_mod_cast hpart
  rw [hsum]
  field_simp [hcard]
  linarith

/-! ### Independent OR Distribution & Entropy Lower Bound -/

/-- Distribution of `X ∨ Y` for independent draws `X, Y ~ P`. -/
noncomputable def indOrDist {n : ℕ} (P : (Fin n → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool with vecOr x y = z, P x * P y

lemma indOrDist_nonneg {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (z : Fin n → Bool) : 0 ≤ indOrDist P z :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hP0 x) (hP0 y)

lemma indOrDist_sum {n : ℕ} {P : (Fin n → Bool) → ℝ} (hPsum : ∑ x, P x = 1) :
    ∑ z : Fin n → Bool, indOrDist P z = 1 := by
  unfold indOrDist
  rw [sum_comm]
  have h1 : ∀ x : Fin n → Bool,
      ∑ z : Fin n → Bool, ∑ y : Fin n → Bool with vecOr x y = z, P x * P y =
        ∑ y : Fin n → Bool, P x * P y := fun x =>
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun y => P x * P y)
  simp_rw [h1, ← mul_sum, hPsum, mul_one, hPsum]

lemma indOrDist_eq_zero_of_notMem {n : ℕ} {B : Finset (Fin n → Bool)} (hB : IsOrClosed B)
    {P : (Fin n → Bool) → ℝ} (hsupp : ∀ x, x ∉ B → P x = 0)
    {z : Fin n → Bool} (hz : z ∉ B) : indOrDist P z = 0 := by
  unfold indOrDist
  refine sum_eq_zero fun x _ => sum_eq_zero fun y hy => ?_
  simp only [mem_filter, mem_univ, true_and] at hy
  by_cases hx : x ∈ B
  · by_cases hyB : y ∈ B
    · exact absurd (hy ▸ hB x hx y hyB) hz
    · rw [hsupp y hyB, mul_zero]
  · rw [hsupp x hx, zero_mul]

/-- Entropy of `X ∨ Y` for `P` supported on an OR-closed family `B` is at most `log (#B)`. -/
lemma finEnt_indOrDist_le_log_card {n : ℕ} {B : Finset (Fin n → Bool)} (hne : B.Nonempty)
    (hB : IsOrClosed B) {P : (Fin n → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (hPsum : ∑ x, P x = 1) (hsupp : ∀ x, x ∉ B → P x = 0) :
    finEnt univ (indOrDist P) ≤ Real.log (#B : ℝ) := by
  have hred : finEnt univ (indOrDist P) = finEnt B (indOrDist P) := by
    unfold finEnt
    symm
    refine sum_subset (subset_univ B) fun z _ hz => ?_
    rw [indOrDist_eq_zero_of_notMem hB hsupp hz]
    simp [Real.negMulLog]
  have hsumB : ∑ z ∈ B, indOrDist P z = 1 := by
    rw [← indOrDist_sum hPsum]
    refine sum_subset (subset_univ B) fun z _ hz => indOrDist_eq_zero_of_notMem hB hsupp hz
  rw [hred]
  exact finEnt_le_log_card hne (fun z _ => indOrDist_nonneg hP0 z) hsumB

/-- **Independent OR Coordinatewise Entropy Lower Bound**:
for any distribution `P` on `Fin n → Bool`,
`∑ i, ∑ α β, prefProb P i α * prefProb P i β * binEnt (zeroProb P i α * zeroProb P i β) ≤ H(X ∨ Y)`. -/
theorem indOr_entropy_lower {n : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hPsum : ∑ x, P x = 1) :
    ∑ i : Fin n, ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          binEnt (zeroProb P i α * zeroProb P i β) ≤
      finEnt univ (indOrDist P) := by
  rw [finEnt_boolVec_eq_sum_cond n (indOrDist P) (indOrDist_nonneg hP0) (indOrDist_sum hPsum)]
  refine sum_le_sum fun i _ => ?_
  -- Apply `condBitEnt_le_of_coarsen` with coarsening `g (α, β) = vecOr α β`!
  let g : (Fin i.1 → Bool) × (Fin i.1 → Bool) → (Fin i.1 → Bool) := fun ab => vecOr ab.1 ab.2
  let p : (Fin i.1 → Bool) × (Fin i.1 → Bool) → ℝ :=
    fun ab => prefProb P i.1 (le_of_lt i.2) ab.1 * prefProb P i.1 (le_of_lt i.2) ab.2
  let q : (Fin i.1 → Bool) × (Fin i.1 → Bool) → ℝ :=
    fun ab => zeroProb P i ab.1 * zeroProb P i ab.2
  have hcoarsen := condBitEnt_le_of_coarsen (s := univ) (t := univ) g p q
    (fun _ _ => mem_univ _)
    (fun ab _ => mul_nonneg (prefProb_nonneg hP0 _ _ _) (prefProb_nonneg hP0 _ _ _))
    (fun ab _ => mul_nonneg (zeroProb_mem_Icc hP0 i ab.1).1 (zeroProb_mem_Icc hP0 i ab.2).1)
    (fun ab _ => by
      have h1 := zeroProb_mem_Icc hP0 i ab.1
      have h2 := zeroProb_mem_Icc hP0 i ab.2
      nlinarith)
  have hLHS : ∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool), p ab * binEnt (q ab) =
      ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          binEnt (zeroProb P i α * zeroProb P i β) := by
    rw [Fintype.sum_prod_type]
  rw [hLHS] at hcoarsen
  refine le_trans hcoarsen (le_of_eq (sum_congr rfl fun γ _ => ?_))
  -- Match denominator: `∑_{(α, β): α ∨ β = γ} prefProb α * prefProb β = prefProb (indOrDist P) γ`
  have hden : (∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool) with g ab = γ, p ab) =
      prefProb (indOrDist P) i.1 (le_of_lt i.2) γ := by
    unfold prefProb indOrDist p g
    -- Both sides equal `∑ x, ∑ y with vecPrefix (x ∨ y) = γ, P x * P y`!
    have hL : ∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool) with vecOr ab.1 ab.2 = γ,
        (∑ x with vecPrefix (le_of_lt i.2) x = ab.1, P x) *
          (∑ y with vecPrefix (le_of_lt i.2) y = ab.2, P y) =
        ∑ xy : (Fin n → Bool) × (Fin n → Bool) with vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ,
          P xy.1 * P xy.2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := {xy : (Fin n → Bool) × (Fin n → Bool) |
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ})
        (t := {ab : (Fin i.1 → Bool) × (Fin i.1 → Bool) | vecOr ab.1 ab.2 = γ})
        (g := fun xy => (vecPrefix (le_of_lt i.2) xy.1, vecPrefix (le_of_lt i.2) xy.2))
        (f := fun xy => P xy.1 * P xy.2)
        (fun xy hxy => by
          simp only [mem_filter, mem_univ, true_and] at hxy ⊢
          exact hxy)
      rw [← hfib]
      refine sum_congr rfl fun ab hab => ?_
      simp only [mem_filter, mem_univ, true_and] at hab
      rw [sum_mul_sum, ← sum_product']
      refine sum_congr ?_ (fun _ _ => rfl)
      ext xy
      simp only [mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [vecPrefix_vecOr, h1, h2, hab], Prod.ext h1 h2⟩
      · rintro ⟨_, hpair⟩
        exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    have hR : ∑ z : Fin n → Bool with vecPrefix (le_of_lt i.2) z = γ,
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool with vecOr x y = z, P x * P y =
        ∑ xy : (Fin n → Bool) × (Fin n → Bool) with vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ,
          P xy.1 * P xy.2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := {xy : (Fin n → Bool) × (Fin n → Bool) |
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ})
        (t := {z : Fin n → Bool | vecPrefix (le_of_lt i.2) z = γ})
        (g := fun xy => vecOr xy.1 xy.2)
        (f := fun xy => P xy.1 * P xy.2)
        (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy)
      rw [← hfib]
      refine sum_congr rfl fun z hz => ?_
      simp only [mem_filter, mem_univ, true_and] at hz
      have hprod : ∑ xy ∈ {xy : (Fin n → Bool) × (Fin n → Bool) |
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ} with vecOr xy.1 xy.2 = z, P xy.1 * P xy.2 =
          ∑ xy : (Fin n → Bool) × (Fin n → Bool) with vecOr xy.1 xy.2 = z, P xy.1 * P xy.2 := by
        refine sum_congr ?_ (fun _ _ => rfl)
        ext xy; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro h; exact h.symm ▸ hz
      rw [hprod, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => by rw [sum_filter]
    dsimp only [prefProb]
    rw [hL, hR]
  -- Match numerator: `∑_{(α, β): α ∨ β = γ} (prefProb α * zeroProb α) * (prefProb β * zeroProb β)`
  have hnum : (∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool) with g ab = γ, p ab * q ab) =
      ∑ z : Fin n → Bool with vecPrefix (le_of_lt i.2) z = γ ∧ z i = false, indOrDist P z := by
    have hmul_eq : ∀ α : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * zeroProb P i α =
          ∑ x : Fin n → Bool with vecPrefix (le_of_lt i.2) x = α ∧ x i = false, P x := by
      intro α
      unfold zeroProb
      rcases eq_or_lt_of_le (prefProb_nonneg hP0 i.1 (le_of_lt i.2) α) with h0 | hpos
      · rw [← h0, zero_mul]
        symm
        refine sum_eq_zero fun x hx => ?_
        simp only [mem_filter, mem_univ, true_and] at hx
        have hle : P x ≤ prefProb P i.1 (le_of_lt i.2) α :=
          single_le_sum (fun y _ => hP0 y) (mem_filter.mpr ⟨mem_univ x, hx.1⟩)
        linarith [hP0 x]
      · exact mul_div_cancel₀ _ (ne_of_gt hpos)
    have hpq : ∀ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool),
        p ab * q ab =
          (∑ x : Fin n → Bool with vecPrefix (le_of_lt i.2) x = ab.1 ∧ x i = false, P x) *
          (∑ y : Fin n → Bool with vecPrefix (le_of_lt i.2) y = ab.2 ∧ y i = false, P y) := by
      intro ab
      dsimp only [p, q]
      calc prefProb P i.1 (le_of_lt i.2) ab.1 * prefProb P i.1 (le_of_lt i.2) ab.2 *
            (zeroProb P i ab.1 * zeroProb P i ab.2)
          = (prefProb P i.1 (le_of_lt i.2) ab.1 * zeroProb P i ab.1) *
            (prefProb P i.1 (le_of_lt i.2) ab.2 * zeroProb P i ab.2) := by ring
        _ = _ := by rw [hmul_eq, hmul_eq]
    simp_rw [hpq]
    have hL : ∑ ab : (Fin i.1 → Bool) × (Fin i.1 → Bool) with vecOr ab.1 ab.2 = γ,
        (∑ x with vecPrefix (le_of_lt i.2) x = ab.1 ∧ x i = false, P x) *
          (∑ y with vecPrefix (le_of_lt i.2) y = ab.2 ∧ y i = false, P y) =
        ∑ xy : (Fin n → Bool) × (Fin n → Bool) with
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 i = false,
          P xy.1 * P xy.2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := {xy : (Fin n → Bool) × (Fin n → Bool) |
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 i = false})
        (t := {ab : (Fin i.1 → Bool) × (Fin i.1 → Bool) | vecOr ab.1 ab.2 = γ})
        (g := fun xy => (vecPrefix (le_of_lt i.2) xy.1, vecPrefix (le_of_lt i.2) xy.2))
        (f := fun xy => P xy.1 * P xy.2)
        (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy.1)
      rw [← hfib]
      refine sum_congr rfl fun ab hab => ?_
      simp only [mem_filter, mem_univ, true_and] at hab
      rw [sum_mul_sum, ← sum_product']
      refine sum_congr ?_ (fun _ _ => rfl)
      ext xy
      simp only [mem_filter, mem_univ, true_and, mem_product, vecOr,
        Bool.or_eq_false_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨by rw [vecPrefix_vecOr, h1, h3, hab], h2, h4⟩, Prod.ext h1 h3⟩
      · rintro ⟨⟨_, h2, h4⟩, hpair⟩
        exact ⟨⟨congrArg Prod.fst hpair, h2⟩, ⟨congrArg Prod.snd hpair, h4⟩⟩
    have hR : ∑ z : Fin n → Bool with vecPrefix (le_of_lt i.2) z = γ ∧ z i = false,
        indOrDist P z =
        ∑ xy : (Fin n → Bool) × (Fin n → Bool) with
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 i = false,
          P xy.1 * P xy.2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := {xy : (Fin n → Bool) × (Fin n → Bool) |
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 i = false})
        (t := {z : Fin n → Bool | vecPrefix (le_of_lt i.2) z = γ ∧ z i = false})
        (g := fun xy => vecOr xy.1 xy.2)
        (f := fun xy => P xy.1 * P xy.2)
        (fun xy hxy => by simp only [mem_filter, mem_univ, true_and] at hxy ⊢; exact hxy)
      rw [← hfib]
      refine sum_congr rfl fun z hz => ?_
      simp only [mem_filter, mem_univ, true_and] at hz
      have hprod : ∑ xy ∈ {xy : (Fin n → Bool) × (Fin n → Bool) |
          vecPrefix (le_of_lt i.2) (vecOr xy.1 xy.2) = γ ∧ vecOr xy.1 xy.2 i = false} with
          vecOr xy.1 xy.2 = z, P xy.1 * P xy.2 =
          ∑ xy : (Fin n → Bool) × (Fin n → Bool) with vecOr xy.1 xy.2 = z, P xy.1 * P xy.2 := by
        refine sum_congr ?_ (fun _ _ => rfl)
        ext xy; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro h; exact h.symm ▸ hz
      rw [hprod]
      unfold indOrDist
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => by rw [sum_filter]
    rw [hL, hR]
  rw [hden, hnum]
  rfl

/-! ### Bitvector Encoding of Union-Closed Families & Independent Entropy Reduction -/

/-- Encode any finite union-closed family `A` into an OR-closed family `B` on `Fin #(A.biUnion id)`
preserving cardinality and element frequencies. -/
lemma exists_orClosed_encoding {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} (hA : IsUnionClosed A) :
    ∃ (n : ℕ) (e : Fin n ≃ A.biUnion id) (B : Finset (Fin n → Bool)),
      IsOrClosed B ∧ #B = #A ∧
      ∀ i : Fin n, #{x ∈ B | x i = true} = freq A (e i).1 := by
  let U := A.biUnion id
  let n := #U
  let e : Fin n ≃ U := U.equivFin.symm
  let toVec : Finset α → (Fin n → Bool) := fun S i => decide ((e i).1 ∈ S)
  let B : Finset (Fin n → Bool) := A.image toVec
  have hinj : Set.InjOn toVec (A : Set (Finset α)) := by
    intro S hS T hT hEq
    ext u
    by_cases hu : u ∈ U
    · let i : Fin n := e.symm ⟨u, hu⟩
      have hi := congrFun hEq i
      have hei : (e i).1 = u := by simp [i]
      simpa [toVec, hei] using hi
    · have hSu : u ∉ S := fun h => hu (mem_biUnion.mpr ⟨S, hS, h⟩)
      have hTu : u ∉ T := fun h => hu (mem_biUnion.mpr ⟨T, hT, h⟩)
      simp [hSu, hTu]
  refine ⟨n, e, B, ?_, card_image_of_injOn hinj, ?_⟩
  · intro x hx y hy
    rcases mem_image.mp hx with ⟨S, hSA, rfl⟩
    rcases mem_image.mp hy with ⟨T, hTA, rfl⟩
    refine mem_image.mpr ⟨S ∪ T, hA S hSA T hTA, ?_⟩
    ext i; simp [toVec, vecOr]
  · intro i
    have hfilt : {x ∈ B | x i = true} = ({S ∈ A | (e i).1 ∈ S}).image toVec := by
      ext x
      simp only [B, mem_filter, mem_image, toVec]
      constructor
      · rintro ⟨⟨S, hSA, rfl⟩, hiS⟩
        exact ⟨S, ⟨hSA, decide_eq_true_eq.mp hiS⟩, rfl⟩
      · rintro ⟨S, ⟨hSA, hiS⟩, rfl⟩
        exact ⟨⟨S, hSA, rfl⟩, decide_eq_true_eq.mpr hiS⟩
    rw [hfilt, card_image_of_injOn (hinj.mono (by intro S hS; exact (mem_filter.mp hS).1))]

/-- **Independent-Sampling Entropy Reduction** (Gilmer 2022 / AHS / Chase–Lovett / Sawin):
If `m > 0` satisfies `2 * m * binEnt (x * y) ≥ x * binEnt y + y * binEnt x` for all `x, y ∈ [0, 1]`,
then every finite union-closed family `A ≠ {∅}` (over `[Nonempty α]`) has an element with frequency
at least `1 - m`. -/
theorem entropy_reduction_independent {α : Type*} [DecidableEq α] [Nonempty α]
    {A : Finset (Finset α)} (hne : A ≠ {∅}) (hA : IsUnionClosed A)
    {m : ℝ} (hm : 0 < m)
    (hineq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x * binEnt y + y * binEnt x ≤ 2 * m * binEnt (x * y)) :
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
  have hcard2 : 2 ≤ #A := by
    have := hAne.card_pos; omega
  obtain ⟨n, e, B, hBor, hBcard, hBfreq⟩ := exists_orClosed_encoding hA
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hlog_pos : 0 < Real.log (#B : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast (show 2 ≤ #B by omega)
    linarith
  -- Suppose for contradiction that every element has frequency `< 1 - m`!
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
  -- Upper bound: `H(X ∨ Y) ≤ log (#B)`
  have hupper := finEnt_indOrDist_le_log_card hBne hBor hP0 hPsum hsupp
  -- Lower bound: `H(X ∨ Y) ≥ ∑ i, ∑ α β, pref α * pref β * binEnt (q α * q β)`
  have hlower := indOr_entropy_lower hP0 hPsum
  -- Coordinatewise inequality from `hineq`!
  have hcoord : ∀ i : Fin n,
      (1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ)) *
        (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α)) ≤
      m * (∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          binEnt (zeroProb P i α * zeroProb P i β)) := by
    intro i
    have h2 : ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
          (zeroProb P i α * binEnt (zeroProb P i β) + zeroProb P i β * binEnt (zeroProb P i α)) ≤
        ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
            (2 * m * binEnt (zeroProb P i α * zeroProb P i β)) := by
      refine sum_le_sum fun α _ => sum_le_sum fun β _ => ?_
      exact mul_le_mul_of_nonneg_left
        (hineq _ (zeroProb_mem_Icc hP0 i α) _ (zeroProb_mem_Icc hP0 i β))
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
          (2 * m * binEnt (zeroProb P i α * zeroProb P i β)) =
        2 * (m * ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
          prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
            binEnt (zeroProb P i α * zeroProb P i β)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun α _ => by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun β _ => by ring
    rw [hLHS_eq, hRHS_eq, sum_prefProb_mul_zeroProb hP0 i, sum_unifVecDist_false hBne i] at h2
    linarith
  -- Sum over `i : Fin n`, using `m < 1 - p_i` strictly!
  have hH_eq : ∑ i : Fin n, ∑ α : Fin i.1 → Bool,
      prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) = Real.log (#B : ℝ) := by
    rw [← finEnt_boolVec_eq_sum_cond n P hP0 hPsum, finEnt_unifVecDist hBne]
  have hstrict : m * Real.log (#B : ℝ) <
      ∑ i : Fin n, (1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ)) *
        (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α)) := by
    rw [← hH_eq, mul_sum]
    -- At least one coordinate has strictly positive conditional entropy since sum = log #B > 0!
    have hex_pos : ∃ i : Fin n, 0 < ∑ α : Fin i.1 → Bool,
        prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α) := by
      by_contra hno
      push Not at hno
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
  rw [← mul_sum] at hsum_coord
  have hcomb : m * Real.log (#B : ℝ) < m * Real.log (#B : ℝ) :=
    calc m * Real.log (#B : ℝ)
        < ∑ i : Fin n, (1 - (#{x ∈ B | x i = true} : ℝ) / (#B : ℝ)) *
            (∑ α : Fin i.1 → Bool, prefProb P i.1 (le_of_lt i.2) α * binEnt (zeroProb P i α)) := hstrict
      _ ≤ m * ∑ i : Fin n, ∑ α : Fin i.1 → Bool, ∑ β : Fin i.1 → Bool,
            prefProb P i.1 (le_of_lt i.2) α * prefProb P i.1 (le_of_lt i.2) β *
              binEnt (zeroProb P i α * zeroProb P i β) := hsum_coord
      _ ≤ m * finEnt univ (indOrDist P) := mul_le_mul_of_nonneg_left hlower (le_of_lt hm)
      _ ≤ m * Real.log (#B : ℝ) := mul_le_mul_of_nonneg_left hupper (le_of_lt hm)
  exact lt_irrefl _ hcomb

/-! ### Measure-Theory-Free Finite Quantile Coupling Lemma -/

/-- **Finite Quantile Coupling Lemma**:
Given any finite family of probabilities `x : ι → [0, 1]`, there exists a finite discrete shared
random variable `j ∈ Fin M` with weights `w j ≥ 0`, `∑ w j = 1`, and `{0, 1}`-valued indicators
`I j α` satisfying `𝔼[I α] = x α` and `𝔼[I α * I β] = min (x α) (x β)` **exactly**. -/
theorem exists_finite_quantile_coupling {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx0 : ∀ α, 0 ≤ x α) (hx1 : ∀ α, x α ≤ 1) :
    ∃ (M : ℕ) (w : Fin M → ℝ) (I : Fin M → ι → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ j α, I j α = 0 ∨ I j α = 1) ∧
      (∀ α, ∑ j, w j * I j α = x α) ∧
      (∀ α β, ∑ j, w j * I j α * I j β = min (x α) (x β)) := by
  classical
  let S : Finset ℝ := insert 0 (insert 1 (univ.image x))
  let L : List ℝ := S.sort (· ≤ ·)
  have hS0 : (0 : ℝ) ∈ S := mem_insert_self 0 _
  have hS1 : (1 : ℝ) ∈ S := mem_insert_of_mem (mem_insert_self 1 _)
  have hlen : 2 ≤ L.length := by
    have hcard : 2 ≤ #S := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hS0
        · exact hS1
      calc 2 = #({0, 1} : Finset ℝ) := by norm_num
        _ ≤ #S := card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  have hL_sorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hL_mem : ∀ v, v ∈ L ↔ v ∈ S := fun v => S.mem_sort (· ≤ ·)
  let M : ℕ := L.length - 1
  have hMlen : M + 1 = L.length := by omega
  let t : Fin (M + 1) → ℝ := fun k => L.get (k.cast hMlen)
  have ht_mono : Monotone t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · exact List.pairwise_iff_get.mp hL_sorted (a.cast hMlen) (b.cast hMlen) hlt
  have ht_zero : t ⟨0, by omega⟩ = 0 := by
    have hge0 : ∀ v ∈ L, (0 : ℝ) ≤ v := by
      intro v hv
      rw [hL_mem] at hv
      simp only [S, mem_insert, mem_image, mem_univ, true_and] at hv
      rcases hv with rfl | rfl | ⟨α, rfl⟩
      · exact le_refl 0
      · exact zero_le_one
      · exact hx0 α
    have h0in : (0 : ℝ) ∈ L := (hL_mem 0).mpr hS0
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h0in
    have hle : t ⟨0, by omega⟩ ≤ 0 := by
      rw [← hk]
      exact ht_mono (show (⟨0, by omega⟩ : Fin (M + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le k.1)
    have hge : 0 ≤ t ⟨0, by omega⟩ := hge0 _ (List.get_mem _ _)
    linarith
  have ht_last : t (Fin.last M) = 1 := by
    have hle1 : ∀ v ∈ L, v ≤ (1 : ℝ) := by
      intro v hv
      rw [hL_mem] at hv
      simp only [S, mem_insert, mem_image, mem_univ, true_and] at hv
      rcases hv with rfl | rfl | ⟨α, rfl⟩
      · exact zero_le_one
      · exact le_refl 1
      · exact hx1 α
    have h1in : (1 : ℝ) ∈ L := (hL_mem 1).mpr hS1
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h1in
    have hge : 1 ≤ t (Fin.last M) := by
      rw [← hk]
      have hk' : k.1 ≤ M := by omega
      exact ht_mono (show (⟨k.1, by omega⟩ : Fin (M + 1)) ≤ Fin.last M from hk')
    have hle : t (Fin.last M) ≤ 1 := hle1 _ (List.get_mem _ _)
    linarith
  -- Rank map `r : ι → Fin (M + 1)` with `t (r α) = x α`
  have hr_ex : ∀ α : ι, ∃ k : Fin (M + 1), t k = x α := by
    intro α
    have hmem : x α ∈ L := (hL_mem _).mpr (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ α))))
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
    exact ⟨⟨k.1, by omega⟩, hk⟩
  choose r hr using hr_ex
  let w : Fin M → ℝ := fun j => t j.succ - t j.castSucc
  let I : Fin M → ι → ℝ := fun j α => if j.1 < (r α).1 then 1 else 0
  -- Telescoping prefix sum helper: `∑ j : Fin M with j.1 < k.1, w j = t k`!
  have htele : ∀ k : Fin (M + 1), (∑ j : Fin M, if j.1 < k.1 then w j else 0) = t k := by
    rintro ⟨k, hk⟩
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, sum_const_zero]
      exact ht_zero.symm
    | succ d ih =>
      have hd : d < M + 1 := by omega
      have hsplit : ∀ j : Fin M,
          (if j.1 < d + 1 then w j else 0) =
            (if j.1 < d then w j else 0) + (if j.1 = d then w j else 0) := by
        intro j
        by_cases h1 : j.1 < d
        · have h2 : j.1 < d + 1 := by omega
          have h3 : j.1 ≠ d := by omega
          simp [h1, h2, h3]
        · by_cases h2 : j.1 = d
          · simp [h2]
          · have h3 : ¬ j.1 < d + 1 := by omega
            simp [h1, h2, h3]
      simp_rw [hsplit, sum_add_distrib, ih hd]
      have hsing : (∑ j : Fin M, if j.1 = d then w j else 0) = w ⟨d, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin M)]
        · simp
        · intro j _ hj
          have hne : j.1 ≠ d := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsing]
      dsimp only [w]
      have h1 : (⟨d, by omega⟩ : Fin M).succ = ⟨d + 1, hk⟩ := rfl
      have h2 : (⟨d, by omega⟩ : Fin M).castSucc = ⟨d, hd⟩ := rfl
      rw [h1, h2]
      ring
  refine ⟨M, w, I, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have : t j.castSucc ≤ t j.succ := ht_mono (Nat.le_succ j.1)
    dsimp only [w]; linarith
  · have h := htele (Fin.last M)
    rw [ht_last] at h
    have hsimp : (∑ j : Fin M, if j.1 < (Fin.last M).1 then w j else 0) = ∑ j : Fin M, w j := by
      refine sum_congr rfl fun j _ => by simp [j.2]
    rw [← hsimp, h]
  · intro j α
    dsimp only [I]; split_ifs <;> simp
  · intro α
    have h := htele (r α)
    rw [hr α] at h
    rw [← h]
    refine sum_congr rfl fun j _ => by dsimp only [I]; split_ifs <;> ring
  · intro α β
    let kmin : Fin (M + 1) := min (r α) (r β)
    have h := htele kmin
    have htk : t kmin = min (x α) (x β) := by
      dsimp only [kmin]
      rcases le_total (r α) (r β) with hle | hle
      · rw [min_eq_left hle, hr α, min_eq_left (by rw [← hr α, ← hr β]; exact ht_mono hle)]
      · rw [min_eq_right hle, hr β, min_eq_right (by rw [← hr α, ← hr β]; exact ht_mono hle)]
    rw [htk] at h
    rw [← h]
    refine sum_congr rfl fun j _ => by
      dsimp only [I, kmin]
      have hiff : j.1 < (min (r α) (r β)).1 ↔ j.1 < (r α).1 ∧ j.1 < (r β).1 := by
        rcases le_total (r α) (r β) with hle | hle
        · rw [min_eq_left hle]; have : (r α).1 ≤ (r β).1 := hle; omega
        · rw [min_eq_right hle]; have : (r β).1 ≤ (r α).1 := hle; omega
      by_cases h1 : j.1 < (r α).1 <;> by_cases h2 : j.1 < (r β).1
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]

end UnionClosed
