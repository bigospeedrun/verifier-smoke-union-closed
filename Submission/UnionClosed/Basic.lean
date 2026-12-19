-- Big O Speedrun smoke fixture: hhmm-umr/union-closed-lean@14fbe62 UnionClosed/Basic.lean, imports renamed to Submission.UnionClosed.*
import Mathlib

/-!
# Basic Infrastructure for Frankl's Union-Closed Sets Conjecture

We define `IsUnionClosed`, `IsInterClosed`, and `HasFreqAtLeast` matching the exact signature of
`FormalConjectures.Wikipedia.UnionClosed`, and prove:

1. **Structural reductions**: adding/removing `∅`, filtering by `i ∈ S` or `i ∉ S`, erasing a
   coordinate, unique maximum element `A.biUnion id ∈ A`, and intersection-closed complementation
   duality.
2. **Double counting & averaging bridge (`hasFreqAtLeast_of_sum_card`)**:
   if `∑ S ∈ A, #S ≥ c * #U * #A` for a nonempty universe `U` containing all sets in `A`, then
   some `i ∈ U` lies in at least `c * #A` sets of `A`.
3. **Elementary exact `1/2` theorems**:
   - `hasFreqAtLeast_of_singleton_mem`: if `{i} ∈ A`, then `i` lies in `≥ |A| / 2` sets.
   - `hasFreqAtLeast_of_pair_mem`: if `{a, b} ∈ A`, then `a` or `b` lies in `≥ |A| / 2` sets.
4. **Sharpness (`union_closed_sharpness`)**: no constant `c > 1/2` holds for all finite
   union-closed families (witnessed by the full powerset `Finset.univ`).
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α]

/-- A finite family `A` of finite subsets of `α` is *union-closed* if `X ∪ Y ∈ A` whenever
`X, Y ∈ A`. Matches `FormalConjectures.Wikipedia.UnionClosed.IsUnionClosed` verbatim. -/
abbrev IsUnionClosed (A : Finset (Finset α)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A

/-- Dual notion: a finite family `B` is *intersection-closed* if `X ∩ Y ∈ B` whenever `X, Y ∈ B`. -/
abbrev IsInterClosed (B : Finset (Finset α)) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ∩ Y ∈ B

/-- Exact statement of Frankl's Union-Closed Sets Conjecture matching
`FormalConjectures.Wikipedia.UnionClosed.union_closed` verbatim. -/
def ConjectureStatement : Prop :=
  ∀ (α : Type) [DecidableEq α] [Nonempty α] (A : Finset (Finset α)),
    A ≠ {∅} → IsUnionClosed A →
      ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}

/-- Frequency count `deg A i = |{S ∈ A | i ∈ S}|`. -/
abbrev freq (A : Finset (Finset α)) (i : α) : ℕ :=
  #{S ∈ A | i ∈ S}

/-- Existence of an element of frequency at least `c` (in `ℝ`). -/
def HasFreqAtLeast (A : Finset (Finset α)) (c : ℝ) : Prop :=
  ∃ i : α, c * (#A : ℝ) ≤ (freq A i : ℝ)

/-- Existence of an element of frequency at least `c` (in `ℚ`, matching `FormalConjectures`). -/
def HasFreqAtLeastQ (A : Finset (Finset α)) (c : ℚ) : Prop :=
  ∃ i : α, c * (#A : ℚ) ≤ (freq A i : ℚ)

lemma hasFreqAtLeastQ_iff_real {A : Finset (Finset α)} {c : ℚ} :
    HasFreqAtLeastQ A c ↔ HasFreqAtLeast A (c : ℝ) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    exact_mod_cast hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    exact_mod_cast hi

lemma hasFreqAtLeast_mono {A : Finset (Finset α)} {c₁ c₂ : ℝ} (h : c₁ ≤ c₂)
    (hA : HasFreqAtLeast A c₂) : HasFreqAtLeast A c₁ := by
  rcases hA with ⟨i, hi⟩
  exact ⟨i, le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hi⟩

lemma hasFreqAtLeast_half_iff {A : Finset (Finset α)} :
    HasFreqAtLeastQ A (1 / 2) ↔ ∃ i : α, #A ≤ 2 * freq A i := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hq : (#A : ℚ) ≤ 2 * (freq A i : ℚ) := by linarith
    exact_mod_cast hq
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hq : (#A : ℚ) ≤ 2 * (freq A i : ℚ) := by exact_mod_cast hi
    linarith

lemma hasFreqAtLeast_empty [Nonempty α] (c : ℝ) :
    HasFreqAtLeast (∅ : Finset (Finset α)) c := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact ⟨i, by simp⟩

/-! ### Basic Operations Preserving Union-Closedness -/

lemma isUnionClosed_univ (α : Type*) [DecidableEq α] [Fintype α] :
    IsUnionClosed (univ (α := Finset α)) := by
  intro _ _ _ _; exact mem_univ _

lemma isUnionClosed_powerset (S : Finset α) : IsUnionClosed S.powerset := by
  intro X hX Y hY
  rw [mem_powerset] at hX hY ⊢
  exact union_subset hX hY

lemma isUnionClosed_insert_empty {A : Finset (Finset α)} (hA : IsUnionClosed A) :
    IsUnionClosed (insert ∅ A) := by
  intro X hX Y hY
  rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
  · simp
  · simpa using mem_insert_of_mem hY'
  · simpa using mem_insert_of_mem hX'
  · exact mem_insert_of_mem (hA X hX' Y hY')

lemma isUnionClosed_erase_empty {A : Finset (Finset α)} (hA : IsUnionClosed A) :
    IsUnionClosed (A.erase ∅) := by
  intro X hX Y hY
  rw [mem_erase] at hX hY ⊢
  refine ⟨fun h => hX.1 (subset_empty.mp (h ▸ subset_union_left)), hA X hX.2 Y hY.2⟩

lemma isUnionClosed_filter_mem {A : Finset (Finset α)} (hA : IsUnionClosed A) (i : α) :
    IsUnionClosed {S ∈ A | i ∈ S} := by
  intro X hX Y hY
  rw [mem_filter] at hX hY ⊢
  exact ⟨hA X hX.1 Y hY.1, mem_union_left Y hX.2⟩

lemma isUnionClosed_filter_notMem {A : Finset (Finset α)} (hA : IsUnionClosed A) (i : α) :
    IsUnionClosed {S ∈ A | i ∉ S} := by
  intro X hX Y hY
  rw [mem_filter] at hX hY ⊢
  exact ⟨hA X hX.1 Y hY.1, by simp [hX.2, hY.2]⟩

lemma isUnionClosed_image_erase {A : Finset (Finset α)} (hA : IsUnionClosed A) (i : α) :
    IsUnionClosed (A.image fun S => S.erase i) := by
  intro X hX Y hY
  rcases mem_image.mp hX with ⟨X', hX', rfl⟩
  rcases mem_image.mp hY with ⟨Y', hY', rfl⟩
  refine mem_image.mpr ⟨X' ∪ Y', hA X' hX' Y' hY', ?_⟩
  ext z; simp [and_or_left]

lemma isUnionClosed_image_inter {A : Finset (Finset α)} (hA : IsUnionClosed A) (U : Finset α) :
    IsUnionClosed (A.image fun S => S ∩ U) := by
  intro X hX Y hY
  rcases mem_image.mp hX with ⟨X', hX', rfl⟩
  rcases mem_image.mp hY with ⟨Y', hY', rfl⟩
  refine mem_image.mpr ⟨X' ∪ Y', hA X' hX' Y' hY', ?_⟩
  ext z; simp [or_and_right]

/-- Adding `∅` to `A` can only decrease element frequencies, so proving `HasFreqAtLeast (insert ∅ A) c`
(for `c ≥ 0`) implies `HasFreqAtLeast A c`. -/
lemma hasFreqAtLeast_of_insert_empty {A : Finset (Finset α)} {c : ℝ} (hc : 0 ≤ c)
    (h : HasFreqAtLeast (insert ∅ A) c) : HasFreqAtLeast A c := by
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hfreq : freq (insert ∅ A) i = freq A i := by
    unfold freq
    congr 1
    ext S
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hS, hiS⟩
      · simp at hiS
      · exact ⟨hS, hiS⟩
    · rintro ⟨hS, hiS⟩
      exact ⟨Or.inr hS, hiS⟩
  have hcard : (#A : ℝ) ≤ (#(insert ∅ A) : ℝ) := by
    exact_mod_cast card_le_card (subset_insert ∅ A)
  rw [hfreq] at hi
  exact le_trans (mul_le_mul_of_nonneg_left hcard hc) hi

/-- Every nonempty union-closed family contains its grand union `A.biUnion id`. -/
lemma biUnion_mem_of_isUnionClosed {A : Finset (Finset α)} (hA : IsUnionClosed A)
    (hne : A.Nonempty) : A.biUnion id ∈ A := by
  classical
  have hsub : ∀ B : Finset (Finset α), B ⊆ A → B.Nonempty → B.biUnion id ∈ A := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _ h; exact absurd h not_nonempty_empty
    | @insert S B' hSB ih =>
      intro hsub _
      have hSA : S ∈ A := hsub (mem_insert_self S B')
      by_cases hB' : B'.Nonempty
      · have hB'A : B'.biUnion id ∈ A :=
          ih (Subset.trans (subset_insert S B') hsub) hB'
        simpa [biUnion_insert] using hA S hSA (B'.biUnion id) hB'A
      · rw [not_nonempty_iff_eq_empty] at hB'
        subst hB'
        simpa using hSA
  exact hsub A Subset.rfl hne

omit [DecidableEq α] in
/-- If `A ≠ {∅}` and `A.Nonempty`, then `A` contains a nonempty set (hence `A.biUnion id` is nonempty). -/
lemma exists_nonempty_mem {A : Finset (Finset α)} (hne : A.Nonempty) (hA : A ≠ {∅}) :
    ∃ S ∈ A, S.Nonempty := by
  by_contra hall
  push Not at hall
  have hsub : A ⊆ {∅} := by
    intro S hS
    rw [mem_singleton]
    exact hall S hS
  have heq : A = {∅} := Subset.antisymm hsub (by
    obtain ⟨S, hS⟩ := hne
    have hSe : S = ∅ := hall S hS
    rw [singleton_subset_iff]
    exact hSe ▸ hS)
  exact hA heq

lemma biUnion_nonempty_of_ne_singleton_empty {A : Finset (Finset α)} (hne : A.Nonempty)
    (hA : A ≠ {∅}) : (A.biUnion id).Nonempty := by
  obtain ⟨S, hSA, x, hxS⟩ := exists_nonempty_mem hne hA
  exact ⟨x, mem_biUnion.mpr ⟨S, hSA, hxS⟩⟩

/-! ### Double Counting & Averaging Bridge -/

/-- Exact double-counting identity: `∑ S ∈ A, #S = ∑ i ∈ U, freq A i` whenever every `S ∈ A`
is a subset of `U`. -/
lemma sum_card_eq_sum_freq {A : Finset (Finset α)} {U : Finset α}
    (hU : ∀ S ∈ A, S ⊆ U) :
    ∑ S ∈ A, #S = ∑ i ∈ U, freq A i := by
  calc
    ∑ S ∈ A, #S = ∑ S ∈ A, ∑ i ∈ U, (if i ∈ S then 1 else 0) := by
      refine sum_congr rfl fun S hS => ?_
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp only [mem_filter]
      exact ⟨fun hi => ⟨hU S hS hi, hi⟩, fun h => h.2⟩
    _ = ∑ i ∈ U, ∑ S ∈ A, (if i ∈ S then 1 else 0) := sum_comm
    _ = ∑ i ∈ U, freq A i := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_boole, Nat.cast_id]

/-- Averaging principle: if the average size of sets in `A` is at least `c * #U` (with `U.Nonempty`
and every `S ∈ A` contained in `U`), then some `i ∈ U` lies in at least `c * #A` sets of `A`. -/
theorem hasFreqAtLeast_of_sum_card {A : Finset (Finset α)} {U : Finset α} {c : ℝ}
    (hU_ne : U.Nonempty) (hU : ∀ S ∈ A, S ⊆ U)
    (hsum : c * (#U : ℝ) * (#A : ℝ) ≤ (∑ S ∈ A, (#S : ℝ))) :
    ∃ i ∈ U, c * (#A : ℝ) ≤ (freq A i : ℝ) := by
  by_contra hnot
  push Not at hnot
  have hlt : (∑ i ∈ U, (freq A i : ℝ)) < ∑ _i ∈ U, (c * (#A : ℝ)) :=
    sum_lt_sum_of_nonempty hU_ne hnot
  rw [sum_const, nsmul_eq_mul] at hlt
  have hdc : (∑ S ∈ A, (#S : ℝ)) = ∑ i ∈ U, (freq A i : ℝ) := by
    exact_mod_cast sum_card_eq_sum_freq hU
  linarith

/-! ### Intersection-Closed Complementation Duality -/

/-- Under complementation inside a ground set `U` containing all sets in `A`, `A` is union-closed
iff its complement family `A.image (U \ ·)` is intersection-closed. -/
theorem isUnionClosed_iff_isInterClosed_compl {A : Finset (Finset α)} {U : Finset α}
    (hU : ∀ S ∈ A, S ⊆ U) :
    IsUnionClosed A ↔ IsInterClosed (A.image fun S => U \ S) := by
  have hinv : ∀ S ∈ A, U \ (U \ S) = S := fun S hS => Finset.sdiff_sdiff_eq_self (hU S hS)
  constructor
  · intro hA X hX Y hY
    rcases mem_image.mp hX with ⟨S, hS, rfl⟩
    rcases mem_image.mp hY with ⟨T, hT, rfl⟩
    refine mem_image.mpr ⟨S ∪ T, hA S hS T hT, ?_⟩
    ext z; simp only [mem_sdiff, mem_union, mem_inter, not_or]; tauto
  · intro hB S hS T hT
    have hST := hB (U \ S) (mem_image_of_mem _ hS) (U \ T) (mem_image_of_mem _ hT)
    rcases mem_image.mp hST with ⟨W, hW, hWeq⟩
    have hEq : U \ (S ∪ T) = U \ W := by
      rw [hWeq]; ext z; simp only [mem_sdiff, mem_union, mem_inter, not_or]; tauto
    have hSTsub : S ∪ T ⊆ U := union_subset (hU S hS) (hU T hT)
    have hEq2 : S ∪ T = W := by
      have := congrArg (U \ ·) hEq
      rwa [Finset.sdiff_sdiff_eq_self hSTsub, hinv W hW] at this
    exact hEq2 ▸ hW

/-- Complementation preserves cardinality and complements frequencies:
`freq A i + freq (A.image (U \ ·)) i = #A` for every `i ∈ U`. -/
lemma freq_add_freq_compl {A : Finset (Finset α)} {U : Finset α}
    (hU : ∀ S ∈ A, S ⊆ U) {i : α} (hi : i ∈ U) :
    freq A i + freq (A.image fun S => U \ S) i = #A := by
  have hinj : Set.InjOn (fun S => U \ S) (A : Set (Finset α)) := by
    intro S hS T hT hEq
    have := congrArg (U \ ·) hEq
    rwa [Finset.sdiff_sdiff_eq_self (hU S hS), Finset.sdiff_sdiff_eq_self (hU T hT)] at this
  have hcomp : {T ∈ A.image (fun S => U \ S) | i ∈ T} =
      ({S ∈ A | i ∉ S}).image (fun S => U \ S) := by
    ext T
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hiT⟩
      exact ⟨S, ⟨hS, (mem_sdiff.mp hiT).2⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hiS⟩, rfl⟩
      exact ⟨⟨S, hS, rfl⟩, mem_sdiff.mpr ⟨hi, hiS⟩⟩
  unfold freq
  rw [hcomp, card_image_of_injOn (hinj.mono (by intro S hS; exact (mem_filter.mp hS).1))]
  exact card_filter_add_card_filter_not _

/-! ### Elementary Exact `1/2` Theorems (1-Set & 2-Set) -/

/-- If a union-closed family `A` contains a singleton `{i}`, then `i` belongs to at least half
the sets in `A`. -/
theorem hasFreqAtLeast_of_singleton_mem {A : Finset (Finset α)} (hA : IsUnionClosed A)
    {i : α} (hi : {i} ∈ A) :
    #A ≤ 2 * freq A i := by
  let B := {S ∈ A | i ∉ S}
  let C := {S ∈ A | i ∈ S}
  have hmaps : Set.MapsTo (insert i) (B : Set (Finset α)) (C : Set (Finset α)) := by
    intro S hS
    simp only [mem_coe, mem_filter, B, C] at hS ⊢
    refine ⟨?_, mem_insert_self i S⟩
    rw [Finset.insert_eq]
    exact hA {i} hi S hS.1
  have hinj : Set.InjOn (insert i) (B : Set (Finset α)) := by
    intro S hS T hT hEq
    simp only [mem_coe, mem_filter, B] at hS hT
    have := congrArg (fun X => X.erase i) hEq
    rwa [erase_insert hS.2, erase_insert hT.2] at this
  have hle : #B ≤ #C := card_le_card_of_injOn (insert i) hmaps hinj
  have hsum : #C + #B = #A := card_filter_add_card_filter_not _
  change #A ≤ 2 * #C
  omega

/-- **2-Set Theorem**: If a union-closed family `A` contains a 2-element set `{a, b}` (`a ≠ b`),
then either `a` or `b` belongs to at least half the sets in `A`. -/
theorem hasFreqAtLeast_of_pair_mem {A : Finset (Finset α)} (hA : IsUnionClosed A)
    {a b : α} (hab : a ≠ b) (hpair : {a, b} ∈ A) :
    #A ≤ 2 * freq A a ∨ #A ≤ 2 * freq A b := by
  let A00 := {S ∈ A | a ∉ S ∧ b ∉ S}
  let A10 := {S ∈ A | a ∈ S ∧ b ∉ S}
  let A01 := {S ∈ A | a ∉ S ∧ b ∈ S}
  let A11 := {S ∈ A | a ∈ S ∧ b ∈ S}
  -- Inject `A00` into `A11` via `S ↦ S ∪ {a, b}`
  have hmaps : Set.MapsTo (fun S => S ∪ {a, b}) (A00 : Set (Finset α)) (A11 : Set (Finset α)) := by
    intro S hS
    simp only [mem_coe, mem_filter, A00, A11] at hS ⊢
    exact ⟨hA S hS.1 {a, b} hpair,
      mem_union_right S (mem_insert_self a {b}),
      mem_union_right S (mem_insert_of_mem (mem_singleton_self b))⟩
  have hinj : Set.InjOn (fun S => S ∪ {a, b}) (A00 : Set (Finset α)) := by
    intro S hS T hT hEq
    simp only [mem_coe, mem_filter, A00] at hS hT
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [hS.2.1, hT.2.1]
    · by_cases hxb : x = b
      · subst hxb; simp [hS.2.2, hT.2.2]
      · have hx := Finset.ext_iff.mp hEq x
        simp only [mem_union, mem_insert, mem_singleton, hxa, hxb, or_false] at hx
        exact hx
  have h00_le_11 : #A00 ≤ #A11 := card_le_card_of_injOn _ hmaps hinj
  -- Partition identities
  have hfa : freq A a = #A10 + #A11 := by
    unfold freq
    have hdisj : Disjoint A10 A11 := by
      rw [disjoint_left]
      intro S h1 h2
      exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    have hunion : {S ∈ A | a ∈ S} = A10 ∪ A11 := by
      ext S; simp only [mem_filter, mem_union, A10, A11]; tauto
    rw [hunion, card_union_of_disjoint hdisj]
  have hfb : freq A b = #A01 + #A11 := by
    unfold freq
    have hdisj : Disjoint A01 A11 := by
      rw [disjoint_left]
      intro S h1 h2
      exact (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have hunion : {S ∈ A | b ∈ S} = A01 ∪ A11 := by
      ext S; simp only [mem_filter, mem_union, A01, A11]; tauto
    rw [hunion, card_union_of_disjoint hdisj]
  have hnot_a : #{S ∈ A | a ∉ S} = #A00 + #A01 := by
    have hdisj : Disjoint A00 A01 := by
      rw [disjoint_left]
      intro S h1 h2
      exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    have hunion : {S ∈ A | a ∉ S} = A00 ∪ A01 := by
      ext S; simp only [mem_filter, mem_union, A00, A01]; tauto
    rw [hunion, card_union_of_disjoint hdisj]
  have htot : freq A a + #{S ∈ A | a ∉ S} = #A := card_filter_add_card_filter_not _
  have _ := hab
  omega

/-- Immediate corollary: if `A` contains any set of size `1` or `2`, Frankl's 1/2 conjecture holds. -/
theorem hasFreqAtLeastQ_half_of_card_eq_one_or_two {A : Finset (Finset α)} (hA : IsUnionClosed A)
    {S : Finset α} (hSA : S ∈ A) (hcard : #S = 1 ∨ #S = 2) :
    HasFreqAtLeastQ A (1 / 2) := by
  rw [hasFreqAtLeast_half_iff]
  rcases hcard with h1 | h2
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    exact ⟨a, hasFreqAtLeast_of_singleton_mem hA hSA⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    rcases hasFreqAtLeast_of_pair_mem hA hab hSA with ha | hb
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩

/-! ### Sharpness of `1/2` -/

/-- No constant `c > 1/2` can hold for all finite union-closed families (witnessed by `Finset.univ`
on any nonempty finite type). -/
theorem union_closed_sharpness (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    {c : ℝ} (hc : 1 / 2 < c) :
    ¬ HasFreqAtLeast (univ (α := Finset α)) c := by
  rintro ⟨i, hi⟩
  have hn : 1 ≤ Fintype.card α := Fintype.card_pos
  have hfreq : freq (univ (α := Finset α)) i = 2 ^ (Fintype.card α - 1) := by
    unfold freq
    have hEq : ({S : Finset α | i ∈ S} : Finset _) = (univ.erase i).powerset.image (insert i) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset, subset_erase, subset_univ]
      constructor
      · intro hiS
        exact ⟨S.erase i, notMem_erase i S, insert_erase hiS⟩
      · rintro ⟨T, _, rfl⟩
        exact mem_insert_self i T
    have hinj : Set.InjOn (insert i) ((univ.erase i).powerset : Set (Finset α)) := by
      intro S hS T hT hEq'
      rw [mem_coe, mem_powerset] at hS hT
      have hSi : i ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
      have hTi : i ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
      have := congrArg (fun X => X.erase i) hEq'
      rwa [erase_insert hSi, erase_insert hTi] at this
    rw [hEq, card_image_of_injOn hinj, card_powerset, card_erase_of_mem (mem_univ i), card_univ]
  have hcard : #(univ (α := Finset α)) = 2 ^ Fintype.card α := by
    rw [card_univ, Fintype.card_finset]
  rw [hcard, hfreq] at hi
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card α - 1) := by positivity
  have hcast : ((2 ^ Fintype.card α : ℕ) : ℝ) = (2 : ℝ) ^ Fintype.card α := by norm_cast
  have hcast2 : ((2 ^ (Fintype.card α - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Fintype.card α - 1) := by norm_cast
  rw [hcast, hcast2, hpow] at hi
  nlinarith

end UnionClosed
