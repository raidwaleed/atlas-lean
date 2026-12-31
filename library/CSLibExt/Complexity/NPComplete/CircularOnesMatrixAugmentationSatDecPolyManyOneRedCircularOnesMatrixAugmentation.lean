/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationCircularOnesMatrixAugmentationMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to CIRCULAR ONES MATRIX AUGMENTATION

`satDec_polyManyOneRed_circularOnesMatrixAugmentation` composes the reduction from SAT to
CONSECUTIVE ONES MATRIX AUGMENTATION with a polynomial-time map to CIRCULAR ONES MATRIX
AUGMENTATION.

A bit string that does not decode as an instance `(n, A, K)` maps to `(0, [], 0)`, which is not
well formed, because its bound is `0`. An instance that is not well formed maps to an instance
that is not well formed.

For a well-formed instance with an `m × n` matrix `A` and the bound `K`, let `K' = min K (m n + 1)`.
At most `m n` entries can change, so `K'` allows the same changes as `K`. The map adds `K' + 1`
columns of zeros to `A` and gives the bound `K'`.

If at most `K` changes turn `A` into a matrix with the consecutive ones property, the same changes
work for the new matrix: its columns are ordered in the same way, with the new columns at the end.
Conversely, let at most `K'` changes give the new matrix the circular ones property. Since there
are more new columns than changes, some column is then zero in every row. Take the circular order
of the columns, cut it at that column, and keep the old columns only. In each row the ones or the
zeros are consecutive in the given order, and the row has a zero at the cut, so its ones are
consecutive in the new order (`ones_of_cut`).

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SR16] CONSECUTIVE ONES MATRIX AUGMENTATION,
  pp. 229-230, comment (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

open BitstringEncoding
open ConsecutiveOnesMatrixAugmentation
open CircularOnesSubmatrix (EntriesConsecutive)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Cutting a circular order at a column of zeros -/

-- The distance from position `p` to position `q` along the circle with `N` positions.
private def lap (N p q : ℕ) : ℕ := if p ≤ q then q - p else q + N - p

private theorem consecutive_iff {n : ℕ} (f : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (b : Bool) :
    EntriesConsecutive (List.ofFn f) σ b ↔ ∀ j₁ j₂ j₃ : Fin n, j₁ ≤ j₂ → j₂ ≤ j₃ →
      f (σ j₁) = b → f (σ j₃) = b → f (σ j₂) = b := by
  have h (x : Fin n) : (List.ofFn f).getD x false = f x := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  simp only [EntriesConsecutive, h]

-- Let the ones or the zeros of a row be consecutive, and let the row have a zero at position `p`.
-- In the order that starts at `p` and goes once around, the ones are consecutive.
private theorem ones_of_cut {n : ℕ} {f : Fin n → Bool} {σ : Equiv.Perm (Fin n)} {p : Fin n}
    (h : EntriesConsecutive (List.ofFn f) σ true ∨ EntriesConsecutive (List.ofFn f) σ false)
    (hp : f (σ p) = false) {j₁ j₂ j₃ : Fin n} (h₁₂ : lap n p j₁ ≤ lap n p j₂)
    (h₂₃ : lap n p j₂ ≤ lap n p j₃) (h₁ : f (σ j₁) = true) (h₃ : f (σ j₃) = true) :
    f (σ j₂) = true := by
  rw [consecutive_iff, consecutive_iff] at h
  by_contra h₂
  rw [Bool.not_eq_true] at h₂
  have l₁ := j₁.isLt
  have l₂ := j₂.isLt
  have l₃ := j₃.isLt
  have l := p.isLt
  rcases h with h | h
  · -- No zero lies between two ones.
    have key (a : Fin n) (ha : f (σ a) = false) :
        ¬(j₁ ≤ a ∧ a ≤ j₃) ∧ ¬(j₃ ≤ a ∧ a ≤ j₁) := by
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · exact Bool.false_ne_true (ha.symm.trans (h _ _ _ hc.1 hc.2 h₁ h₃))
      · exact Bool.false_ne_true (ha.symm.trans (h _ _ _ hc.1 hc.2 h₃ h₁))
    have k₁ := key p hp
    have k₂ := key j₂ h₂
    simp only [Fin.le_def] at k₁ k₂
    unfold lap at h₁₂ h₂₃
    split_ifs at h₁₂ h₂₃ <;> omega
  · -- No one lies between two zeros.
    have key (a : Fin n) (ha : f (σ a) = true) :
        ¬(p ≤ a ∧ a ≤ j₂) ∧ ¬(j₂ ≤ a ∧ a ≤ p) := by
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · exact Bool.false_ne_true ((h _ _ _ hc.1 hc.2 hp h₂).symm.trans ha)
      · exact Bool.false_ne_true ((h _ _ _ hc.1 hc.2 h₂ hp).symm.trans ha)
    have k₁ := key j₁ h₁
    have k₃ := key j₃ h₃
    simp only [Fin.le_def] at k₁ k₃
    unfold lap at h₁₂ h₂₃
    split_ifs at h₁₂ h₂₃ <;> omega

/-! ### Adding columns of zeros -/

section Matrices

variable {m n z : ℕ}

private theorem consecutive_of_circular {B : Fin m → Fin (n + z) → Bool} (h : HasCircularOnes B)
    {c : Fin (n + z)} (hc : ∀ r, B r c = false) :
    HasConsecutiveOnes fun r (j : Fin n) => B r (Fin.castAdd z j) := by
  obtain ⟨σ, hσ⟩ := h
  let key (j : Fin n) : ℕ := lap (n + z) (σ.symm c) (σ.symm (Fin.castAdd z j))
  have hm := Tuple.monotone_sort key
  refine ⟨Tuple.sort key, fun r j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃ => ?_⟩
  have hx (x : Fin (n + z)) : σ (σ.symm x) = x := σ.apply_symm_apply x
  have := ones_of_cut (hσ r) (p := σ.symm c) (by rw [hx]; exact hc r) (hm h₁₂) (hm h₂₃)
    (by rw [hx]; exact h₁) (by rw [hx]; exact h₃)
  rwa [hx] at this

private def extend (B : Fin m → Fin n → Bool) (z : ℕ) (r : Fin m) (c : Fin (n + z)) : Bool :=
  Fin.addCases (B r) (fun _ => false) c

private theorem circular_extend {B : Fin m → Fin n → Bool} (h : HasConsecutiveOnes B) (z : ℕ) :
    HasCircularOnes (extend B z) := by
  obtain ⟨σ, hσ⟩ := h
  let τ : Equiv.Perm (Fin (n + z)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σ (Equiv.refl (Fin z)))).trans finSumFinEquiv
  have hl (j : Fin n) : τ (Fin.castAdd z j) = Fin.castAdd z (σ j) := by simp [τ]
  have hr (j : Fin z) : τ (Fin.natAdd n j) = Fin.natAdd n j := by simp [τ]
  refine ⟨τ, fun r => .inl ((consecutive_iff _ _ _).mpr fun j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃ => ?_)⟩
  cases j₃ using Fin.addCases with
  | right j₃ => simp [hr, extend] at h₃
  | left j₃ =>
    have h₂ : j₂.val < n := lt_of_le_of_lt h₂₃ j₃.isLt
    obtain ⟨j₂, rfl⟩ : ∃ j, Fin.castAdd z j = j₂ := ⟨⟨j₂, h₂⟩, rfl⟩
    obtain ⟨j₁, rfl⟩ : ∃ j, Fin.castAdd z j = j₁ := ⟨⟨j₁, lt_of_le_of_lt h₁₂ h₂⟩, rfl⟩
    simp only [hl, extend, Fin.addCases_left] at h₁ h₃ ⊢
    exact hσ r j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃

-- The number of zeros of `A` that are ones of `B`.
private def changes (A B : Fin m → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 = false ∧ B p.1 p.2 = true).card

private theorem changes_le (A B : Fin m → Fin n → Bool) : changes A B ≤ m * n :=
  (Finset.card_filter_le _ _).trans (by simp)

private theorem changes_extend (A B : Fin m → Fin n → Bool) (z : ℕ) :
    changes (extend A z) (extend B z) ≤ changes A B := by
  refine Finset.card_le_card_of_surjOn (fun p => (p.1, Fin.castAdd z p.2)) ?_
  rintro ⟨r, c⟩ h
  rw [Finset.mem_coe, Finset.mem_filter] at h
  cases c using Fin.addCases with
  | right c => simp [extend] at h
  | left c =>
    exact ⟨(r, c), Finset.mem_coe.mpr (Finset.mem_filter.mpr (by simpa [extend] using h)), rfl⟩

private theorem changes_restrict (A : Fin m → Fin n → Bool) (B : Fin m → Fin (n + z) → Bool) :
    changes A (fun r c => B r (Fin.castAdd z c)) ≤ changes (extend A z) B := by
  refine Finset.card_le_card_of_injOn (fun p => (p.1, Fin.castAdd z p.2)) ?_ ?_
  · rintro ⟨r, c⟩ h
    rw [Finset.mem_coe, Finset.mem_filter] at h ⊢
    simpa [extend] using h
  · rintro ⟨r, c⟩ - ⟨r', c'⟩ - h
    simpa using h

-- With fewer changes than added columns, some column is zero in every row.
private theorem exists_zero_column (A : Fin m → Fin n → Bool) (B : Fin m → Fin (n + z) → Bool)
    (h : changes (extend A z) B < z) : ∃ c, ∀ r, B r c = false := by
  by_contra hc
  push Not at hc
  choose r hr using hc
  refine absurd h (not_lt.mpr ?_)
  calc z = (Finset.univ : Finset (Fin z)).card := by simp
    _ ≤ changes (extend A z) B := by
      refine Finset.card_le_card_of_injOn (fun j => (r (Fin.natAdd n j), Fin.natAdd n j)) ?_ ?_
      · intro j _
        rw [Finset.mem_coe, Finset.mem_filter]
        simpa [extend] using hr (Fin.natAdd n j)
      · intro j _ j' _ h
        simpa using (Prod.mk.inj h).2

private theorem augment_iff (A : Fin m → Fin n → Bool) {k k' : ℕ} (hk : k' = min k (m * n + 1)) :
    (∃ B : Fin m → Fin (n + (k' + 1)) → Bool, (∀ r c, extend A (k' + 1) r c = true → B r c = true) ∧
        changes (extend A (k' + 1)) B ≤ k' ∧ HasCircularOnes B) ↔
      ∃ B : Fin m → Fin n → Bool, (∀ r c, A r c = true → B r c = true) ∧ changes A B ≤ k ∧
        HasConsecutiveOnes B := by
  constructor
  · rintro ⟨B, hA, hB, hc⟩
    obtain ⟨c, h0⟩ := exists_zero_column A B (Nat.lt_succ_of_le hB)
    refine ⟨_, fun r j h => hA r _ (by simpa [extend] using h), ?_, consecutive_of_circular hc h0⟩
    exact (changes_restrict A B).trans (hB.trans (hk ▸ min_le_left _ _))
  · rintro ⟨B, hA, hB, hc⟩
    refine ⟨extend B _, fun r c h => ?_, (changes_extend A B _).trans ?_, circular_extend hc _⟩
    · cases c using Fin.addCases with
      | right c => simp [extend] at h
      | left c => simpa [extend] using hA r c (by simpa [extend] using h)
    · have := changes_le A B
      omega

end Matrices

/-! ### The map on instances -/

-- The new bound: the old one, but at most one more than the number of entries.
private def budget (i : ConsecutiveOnesMatrixAugmentationInstance) : List Bool :=
  (true :: i.2.1.flatten).take i.2.2

-- One zero more than the new bound.
private def zeros (i : ConsecutiveOnesMatrixAugmentationInstance) : List Bool :=
  false :: (budget i).map fun _ => false

private def convert (i : ConsecutiveOnesMatrixAugmentationInstance) :
    ConsecutiveOnesMatrixAugmentationInstance :=
  (i.1 + (zeros i).length, i.2.1.map (fun row => row ++ zeros i), (budget i).length)

private theorem length_zeros (i : ConsecutiveOnesMatrixAugmentationInstance) :
    (zeros i).length = (budget i).length + 1 := by simp [zeros]

private theorem getD_zeros (i : ConsecutiveOnesMatrixAugmentationInstance) (j : ℕ) :
    (zeros i).getD j false = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have hj : j < (zeros i).length := by
    by_contra hj
    rw [List.getD_eq_default _ _ (by omega)] at h
    exact Bool.false_ne_true h
  rw [List.getD_eq_getElem _ _ hj] at h
  have := List.getElem_mem hj
  rw [h] at this
  simp [zeros] at this

private theorem wellFormed_convert (i : ConsecutiveOnesMatrixAugmentationInstance) :
    ConsecutiveOnesMatrixAugmentation.WellFormed (convert i) ↔
      ConsecutiveOnesMatrixAugmentation.WellFormed i := by
  refine and_congr ?_ ?_
  · simp [convert]
  · simp [convert, budget]

private theorem length_budget {i : ConsecutiveOnesMatrixAugmentationInstance}
    (hw : ConsecutiveOnesMatrixAugmentation.WellFormed i) :
    (budget i).length = min i.2.2 (i.2.1.length * i.1 + 1) := by
  have h : i.2.1.flatten.length = i.2.1.length * i.1 := by
    rw [List.length_flatten, List.eq_replicate_of_mem (a := i.1) (l := i.2.1.map List.length)
      fun a ha => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ha
        exact hw.1 row hr]
    simp
  rw [budget, List.length_take, List.length_cons, h]

-- The question for a matrix given as a function.
private def Augmentable {m n : ℕ} (A : Fin m → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ B : Fin m → Fin n → Bool, (∀ r c, A r c = true → B r c = true) ∧ changes A B ≤ k ∧
    HasCircularOnes B

private theorem feasible_convert_iff {i : ConsecutiveOnesMatrixAugmentationInstance}
    (hw : ConsecutiveOnesMatrixAugmentation.WellFormed i) :
    CircularOnesMatrixAugmentationFeasible (convert i) ↔
      ConsecutiveOnesMatrixAugmentationFeasible i := by
  refine Iff.trans ?_ (augment_iff (entry i) (length_budget hw))
  obtain ⟨n, rows, k⟩ := i
  set z := (budget (n, rows, k)).length with hz
  -- Both sides are about the same matrix, up to the names of its rows and columns.
  have key : ∀ (m' n' : ℕ) (A' : Fin m' → Fin n' → Bool) (hm : m' = rows.length)
      (hn : n' = n + (z + 1)), (∀ r c, A' r c =
        extend (entry (n, rows, k)) (z + 1) (Fin.cast hm r) (Fin.cast hn c)) →
      (Augmentable A' z ↔ Augmentable (extend (entry (n, rows, k)) (z + 1)) z) := by
    rintro m' n' A' rfl rfl h
    rw [show A' = extend (entry (n, rows, k)) (z + 1) from funext fun r => funext fun c => h r c]
  refine key _ _ (entry (convert (n, rows, k))) (by simp [convert])
    (by simp [convert, length_zeros, hz]) fun r c => ?_
  have hr : r.val < rows.length := by simpa [convert] using r.isLt
  have hlen : (rows[r.val]'hr).length = n := hw.1 _ (List.getElem_mem hr)
  have hget : (convert (n, rows, k)).2.1.get r = rows[r.val]'hr ++ zeros (n, rows, k) := by
    change (rows.map _)[r.val]'_ = _
    rw [List.getElem_map]
  rw [entry, hget]
  rcases Nat.lt_or_ge c.val n with hc | hc
  · have he : Fin.cast (by simp [convert, length_zeros, hz]) c =
        Fin.castAdd (z + 1) (⟨c.val, hc⟩ : Fin n) := rfl
    rw [he, extend, Fin.addCases_left, entry, List.getD_append _ _ _ _ (by omega)]
    rfl
  · have he : Fin.cast (by simp [convert, length_zeros, hz]) c =
        Fin.natAdd n (⟨c.val - n, by
          have := c.isLt
          simp only [convert, length_zeros, ← hz] at this
          omega⟩ : Fin (z + 1)) := by
      ext
      simp
      omega
    rw [he, extend, Fin.addCases_right, List.getD_append_right _ _ _ _ (by omega), getD_zeros]

/-! ### Polynomial time -/

private theorem polyConvert : PolyRaw convert := by
  have hb : PolyRaw budget := by
    unfold budget
    fun_prop
  have hz : PolyRaw zeros := by
    unfold zeros
    fun_prop
  have hr : PolyRaw fun i : ConsecutiveOnesMatrixAugmentationInstance =>
      i.2.1.map fun row => row ++ zeros i :=
    PolyRaw.listMap (f := fun i row => row ++ zeros i) (PolyRaw.fst_comp PolyRaw.snd)
      (PolyRaw.snd.append (PolyRaw.fst.comp hz))
  exact (BinaryNatGcd.add2 PolyRaw.fst hz.length_comp).pair (hr.pair hb.length_comp)

private theorem consecutiveReduction : Cslib.Complexity.PolyManyOneRed
    consecutiveOnesMatrixAugmentationDec circularOnesMatrixAugmentationDec := by
  have hp := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
        polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        polyDecodable_nat))
    polyConvert (0, [], 0)
  refine ⟨_, hp.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hdec (j : ConsecutiveOnesMatrixAugmentationInstance) :
      circularOnesMatrixAugmentationDec (bitEncode j) = true ↔
        ConsecutiveOnesMatrixAugmentation.WellFormed j ∧
          CircularOnesMatrixAugmentationFeasible j := by
    simp [circularOnesMatrixAugmentationDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, hdec]
  unfold consecutiveOnesMatrixAugmentationDec
  cases bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) x with
  | none => simp [ConsecutiveOnesMatrixAugmentation.WellFormed]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    rw [wellFormed_convert]
    exact and_congr_right fun hw => (feasible_convert_iff hw).symm

/-- **SAT reduces to CIRCULAR ONES MATRIX AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR16], comment. -/
public theorem satDec_polyManyOneRed_circularOnesMatrixAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularOnesMatrixAugmentationDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    satDec_polyManyOneRed_consecutiveOnesMatrixAugmentation consecutiveReduction

end MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation
