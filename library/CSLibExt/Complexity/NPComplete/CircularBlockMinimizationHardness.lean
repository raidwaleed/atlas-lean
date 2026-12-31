/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationDefs
import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationSatDecPolyManyOneRedConsecutiveBlockMinimization
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A polynomial-time many-one reduction from SAT to CIRCULAR BLOCK MINIMIZATION

This polynomial-time many-one reduction composes the polynomial-time many-one reduction from SAT to
CONSECUTIVE BLOCK MINIMIZATION with a polynomial-time many-one reduction to CIRCULAR BLOCK
MINIMIZATION. If the intermediate bit string decodes to a triple, the second one increases the
declared width by one, appends `false` to each row, keeps `K` and encodes the result. If it does
not decode, the second one returns the encoding of `(0, [], 0)`, which is rejected because `K = 0`.

When every row has the declared width, the appended entries form a column of zeros. In a cyclic
order of the columns this column cuts the circle: a circular block of ones never runs across it.
For such a matrix, an order of the old columns, followed by the zero column, has at most as many
circular blocks as the old order has blocks. Conversely, any order of the columns of the new matrix
can be rotated until the zero column is last, and removing that column then leaves an order of the
old columns with at most as many blocks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

open BitstringEncoding ConsecutiveBlockMinimization
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Increase the declared width by one, append `false` to each row, and keep `K`. -/
private def addZeroColumn (i : ConsecutiveBlockMinimizationInstance) :
    ConsecutiveBlockMinimizationInstance :=
  (i.1 + 1, i.2.1.map fun row => row ++ [false], i.2.2)

/-- The entry in row `r` and column `x` of a matrix, and `false` outside the matrix. -/
private def entry (A : List (List Bool)) (r x : ℕ) : Bool := (A.getD r []).getD x false

private theorem entry_append (A : List (List Bool)) (r x : ℕ) :
    entry (A.map fun row => row ++ [false]) r x = entry A r x := by
  have key (row : List Bool) : (row ++ [false]).getD x false = row.getD x false := by
    by_cases hx : x < row.length
    · rw [List.getD_append _ _ _ _ hx]
    · rw [List.getD_append_right _ _ _ _ (not_lt.1 hx), List.getD_eq_default _ _ (not_lt.1 hx)]
      cases x - row.length <;> simp
  unfold entry
  simp only [List.getD_eq_getElem?_getD (l := List.map _ A), List.getElem?_map,
    List.getD_eq_getElem?_getD (l := A)]
  cases A[r]? with
  | none => rfl
  | some row => exact key row

/-- In a matrix whose rows all have length `n`, column `n` lies outside, so its entries are read as
`false`. -/
private theorem entry_width {n : ℕ} {A : List (List Bool)} (h : ∀ row ∈ A, row.length = n)
    (r : ℕ) : entry A r n = false := by
  unfold entry
  by_cases hr : r < A.length
  · rw [List.getD_eq_getElem _ _ hr]
    exact List.getD_eq_default _ _ (h _ (List.getElem_mem hr)).le
  · rw [List.getD_eq_default A _ (not_lt.1 hr)]
    simp

private theorem permutedEntry_eq (i : ConsecutiveBlockMinimizationInstance)
    (σ : Equiv.Perm (Fin i.1)) (r j : ℕ) :
    permutedEntry i σ r j = if h : j < i.1 then entry i.2.1 r (σ ⟨j, h⟩) else false := rfl

private theorem permutedEntry_addZeroColumn (i : ConsecutiveBlockMinimizationInstance)
    (τ : Equiv.Perm (Fin (i.1 + 1))) (r j : ℕ) :
    permutedEntry (addZeroColumn i) τ r j =
      if h : j < i.1 + 1 then entry i.2.1 r (τ ⟨j, h⟩) else false := by
  change (if h : j < i.1 + 1 then
    entry (i.2.1.map fun row => row ++ [false]) r (τ ⟨j, h⟩) else false) = _
  simp only [entry_append]

/-- If the rows have the right length and some order of the columns has at most `K` blocks, then
some order of the columns of the new matrix has at most `K` circular blocks: put the zero column
last. -/
private theorem feasible_of_consecutive {i : ConsecutiveBlockMinimizationInstance}
    (hw : ∀ row ∈ i.2.1, row.length = i.1) (h : ConsecutiveBlockMinimizationFeasible i) :
    CircularBlockMinimizationFeasible (addZeroColumn i) := by
  obtain ⟨σ, hσ⟩ := h
  let τ : Equiv.Perm (Fin (i.1 + 1)) :=
    finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
  have hτ (j : ℕ) (hj : j < i.1) : ((τ ⟨j, by omega⟩ : Fin (i.1 + 1)) : ℕ) = σ ⟨j, hj⟩ := by
    change ((τ (Fin.castSucc ⟨j, hj⟩) : Fin (i.1 + 1)) : ℕ) = _
    simp only [τ, Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquivLast_symm_some, Fin.val_castSucc]
  have hlast : ((τ ⟨i.1, by omega⟩ : Fin (i.1 + 1)) : ℕ) = i.1 := by
    change ((τ (Fin.last i.1) : Fin (i.1 + 1)) : ℕ) = _
    simp [τ]
  have hold (r j : ℕ) (hj : j < i.1) :
      permutedEntry (addZeroColumn i) τ r j = permutedEntry i σ r j := by
    rw [permutedEntry_addZeroColumn, permutedEntry_eq, dite_eq_left (by omega), dite_eq_left hj,
      hτ j hj]
  refine ⟨τ, (Finset.card_le_card fun p hp => ?_).trans hσ⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  obtain ⟨⟨hr, hj⟩, h₁, h₂, -⟩ := hp
  have hr' : p.1 < i.2.1.length := by simpa [addZeroColumn] using hr
  have hj' : p.2 < i.1 := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun he => ?_
    rw [permutedEntry_addZeroColumn, dite_eq_left (by omega)] at h₁
    simp only [he, hlast, entry_width hw, Bool.false_eq_true] at h₁
  refine ⟨⟨hr', hj'⟩, hold _ _ hj' ▸ h₁, ?_⟩
  by_cases hs : p.2 + 1 < i.1
  · exact hold _ _ hs ▸ h₂
  · rw [permutedEntry_eq, dite_eq_right hs]

/-- If the rows have the right length and some order of the columns of the matrix with the
additional zero column has at most `K` circular blocks, then some order of the columns of the old
matrix has at most `K` blocks: rotate the order until the zero column is last, and remove it. -/
private theorem consecutive_of_feasible {i : ConsecutiveBlockMinimizationInstance}
    (hw : ∀ row ∈ i.2.1, row.length = i.1)
    (h : CircularBlockMinimizationFeasible (addZeroColumn i)) :
    ConsecutiveBlockMinimizationFeasible i := by
  obtain ⟨τ, hτ⟩ := h
  change Equiv.Perm (Fin (i.1 + 1)) at τ
  -- `s j` is the position in the original order corresponding to position `j` in the rotated order.
  let s : Fin (i.1 + 1) → Fin (i.1 + 1) := fun j => j + (τ.symm (Fin.last i.1) + 1)
  have hs : Function.Injective s := add_left_injective _
  have hlast : τ (s (Fin.last i.1)) = Fin.last i.1 := by
    have : s (Fin.last i.1) = τ.symm (Fin.last i.1) := by
      simp only [s]
      rw [add_comm (τ.symm _) 1, ← add_assoc, Fin.last_add_one, zero_add]
    rw [this, Equiv.apply_symm_apply]
  have hne (j : Fin i.1) : ((τ (s j.castSucc) : Fin (i.1 + 1)) : ℕ) < i.1 := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (τ (s j.castSucc)).2) fun he => ?_
    have := hs (τ.injective ((Fin.ext (by simpa using he)).trans hlast.symm))
    exact (Fin.castSucc_lt_last j).ne this
  let σ : Equiv.Perm (Fin i.1) := Equiv.ofBijective (fun j => ⟨τ (s j.castSucc), hne j⟩)
    (Finite.injective_iff_bijective.1 fun a b hab => by
      have := hs (τ.injective (Fin.ext (Fin.mk.inj_iff.1 hab)))
      exact Fin.castSucc_injective _ this)
  have hσ (j : ℕ) (hj : j < i.1) : ((σ ⟨j, hj⟩ : Fin i.1) : ℕ) = τ (s ⟨j, by omega⟩) := rfl
  refine ⟨σ, le_trans (Finset.card_le_card_of_injOn
    (fun p => (p.1, if h : p.2 < i.1 + 1 then ((s ⟨p.2, h⟩ : Fin (i.1 + 1)) : ℕ) else 0))
    (fun p hp => ?_) (fun p hp q hq hpq => ?_)) hτ⟩
  · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hr, hj⟩, h₁, h₂⟩ := hp
    have hj1 : p.2 < i.1 + 1 := by omega
    set k := s ⟨p.2, hj1⟩ with hk
    -- The next column in the cyclic order is zero in this row.
    have hnext : entry i.2.1 p.1 (τ (k + 1)) = false := by
      have hk1 : k + 1 = s ⟨p.2 + 1, by omega⟩ := by
        have : (⟨p.2 + 1, by omega⟩ : Fin (i.1 + 1)) = ⟨p.2, hj1⟩ + 1 := by
          have := Fin.coeSucc_eq_succ (a := (⟨p.2, hj⟩ : Fin i.1))
          exact this.symm
        simp only [hk, s, this]
        abel
      rw [hk1]
      by_cases hs1 : p.2 + 1 < i.1
      · rw [permutedEntry_eq, dite_eq_left hs1, hσ _ hs1] at h₂
        exact h₂
      · have : (⟨p.2 + 1, by omega⟩ : Fin (i.1 + 1)) = Fin.last i.1 := Fin.ext (by simp; omega)
        rw [this, hlast]
        exact entry_width hw _
    rw [permutedEntry_eq, dite_eq_left hj, hσ _ hj] at h₁
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq,
      dite_eq_left hj1, ← hk]
    refine ⟨⟨by simpa [addZeroColumn] using hr, k.2⟩, ?_, ?_, fun he => ?_⟩
    · rw [permutedEntry_addZeroColumn, dite_eq_left k.2]
      exact h₁
    · rw [permutedEntry_addZeroColumn]
      split
      · rename_i hlt
        have : (⟨(k : ℕ) + 1, hlt⟩ : Fin (i.1 + 1)) = k + 1 := by
          refine Fin.ext ?_
          rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]
        rw [this]
        exact hnext
      · rfl
    · rw [permutedEntry_addZeroColumn, dite_eq_left (by omega)]
      have hkl : k = Fin.last i.1 := Fin.ext (by simpa [addZeroColumn] using he)
      rw [hkl, Fin.last_add_one] at hnext
      exact hnext
  · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp hq
    have hp1 : p.2 < i.1 + 1 := by omega
    have hq1 : q.2 < i.1 + 1 := by omega
    simp only [Prod.mk.injEq, dite_eq_left hp1, dite_eq_left hq1] at hpq
    exact Prod.ext hpq.1 (Fin.mk.inj_iff.1 (hs (Fin.ext hpq.2)))

private theorem addZeroColumn_correct (i : ConsecutiveBlockMinimizationInstance) :
    WellFormed i ∧ ConsecutiveBlockMinimizationFeasible i ↔
      WellFormed (addZeroColumn i) ∧ CircularBlockMinimizationFeasible (addZeroColumn i) := by
  have hwf : WellFormed (addZeroColumn i) ↔ WellFormed i := by
    simp [WellFormed, addZeroColumn]
  rw [hwf]
  exact and_congr_right fun hw => ⟨feasible_of_consecutive hw.1, consecutive_of_feasible hw.1⟩

private theorem polyAddZeroColumn : PolyRaw addZeroColumn :=
  (PolyRaw.fst.comp PolyRaw.succ).pair
    ((PolyRaw.listMap (f := fun _ row => row ++ [false]) (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.snd.append (PolyRaw.const [false]))).pair (PolyRaw.snd.comp PolyRaw.snd))

/-- **SAT reduces to CIRCULAR BLOCK MINIMIZATION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR17], comment; Booth (1975). -/
public theorem satDec_polyManyOneRed_circularBlockMinimization :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularBlockMinimizationDec := by
  apply ConsecutiveBlockMinimization.satDec_polyManyOneRed_consecutiveBlockMinimization.trans
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd polyAddZeroColumn (0, [], 0)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold consecutiveBlockMinimizationDec circularBlockMinimizationDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := ConsecutiveBlockMinimizationInstance) x with
  | none => simp [WellFormed]
  | some i =>
    classical
    rw [Option.elim_some, decide_eq_true_eq, decide_eq_true_eq]
    exact addZeroColumn_correct i

end MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization
