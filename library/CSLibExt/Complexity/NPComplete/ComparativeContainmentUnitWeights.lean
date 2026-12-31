/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HittingSetDefs
import CSLibExt.Complexity.NPComplete.HittingSetSatDecPolyManyOneRedHittingSet
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD

/-!
# SAT reduces to COMPARATIVE CONTAINMENT with unit weights

* `satDec_polyManyOneRed_comparativeContainmentUnitWeights`: SAT has a polynomial-time many-one
  reduction to COMPARATIVE CONTAINMENT with unit weights.

The proof composes the library's reduction from SAT to HITTING SET with the following map. Let
`(n, C, K)` be a well-formed HITTING SET instance, let `L` be the concatenation of the lists in `C`
and let `m = |L|`. The ground set `X` consists of the `m` positions of `L`, so its size is
polynomial although `n` is written in binary. All weights are 1, and a subset is listed as often as
it has to count:

* `R` lists `X ∖ {p}` for each position `p`, so `Y` lies in `m - |Y|` members of `R`;
* `S` lists `X` itself `m - K` times (not at all when `K ≥ m`) and, for each `c` in `C`, the set of
  the positions whose entry is not in `c`, `m + 1` times. This set contains `Y` exactly when the
  entries of `L` at the positions in `Y` do not meet `c`.

So `Y` lies in at least as many members of `R` as of `S` exactly when `|Y| ≤ K` and the entries at
`Y` meet every `c` in `C`. Such a `Y` gives the hitting set of its entries, and a hitting set `S'`
gives the set of the first positions in `L` of its elements. A malformed HITTING SET instance goes
to a fixed no-instance.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP10] COMPARATIVE CONTAINMENT,
p. 223, comment, which records the unit-weight case as an unpublished result of Garey and Johnson.
The reduction from HITTING SET is derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
  (WeightedSubsetWellFormed containingWeight)
open MetaMathlibExt.Complexity.NPComplete.HittingSet
  (HittingSetInstance HittingSetFeasible hittingSetDec satDec_polyManyOneRed_hittingSet)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-! ### The reduction -/

-- The boolean test of `HittingSet.WellFormed`.
private def valid (i : HittingSetInstance) : Bool :=
  i.2.1.all (fun c => decide (c.dedup = c) && c.all fun x => decide (x < i.1)) &&
    (decide (0 < i.2.2) && !decide (i.1 < i.2.2))

-- The members of `R`: all positions but one.
private def others (m : ℕ) : List (List ℕ × ℕ) :=
  (List.range m).map fun p => ((List.range m).filter fun q => !decide (q = p), 1)

-- The first members of `S`: `m - K` copies of the ground set.
private def copies (m K : ℕ) : List (List ℕ × ℕ) :=
  ((List.range m).drop K).map fun _ => (List.range m, 1)

-- The remaining members of `S`: for each `c` in `C`, the positions of `L` whose entry is not in
-- `c`, listed `|L| + 1` times.
private def misses (L : List ℕ) (C : List (List ℕ)) : List (List ℕ × ℕ) :=
  C.flatMap fun c => (0 :: List.range L.length).map fun _ =>
    ((List.range L.length).filter fun q => !decide (L.getD q 0 ∈ c), 1)

-- A malformed HITTING SET instance goes to the no-instance `X = ∅`, `R = ∅`, `S = {∅}`.
private def reduce (i : HittingSetInstance) : ComparativeContainmentUnitWeightsInstance :=
  if valid i then
    (i.2.1.flatten.length, others i.2.1.flatten.length,
      copies i.2.1.flatten.length i.2.2 ++ misses i.2.1.flatten i.2.1)
  else (0, [], [([], 1)])

/-! ### Well-formedness -/

private theorem valid_iff (i : HittingSetInstance) : valid i = true ↔ HittingSet.WellFormed i := by
  simp [valid, HittingSet.WellFormed, List.all_eq_true, List.dedup_eq_self]

private theorem wellFormed_reduce (i : HittingSetInstance) : WellFormed (reduce i) := by
  unfold reduce
  split_ifs
  · refine ⟨⟨fun T hT => ?_, fun T hT => ?_⟩, fun T hT => ?_, fun T hT => ?_⟩
    · simp only [others, List.mem_map] at hT
      obtain ⟨p, -, rfl⟩ := hT
      exact ⟨List.nodup_range.filter _,
        fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1, one_pos⟩
    · simp only [copies, misses, List.mem_append, List.mem_map, List.mem_flatMap] at hT
      rcases hT with ⟨p, -, rfl⟩ | ⟨c, -, p, -, rfl⟩
      · exact ⟨List.nodup_range, fun x hx => List.mem_range.mp hx, one_pos⟩
      · exact ⟨List.nodup_range.filter _,
          fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1, one_pos⟩
    · simp only [others, List.mem_map] at hT
      obtain ⟨p, -, rfl⟩ := hT
      rfl
    · simp only [copies, misses, List.mem_append, List.mem_map, List.mem_flatMap] at hT
      rcases hT with ⟨p, -, rfl⟩ | ⟨c, -, p, -, rfl⟩ <;> rfl
  · simp [WellFormed, ComparativeContainment.WellFormed, WeightedSubsetWellFormed]

/-! ### Containing weights -/

private theorem containingWeight_append {n : ℕ} (C D : List (List ℕ × ℕ)) (Y : Finset (Fin n)) :
    containingWeight (C ++ D) Y = containingWeight C Y + containingWeight D Y := by
  simp [containingWeight]

-- Entries with the same subset `T` and weight 1 count once each when `Y ⊆ T`.
private theorem containingWeight_const {n : ℕ} {α : Type} (l : List α) (T : List ℕ)
    (Y : Finset (Fin n)) : containingWeight (l.map fun _ => (T, 1)) Y =
      if ∀ y ∈ Y, (y : ℕ) ∈ T then l.length else 0 := by
  rw [containingWeight, List.map_map]
  change (l.map fun _ => if ∀ y ∈ Y, (y : ℕ) ∈ T then 1 else 0).sum = _
  split_ifs <;> simp

-- `Y` lies in `m - |Y|` of the sets `X \ {p}`.
private theorem containingWeight_others {m : ℕ} (Y : Finset (Fin m)) :
    containingWeight (others m) Y = m - Y.card := by
  have h : containingWeight (others m) Y =
      ∑ p ∈ Finset.range m, if ∀ y ∈ Y, (y : ℕ) ≠ p then 1 else 0 := by
    rw [containingWeight, others, List.map_map]
    change _ = ((List.range m).map _).sum
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp
  rw [h, Finset.sum_range]
  have h' : ∀ p : Fin m, (∀ y ∈ Y, (y : ℕ) ≠ p) ↔ p ∈ Yᶜ := fun p => by
    rw [Finset.mem_compl]
    exact ⟨fun h hp => h p hp rfl, fun h y hy hyp => h (Fin.ext hyp ▸ hy)⟩
  simp only [h', Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_compl, Fintype.card_fin, Nat.cast_id]

private theorem containingWeight_copies {m : ℕ} (K : ℕ) (Y : Finset (Fin m)) :
    containingWeight (copies m K) Y = m - K := by
  rw [copies, containingWeight_const]
  simp

-- Some position in `Y` has its entry in `c`.
private abbrev Hits (L : List ℕ) (Y : Finset (Fin L.length)) (c : List ℕ) : Prop :=
  ∃ y ∈ Y, L.getD y 0 ∈ c

private theorem containingWeight_misses (L : List ℕ) (C : List (List ℕ))
    (Y : Finset (Fin L.length)) :
    containingWeight (misses L C) Y =
      (C.map fun c => if Hits L Y c then 0 else L.length + 1).sum := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    have hc : misses L (c :: C) = (0 :: List.range L.length).map (fun _ =>
        ((List.range L.length).filter fun q => !decide (L.getD q 0 ∈ c), 1)) ++ misses L C := rfl
    rw [hc, containingWeight_append, containingWeight_const, ih, List.map_cons (a := c),
      List.sum_cons]
    congr 1
    have h : (∀ y ∈ Y, (y : ℕ) ∈ (List.range L.length).filter
        fun q => !decide (L.getD q 0 ∈ c)) ↔ ¬ Hits L Y c := by
      simp only [List.mem_filter, List.mem_range, Fin.is_lt, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, not_exists, not_and]
    by_cases hY : Hits L Y c
    · rw [ite_eq_left hY, ite_eq_right fun hn => h.mp hn hY]
    · rw [ite_eq_right hY, ite_eq_left (h.mpr hY), List.length_cons, List.length_range]

-- `Y` answers the question when its entries hit every set in `C` and `|Y| ≤ K`.
private theorem containingWeight_le_iff (L : List ℕ) (C : List (List ℕ)) (K : ℕ)
    (Y : Finset (Fin L.length)) :
    containingWeight (copies L.length K ++ misses L C) Y ≤ containingWeight (others L.length) Y ↔
      Y.card ≤ K ∧ ∀ c ∈ C, Hits L Y c := by
  have hY : Y.card ≤ L.length := by simpa using Y.card_le_univ
  rw [containingWeight_append, containingWeight_copies, containingWeight_misses,
    containingWeight_others]
  constructor
  · intro h
    refine ⟨by omega, fun c hc => by_contra fun hn => ?_⟩
    have := List.single_le_sum (l := C.map fun c => if Hits L Y c then 0 else L.length + 1)
      (fun _ _ => Nat.zero_le _) (L.length + 1)
      (List.mem_map.mpr ⟨c, hc, ite_eq_right hn⟩)
    omega
  · rintro ⟨hK, hC⟩
    rw [List.sum_eq_zero fun a ha => ?_]
    · omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact ite_eq_left (hC c hc)

/-! ### Correctness -/

private theorem feasible_reduce {i : HittingSetInstance} (hi : HittingSet.WellFormed i) :
    ComparativeContainmentUnitWeightsFeasible (reduce i) ↔ HittingSetFeasible i := by
  obtain ⟨n, C, K⟩ := i
  have hn : ∀ x ∈ C.flatten, x < n := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
    exact (hi.1 c hc).2 x hxc
  rw [reduce, ite_eq_left ((valid_iff _).mpr hi)]
  change (∃ Y : Finset (Fin C.flatten.length), _ ≤ _) ↔ ∃ S : Finset (Fin n), _ ∧ _
  simp only [containingWeight_le_iff]
  have hget (y : Fin C.flatten.length) : C.flatten.getD y 0 ∈ C.flatten := by
    rw [List.getD_eq_getElem _ _ y.isLt]
    exact List.getElem_mem _
  constructor
  · rintro ⟨Y, hK, hY⟩
    refine ⟨Y.image fun y : Fin C.flatten.length => ⟨C.flatten.getD y 0, hn _ (hget y)⟩,
      Finset.card_image_le.trans hK, fun c hc => ?_⟩
    obtain ⟨y, hy, hyc⟩ := hY c hc
    exact ⟨_, Finset.mem_image_of_mem _ hy, hyc⟩
  · rintro ⟨S, hK, hS⟩
    refine ⟨Finset.univ.filter fun y => ∃ x ∈ S, C.flatten.idxOf (x : ℕ) = y, ?_, fun c hc => ?_⟩
    · refine le_trans ?_ hK
      rw [← Finset.card_map Fin.valEmbedding]
      refine (Finset.card_le_card (t := S.image fun x : Fin n => C.flatten.idxOf (x : ℕ)) ?_).trans
        Finset.card_image_le
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨x, hx, hxy⟩
    · obtain ⟨x, hx, hxc⟩ := hS c hc
      have hlt := List.idxOf_lt_length_iff.mpr (List.mem_flatten.mpr ⟨c, hc, hxc⟩)
      refine ⟨⟨C.flatten.idxOf (x : ℕ), hlt⟩, by simpa using ⟨x, hx, rfl⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
      exact hxc

private theorem not_feasible_noInstance :
    ¬ ComparativeContainmentUnitWeightsFeasible (0, [], [([], 1)]) := by
  rintro ⟨Y, hY⟩
  rw [Subsingleton.elim Y ∅] at hY
  simp [containingWeight] at hY

private theorem reduce_correct (i : HittingSetInstance) :
    (WellFormed (reduce i) ∧ ComparativeContainmentUnitWeightsFeasible (reduce i)) ↔
      HittingSet.WellFormed i ∧ HittingSetFeasible i := by
  by_cases hi : HittingSet.WellFormed i
  · simp only [wellFormed_reduce, feasible_reduce hi, hi, true_and]
  · have hr : reduce i = (0, [], [([], 1)]) := ite_eq_right fun h => hi ((valid_iff i).mp h)
    simp only [hr, not_feasible_noInstance, hi, and_false, false_and]

/-! ### Polynomial time -/

private theorem polyReduce : PolyRaw reduce := by
  unfold reduce valid others copies misses
  fun_prop

-- The map on bit strings; an undecodable string goes to the same no-instance as a malformed one.
private def reduceBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HittingSetInstance) x).elim (0, [], [([], 1)]) reduce)

private theorem polyReduceBits : ComplexityTheory.IsPolyTime reduceBits := by
  have hc : PolyCanonical HittingSetInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
        polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable HittingSetInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
        FrameLoop.polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd polyReduce _).comp polyEncode

private theorem hittingSetDec_eq (x : List Bool) :
    hittingSetDec x = comparativeContainmentUnitWeightsDec (reduceBits x) := by
  classical
  rw [Bool.eq_iff_iff]
  unfold hittingSetDec comparativeContainmentUnitWeightsDec reduceBits
  rw [bitDecode_bitEncode]
  cases bitDecode (α := HittingSetInstance) x with
  | none =>
    exact iff_of_false Bool.false_ne_true fun h =>
      not_feasible_noInstance (of_decide_eq_true h).2
  | some i =>
    exact decide_eq_true_iff.trans ((reduce_correct i).symm.trans decide_eq_true_iff.symm)

/-! ### The main theorem -/

/-- **SAT reduces to COMPARATIVE CONTAINMENT with unit weights.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP10], comment. -/
public theorem satDec_polyManyOneRed_comparativeContainmentUnitWeights :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec comparativeContainmentUnitWeightsDec :=
  satDec_polyManyOneRed_hittingSet.trans ⟨reduceBits, polyReduceBits, hittingSetDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights
