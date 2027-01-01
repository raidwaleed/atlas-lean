/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph.PolyTime

/-!
# The matrix of an instance of exact hitting set

An instance of exact hitting set consists of a number `r` and a list `L` of subsets of
`{0, …, r - 1}`. The question is whether there is a set that contains exactly one element of every
subset. This module turns `L` into a matrix (`hit`) such that the answer is yes if and only if some
set of columns contains exactly one true entry of every row (`feasible_iff`). The table of
neighbours of the graph of this matrix (`table`) and the test whether an instance is well formed
(`valid`) can be computed in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

open Cslib.Complexity.PolynomialEncoding
open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible)

/- The matrix of a list of sets. The rows are the sets and the columns are the entries of all sets,
one after the other; the entry of the matrix tells whether the entry of the column belongs to the
set of the row. An element that belongs to several sets has several columns, of which it suffices to
choose one. -/
def hit (L : List (List ℕ)) (i j : ℕ) : Bool :=
  decide (j < L.flatten.length ∧ L.flatten.getD j 0 ∈ L.getD i [])

theorem hit_lt {L : List (List ℕ)} (i j : ℕ) (h : hit L i j = true) : i < L.length := by
  by_contra hi
  have h := (of_decide_eq_true h).2
  rw [List.getD_eq_default _ _ (not_lt.mp hi)] at h
  exact List.not_mem_nil h

private theorem length_filter_eq_one {s : List ℕ} (hs : s.Nodup) (P : ℕ → Prop) [DecidablePred P] :
    (s.filter P).length = 1 ↔ ∃! c, c ∈ s ∧ P c := by
  rw [← List.toFinset_card_of_nodup (hs.filter _), Finset.card_eq_one]
  simp only [Finset.ext_iff, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, (hc c).mpr rfl, fun d => (hc d).mp⟩,
    fun ⟨c, hc, hu⟩ => ⟨c, fun d => ⟨hu d, fun h => h ▸ hc⟩⟩⟩

/- There is an exact hitting set if and only if some set of columns contains exactly one true entry
of every row. There is one more column than entries, so that there is always a column. -/
theorem feasible_iff {r : ℕ} {L : List (List ℕ)} (hw : ExactHittingSet.WellFormed (r, L)) :
    ExactHittingSetFeasible (r, L) ↔ ∃ U : ℕ → Bool, ∀ i < L.length,
      ∃! j, j < L.flatten.length + 1 ∧ hit L i j = true ∧ U j = true := by
  classical
  -- the entry of a column that is chosen and meets the row `i`
  have key {i : ℕ} (hi : i < L.length) (j : ℕ) :
      hit L i j = true ↔ ∃ c, L.flatten[j]? = some c ∧ c ∈ L[i] := by
    simp only [hit, decide_eq_true_eq, List.getD_eq_getElem _ _ hi, List.getElem?_eq_some_iff]
    exact ⟨fun ⟨hj, h⟩ => ⟨_, ⟨hj, rfl⟩, by rwa [← List.getD_eq_getElem _ 0 hj]⟩,
      fun ⟨_, ⟨hj, rfl⟩, h⟩ => ⟨hj, by rwa [List.getD_eq_getElem _ _ hj]⟩⟩
  have mem {i : ℕ} (hi : i < L.length) {c : ℕ} (hc : c ∈ L[i]) : c ∈ L.flatten :=
    List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hc⟩
  constructor
  · rintro ⟨W, -, hW⟩
    -- every element of `W` is represented by its first column
    refine ⟨fun j => decide (∃ c ∈ W, L.flatten[j]? = some c ∧ L.flatten.idxOf c = j),
      fun i hi => ?_⟩
    obtain ⟨c, ⟨hc, hcW⟩, hu⟩ :=
      (length_filter_eq_one (hw _ (List.getElem_mem hi)).1 _).mp (hW _ (List.getElem_mem hi))
    have hl := List.idxOf_lt_length_of_mem (mem hi hc)
    have hg : L.flatten[L.flatten.idxOf c]? = some c :=
      List.getElem?_eq_some_iff.mpr ⟨hl, List.getElem_idxOf hl⟩
    refine ⟨L.flatten.idxOf c, ⟨by omega, (key hi _).mpr ⟨c, hg, hc⟩,
      decide_eq_true ⟨c, hcW, hg, rfl⟩⟩, ?_⟩
    rintro j ⟨-, hj, hU⟩
    obtain ⟨d, hd, hds⟩ := (key hi j).mp hj
    obtain ⟨e, he, he', rfl⟩ := of_decide_eq_true hU
    obtain rfl : d = e := Option.some.inj (hd.symm.trans he')
    rw [hu d ⟨hds, he⟩]
  · rintro ⟨U, hU⟩
    refine ⟨L.flatten.toFinset.filter fun c => ∃ j, L.flatten[j]? = some c ∧ U j = true,
      fun x hx => ?_, fun s hs => ?_⟩
    · obtain ⟨s, hs, hx⟩ := List.mem_flatten.mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      exact (hw s hs).2 x hx
    · rw [length_filter_eq_one (hw s hs).1]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      obtain ⟨j, ⟨-, hj, hUj⟩, hu⟩ := hU i hi
      obtain ⟨c, hc, hcs⟩ := (key hi j).mp hj
      refine ⟨c, ⟨hcs, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem hi hcs), j, hc, hUj⟩⟩, ?_⟩
      rintro d ⟨hd, hdW⟩
      obtain ⟨-, k, hk, hUk⟩ := Finset.mem_filter.mp hdW
      have := (List.getElem?_eq_some_iff.mp hk).1
      rw [hu k ⟨by omega, (key hi k).mpr ⟨d, hk, hd⟩, hUk⟩] at hk
      exact Option.some.inj (hk.symm.trans hc)

/- The table of neighbours for the matrix of a list of sets. -/
def table (L : List (List ℕ)) : MatrixGraph.Vtx → List MatrixGraph.Vtx :=
  MatrixGraph.nbrs (hit L) L.length (L.flatten.length + 1)

@[fun_prop]
theorem rawTable {α : Type} [BitstringEncoding α] {L : α → List (List ℕ)} {v : α → MatrixGraph.Vtx}
    (hL : PolyRaw L) (hv : PolyRaw v) : PolyRaw fun a => table (L a) (v a) :=
  MatrixGraph.rawNbrs (B := fun a => hit (L a)) (by fun_prop) (by fun_prop) hv (by
    unfold hit
    fun_prop)

/- The test whether an instance is well formed. -/
def valid (p : ExactHittingSetInstance) : Bool :=
  p.2.all fun s => decide (s.dedup = s) && s.all fun x => decide (x < p.1)

theorem valid_iff (p : ExactHittingSetInstance) :
    valid p = true ↔ ExactHittingSet.WellFormed p := by
  simp [valid, ExactHittingSet.WellFormed, List.dedup_eq_self]

theorem rawValid : PolyRaw valid := by
  change PolyRaw fun p => valid p
  unfold valid
  fun_prop

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
