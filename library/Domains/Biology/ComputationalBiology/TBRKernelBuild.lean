/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelConv
public import Domains.Biology.ComputationalBiology.TBRKernelParent
public import Domains.Biology.ComputationalBiology.TBRKernelHier
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Mathlib.Tactic.FunProp

/-!
# Raw trees from canonical splits

A polynomial-time list program builds raw tree data from the canonical edge splits
through the clusters seen from taxon `0`, each joined to its smallest strict superset.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

/-! ### The programs -/

/- Inclusion test for lists of naturals. -/
def subL (S S' : List ℕ) : Bool :=
  decide ((S.flatMap fun z => if memN z S' then [] else [true]).length = 0)

/- Remove repeated lists, keeping first occurrences. -/
def dedupL (l : List (List ℕ)) : List (List ℕ) :=
  l.foldl (fun acc S => if memL S acc then acc else acc ++ [S]) []

/- The clusters seen from taxon `0`: the listed splits without `0`, once each. -/
def clustersOf (l : List (List ℕ)) : List (List ℕ) :=
  dedupL (l.flatMap fun S => if memN 0 S then [] else [S])

/- The members of `H` strictly containing `S`, with their positions. -/
def supersL (H : List (List ℕ)) (S : List ℕ) : List (List ℕ × ℕ) :=
  H.zipIdx.flatMap fun p => if subL S p.1 && decide (S.length < p.1.length) then [p] else []

/- One more than the position of the shortest member of `H` strictly containing `S`; `0` when
there is none. -/
def parPos (H : List (List ℕ)) (S : List ℕ) : ℕ :=
  (((supersL H S).flatMap fun p => if decide (((supersL H S).flatMap fun q =>
      if decide (q.1.length < p.1.length) then [true] else []).length = 0) then [p] else []).take
    1).foldl (fun _ p => p.2 + 1) 0

/- One more than the position of `S` in `H`; `0` when absent. -/
def posOf (H : List (List ℕ)) (S : List ℕ) : ℕ :=
  ((H.zipIdx.flatMap fun p => if eqL p.1 S then [p] else []).take 1).foldl
    (fun _ p => p.2 + 1) 0

/- The raw tree built from the canonical splits `l` of a tree on `m` taxa: vertex `0` is the
leaf of taxon `0`, vertex `j + 1` the `j`-th cluster, joined to its smallest strict superset. -/
abbrev buildTree (m : ℕ) (l : List (List ℕ)) : TreeData :=
  ((clustersOf l).length + 1,
    (clustersOf l).zipIdx.map (fun p => (p.2 + 1, parPos (clustersOf l) p.1)),
    ((List.range (l.length + 1)).flatMap fun x => if decide (x < m) then [x] else []).map
      fun x => if decide (x = 0) then 0 else posOf (clustersOf l) [x])

/-! ### Meaning of the list programs -/

theorem subL_iff (S S' : List ℕ) : subL S S' = true ↔ ∀ z ∈ S, z ∈ S' := by
  simp only [subL, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    ite_eq_left_iff, reduceCtorEq, imp_false, memN_iff]
  constructor
  · intro h z hz
    by_contra hn
    exact absurd (h z hz) (by simp [hn])
  · intro h z hz
    simp [h z hz]

theorem dedupL_spec (l : List (List ℕ)) :
    (∀ S, S ∈ dedupL l ↔ S ∈ l) ∧ (dedupL l).Nodup := by
  suffices ∀ acc : List (List ℕ), acc.Nodup →
      (∀ S, S ∈ l.foldl (fun acc S => if memL S acc then acc else acc ++ [S]) acc ↔
        S ∈ acc ∨ S ∈ l) ∧
      (l.foldl (fun acc S => if memL S acc then acc else acc ++ [S]) acc).Nodup by
    obtain ⟨h1, h2⟩ := this [] List.nodup_nil
    exact ⟨fun S => (h1 S).trans (by simp), h2⟩
  induction l with
  | nil => intro acc hacc; simp [hacc]
  | cons T l ih =>
    intro acc hacc
    rw [List.foldl_cons]
    by_cases hT : T ∈ acc
    · simp only [(memL_iff T acc).mpr hT, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih acc hacc
      refine ⟨fun S => (h1 S).trans ?_, h2⟩
      rw [List.mem_cons]
      exact ⟨by tauto, by rintro (h | rfl | h) <;> tauto⟩
    · simp only [mt (memL_iff T acc).mp hT, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (acc ++ [T]) (by simpa using hacc.concat hT)
      refine ⟨fun S => (h1 S).trans ?_, h2⟩
      simp only [List.mem_append, List.mem_cons]
      tauto

theorem foldl_take_one {β : Type} (B : List (β × ℕ)) :
    (B.take 1).foldl (fun _ p => p.2 + 1) 0 = match B with
      | [] => 0
      | p :: _ => p.2 + 1 := by
  cases B <;> simp

/- If `a` is listed in `B` and every pair listed in `B` equals `a`, the fold over the first pair
of `B` gives `a.2 + 1`. -/
private theorem foldl_take_one_eq {β : Type} {B : List (β × ℕ)} {a : β × ℕ} (ha : a ∈ B)
    (h : ∀ p ∈ B, p = a) : (B.take 1).foldl (fun _ p => p.2 + 1) 0 = a.2 + 1 := by
  rw [foldl_take_one]
  cases B with
  | nil => simp at ha
  | cons p B => simp [h p]

/- If every position listed in `B` is below `n`, the fold over the first pair of `B` gives at most
`n`. -/
private theorem foldl_take_one_le {β : Type} {B : List (β × ℕ)} {n : ℕ}
    (h : ∀ p ∈ B, p.2 < n) : (B.take 1).foldl (fun _ p => p.2 + 1) 0 ≤ n := by
  rw [foldl_take_one]
  cases B with
  | nil => exact Nat.zero_le _
  | cons p B => exact h p List.mem_cons_self

/- The candidates in `parPos`, for `L` the strict supersets of a list, are the members of `L` whose
lists are shortest. -/
private theorem mem_shortest_iff {L : List (List ℕ × ℕ)} {p : List ℕ × ℕ} :
    (p ∈ L.flatMap fun p => if decide ((L.flatMap fun q =>
      if decide (q.1.length < p.1.length) then [true] else []).length = 0) then [p] else []) ↔
      p ∈ L ∧ ∀ q ∈ L, p.1.length ≤ q.1.length := by
  simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, exists_eq_right_right',
    decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_lt]

/- The candidates in `posOf` are the entries of `H` equal to `S`, with their positions. -/
private theorem mem_matches_iff {H : List (List ℕ)} {S : List ℕ} {p : List ℕ × ℕ} :
    (p ∈ H.zipIdx.flatMap fun p => if eqL p.1 S then [p] else []) ↔
      (∃ hj : p.2 < H.length, H[p.2] = p.1) ∧ p.1 = S := by
  simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, exists_eq_right_right',
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, eqL_iff]

theorem mem_supersL {H : List (List ℕ)} {S S' : List ℕ} {j : ℕ} :
    (S', j) ∈ supersL H S ↔ ∃ hj : j < H.length, H[j] = S' ∧ (∀ z ∈ S, z ∈ S') ∧
      S.length < S'.length := by
  simp only [supersL, List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton,
    exists_eq_right_right', List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff,
    Bool.and_eq_true, subL_iff, decide_eq_true_eq, exists_and_right]

theorem parPos_le (H : List (List ℕ)) (S : List ℕ) : parPos H S ≤ H.length :=
  foldl_take_one_le fun _ hp => (mem_supersL.mp (mem_shortest_iff.mp hp).1).1

/-! ### The clusters of a listed tree -/

section Clusters

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}

theorem mem_clusterSet_iff (a : Fin m) {C : Finset (Fin m)} :
    C ∈ clusterSet U a ↔ C ∈ edgeSplits U ∧ a ∉ C := by
  constructor
  · intro h
    exact ⟨mem_edgeSplits_of_mem_clusterSet h, notMem_of_mem_clusterSet U a h⟩
  · rintro ⟨h, ha⟩
    rw [← splitSet_eq_edgeSplits U a, splitSet, Finset.mem_union, Finset.mem_image] at h
    rcases h with h | ⟨D, hD, rfl⟩
    · exact h
    · exact absurd (Finset.mem_compl.mpr (notMem_of_mem_clusterSet U a hD)) ha

variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl

theorem clustersOf_spec :
    (∀ S ∈ clustersOf l, S ∈ l ∧ 0 ∉ S) ∧ (clustersOf l).Nodup ∧
      (∀ S ∈ clustersOf l, finsetOf m S ∈ clusterSet U ⟨0, hm⟩) ∧
      (∀ C ∈ clusterSet U ⟨0, hm⟩, ∃ S ∈ clustersOf l, finsetOf m S = C) := by
  obtain ⟨hmem, hnd⟩ := dedupL_spec (l.flatMap fun S => if memN 0 S then [] else [S])
  have hmem' : ∀ S, S ∈ clustersOf l ↔ S ∈ l ∧ 0 ∉ S := by
    intro S
    rw [clustersOf, hmem]
    simp [List.mem_flatMap, ← memN_iff]
  refine ⟨fun S hS => (hmem' S).1 hS, hnd, fun S hS => ?_, fun C hC => ?_⟩
  · obtain ⟨hS, h0⟩ := (hmem' S).1 hS
    rw [mem_clusterSet_iff]
    refine ⟨(hl _).2 ⟨S, hS, rfl⟩, fun h => h0 ?_⟩
    simpa using mem_finsetOf.mp h
  · obtain ⟨hC, ha⟩ := (mem_clusterSet_iff _).1 hC
    obtain ⟨S, hS, rfl⟩ := (hl C).1 hC
    refine ⟨S, (hmem' S).2 ⟨hS, fun h => ha (mem_finsetOf.mpr h)⟩, rfl⟩

end Clusters

theorem subset_finsetOf_iff {m : ℕ} {S S' : List ℕ} (hS : ∀ z ∈ S, z < m) :
    (∀ z ∈ S, z ∈ S') ↔ finsetOf m S ⊆ finsetOf m S' := by
  constructor
  · intro h i hi
    exact mem_finsetOf.mpr (h _ (mem_finsetOf.mp hi))
  · intro h z hz
    exact mem_finsetOf.mp (h (mem_finsetOf.mpr (show ((⟨z, hS z hz⟩ : Fin m) : ℕ) ∈ S from hz)))

/- The set listed by `[x]` is `{x}`. -/
private theorem finsetOf_singleton {m : ℕ} (x : Fin m) : finsetOf m [(x : ℕ)] = {x} := by
  ext y
  simp [mem_finsetOf, Fin.ext_iff]

/- A strictly increasing list of taxa below `m` whose set is `{x}` is `[x]`. -/
private theorem eq_singleton_of_finsetOf {m : ℕ} {S : List ℕ} {x : Fin m}
    (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m) (h : finsetOf m S = {x}) : S = [(x : ℕ)] :=
  eq_of_finsetOf_eq hS (by simp) (h.trans (finsetOf_singleton x).symm)

section Parents

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

theorem canon_clustersOf : ∀ S ∈ clustersOf l, S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m :=
  fun S hS => hc S ((clustersOf_spec hl hm).1 S hS).1

/- The parent position of a cluster: none for the whole set, else that of its parent. -/
theorem parPos_spec {i : ℕ} (hi : i < (clustersOf l).length) :
    (finsetOf m (clustersOf l)[i] = Finset.univ.erase ⟨0, hm⟩ →
      parPos (clustersOf l) (clustersOf l)[i] = 0) ∧
    (finsetOf m (clustersOf l)[i] ≠ Finset.univ.erase ⟨0, hm⟩ →
      ∃ j, ∃ hj : j < (clustersOf l).length, parPos (clustersOf l) (clustersOf l)[i] = j + 1 ∧
        IsParentC (clusterSet U ⟨0, hm⟩) (finsetOf m (clustersOf l)[i])
          (finsetOf m (clustersOf l)[j])) := by
  obtain ⟨-, hnd, hin, hall⟩ := clustersOf_spec hl hm
  have hcan := canon_clustersOf hl hc hm
  set H := clustersOf l with hHdef
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  have hmem : ∀ {j : ℕ} (hj : j < H.length), H[j] ∈ H := fun hj => List.getElem_mem hj
  have hcard : ∀ {j : ℕ} (hj : j < H.length), (finsetOf m H[j]).card = H[j].length :=
    fun hj => card_finsetOf (hcan _ (hmem hj))
  -- strict supersets in list form
  have hstrict : ∀ {T : List ℕ} {j : ℕ}, (T, j) ∈ supersL H H[i] →
      ∃ hj : j < H.length, H[j] = T ∧ finsetOf m H[i] ⊂ finsetOf m T := by
    intro T j hT
    obtain ⟨hj, rfl, h1, h2⟩ := mem_supersL.mp hT
    refine ⟨hj, rfl, Finset.ssubset_iff_subset_ne.mpr
      ⟨(subset_finsetOf_iff (hcan _ (hmem hi)).2).1 h1, fun e => ?_⟩⟩
    rw [← hcard hi, ← hcard hj, e] at h2
    exact lt_irrefl _ h2
  constructor
  · intro hwhole
    have hnil : supersL H H[i] = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨T, j⟩ hT
      obtain ⟨hj, rfl, hlt⟩ := hstrict hT
      rw [hwhole] at hlt
      exact not_ssubset_of_subset' (hH.2.1 _ (hin _ (hmem hj))).2 hlt
    unfold parPos
    rw [hnil]
    rfl
  · intro hne
    obtain ⟨D, hD⟩ := exists_parentC hH (hin _ (hmem hi)) hne
    obtain ⟨T, hT, rfl⟩ := hall D hD.1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
    refine ⟨j, hj, ?_, hD⟩
    have hjmem : (H[j], j) ∈ supersL H H[i] :=
      mem_supersL.mpr ⟨hj, rfl, (subset_finsetOf_iff (hcan _ (hmem hi)).2).2 hD.2.1.1,
        by simpa only [hcard] using Finset.card_lt_card hD.2.1⟩
    -- the parent is contained in every strict superset
    have hsub : ∀ {T : List ℕ} {k : ℕ}, (T, k) ∈ supersL H H[i] →
        ∃ hk : k < H.length, H[k] = T ∧ finsetOf m H[j] ⊆ finsetOf m T := by
      intro T k hT
      obtain ⟨hk, rfl, hlt⟩ := hstrict hT
      exact ⟨hk, rfl, hD.2.2 _ (hin _ (hmem hk)) hlt⟩
    -- so the shortest strict supersets are exactly the parent
    refine foldl_take_one_eq (a := (H[j], j)) (mem_shortest_iff.mpr ⟨hjmem, ?_⟩) ?_
    · rintro ⟨T, k⟩ hq
      obtain ⟨hk, rfl, hs⟩ := hsub hq
      simpa only [hcard] using Finset.card_le_card hs
    · rintro ⟨T, k⟩ hp
      obtain ⟨hp, hmin⟩ := mem_shortest_iff.mp hp
      obtain ⟨hk, rfl, hs⟩ := hsub hp
      have heq := Finset.eq_of_subset_of_card_le hs (by simpa only [hcard] using hmin _ hjmem)
      have hl' := eq_of_finsetOf_eq (hcan _ (hmem hj)) (hcan _ (hmem hk)) heq
      obtain rfl : j = k := (hnd.getElem_inj_iff).mp hl'
      rfl

omit hc in
theorem posOf_spec {j : ℕ} (hj : j < (clustersOf l).length) :
    posOf (clustersOf l) (clustersOf l)[j] = j + 1 := by
  obtain ⟨-, hnd, -, -⟩ := clustersOf_spec hl hm
  set H := clustersOf l
  refine foldl_take_one_eq (a := (H[j], j)) (mem_matches_iff.mpr ⟨⟨hj, rfl⟩, rfl⟩) ?_
  rintro ⟨T, k⟩ hp
  obtain ⟨⟨hk, he⟩, rfl⟩ := mem_matches_iff.mp hp
  obtain rfl : k = j := (hnd.getElem_inj_iff).mp he
  rfl

end Parents

/-! ### The built tree is a parent-pointer tree -/

/- The parent of a vertex of the built tree (the root leaf `0` is its own parent). -/
def parB (H : List (List ℕ)) (v : Fin (H.length + 1)) : Fin (H.length + 1) :=
  if (v : ℕ) = 0 then ⟨0, Nat.succ_pos _⟩
  else ⟨parPos H (H.getD ((v : ℕ) - 1) []), Nat.lt_succ_of_le (parPos_le _ _)⟩

/- The level of a vertex of the built tree. -/
def depB {m : ℕ} (H : List (List ℕ)) (𝓗 : Finset (Finset (Fin m))) (v : Fin (H.length + 1)) : ℕ :=
  if (v : ℕ) = 0 then 0 else (supers 𝓗 (finsetOf m (H.getD ((v : ℕ) - 1) []))).card + 1

theorem mem_edges_buildTree {m : ℕ} {l : List (List ℕ)} {x y : ℕ} :
    (x, y) ∈ (buildTree m l).2.1 ↔ ∃ i, ∃ hi : i < (clustersOf l).length, x = i + 1 ∧
      y = parPos (clustersOf l) (clustersOf l)[i] := by
  simp only [List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨S, i⟩, hi, rfl, rfl⟩
    obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨i, hi', rfl, by rw [← he]⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨((clustersOf l)[i], i), List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, rfl, rfl⟩

theorem graph_buildTree {m : ℕ} (l : List (List ℕ)) :
    graph (buildTree m l) = parentGraph (0 : Fin ((clustersOf l).length + 1))
      (parB (clustersOf l)) := by
  have key : ∀ a b : Fin ((clustersOf l).length + 1),
      ((a : ℕ), (b : ℕ)) ∈ (buildTree m l).2.1 ↔ (a ≠ 0 ∧ parB (clustersOf l) a = b) := by
    intro a b
    rw [mem_edges_buildTree]
    constructor
    · rintro ⟨i, hi, ha, hb⟩
      refine ⟨fun h => by simp [h] at ha, Fin.ext ?_⟩
      simp only [parB, ha, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        List.getD_eq_getElem _ _ hi, hb]
    · rintro ⟨ha, rfl⟩
      have ha' : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      refine ⟨(a : ℕ) - 1, by omega, by omega, ?_⟩
      simp only [parB, ha', ↓reduceIte, List.getD_eq_getElem _ _ (show (a : ℕ) - 1 <
        (clustersOf l).length by omega)]
  change Cslib.Complexity.Karp.edgeGraph ((clustersOf l).length + 1) (buildTree m l).2.1 = _
  unfold Cslib.Complexity.Karp.edgeGraph parentGraph
  congr 1
  funext a b
  exact propext (key a b)

section Built

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

theorem depB_parB (v : Fin ((clustersOf l).length + 1)) (hv : v ≠ 0) :
    depB (clustersOf l) (clusterSet U ⟨0, hm⟩) (parB (clustersOf l) v) + 1 =
      depB (clustersOf l) (clusterSet U ⟨0, hm⟩) v := by
  have hv' : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
  have hi : (v : ℕ) - 1 < (clustersOf l).length := by omega
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  obtain ⟨h1, h2⟩ := parPos_spec hl hc hm hi
  simp only [depB, hv', ↓reduceIte, List.getD_eq_getElem _ _ hi]
  by_cases hw : finsetOf m (clustersOf l)[(v : ℕ) - 1] = Finset.univ.erase ⟨0, hm⟩
  · have hp : parB (clustersOf l) v = 0 := by
      apply Fin.ext
      simp only [parB, hv', ↓reduceIte, List.getD_eq_getElem _ _ hi, h1 hw, Fin.val_zero]
    rw [hp]
    simp only [Fin.val_zero, ↓reduceIte, zero_add, hw]
    have : supers (clusterSet U ⟨0, hm⟩) (Finset.univ.erase ⟨0, hm⟩) = ∅ := by
      ext E
      simp only [supers, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hE hlt
      exact not_ssubset_of_subset' (hH.2.1 E hE).2 hlt
    rw [this, Finset.card_empty]
  · obtain ⟨j, hj, hpj, hP⟩ := h2 hw
    have hp : (parB (clustersOf l) v : ℕ) = j + 1 := by
      simp only [parB, hv', ↓reduceIte, List.getD_eq_getElem _ _ hi, hpj]
    simp only [hp, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hj]
    rw [card_supers_parent hP]

theorem isTree_buildTree : (graph (buildTree m l)).IsTree := by
  rw [graph_buildTree]
  exact isTree_parentGraph (depB_parB hl hc hm)

end Built

/-! ### Counting and leaves of the built tree -/

theorem range_flatMap_lt (m n : ℕ) :
    ((List.range n).flatMap fun x => if decide (x < m) then [x] else []) =
      List.range (min n m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases hn : n < m
    · rw [show min (n + 1) m = min n m + 1 by omega, List.range_succ,
        show min n m = n by omega]
      simp [hn]
    · rw [show min (n + 1) m = min n m by omega]
      simp [hn]

theorem posOf_le (H : List (List ℕ)) (S : List ℕ) : posOf H S ≤ H.length := by
  refine foldl_take_one_le fun p hp => ?_
  simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at hp
  obtain ⟨_, hq, -, rfl⟩ := hp
  exact List.snd_lt_of_mem_zipIdx hq

section Built2

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

theorem cl_injective {i j : ℕ} (hi : i < (clustersOf l).length) (hj : j < (clustersOf l).length)
    (h : finsetOf m (clustersOf l)[i] = finsetOf m (clustersOf l)[j]) : i = j := by
  have hcan := canon_clustersOf hl hc hm
  have e := eq_of_finsetOf_eq (hcan _ (List.getElem_mem hi)) (hcan _ (List.getElem_mem hj)) h
  exact ((clustersOf_spec hl hm).2.1.getElem_inj_iff).mp e

open Classical in
theorem card_filter_cl (P : Finset (Fin m) → Prop) :
    (Finset.univ.filter (fun i : Fin (clustersOf l).length =>
      P (finsetOf m (clustersOf l)[i]))).card = ((clusterSet U ⟨0, hm⟩).filter P).card := by
  obtain ⟨-, -, hin, hall⟩ := clustersOf_spec hl hm
  refine Finset.card_bij (fun (i : Fin (clustersOf l).length) _ =>
    finsetOf m (clustersOf l)[(i : ℕ)]) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hin _ (List.getElem_mem _), hi⟩
  · intro i _ j _ he
    exact Fin.ext (cl_injective hl hc hm i.isLt j.isLt he)
  · intro C hC
    simp only [Finset.mem_filter] at hC
    obtain ⟨S, hS, rfl⟩ := hall C hC.1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS
    exact ⟨⟨j, hj⟩, by simpa using hC.2, rfl⟩

theorem parPos_eq_zero_iff {i : ℕ} (hi : i < (clustersOf l).length) :
    parPos (clustersOf l) (clustersOf l)[i] = 0 ↔
      finsetOf m (clustersOf l)[i] = Finset.univ.erase ⟨0, hm⟩ := by
  obtain ⟨h1, h2⟩ := parPos_spec hl hc hm hi
  constructor
  · intro h
    by_contra hn
    obtain ⟨j, -, hj, -⟩ := h2 hn
    omega
  · exact h1

theorem parPos_eq_succ_iff {i j : ℕ} (hi : i < (clustersOf l).length)
    (hj : j < (clustersOf l).length) :
    parPos (clustersOf l) (clustersOf l)[i] = j + 1 ↔
      IsParentC (clusterSet U ⟨0, hm⟩) (finsetOf m (clustersOf l)[i])
        (finsetOf m (clustersOf l)[j]) := by
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  obtain ⟨h1, h2⟩ := parPos_spec hl hc hm hi
  constructor
  · intro h
    by_cases hw : finsetOf m (clustersOf l)[i] = Finset.univ.erase ⟨0, hm⟩
    · rw [h1 hw] at h
      omega
    · obtain ⟨j', hj', hp, hP⟩ := h2 hw
      have : j' = j := by omega
      subst this
      exact hP
  · intro hP
    have hw : finsetOf m (clustersOf l)[i] ≠ Finset.univ.erase ⟨0, hm⟩ := by
      intro e
      rw [e] at hP
      exact not_isParentC_whole hH hP
    obtain ⟨j', hj', hp, hP'⟩ := h2 hw
    rw [hp, cl_injective hl hc hm hj' hj (hP'.unique hP)]

omit hl hc in
open Classical in
theorem card_children (C : Finset (Fin m)) (hC : C ∈ clusterSet U ⟨0, hm⟩) :
    ((clusterSet U ⟨0, hm⟩).filter (fun E => IsParentC (clusterSet U ⟨0, hm⟩) E C)).card =
      if 1 < C.card then 2 else 0 := by
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  split_ifs with h
  · obtain ⟨D₁, h₁, D₂, h₂, hd, hu⟩ := hH.2.2.2.2 C hC h
    rw [children_eq hH hC h₁ h₂ hd hu, Finset.card_pair]
    intro e
    subst e
    obtain ⟨y, hy⟩ := (hH.2.1 D₁ h₁).1
    exact Finset.disjoint_left.mp hd hy hy
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro E hE hP
    have := Finset.card_lt_card hP.2.1
    have := (hH.2.1 E hE).1.card_pos
    omega

end Built2

/-! ### Degrees of the built tree -/

theorem adj_buildTree {m : ℕ} {l : List (List ℕ)} (u w : Fin ((clustersOf l).length + 1)) :
    (graph (buildTree m l)).Adj u w ↔
      (parentGraph (0 : Fin ((clustersOf l).length + 1)) (parB (clustersOf l))).Adj u w := by
  rw [graph_buildTree]

theorem parB_succ {H : List (List ℕ)} (i : Fin H.length) :
    ((parB H i.succ : Fin (H.length + 1)) : ℕ) = parPos H H[(i : ℕ)] := by
  simp [parB]

section Built3

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

open Classical in
theorem degree_buildTree (v : Fin ((clustersOf l).length + 1)) :
    (graph (buildTree m l)).degree v = (if v = 0 then 0 else 1) +
      (Finset.univ.filter (fun i : Fin (clustersOf l).length =>
        parB (clustersOf l) i.succ = v)).card := by
  have hpar := depB_parB hl hc hm
  have h1 : (graph (buildTree m l)).degree v =
      (parentGraph (0 : Fin ((clustersOf l).length + 1)) (parB (clustersOf l))).degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      adj_buildTree]
  rw [h1, degree_parentGraph hpar]
  congr 1
  rw [Fin.univ_succ, Finset.filter_cons, ite_eq_right (by simp)]
  rw [Finset.filter_map, Finset.card_map]
  rfl

theorem degree_buildTree_zero : (graph (buildTree m l)).degree 0 = 1 := by
  classical
  rw [degree_buildTree hl hc hm]
  simp only [↓reduceIte, zero_add]
  have he : ∀ i : Fin (clustersOf l).length, parB (clustersOf l) i.succ = 0 ↔
      finsetOf m (clustersOf l)[(i : ℕ)] = Finset.univ.erase ⟨0, hm⟩ := by
    intro i
    rw [← parPos_eq_zero_iff hl hc hm i.isLt, Fin.ext_iff, parB_succ]
    rfl
  simp only [he]
  have h2 : ((clusterSet U ⟨0, hm⟩).filter (· = Finset.univ.erase ⟨0, hm⟩)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨Finset.univ.erase ⟨0, hm⟩, ?_⟩
    ext C
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl
    exact (isBinaryHierarchy_clusterSet U ⟨0, hm⟩).1
  rw [← h2]
  convert card_filter_cl hl hc hm (· = Finset.univ.erase ⟨0, hm⟩) using 2 <;>
    (ext; simp)

theorem degree_buildTree_succ (j : Fin (clustersOf l).length) :
    (graph (buildTree m l)).degree j.succ =
      1 + if 1 < (finsetOf m (clustersOf l)[(j : ℕ)]).card then 2 else 0 := by
  classical
  rw [degree_buildTree hl hc hm]
  simp only [Fin.succ_ne_zero, ↓reduceIte]
  have he : ∀ i : Fin (clustersOf l).length, parB (clustersOf l) i.succ = j.succ ↔
      IsParentC (clusterSet U ⟨0, hm⟩) (finsetOf m (clustersOf l)[(i : ℕ)])
        (finsetOf m (clustersOf l)[(j : ℕ)]) := by
    intro i
    rw [← parPos_eq_succ_iff hl hc hm i.isLt j.isLt, Fin.ext_iff, parB_succ]
    rfl
  simp only [he]
  rw [← card_children hm _ ((clustersOf_spec hl hm).2.2.1 _ (List.getElem_mem _))]
  congr 1
  convert card_filter_cl hl hc hm (fun E => IsParentC (clusterSet U ⟨0, hm⟩) E
    (finsetOf m (clustersOf l)[(j : ℕ)])) using 2

end Built3

/-! ### The built tree is a phylogenetic tree -/

section Built4

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

theorem singleton_mem_clustersOf (x : Fin m) (hx : (x : ℕ) ≠ 0) :
    [(x : ℕ)] ∈ clustersOf l := by
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  have hxa : x ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m) :=
    Finset.mem_erase.mpr ⟨fun h => hx (by rw [h]), Finset.mem_univ _⟩
  obtain ⟨S, hS, hSe⟩ := (clustersOf_spec hl hm).2.2.2 {x} (hH.2.2.1 x hxa)
  rwa [← eq_singleton_of_finsetOf (canon_clustersOf hl hc hm S hS) hSe]

/- Let `l` list the edge splits of a tree on `m > 0` taxa, each split strictly increasing with
entries below `m`. For a taxon `x ≠ 0`, the cluster `[x]` is at some position `j` of
`clustersOf l`, and `posOf` gives `j + 1`. -/
private theorem exists_posOf_singleton (x : Fin m) (hx : (x : ℕ) ≠ 0) :
    ∃ j, ∃ hj : j < (clustersOf l).length, (clustersOf l)[j] = [(x : ℕ)] ∧
      posOf (clustersOf l) [(x : ℕ)] = j + 1 := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (singleton_mem_clustersOf hl hc hm x hx)
  exact ⟨j, hj, he, by rw [← he, posOf_spec hl hm hj]⟩

omit hm in
theorem m_le_length : m ≤ l.length := by
  have hsub : (Finset.univ.image fun x : Fin m => [(x : ℕ)]) ⊆ l.toFinset := by
    intro S hS
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T, hT, hTe⟩ := (hl {x}).1 (singleton_mem_edgeSplits U x)
    rw [List.mem_toFinset, ← eq_singleton_of_finsetOf (hc T hT) hTe]
    exact hT
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using h)),
    Finset.card_univ, Fintype.card_fin] at h1
  exact h1.trans (List.toFinset_card_le l)

omit hm in
theorem leaves_buildTree : (buildTree m l).2.2 =
    (List.range m).map fun x => if decide (x = 0) then 0 else posOf (clustersOf l) [x] := by
  have := m_le_length hl hc
  dsimp only
  rw [range_flatMap_lt, show min (l.length + 1) m = m by omega]

end Built4

section Built5

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

theorem cl_card_one_iff {j : ℕ} (hj : j < (clustersOf l).length) :
    (finsetOf m (clustersOf l)[j]).card = 1 ↔
      ∃ x : Fin m, (x : ℕ) ≠ 0 ∧ (clustersOf l)[j] = [(x : ℕ)] := by
  have hcan := canon_clustersOf hl hc hm _ (List.getElem_mem hj)
  have h0 := ((clustersOf_spec hl hm).1 _ (List.getElem_mem hj)).2
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    refine ⟨x, fun e => h0 ?_, ?_⟩
    · have : x ∈ finsetOf m (clustersOf l)[j] := hx ▸ Finset.mem_singleton_self x
      rw [← e]
      exact mem_finsetOf.mp this
    · exact eq_singleton_of_finsetOf hcan hx
  · rintro ⟨x, -, he⟩
    rw [he, card_finsetOf (by simp)]
    rfl

theorem dep_contra {i j : Fin (clustersOf l).length}
    (h1 : parB (clustersOf l) i.succ = j.succ) (h2 : parB (clustersOf l) j.succ = i.succ) :
    False := by
  have e1 := depB_parB hl hc hm i.succ (Fin.succ_ne_zero _)
  have e2 := depB_parB hl hc hm j.succ (Fin.succ_ne_zero _)
  rw [h1] at e1
  rw [h2] at e2
  omega

theorem isPhyloTree_buildTree : IsPhyloTree m (buildTree m l) := by
  have hpar := depB_parB hl hc hm
  have hls := leaves_buildTree hl hc
  -- leaves
  have hmemls : ∀ v : ℕ, v ∈ (buildTree m l).2.2 ↔ v = 0 ∨
      ∃ j, ∃ hj : j < (clustersOf l).length, v = j + 1 ∧
        ∃ x : Fin m, (x : ℕ) ≠ 0 ∧ (clustersOf l)[j] = [(x : ℕ)] := by
    intro v
    rw [hls, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [List.mem_range] at hx
      by_cases hx0 : x = 0
      · left
        simp [hx0]
      · right
        obtain ⟨j, hj, he, hp⟩ := exists_posOf_singleton hl hc hm ⟨x, hx⟩ hx0
        exact ⟨j, hj, by simpa [hx0] using hp, ⟨x, hx⟩, hx0, he⟩
    · rintro (rfl | ⟨j, hj, rfl, x, hx0, he⟩)
      · exact ⟨0, List.mem_range.mpr hm, by simp⟩
      · refine ⟨x, List.mem_range.mpr x.isLt, ?_⟩
        simp only [hx0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← he, posOf_spec hl hm hj]
  refine ⟨⟨?_, ?_⟩, isTree_buildTree hl hc hm, ?_, ?_, ?_, ?_, ?_⟩
  · -- the edge list has no repeats
    refine List.Nodup.map_on ?_ ?_
    · rintro ⟨S, i⟩ hp ⟨T, j⟩ hq he
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at he
      obtain ⟨rfl, -⟩ := he
      rw [List.mem_zipIdx_iff_getElem?] at hp hq
      rw [hp] at hq
      simp only [Option.some.injEq] at hq
      rw [hq]
    · exact List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  · intro e he
    obtain ⟨e1, e2⟩ := e
    obtain ⟨i, hi, rfl, rfl⟩ := mem_edges_buildTree.mp he
    have hle := parPos_le (clustersOf l) (clustersOf l)[i]
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun h => ?_,
      fun h => ?_⟩
    · have := hpar (⟨i, hi⟩ : Fin _).succ (Fin.succ_ne_zero _)
      have hp : parB (clustersOf l) (⟨i, hi⟩ : Fin _).succ = (⟨i, hi⟩ : Fin _).succ :=
        Fin.ext (by rw [parB_succ]; simpa using h.symm)
      rw [hp] at this
      omega
    · obtain ⟨j, hj, h1, h2⟩ := mem_edges_buildTree.mp h
      exact dep_contra hl hc hm (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
        (Fin.ext (by rw [parB_succ]; simpa using h1))
        (Fin.ext (by rw [parB_succ]; simpa using h2.symm))
  · rw [hls]
    simp
  · intro v hv
    rcases (hmemls v).1 hv with rfl | ⟨j, hj, rfl, -⟩
    · dsimp only
      omega
    · dsimp only
      omega
  · rw [hls]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy he
    rw [List.mem_range] at hx hy
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · rw [hx0, hy0]
    · obtain ⟨j, hj, -, hp⟩ := exists_posOf_singleton hl hc hm ⟨y, hy⟩ hy0
      simp [hx0, hy0, hp] at he
    · obtain ⟨j, hj, -, hp⟩ := exists_posOf_singleton hl hc hm ⟨x, hx⟩ hx0
      simp [hx0, hy0, hp] at he
    · obtain ⟨j, hj, hje, hp⟩ := exists_posOf_singleton hl hc hm ⟨x, hx⟩ hx0
      obtain ⟨k, hk, hke, hq⟩ := exists_posOf_singleton hl hc hm ⟨y, hy⟩ hy0
      simp only [hx0, hy0, decide_false, Bool.false_eq_true, ↓reduceIte, hp, hq] at he
      obtain rfl : j = k := by omega
      simpa using hje.symm.trans hke
  · intro v
    refine Fin.cases ?_ (fun j => ?_) v
    · rw [degree_buildTree_zero hl hc hm]
      simp only [Fin.val_zero, true_iff]
      exact (hmemls 0).2 (Or.inl rfl)
    · rw [degree_buildTree_succ hl hc hm, Fin.val_succ, hmemls]
      have hne := ((isBinaryHierarchy_clusterSet U ⟨0, hm⟩).2.1 _
        ((clustersOf_spec hl hm).2.2.1 _ (List.getElem_mem j.isLt))).1.card_pos
      constructor
      · intro h
        right
        have h1 : (finsetOf m (clustersOf l)[(j : ℕ)]).card = 1 := by
          split_ifs at h with h' <;> omega
        exact ⟨j, j.isLt, rfl, (cl_card_one_iff hl hc hm j.isLt).1 h1⟩
      · rintro (h | ⟨j', hj', he, hx⟩)
        · omega
        · have : (j : ℕ) = j' := by omega
          subst this
          rw [(cl_card_one_iff hl hc hm j.isLt).2 hx]
          simp
  · intro v hv
    revert hv
    refine Fin.cases ?_ (fun j => ?_) v
    · rw [degree_buildTree_zero hl hc hm]
      simp
    · rw [degree_buildTree_succ hl hc hm]
      split_ifs <;> simp

end Built5

/-! ### The clusters of the built tree -/

section Built6

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

/- The cluster attached to a vertex of the built tree (all taxa at the root leaf). -/
def clV (v : Fin ((clustersOf l).length + 1)) : Finset (Fin m) :=
  Fin.cases Finset.univ (fun i : Fin (clustersOf l).length => finsetOf m (clustersOf l)[(i : ℕ)]) v

omit hl hc hm in
theorem parB_zero : parB (clustersOf l) 0 = 0 := Fin.ext (by simp [parB])

omit hl hc hm in
theorem clV_zero : clV (m := m) (l := l) 0 = Finset.univ := rfl

omit hl hc hm in
theorem clV_succ (i : Fin (clustersOf l).length) :
    clV (m := m) (l := l) i.succ = finsetOf m (clustersOf l)[(i : ℕ)] := rfl

theorem parB_eq_zero_or {i : Fin (clustersOf l).length} :
    (finsetOf m (clustersOf l)[(i : ℕ)] = Finset.univ.erase ⟨0, hm⟩ ∧
        parB (clustersOf l) i.succ = 0) ∨
      ∃ j : Fin (clustersOf l).length, parB (clustersOf l) i.succ = j.succ ∧
        IsParentC (clusterSet U ⟨0, hm⟩) (finsetOf m (clustersOf l)[(i : ℕ)])
          (finsetOf m (clustersOf l)[(j : ℕ)]) := by
  obtain ⟨h1, h2⟩ := parPos_spec hl hc hm i.isLt
  by_cases hw : finsetOf m (clustersOf l)[(i : ℕ)] = Finset.univ.erase ⟨0, hm⟩
  · exact Or.inl ⟨hw, Fin.ext (by rw [parB_succ, h1 hw]; rfl)⟩
  · obtain ⟨j, hj, hp, hP⟩ := h2 hw
    exact Or.inr ⟨⟨j, hj⟩, Fin.ext (by rw [parB_succ, hp]; rfl), hP⟩

theorem clV_mono (v : Fin ((clustersOf l).length + 1)) :
    clV (m := m) v ⊆ clV (parB (clustersOf l) v) := by
  refine Fin.cases ?_ (fun i => ?_) v
  · have h0 : parB (clustersOf l) 0 = 0 := Fin.ext (by simp [parB])
    rw [h0]
  · rcases parB_eq_zero_or hl hc hm (i := i) with ⟨-, hp⟩ | ⟨j, hp, hP⟩
    · rw [hp, clV_zero]
      exact Finset.subset_univ _
    · rw [hp, clV_succ, clV_succ]
      exact hP.2.1.1

theorem iterate_parB_zero (w : Fin ((clustersOf l).length + 1)) :
    (parB (clustersOf l))^[depB (clustersOf l) (clusterSet U ⟨0, hm⟩) w] w = 0 := by
  have hpar := depB_parB hl hc hm
  induction hd : depB (clustersOf l) (clusterSet U ⟨0, hm⟩) w using Nat.strong_induction_on
    generalizing w with
  | _ d ih =>
    by_cases hw : w = 0
    · subst hw
      simp only [depB, Fin.val_zero, ↓reduceIte] at hd
      subst hd
      rfl
    · have := hpar w hw
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      exact ih d' (by omega) _ (by omega)

theorem ancestor_iff {i : Fin (clustersOf l).length} {x : Fin m}
    {w : Fin ((clustersOf l).length + 1)} (hw : clV w = {x}) :
    (∃ k, (parB (clustersOf l))^[k] w = i.succ) ↔ x ∈ finsetOf m (clustersOf l)[(i : ℕ)] := by
  have hpar := depB_parB hl hc hm
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  constructor
  · rintro ⟨k, hk⟩
    have : ∀ k, x ∈ clV (m := m) ((parB (clustersOf l))^[k] w) := by
      intro k
      induction k with
      | zero => simp [hw]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact clV_mono hl hc hm _ ih
    have h := this k
    rwa [hk, clV_succ] at h
  · intro hx
    suffices ∀ d (w : Fin ((clustersOf l).length + 1)),
        depB (clustersOf l) (clusterSet U ⟨0, hm⟩) w = d → w ≠ 0 → x ∈ clV w →
          clV w ⊆ finsetOf m (clustersOf l)[(i : ℕ)] →
          ∃ k, (parB (clustersOf l))^[k] w = i.succ by
      refine this _ w rfl ?_ (by simp [hw]) (by rw [hw]; exact Finset.singleton_subset_iff.mpr hx)
      rintro rfl
      have := Finset.card_eq_one.mpr ⟨x, hw⟩
      rw [clV_zero, Finset.card_univ, Fintype.card_fin] at this
      have hci := (hH.2.1 _ ((clustersOf_spec hl hm).2.2.1 _ (List.getElem_mem i.isLt))).2
      have := Finset.card_le_card hci
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      have := (finsetOf m (clustersOf l)[(i : ℕ)]).card_pos.mpr ⟨x, hx⟩
      omega
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd hw0 hxw hsub
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hw0
      rw [clV_succ] at hxw hsub
      by_cases he : finsetOf m (clustersOf l)[(j : ℕ)] = finsetOf m (clustersOf l)[(i : ℕ)]
      · have := cl_injective hl hc hm j.isLt i.isLt he
        exact ⟨0, by simp [Fin.ext_iff, this]⟩
      · have hlt : finsetOf m (clustersOf l)[(j : ℕ)] ⊂ finsetOf m (clustersOf l)[(i : ℕ)] :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, he⟩
        rcases parB_eq_zero_or hl hc hm (i := j) with ⟨hw, -⟩ | ⟨j', hp, hP⟩
        · exfalso
          rw [hw] at hlt
          exact not_ssubset_of_subset'
            (hH.2.1 _ ((clustersOf_spec hl hm).2.2.1 _ (List.getElem_mem i.isLt))).2 hlt
        · have hsub' : finsetOf m (clustersOf l)[(j' : ℕ)] ⊆
              finsetOf m (clustersOf l)[(i : ℕ)] :=
            hP.2.2 _ ((clustersOf_spec hl hm).2.2.1 _ (List.getElem_mem i.isLt)) hlt
          have hd' := hpar j.succ (Fin.succ_ne_zero _)
          rw [hp] at hd'
          obtain ⟨k, hk⟩ := ih _ (by omega) j'.succ rfl (Fin.succ_ne_zero _)
            (by rw [clV_succ]; exact hP.2.1.1 hxw) (by rw [clV_succ]; exact hsub')
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, hp, hk]⟩

end Built6

section Built7

variable {m : ℕ} {U : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l U) (hc : Canon m l) (hm : 0 < m)
include hl hc hm

/- The vertex of the built tree carrying the leaf of a taxon. -/
noncomputable abbrev labB (x : Fin m) : Fin ((clustersOf l).length + 1) :=
  ((toTree (isPhyloTree_buildTree hl hc hm)).label x).1

theorem labB_val (x : Fin m) :
    ((labB hl hc hm x : Fin ((clustersOf l).length + 1)) : ℕ) =
      if decide ((x : ℕ) = 0) then 0 else posOf (clustersOf l) [(x : ℕ)] := by
  have hls := leaves_buildTree hl hc
  have hx : (x : ℕ) < (buildTree m l).2.2.length := by rw [hls]; simp
  change (buildTree m l).2.2[(x : ℕ)]'hx = _
  rw [List.getElem_of_eq hls]
  simp

theorem labB_zero : labB hl hc hm ⟨0, hm⟩ = 0 := by
  apply Fin.ext
  rw [labB_val]
  simp

theorem clV_labB {x : Fin m} (hx : (x : ℕ) ≠ 0) :
    clV (m := m) (l := l) (labB hl hc hm x) = {x} := by
  obtain ⟨j, hj, hje, hp⟩ := exists_posOf_singleton hl hc hm x hx
  have hv : labB hl hc hm x = (⟨j, hj⟩ : Fin _).succ := by
    apply Fin.ext
    rw [labB_val]
    simpa [hx] using hp
  rw [hv, clV_succ]
  simp only [hje, finsetOf_singleton]

omit hc hm hl in
theorem dist_buildTree (u w : Fin ((clustersOf l).length + 1)) :
    (graph (buildTree m l)).dist u w =
      (parentGraph (0 : Fin ((clustersOf l).length + 1)) (parB (clustersOf l))).dist u w := by
  rw [graph_buildTree]

theorem cluster_buildTree (v : Fin ((clustersOf l).length + 1)) :
    cluster (toTree (isPhyloTree_buildTree hl hc hm)) ⟨0, hm⟩ v =
      Fin.cases (Finset.univ.erase ⟨0, hm⟩)
        (fun i : Fin (clustersOf l).length => finsetOf m (clustersOf l)[(i : ℕ)]) v := by
  have hpar := depB_parB hl hc hm
  have h0 : depB (clustersOf l) (clusterSet U ⟨0, hm⟩) 0 = 0 := by simp [depB]
  ext x
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  change x ≠ ⟨0, hm⟩ ∧ (graph (buildTree m l)).dist (labB hl hc hm ⟨0, hm⟩) v +
      (graph (buildTree m l)).dist v (labB hl hc hm x) =
      (graph (buildTree m l)).dist (labB hl hc hm ⟨0, hm⟩) (labB hl hc hm x) ↔ _
  rw [dist_buildTree, dist_buildTree, dist_buildTree, labB_zero,
    between_root_iff hpar h0 (parB_zero (l := l))]
  refine Fin.cases ?_ (fun i => ?_) v
  · simp only [Fin.cases_zero, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, _, iterate_parB_zero hl hc hm _⟩⟩
  · simp only [Fin.cases_succ]
    by_cases hx : x = ⟨0, hm⟩
    · subst hx
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      intro h
      exact ((clustersOf_spec hl hm).1 _ (List.getElem_mem i.isLt)).2 (mem_finsetOf.mp h)
    · have hx' : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
      rw [ancestor_iff hl hc hm (clV_labB hl hc hm hx')]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem clusterSet_buildTree :
    clusterSet (toTree (isPhyloTree_buildTree hl hc hm)) ⟨0, hm⟩ = clusterSet U ⟨0, hm⟩ := by
  obtain ⟨-, -, hin, hall⟩ := clustersOf_spec hl hm
  have hH := isBinaryHierarchy_clusterSet U ⟨0, hm⟩
  ext C
  constructor
  · intro hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    have hall' : ∀ w : Fin ((clustersOf l).length + 1), Fin.cases (Finset.univ.erase ⟨0, hm⟩)
        (fun i : Fin (clustersOf l).length => finsetOf m (clustersOf l)[(i : ℕ)]) w ∈
          clusterSet U ⟨0, hm⟩ := by
      intro w
      refine Fin.cases ?_ (fun i => ?_) w
      · exact hH.1
      · exact hin _ (List.getElem_mem i.isLt)
    rw [cluster_buildTree hl hc hm v]
    exact hall' v
  · intro hC
    obtain ⟨S, hS, rfl⟩ := hall C hC
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS
    refine Finset.mem_image.mpr ⟨((⟨j, hj⟩ : Fin _).succ : Fin ((clustersOf l).length + 1)),
      Finset.mem_univ _, ?_⟩
    rw [cluster_buildTree hl hc hm]
    rfl

theorem listsSplits_buildTree : ListsSplits l (toTree (isPhyloTree_buildTree hl hc hm)) := by
  have he : edgeSplits (toTree (isPhyloTree_buildTree hl hc hm)) = edgeSplits U := by
    rw [← splitSet_eq_edgeSplits _ ⟨0, hm⟩, ← splitSet_eq_edgeSplits U ⟨0, hm⟩, splitSet,
      splitSet, clusterSet_buildTree hl hc hm]
  intro A
  rw [he]
  exact hl A

end Built7

/-! ### The running time of the building program -/

attribute [local fun_prop] PolyRaw PolyRaw.id PolyRaw.const PolyRaw.comp PolyRaw.pair PolyRaw.fst
  PolyRaw.snd PolyRaw.ite PolyRaw.lt PolyRaw.eqNat PolyRaw.succ PolyRaw.cons
  PolyRaw.append PolyRaw.length PolyRaw.zipIdx PolyRaw.listFlatMap PolyRaw.listMap
  polyRaw_memN polyRaw_memL polyRaw_eqL

theorem polyRaw_subL : PolyRaw (fun p : List ℕ × List ℕ => subL p.1 p.2) := by
  unfold subL
  fun_prop

/- One step of the duplicate removal. -/
def dedupStep (q : List (List ℕ) × List ℕ) : List (List ℕ) :=
  if memL q.2 q.1 then q.1 else q.1 ++ [q.2]

theorem len_foldl_dedupStep (acc : List (List ℕ)) (l : List (List ℕ)) :
    (bitEncode (l.foldl (fun c a => dedupStep (c, a)) acc)).length ≤
      (bitEncode acc).length + (bitEncode l).length := by
  induction l generalizing acc with
  | nil => simp
  | cons S l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    unfold dedupStep
    dsimp only
    split_ifs
    · omega
    · rw [PolyRaw.encode_append, List.length_append, PolyRaw.encode_cons, PolyRaw.encode_nil,
        List.append_nil, length_delimit]
      omega

theorem polyRaw_dedupL : PolyRaw dedupL := by
  have hstep : PolyRaw dedupStep := by
    unfold dedupStep
    fun_prop
  have hfold := PolyRaw.foldl hstep Polynomial.X (fun c l => by
    simp only [Polynomial.eval_X]
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    have := len_foldl_dedupStep c l
    omega)
  exact (PolyRaw.comp (f := fun l : List (List ℕ) => (([] : List (List ℕ)), l))
    (PolyRaw.pair (PolyRaw.const []) PolyRaw.id) hfold).congr fun l => rfl

theorem polyRaw_clustersOf : PolyRaw clustersOf := by
  have hfl : PolyRaw (fun l : List (List ℕ) =>
      l.flatMap fun S => if memN 0 S then ([] : List (List ℕ)) else [S]) := by
    fun_prop
  exact hfl.comp polyRaw_dedupL

attribute [local fun_prop] polyRaw_subL

theorem polyRaw_supersL :
    PolyRaw (fun p : List (List ℕ) × List ℕ => supersL p.1 p.2) :=
  PolyRaw.listFlatMap (h := fun p : List (List ℕ) × List ℕ => p.1.zipIdx)
    (f := fun p q => if subL p.2 q.1 && decide (p.2.length < q.1.length) then [q] else [])
    (by fun_prop)
    (.ite (.boolOp (· && ·) (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

theorem polyRaw_lastIdx :
    PolyRaw (fun B : List (List ℕ × ℕ) => (B.take 1).foldl (fun _ p => p.2 + 1) 0) := by
  have hstep : PolyRaw (fun q : ℕ × (List ℕ × ℕ) => q.2.2 + 1) := by
    fun_prop
  have hfold := PolyRaw.foldl hstep (Polynomial.X + 1) (fun c B => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    induction B generalizing c with
    | nil =>
      simp only [List.foldl_nil, PolyRaw.encode_nil, List.length_nil,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      omega
    | cons p B ih =>
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      rw [PolyRaw.encode_cons, List.length_append, length_delimit, PolyRaw.encode_prod,
        List.length_append, length_delimit]
      simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      have := Nat.size_le_size (Nat.le_succ p.2)
      have h2 : (p.2 + 1).size ≤ p.2.size + 1 := Nat.size_le.mpr (by
        have := Nat.lt_size_self p.2
        rw [pow_succ]
        omega)
      omega)
  exact (PolyRaw.comp (f := fun B : List (List ℕ × ℕ) => (0, B.take 1))
    (PolyRaw.pair (PolyRaw.const 0) polyRaw_take_one) hfold).congr fun B => rfl

/- `polyRaw_lastIdx` after a raw polynomial-time map `B`. -/
private theorem polyRaw_lastIdx_comp {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {B : α → List (List ℕ × ℕ)} (hB : PolyRaw B) :
    PolyRaw (fun a => ((B a).take 1).foldl (fun _ p => p.2 + 1) 0) :=
  hB.comp polyRaw_lastIdx

attribute [local fun_prop] polyRaw_supersL

theorem polyRaw_parPos : PolyRaw (fun p : List (List ℕ) × List ℕ => parPos p.1 p.2) := by
  unfold parPos
  exact polyRaw_lastIdx_comp (by fun_prop)

theorem polyRaw_posOf : PolyRaw (fun p : List (List ℕ) × List ℕ => posOf p.1 p.2) := by
  unfold posOf
  exact polyRaw_lastIdx_comp (by fun_prop)

attribute [local fun_prop] polyRaw_parPos polyRaw_posOf

/- The edge list of the built tree. -/
def edgesB (H : List (List ℕ)) : List (ℕ × ℕ) := H.zipIdx.map fun p => (p.2 + 1, parPos H p.1)

/- The leaf list of the built tree. -/
def leavesB (m : ℕ) (l H : List (List ℕ)) : List ℕ :=
  ((List.range (l.length + 1)).flatMap fun x => if decide (x < m) then [x] else []).map
    fun x => if decide (x = 0) then 0 else posOf H [x]

theorem polyRaw_edgesB : PolyRaw edgesB := by
  unfold edgesB
  fun_prop

theorem polyRaw_leavesB :
    PolyRaw (fun q : ℕ × List (List ℕ) × List (List ℕ) => leavesB q.1 q.2.1 q.2.2) := by
  have hR : PolyRaw (fun q : ℕ × List (List ℕ) × List (List ℕ) => List.range (q.2.1.length + 1)) :=
    PolyRaw.comp (f := fun q : ℕ × List (List ℕ) × List (List ℕ) => ([] : List ℕ) :: q.2.1)
      (by fun_prop) PolyRaw.rangeLength
  unfold leavesB
  fun_prop

theorem buildTree_eq (m : ℕ) (l : List (List ℕ)) :
    buildTree m l = ((clustersOf l).length + 1, edgesB (clustersOf l),
      leavesB m l (clustersOf l)) := rfl

attribute [local fun_prop] polyRaw_clustersOf polyRaw_edgesB polyRaw_leavesB

theorem polyRaw_buildTree : PolyRaw (fun q : ℕ × List (List ℕ) => buildTree q.1 q.2) := by
  have h : PolyRaw (fun q : ℕ × List (List ℕ) => ((clustersOf q.2).length + 1,
      edgesB (clustersOf q.2), leavesB q.1 q.2 (clustersOf q.2))) := by
    fun_prop
  exact h.congr fun q => (buildTree_eq q.1 q.2).symm

end WantedExt.Biology.TBRKernelWanted.Kernel
