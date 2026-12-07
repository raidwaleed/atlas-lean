/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Readability of trees and almost all graphs

Proves the remaining three readability bounds of Chikhi, Medvedev, Milanič and Raskhodnikova,
*On the readability of overlap digraphs*, arXiv:1504.04616 (2015):

* `bipReadability_le_p4Number_of_isTree`: for a tree `bipGraph R` on finite `S` and `P`,
  `bipReadability R ≤ p4Number R` (Theorem 3.1 and Lemma 3.3).
* `tendsto_card_bipReadability_lt_div_log`: for some `c > 0`, the fraction of bipartite relations
  `G : Fin n → Fin n → Prop` with `bipReadability G < c n / log n` tends to `0` (Theorem 4.1).
* `tendsto_card_readability_lt_div_log`: for some `c > 0`, the fraction of digraph relations
  `G : Fin n → Fin n → Prop` with `readability ⟨G⟩ < c n / log n` tends to `0` (Theorem 4.1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

open Filter Topology

universe u

/-! ### Part 1: Readability of trees (`bipReadability_le_p4Number_of_isTree`) -/

private structure RealizesTree {S P α : Type u} (R : S → P → Prop) (w : S → P → ℕ)
    (ls : S → List α) (lp : P → List α) : Prop where
  edge : ∀ s p, R s p → OverlapsBy (ls s) (lp p) (w s p)
  sound : ∀ s p i, OverlapsBy (ls s) (lp p) i → R s p
  left_max : ∀ s, (ls s).length = 0 ∨ ∃ p, R s p ∧ w s p = (ls s).length
  right_max : ∀ p, (lp p).length = 0 ∨ ∃ s, R s p ∧ w s p = (lp p).length

private theorem overlap_index_t {α : Type*} {X Y : List α} {i j : ℕ}
    (h : OverlapsBy X Y i) (hj : j < i) : X[X.length - i + j]? = Y[j]? := by
  have e := congrArg (fun l : List α => l[j]?) h.2.2.2
  simpa only [List.getElem?_drop, List.getElem?_take, ite_eq_left hj] using e

private theorem overlaps_left_short_t {α : Type*} {A X Y : List α} {i : ℕ}
    (hi : i ≤ X.length) : OverlapsBy (A ++ X) Y i ↔ OverlapsBy X Y i := by
  unfold OverlapsBy
  have e : (A ++ X).drop ((A ++ X).length - i) = X.drop (X.length - i) := by
    rw [List.length_append, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1; omega
  rw [e, List.length_append]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨h0, by omega, h2, h3⟩

private theorem overlaps_right_short_t {α : Type*} {X Y B : List α} {i : ℕ}
    (hi : i ≤ Y.length) : OverlapsBy X (Y ++ B) i ↔ OverlapsBy X Y i := by
  unfold OverlapsBy
  have e : (Y ++ B).take i = Y.take i := by
    rw [List.take_append, Nat.sub_eq_zero_of_le hi, List.take_zero, List.append_nil]
  rw [e, List.length_append]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨h0, h1, by omega, h3⟩

private theorem fresh_at_t {α : Type*} (X Y : List α) (c j : ℕ) (hj : j < c) :
    (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl)[Y.length + j]? =
      some (Sum.inr j : α ⊕ ℕ) := by
  rw [List.append_assoc, List.getElem?_append_right (by simp only [List.length_map]; omega),
    List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem fresh_left_t {α : Type*} (X Y Z : List α) {c i : ℕ} (hc : 0 < c) :
    OverlapsBy (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl)
      (Z.map Sum.inl) i ↔ OverlapsBy X Z i := by
  have hl : (Y.map (Sum.inl : α → α ⊕ ℕ) ++ (List.range c).map Sum.inr ++
      X.map Sum.inl).length = Y.length + c + X.length := by simp [Nat.add_assoc]
  by_cases hi : i ≤ X.length
  · rw [overlaps_left_short_t (by simpa using hi), overlapsBy_map_iff Sum.inl_injective]
  · constructor
    · intro h
      have hj : i - X.length - 1 < i := by omega
      have e := overlap_index_t h hj
      rw [hl, show Y.length + c + X.length - i + (i - X.length - 1) =
          Y.length + (c - 1) by have := h.le_left; rw [hl] at this; omega,
        fresh_at_t X Y c (c - 1) (by omega)] at e
      have hm := List.mem_of_getElem? e.symm
      simp at hm
    · intro h
      exact False.elim (hi h.le_left)

private theorem fresh_right_t {α : Type*} (X Y Z : List α) {c i : ℕ} (hc : 0 < c) :
    OverlapsBy (Z.map Sum.inl)
      (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl) i ↔
      OverlapsBy Z Y i := by
  by_cases hi : i ≤ Y.length
  · rw [List.append_assoc, overlaps_right_short_t (by simpa using hi),
      overlapsBy_map_iff Sum.inl_injective]
  · constructor
    · intro h
      have e := overlap_index_t h (show Y.length < i by omega)
      rw [show Y.length = Y.length + 0 by omega, fresh_at_t X Y c 0 hc] at e
      have hm := List.mem_of_getElem? e
      simp at hm
    · intro h
      exact False.elim (hi h.le_right)

private theorem fresh_add_t {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : RealizesTree Q w ls lp) (u : S) (v : P)
    (hnot : ¬ Q u v) (hn : 0 < w u v) (hsum : (ls u).length + (lp v).length < w u v) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      RealizesTree (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  classical
  let c := w u v - (ls u).length - (lp v).length
  have hc : 0 < c := by dsimp [c]; omega
  let T : List (α ⊕ ℕ) := (lp v).map Sum.inl ++ (List.range c).map Sum.inr ++
    (ls u).map Sum.inl
  have hT : T.length = w u v := by
    simp only [T, List.length_append, List.length_map, List.length_range]
    dsimp [c]; omega
  let ls' : S → List (α ⊕ ℕ) := fun s => if s = u then T else (ls s).map Sum.inl
  let lp' : P → List (α ⊕ ℕ) := fun p => if p = v then T else (lp p).map Sum.inl
  refine ⟨α ⊕ ℕ, ls', lp', ?_⟩
  constructor
  · intro s p he
    rcases he with he | ⟨rfl, rfl⟩
    · by_cases hs : s = u
      · subst s
        have hp : p ≠ v := fun e => hnot (e ▸ he)
        simp only [ls', lp', ite_eq_left, ite_eq_right hp]
        exact (fresh_left_t (ls u) (lp v) (lp p) hc).mpr (h.edge u p he)
      · by_cases hp : p = v
        · subst p
          simp only [ls', lp', ite_eq_right hs, ite_eq_left]
          exact (fresh_right_t (ls u) (lp v) (ls s) hc).mpr (h.edge s v he)
        · simp only [ls', lp', ite_eq_right hs, ite_eq_right hp]
          exact (overlapsBy_map_iff Sum.inl_injective).mpr (h.edge s p he)
    · simp only [ls', lp', ite_eq_left]
      refine ⟨hn, by omega, by omega, ?_⟩
      rw [hT, Nat.sub_self, List.drop_zero, ← hT, List.take_length]
  · intro s p i ho
    by_cases hs : s = u
    · subst s
      by_cases hp : p = v
      · subst p; exact Or.inr ⟨rfl, rfl⟩
      · simp only [ls', lp', ite_eq_left, ite_eq_right hp] at ho
        exact Or.inl (h.sound u p i ((fresh_left_t (ls u) (lp v) (lp p) hc).mp ho))
    · by_cases hp : p = v
      · subst p
        simp only [ls', lp', ite_eq_right hs, ite_eq_left] at ho
        exact Or.inl (h.sound s v i ((fresh_right_t (ls u) (lp v) (ls s) hc).mp ho))
      · simp only [ls', lp', ite_eq_right hs, ite_eq_right hp] at ho
        exact Or.inl (h.sound s p i ((overlapsBy_map_iff Sum.inl_injective).mp ho))
  · intro s
    by_cases hs : s = u
    · subst s
      exact Or.inr ⟨v, Or.inr ⟨rfl, rfl⟩, by simp only [ls', ite_eq_left, hT]⟩
    · simp only [ls', ite_eq_right hs, List.length_map]
      rcases h.left_max s with hz | ⟨p, hp, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨p, Or.inl hp, he⟩
  · intro p
    by_cases hp : p = v
    · subst p
      exact Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩, by simp only [lp', ite_eq_left, hT]⟩
    · simp only [lp', ite_eq_right hp, List.length_map]
      rcases h.right_max p with hz | ⟨s, hs, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨s, Or.inl hs, he⟩

private theorem zero_left_add_t {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : RealizesTree Q w ls lp) (u : S) (v : P)
    (hn : 0 < w u v) (hpos : ∀ s p, Q s p → 0 < w s p)
    (hz : (ls u).length = 0) (hv : (lp v).length = w u v)
    (hmax : ∀ s p, Q s p → w s p ≤ w u v)
    (hp4 : SatisfiesP4Rule (fun s p => Q s p ∨ s = u ∧ p = v) w) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      RealizesTree (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  classical
  have hu : ∀ p, ¬ Q u p := by
    intro p he
    have ho := h.edge u p he
    have := ho.le_left; rw [hz] at this; have := ho.pos; omega
  obtain ⟨u', he, hw⟩ : ∃ s, Q s v ∧ w s v = w u v := by
    rcases h.right_max v with h0 | ⟨s, he, hw⟩
    · omega
    · exact ⟨s, he, hw.trans hv⟩
  have hlen : (ls u').length = w u v := by
    have ho := h.edge u' v he
    rcases h.left_max u' with h0 | ⟨p, hp, hlen⟩
    · have := ho.le_left; omega
    · have := hmax u' p hp; have := ho.le_left; omega
  have eqLabel : ls u' = lp v := by
    have ho := (h.edge u' v he).2.2.2
    rw [hlen, hw, Nat.sub_self, List.drop_zero, ← hv, List.take_length] at ho
    exact ho
  let ls' : S → List α := fun s => if s = u then lp v else ls s
  refine ⟨α, ls', lp, ?_⟩
  constructor
  · intro s p he'
    rcases he' with he' | ⟨rfl, rfl⟩
    · have hs : s ≠ u := by rintro rfl; exact hu p he'
      simpa only [ls', ite_eq_right hs] using h.edge s p he'
    · simp only [ls', ite_eq_left]
      refine ⟨hn, by omega, by omega, ?_⟩
      rw [hv, Nat.sub_self, List.drop_zero, ← hv, List.take_length]
  · intro s p i ho
    by_cases hs : s = u
    · subst s
      simp only [ls', ite_eq_left] at ho
      rw [← eqLabel] at ho
      have hep := h.sound u' p i ho
      have hp : p = v := by
        by_contra hp
        have hnot : ¬ (Q u p ∨ u = u ∧ p = v) := by
          rintro (he' | ⟨_, he'⟩)
          · exact hu p he'
          · exact hp he'
        have hh := hp4 u' u p v (Or.inl hep) (Or.inl he) (Or.inr ⟨rfl, rfl⟩) hnot
          (max_le (by rw [hw]; exact hmax u' p hep) (by rw [hw]))
        have hpos' := hpos u' p hep
        omega
      subst p; exact Or.inr ⟨rfl, rfl⟩
    · simp only [ls', ite_eq_right hs] at ho
      exact Or.inl (h.sound s p i ho)
  · intro s
    by_cases hs : s = u
    · subst s; exact Or.inr ⟨v, Or.inr ⟨rfl, rfl⟩, by simp only [ls', ite_eq_left, hv]⟩
    · simp only [ls', ite_eq_right hs]
      rcases h.left_max s with h0 | ⟨p, he', hw'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨p, Or.inl he', hw'⟩
  · intro p
    rcases h.right_max p with h0 | ⟨s, he', hw'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s, Or.inl he', hw'⟩

private theorem overlap_reverse_t {α : Type*} {X Y : List α} {i : ℕ} :
    OverlapsBy Y.reverse X.reverse i ↔ OverlapsBy X Y i := by
  unfold OverlapsBy
  simp only [List.length_reverse, List.drop_reverse, List.take_reverse]
  by_cases hi : i ≤ Y.length
  · rw [Nat.sub_sub_self hi, List.reverse_inj]; tauto
  · constructor
    · rintro ⟨_, h1, _, _⟩; exact False.elim (hi h1)
    · rintro ⟨_, _, h2, _⟩; exact False.elim (hi h2)

private theorem transpose_realizes_t {S P α : Type u} {R : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : RealizesTree R w ls lp) :
    RealizesTree (fun p s => R s p) (fun p s => w s p)
      (fun p => (lp p).reverse) (fun s => (ls s).reverse) := by
  constructor
  · intro p s he; exact overlap_reverse_t.mpr (h.edge s p he)
  · intro p s i ho; exact h.sound s p i (overlap_reverse_t.mp ho)
  · simpa only [List.length_reverse] using h.right_max
  · simpa only [List.length_reverse] using h.left_max

private theorem transpose_p4 {S P : Type*} {R : S → P → Prop} {w : S → P → ℕ}
    (h : SatisfiesP4Rule R w) :
    SatisfiesP4Rule (fun p s => R s p) (fun p s => w s p) := by
  intro p p' s s' h1 h2 h3 h4 hm
  simpa only [Nat.add_comm] using h s' s p' p h3 h2 h1 h4 (by simpa only [max_comm] using hm)

private theorem bipGraph_adj_iff {S P : Type*} (R : S → P → Prop) :
    (∀ s p, (bipGraph R).Adj (Sum.inl s) (Sum.inr p) ↔ R s p) ∧
    (∀ s s', ¬ (bipGraph R).Adj (Sum.inl s) (Sum.inl s')) ∧
    (∀ p p', ¬ (bipGraph R).Adj (Sum.inr p) (Sum.inr p')) := by
  refine ⟨fun s p => ?_, fun s s' => ?_, fun p p' => ?_⟩
  · simp [bipGraph, bipAdj]
  · simp [bipGraph, bipAdj]
  · simp [bipGraph, bipAdj]

private theorem isC4Free_of_isAcyclic {S P : Type*} {R : S → P → Prop}
    (hA : (bipGraph R).IsAcyclic) : IsC4Free R := by
  intro u u' v v' hu hv h1 h2 h3 h4
  have hadj := (bipGraph_adj_iff R).1
  let w : (bipGraph R).Walk (Sum.inl u) (Sum.inl u) :=
    SimpleGraph.Walk.cons ((hadj u v).mpr h1)
      (SimpleGraph.Walk.cons (((hadj u' v).mpr h3).symm)
        (SimpleGraph.Walk.cons ((hadj u' v').mpr h4)
          (SimpleGraph.Walk.cons (((hadj u v').mpr h2).symm) SimpleGraph.Walk.nil)))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [w, hu, hv, hu.symm]⟩, by simp [w], ?_⟩
    simp [w, hv, hu.symm]
  exact hA w hcyc

private theorem not_reachable_of_acyclic_insert {S P : Type*} {Q : S → P → Prop}
    (u : S) (v : P) (hnot : ¬ Q u v)
    (hA : (bipGraph (fun s p => Q s p ∨ s = u ∧ p = v)).IsAcyclic) :
    ¬ (bipGraph Q).Reachable (Sum.inl u) (Sum.inr v) := by
  intro hr
  let Q' : S → P → Prop := fun s p => Q s p ∨ s = u ∧ p = v
  have hle : bipGraph Q ≤ bipGraph Q' := by
    intro x y hxy
    rcases x with s | p <;> rcases y with s' | p'
    · exact False.elim ((bipGraph_adj_iff Q).2.1 s s' hxy)
    · exact ((bipGraph_adj_iff Q').1 s p').mpr (Or.inl (((bipGraph_adj_iff Q).1 s p').mp hxy))
    · exact (((bipGraph_adj_iff Q').1 s' p).mpr
        (Or.inl (((bipGraph_adj_iff Q).1 s' p).mp hxy.symm))).symm
    · exact False.elim ((bipGraph_adj_iff Q).2.2 p p' hxy)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let p' : (bipGraph Q').Walk (Sum.inl u) (Sum.inr v) := p.mapLe hle
  have hp' : p'.IsPath := hp.mapLe hle
  have huv : (bipGraph Q').Adj (Sum.inr v) (Sum.inl u) :=
    (((bipGraph_adj_iff Q').1 u v).mpr (Or.inr ⟨rfl, rfl⟩)).symm
  have hnotmem : s(Sum.inr v, Sum.inl u) ∉ p'.edges := by
    intro hmem
    have hedges : p'.edges = p.edges := by
      simp [p', SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map]
    rw [hedges] at hmem
    have hadjQ : (bipGraph Q).Adj (Sum.inr v) (Sum.inl u) := p.adj_of_mem_edges hmem
    exact hnot (((bipGraph_adj_iff Q).1 u v).mp hadjQ.symm)
  have hcyc : (SimpleGraph.Walk.cons huv p').IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [SimpleGraph.Walk.edges_cons, hnotmem, hp'.edges_nodup]⟩, by simp, ?_⟩
    simpa [SimpleGraph.Walk.support_cons] using hp'.support_nodup
  exact hA (SimpleGraph.Walk.cons huv p') hcyc

private theorem concat_add_t {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : RealizesTree Q w ls lp) (u : S) (v : P)
    (hnot : ¬ Q u v) (hA : (bipGraph (fun s p => Q s p ∨ s = u ∧ p = v)).IsAcyclic)
    (hu_pos : 0 < (ls u).length) (hv_pos : 0 < (lp v).length)
    (hsum : (ls u).length + (lp v).length = w u v) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      RealizesTree (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  classical
  let inComp : S ⊕ P → Bool := fun x => decide ((bipGraph Q).Reachable (Sum.inl u) x)
  have hu_c : inComp (Sum.inl u) = true := by
    simp [inComp]
  have hv_c : inComp (Sum.inr v) = false := by
    simp [inComp, not_reachable_of_acyclic_insert u v hnot hA]
  have hedge_c : ∀ s p, Q s p → inComp (Sum.inl s) = inComp (Sum.inr p) := by
    intro s p hsp
    have hadj : (bipGraph Q).Adj (Sum.inl s) (Sum.inr p) :=
      ((bipGraph_adj_iff Q).1 s p).mpr hsp
    have hiff : (bipGraph Q).Reachable (Sum.inl u) (Sum.inl s) ↔
        (bipGraph Q).Reachable (Sum.inl u) (Sum.inr p) :=
      ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
    simp [inComp, hiff]
  let ls_t : S → List (Bool × α) := fun s => (ls s).map (fun a => (inComp (Sum.inl s), a))
  let lp_t : P → List (Bool × α) := fun p => (lp p).map (fun a => (inComp (Sum.inr p), a))
  have hfst_ls : ∀ s (k : ℕ) (x : Bool × α), (ls_t s)[k]? = some x → x.1 = inComp (Sum.inl s) := by
    intro s k x hx
    have hm := List.mem_of_getElem? hx
    simp only [ls_t, List.mem_map] at hm
    obtain ⟨_, _, rfl⟩ := hm; rfl
  have hfst_lp : ∀ p (k : ℕ) (x : Bool × α), (lp_t p)[k]? = some x → x.1 = inComp (Sum.inr p) := by
    intro p k x hx
    have hm := List.mem_of_getElem? hx
    simp only [lp_t, List.mem_map] at hm
    obtain ⟨_, _, rfl⟩ := hm; rfl
  let T : List (Bool × α) := lp_t v ++ ls_t u
  have hT : T.length = w u v := by
    simp only [T, ls_t, lp_t, List.length_append, List.length_map]; omega
  let ls' : S → List (Bool × α) := fun s => if s = u then T else ls_t s
  let lp' : P → List (Bool × α) := fun p => if p = v then T else lp_t p
  refine ⟨Bool × α, ls', lp', ?_⟩
  constructor
  · intro s p he
    rcases he with he | ⟨rfl, rfl⟩
    · have hc := hedge_c s p he
      have hmap : OverlapsBy (ls_t s) (lp_t p) (w s p) := by
        dsimp only [ls_t, lp_t]
        rw [hc]
        exact (overlapsBy_map_iff (fun _ _ h => (Prod.mk.inj h).2)).mpr (h.edge s p he)
      by_cases hs : s = u
      · subst s
        have hp : p ≠ v := fun e => hnot (e ▸ he)
        simp only [ls', lp', ite_eq_left, ite_eq_right hp]
        exact (overlaps_left_short_t (by simpa [ls_t] using (h.edge u p he).le_left)).mpr hmap
      · by_cases hp : p = v
        · subst p
          simp only [ls', lp', ite_eq_right hs, ite_eq_left]
          exact (overlaps_right_short_t (by simpa [lp_t] using (h.edge s v he).le_right)).mpr hmap
        · simp only [ls', lp', ite_eq_right hs, ite_eq_right hp]
          exact hmap
    · simp only [ls', lp', ite_eq_left]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hT, Nat.sub_self, List.drop_zero, ← hT, List.take_length]
  · intro s p i ho
    by_cases hs : s = u
    · subst s
      by_cases hp : p = v
      · subst p; exact Or.inr ⟨rfl, rfl⟩
      · simp only [ls', lp', ite_eq_left, ite_eq_right hp] at ho
        have hp_c : inComp (Sum.inr p) = true := by
          have hj : i - 1 < i := by have := ho.pos; omega
          have e := overlap_index_t ho hj
          have hpos_i := ho.pos
          have hle_l := ho.le_left
          have hle_r := ho.le_right
          have hTlen : T.length = (lp_t v).length + (ls_t u).length := List.length_append
          have hidx : T.length - i + (i - 1) = (lp_t v).length + ((ls_t u).length - 1) := by
            have : 0 < (ls_t u).length := by simpa [ls_t] using hu_pos
            omega
          rw [hidx] at e
          have eL : T[(lp_t v).length + ((ls_t u).length - 1)]? =
              (ls_t u)[(ls_t u).length - 1]? := by
            dsimp only [T]
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          rw [eL] at e
          have hlt_u : (ls_t u).length - 1 < (ls_t u).length := by simp [ls_t]; omega
          have hx := List.getElem?_eq_getElem hlt_u
          have h1 := hfst_ls u ((ls_t u).length - 1) _ hx
          have h2 := hfst_lp p (i - 1) _ (e.symm.trans hx)
          rw [← h2, h1, hu_c]
        have hi : i ≤ (ls_t u).length := by
          by_contra hgt
          push Not at hgt
          have hj : i - (ls_t u).length - 1 < i := by omega
          have e := overlap_index_t ho hj
          have hle_l := ho.le_left
          have hTlen : T.length = (lp_t v).length + (ls_t u).length := List.length_append
          have hidx : T.length - i + (i - (ls_t u).length - 1) = (lp_t v).length - 1 := by omega
          rw [hidx] at e
          have eL : T[(lp_t v).length - 1]? = (lp_t v)[(lp_t v).length - 1]? := by
            dsimp only [T]
            rw [List.getElem?_append_left (by simp [lp_t]; omega)]
          rw [eL] at e
          have hlt_v : (lp_t v).length - 1 < (lp_t v).length := by simp [lp_t]; omega
          have hx := List.getElem?_eq_getElem hlt_v
          have h1 := hfst_lp v ((lp_t v).length - 1) _ hx
          have h2 := hfst_lp p (i - (ls_t u).length - 1) _ (e.symm.trans hx)
          rw [hv_c] at h1; rw [hp_c] at h2; exact Bool.false_ne_true (h1.symm.trans h2)
        have ho' := (overlaps_left_short_t hi).mp ho
        dsimp only [ls_t, lp_t] at ho'
        rw [hu_c, hp_c] at ho'
        exact Or.inl (h.sound u p i
          ((overlapsBy_map_iff (fun _ _ h => (Prod.mk.inj h).2)).mp ho'))
    · by_cases hp : p = v
      · subst p
        simp only [ls', lp', ite_eq_right hs, ite_eq_left] at ho
        have hs_c : inComp (Sum.inl s) = false := by
          have e := overlap_index_t ho ho.pos
          have eR : T[0]? = (lp_t v)[0]? := by
            dsimp only [T]; rw [List.getElem?_append_left (by simp [lp_t]; omega)]
          rw [eR] at e
          have hlt_v0 : 0 < (lp_t v).length := by simp [lp_t]; omega
          have hx := List.getElem?_eq_getElem hlt_v0
          have h1 := hfst_ls s ((ls_t s).length - i + 0) _ (e.trans hx)
          have h2 := hfst_lp v 0 _ hx
          rw [← h1, h2, hv_c]
        have hi : i ≤ (lp_t v).length := by
          by_contra hgt
          push Not at hgt
          have e := overlap_index_t ho hgt
          have eR : T[(lp_t v).length]? = (ls_t u)[0]? := by
            dsimp only [T]; rw [List.getElem?_append_right le_rfl, Nat.sub_self]
          rw [eR] at e
          have hlt_u0 : 0 < (ls_t u).length := by simp [ls_t]; omega
          have hx := List.getElem?_eq_getElem hlt_u0
          have h1 := hfst_ls s ((ls_t s).length - i + (lp_t v).length) _ (e.trans hx)
          have h2 := hfst_ls u 0 _ hx
          rw [hs_c] at h1; rw [hu_c] at h2; exact Bool.false_ne_true (h1.symm.trans h2)
        have ho' := (overlaps_right_short_t hi).mp ho
        dsimp only [ls_t, lp_t] at ho'
        rw [hs_c, hv_c] at ho'
        exact Or.inl (h.sound s v i
          ((overlapsBy_map_iff (fun _ _ h => (Prod.mk.inj h).2)).mp ho'))
      · simp only [ls', lp', ite_eq_right hs, ite_eq_right hp] at ho
        have hce : inComp (Sum.inl s) = inComp (Sum.inr p) := by
          have e := overlap_index_t ho ho.pos
          have hlt_p0 : 0 < (lp_t p).length := by have := ho.pos; have := ho.le_right; omega
          have hx := List.getElem?_eq_getElem hlt_p0
          have h1 := hfst_ls s ((ls_t s).length - i + 0) _ (e.trans hx)
          have h2 := hfst_lp p 0 _ hx
          exact h1.symm.trans h2
        dsimp only [ls_t, lp_t] at ho
        rw [hce] at ho
        exact Or.inl (h.sound s p i
          ((overlapsBy_map_iff (fun _ _ h => (Prod.mk.inj h).2)).mp ho))
  · intro s
    by_cases hs : s = u
    · subst s; exact Or.inr ⟨v, Or.inr ⟨rfl, rfl⟩, by simp only [ls', ite_eq_left, hT]⟩
    · simp only [ls', ls_t, ite_eq_right hs, List.length_map]
      rcases h.left_max s with hz | ⟨p, hp, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨p, Or.inl hp, he⟩
  · intro p
    by_cases hp : p = v
    · subst p; exact Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩, by simp only [lp', ite_eq_left, hT]⟩
    · simp only [lp', lp_t, ite_eq_right hp, List.length_map]
      rcases h.right_max p with hz | ⟨s, hs, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨s, Or.inl hs, he⟩

private theorem add_labels_t {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : RealizesTree Q w ls lp) (u : S) (v : P)
    (hnot : ¬ Q u v) (hn : 0 < w u v) (hpos : ∀ s p, Q s p → 0 < w s p)
    (hmax : ∀ s p, Q s p → w s p ≤ w u v)
    (hA : (bipGraph (fun s p => Q s p ∨ s = u ∧ p = v)).IsAcyclic)
    (hp4 : SatisfiesP4Rule (fun s p => Q s p ∨ s = u ∧ p = v) w) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      RealizesTree (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  have ha : (ls u).length ≤ w u v := by
    rcases h.left_max u with hz | ⟨p, he, hw⟩
    · omega
    · rw [← hw]; exact hmax u p he
  have hb : (lp v).length ≤ w u v := by
    rcases h.right_max v with hz | ⟨s, he, hw⟩
    · omega
    · rw [← hw]; exact hmax s v he
  by_cases hsum : (ls u).length + (lp v).length < w u v
  · exact fresh_add_t h u v hnot hn hsum
  · by_cases hzu : (ls u).length = 0
    · exact zero_left_add_t h u v hn hpos hzu (by omega) hmax hp4
    · by_cases hzv : (lp v).length = 0
      · obtain ⟨β, a, b, hr⟩ := zero_left_add_t (transpose_realizes_t h) v u hn
          (fun p s he => hpos s p he)
          (by simpa only [List.length_reverse] using hzv)
          (by simp only [List.length_reverse]; omega)
          (fun p s he => hmax s p he)
          (by simpa only [and_comm] using transpose_p4 hp4)
        exact ⟨β, (fun s => (b s).reverse), (fun p => (a p).reverse),
          by simpa only [and_comm] using transpose_realizes_t hr⟩
      · obtain ⟨p, hep, hwp⟩ := (h.left_max u).resolve_left hzu
        obtain ⟨s, hes, hws⟩ := (h.right_max v).resolve_left hzv
        have hs : u ≠ s := by rintro rfl; exact hnot hes
        have hp : p ≠ v := by rintro rfl; exact hnot hep
        have hC := isC4Free_of_isAcyclic hA
        have hmissing : ¬ (Q s p ∨ s = u ∧ p = v) := by
          intro he
          exact hC u s p v hs hp (Or.inl hep) (Or.inr ⟨rfl, rfl⟩) he (Or.inl hes)
        have hh := hp4 u s p v (Or.inl hep) (Or.inr ⟨rfl, rfl⟩) (Or.inl hes)
          hmissing (max_le (hmax u p hep) (hmax s v hes))
        exact concat_add_t h u v hnot hA (by omega) (by omega) (by omega)

private theorem p4_restrict {S P : Type*} {R Q : S → P → Prop} {w : S → P → ℕ}
    (hC : IsC4Free R) (h : SatisfiesP4Rule R w) (hQ : ∀ s p, Q s p → R s p) :
    SatisfiesP4Rule Q w := by
  intro s s' p p' h1 h2 h3 h4 hm
  have hs : s ≠ s' := by rintro rfl; exact h4 h1
  have hp : p ≠ p' := by rintro rfl; exact h4 h3
  exact h s s' p p' (hQ s p h1) (hQ s p' h2) (hQ s' p' h3)
    (fun he => hC s s' p p' hs hp (hQ s p h1) (hQ s p' h2) he (hQ s' p' h3)) hm

private theorem isAcyclic_sub {S P : Type*} {R Q : S → P → Prop}
    (hA : (bipGraph R).IsAcyclic) (hQ : ∀ s p, Q s p → R s p) :
    (bipGraph Q).IsAcyclic := by
  have hle : bipGraph Q ≤ bipGraph R := by
    intro x y hxy
    rcases x with s | p <;> rcases y with s' | p'
    · exact False.elim ((bipGraph_adj_iff Q).2.1 s s' hxy)
    · exact ((bipGraph_adj_iff R).1 s p').mpr (hQ s p' (((bipGraph_adj_iff Q).1 s p').mp hxy))
    · exact (((bipGraph_adj_iff R).1 s' p).mpr
        (hQ s' p (((bipGraph_adj_iff Q).1 s' p).mp hxy.symm))).symm
    · exact False.elim ((bipGraph_adj_iff Q).2.2 p p' hxy)
  exact hA.anti hle

private theorem exists_labels_finset_t {S P : Type u} (E : Finset (S × P))
    (w : S → P → ℕ) (hpos : ∀ e ∈ E, 0 < w e.1 e.2)
    (hA : (bipGraph (fun s p => (s, p) ∈ E)).IsAcyclic)
    (hp4 : SatisfiesP4Rule (fun s p => (s, p) ∈ E) w) :
    ∃ (α : Type u) (ls : S → List α) (lp : P → List α),
      RealizesTree (fun s p => (s, p) ∈ E) w ls lp := by
  classical
  revert hpos hA hp4
  refine Finset.strongInductionOn E ?_
  intro E ih hpos hA hp4
  by_cases hne : E.Nonempty
  · obtain ⟨⟨u, v⟩, he, hm⟩ := Finset.exists_max_image E (fun e => w e.1 e.2) hne
    let Q : S → P → Prop := fun s p => (s, p) ∈ E.erase (u, v)
    have hsub : ∀ s p, Q s p → (s, p) ∈ E := fun s p h => Finset.mem_of_mem_erase h
    obtain ⟨α, ls, lp, hl⟩ := ih (E.erase (u, v)) (Finset.erase_ssubset he)
      (fun e h => hpos e (Finset.mem_of_mem_erase h)) (isAcyclic_sub hA hsub)
      (p4_restrict (isC4Free_of_isAcyclic hA) hp4 hsub)
    have hN : (fun s p => Q s p ∨ s = u ∧ p = v) = (fun s p => (s, p) ∈ E) := by
      funext s p; apply propext
      constructor
      · rintro (h | ⟨rfl, rfl⟩)
        · exact hsub s p h
        · exact he
      · intro h
        by_cases heq : (s, p) = (u, v)
        · exact Or.inr (Prod.mk.inj heq)
        · exact Or.inl (Finset.mem_erase.mpr ⟨heq, h⟩)
    obtain ⟨β, ls', lp', hl'⟩ := add_labels_t hl u v (by simp) (hpos (u, v) he)
      (fun s p h => hpos (s, p) (hsub s p h))
      (fun s p h => hm (s, p) (hsub s p h)) (by rw [hN]; exact hA) (by rw [hN]; exact hp4)
    exact ⟨β, ls', lp', by rwa [hN] at hl'⟩
  · have hE : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst E
    refine ⟨S ⊕ P, (fun _ => []), (fun _ => []), ?_⟩
    constructor
    · intro s p he; simp at he
    · intro s p i ho; have := ho.pos; have := ho.le_left; simp at this; omega
    · intro s; exact Or.inl rfl
    · intro p; exact Or.inl rfl

private theorem pad_overlaps_t {α : Type*} (X Y : List α) {k i : ℕ}
    (hX : X.length ≤ k) (hY : Y.length ≤ k) :
    OverlapsBy (List.replicate (k - X.length) (Sum.inr 0 : α ⊕ ℕ) ++ X.map Sum.inl)
      (Y.map Sum.inl ++ List.replicate (k - Y.length) (Sum.inr 1)) i ↔ OverlapsBy X Y i := by
  have hLX : (List.replicate (k - X.length) (Sum.inr 0 : α ⊕ ℕ) ++
      X.map Sum.inl).length = k := by simp; omega
  have hLY : (Y.map (Sum.inl : α → α ⊕ ℕ) ++
      List.replicate (k - Y.length) (Sum.inr 1)).length = k := by simp; omega
  constructor
  · intro ho
    have hiX : i ≤ X.length := by
      by_contra hiX
      have e := overlap_index_t ho ho.pos
      have hi := ho.le_left; rw [hLX] at hi
      rw [hLX, Nat.add_zero, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate, ite_eq_left (by omega)] at e
      have hm := List.mem_of_getElem? e.symm
      simp at hm
    have hiY : i ≤ Y.length := by
      by_contra hiY
      have e := overlap_index_t ho (show i - 1 < i by have := ho.pos; omega)
      have hi := ho.le_right; rw [hLY] at hi
      rw [List.getElem?_append_right (l₁ := Y.map (Sum.inl : α → α ⊕ ℕ))
        (by simp only [List.length_map]; omega),
        List.length_map, List.getElem?_replicate, ite_eq_left (by omega)] at e
      have hm := List.mem_of_getElem? e
      simp at hm
    rw [overlaps_left_short_t (by simpa only [List.length_map] using hiX),
      overlaps_right_short_t (by simpa only [List.length_map] using hiY),
      overlapsBy_map_iff Sum.inl_injective] at ho
    exact ho
  · intro ho
    exact (overlaps_left_short_t (by simpa only [List.length_map] using ho.le_left)).mpr
      ((overlaps_right_short_t (by simpa only [List.length_map] using ho.le_right)).mpr
        ((overlapsBy_map_iff Sum.inl_injective).mpr ho))

/-- **Readability of trees: the upper bound.**
Let `S` and `P` be finite and let `R : S → P → Prop` be such that `bipGraph R` is a tree.
Then `bipReadability R ≤ p4Number R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.1 and Lemma 3.3. -/
public theorem bipReadability_le_p4Number_of_isTree {S P : Type u} [Finite S]
    [Finite P] (R : S → P → Prop) (hT : (bipGraph R).IsTree) :
    bipReadability R ≤ p4Number R := by
  classical
  obtain ⟨α₀, ls₀, lp₀, h₀⟩ := bipReadability_spec R
  have hne : Set.Nonempty {k | ∃ w, IsDecomposition R w k ∧ SatisfiesP4Rule R w} :=
    ⟨bipReadability R, _, (isHUBDecomposition_ovDecomposition h₀).1,
      satisfiesP4Rule_ovDecomposition h₀⟩
  obtain ⟨w, hdec, hp4⟩ := Nat.sInf_mem hne
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite P
  let E := Finset.univ.filter (fun e : S × P => R e.1 e.2)
  have hE : ∀ s p, (s, p) ∈ E ↔ R s p := by intro s p; simp [E]
  obtain ⟨α, ls, lp, h⟩ := exists_labels_finset_t E w
    (fun e he => (hdec e.1 e.2 ((hE e.1 e.2).mp he)).1)
    (by simpa only [hE] using hT.isAcyclic) (by simpa only [hE] using hp4)
  set k := p4Number R
  have hs : ∀ s, (ls s).length ≤ k := by
    intro s
    rcases h.left_max s with hz | ⟨p, he, hw⟩
    · omega
    · rw [← hw]; exact (hdec s p ((hE s p).mp he)).2
  have hp : ∀ p, (lp p).length ≤ k := by
    intro p
    rcases h.right_max p with hz | ⟨s, he, hw⟩
    · omega
    · rw [← hw]; exact (hdec s p ((hE s p).mp he)).2
  let ls' : S → List (α ⊕ ℕ) := fun s => List.replicate (k - (ls s).length) (Sum.inr 0) ++
    (ls s).map Sum.inl
  let lp' : P → List (α ⊕ ℕ) := fun p => (lp p).map Sum.inl ++
    List.replicate (k - (lp p).length) (Sum.inr 1)
  refine bipReadability_le (β := α ⊕ ℕ) (ℓs := ls') (ℓp := lp') (r := k) ⟨?_, ?_, ?_⟩
  · intro s; simp only [ls', List.length_append, List.length_replicate, List.length_map]
    have := hs s; omega
  · intro p; simp only [lp', List.length_append, List.length_replicate, List.length_map]
    have := hp p; omega
  · intro s p
    rw [ov_pos_iff]
    constructor
    · intro he
      exact ⟨w s p, (pad_overlaps_t (ls s) (lp p) (hs s) (hp p)).mpr
        (h.edge s p ((hE s p).mpr he))⟩
    · rintro ⟨i, ho⟩
      exact (hE s p).mp (h.sound s p i ((pad_overlaps_t (ls s) (lp p) (hs s) (hp p)).mp ho))

/-! ### Part 2: Almost all bipartite graphs and digraphs have large readability -/

private theorem overlapsBy_attach_map_iff {α β : Type*} {P : α → Prop}
    (f : {a : α // P a} → β) (hf : Function.Injective f)
    (l₁ l₂ : List α) (h₁ : ∀ a ∈ l₁, P a) (h₂ : ∀ a ∈ l₂, P a) (i : ℕ) :
    OverlapsBy (l₁.attach.map fun x => f ⟨x.1, h₁ x.1 x.2⟩)
      (l₂.attach.map fun x => f ⟨x.1, h₂ x.1 x.2⟩) i ↔ OverlapsBy l₁ l₂ i := by
  have hlen1 : (l₁.attach.map fun x => f ⟨x.1, h₁ x.1 x.2⟩).length = l₁.length := by simp
  have hlen2 : (l₂.attach.map fun x => f ⟨x.1, h₂ x.1 x.2⟩).length = l₂.length := by simp
  have hget : ∀ (l : List α) (hl : ∀ a ∈ l, P a) (j : ℕ) (hj : j < l.length),
      (l.attach.map fun x => f ⟨x.1, hl x.1 x.2⟩)[j]? =
        some (f ⟨l[j], hl l[j] (List.getElem_mem hj)⟩) := by
    intro l hl j hj
    rw [List.getElem?_eq_getElem (by simpa only [List.length_map, List.length_attach] using hj)]
    simp
  constructor
  · intro hi
    refine ⟨hi.pos, by have := hi.le_left; rwa [hlen1] at this,
      by have := hi.le_right; rwa [hlen2] at this, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < i
    · have e := overlap_index_t hi hj
      rw [List.getElem?_drop, List.getElem?_take, ite_eq_left hj]
      have hlt1 : l₁.length - i + j < l₁.length := by have := hi.le_left; rw [hlen1] at this; omega
      have hlt2 : j < l₂.length := by have := hi.le_right; rw [hlen2] at this; omega
      rw [hlen1, hget l₁ h₁ _ hlt1, hget l₂ h₂ _ hlt2] at e
      have hval := congrArg Subtype.val (hf (Option.some.inj e))
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
      exact congrArg some hval
    · rw [List.getElem?_eq_none, List.getElem?_eq_none]
      · simp; omega
      · simp; have := hi.le_left; rw [hlen1] at this; omega
  · intro hi
    refine ⟨hi.pos, by rw [hlen1]; exact hi.le_left, by rw [hlen2]; exact hi.le_right, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < i
    · have e := overlap_index_t hi hj
      rw [List.getElem?_drop, List.getElem?_take, ite_eq_left hj, hlen1]
      have hlt1 : l₁.length - i + j < l₁.length := by have := hi.le_left; omega
      have hlt2 : j < l₂.length := by have := hi.le_right; omega
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at e
      rw [hget l₁ h₁ _ hlt1, hget l₂ h₂ _ hlt2]
      congr 2; exact Subtype.ext (Option.some.inj e)
    · rw [List.getElem?_eq_none, List.getElem?_eq_none]
      · simp; omega
      · simp [hlen1]; have := hi.le_left; omega

private theorem ov_attach_map_eq {α β : Type*} {P : α → Prop}
    (f : {a : α // P a} → β) (hf : Function.Injective f)
    (l₁ l₂ : List α) (h₁ : ∀ a ∈ l₁, P a) (h₂ : ∀ a ∈ l₂, P a) :
    ov (l₁.attach.map fun x => f ⟨x.1, h₁ x.1 x.2⟩)
      (l₂.attach.map fun x => f ⟨x.1, h₂ x.1 x.2⟩) = ov l₁ l₂ := by
  by_cases hpos : 0 < ov l₁ l₂
  · have hpos' : 0 < ov (l₁.attach.map fun x => f ⟨x.1, h₁ x.1 x.2⟩)
        (l₂.attach.map fun x => f ⟨x.1, h₂ x.1 x.2⟩) :=
      ov_pos_iff.mpr ⟨ov l₁ l₂,
        (overlapsBy_attach_map_iff f hf l₁ l₂ h₁ h₂ _).mpr (overlapsBy_ov hpos)⟩
    exact le_antisymm
      (ov_le ((overlapsBy_attach_map_iff f hf l₁ l₂ h₁ h₂ _).mpr (overlapsBy_ov hpos)))
      (ov_le ((overlapsBy_attach_map_iff f hf l₁ l₂ h₁ h₂ _).mp (overlapsBy_ov hpos')))
  · have hnot : ¬ 0 < ov (l₁.attach.map fun x => f ⟨x.1, h₁ x.1 x.2⟩)
        (l₂.attach.map fun x => f ⟨x.1, h₂ x.1 x.2⟩) := by
      intro hpos'
      exact hpos (ov_pos_iff.mpr ⟨_,
        (overlapsBy_attach_map_iff f hf l₁ l₂ h₁ h₂ _).mp (overlapsBy_ov hpos')⟩)
    omega

private theorem compress_alphabet_bip {n r R : ℕ} (hr : r ≤ R)
    {G : Fin n → Fin n → Prop} {α : Type} {ℓs ℓp : Fin n → List α}
    (hG : IsBipOverlapLabeling G ℓs ℓp r) :
    ∃ (ℓs' ℓp' : Fin n → List (Fin (2 * n * R))), IsBipOverlapLabeling G ℓs' ℓp' r := by
  classical
  let used : Finset α :=
    (Finset.univ.biUnion fun u : Fin n => (ℓs u).toFinset) ∪
    (Finset.univ.biUnion fun v : Fin n => (ℓp v).toFinset)
  have hcard : used.card ≤ 2 * n * R := by
    have h1 : (Finset.univ.biUnion fun u : Fin n => (ℓs u).toFinset).card ≤ n * R := by
      calc (Finset.univ.biUnion fun u : Fin n => (ℓs u).toFinset).card
          ≤ ∑ u : Fin n, (ℓs u).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _u : Fin n, R := Finset.sum_le_sum fun u _ =>
            (List.toFinset_card_le (ℓs u)).trans (by rw [hG.1 u]; exact hr)
        _ = n * R := by simp
    have h2 : (Finset.univ.biUnion fun v : Fin n => (ℓp v).toFinset).card ≤ n * R := by
      calc (Finset.univ.biUnion fun v : Fin n => (ℓp v).toFinset).card
          ≤ ∑ v : Fin n, (ℓp v).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _v : Fin n, R := Finset.sum_le_sum fun v _ =>
            (List.toFinset_card_le (ℓp v)).trans (by rw [hG.2.1 v]; exact hr)
        _ = n * R := by simp
    calc used.card
        ≤ (Finset.univ.biUnion fun u : Fin n => (ℓs u).toFinset).card +
          (Finset.univ.biUnion fun v : Fin n => (ℓp v).toFinset).card := Finset.card_union_le _ _
      _ ≤ n * R + n * R := Nat.add_le_add h1 h2
      _ = 2 * n * R := by ring
  let e : used ≃ Fin used.card := Fintype.equivFinOfCardEq (Fintype.card_coe used)
  let emb : {a : α // a ∈ used} → Fin (2 * n * R) := fun x => Fin.castLE hcard (e x)
  have hemb : Function.Injective emb := (Fin.castLE_injective hcard).comp e.injective
  have hs_mem : ∀ u a, a ∈ ℓs u → a ∈ used := fun u a ha =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
      List.mem_toFinset.mpr ha⟩)
  have hp_mem : ∀ v a, a ∈ ℓp v → a ∈ used := fun v a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      List.mem_toFinset.mpr ha⟩)
  refine ⟨fun u => (ℓs u).attach.map fun x => emb ⟨x.1, hs_mem u x.1 x.2⟩,
    fun v => (ℓp v).attach.map fun x => emb ⟨x.1, hp_mem v x.1 x.2⟩, ?_, ?_, ?_⟩
  · intro u; simp [hG.1 u]
  · intro v; simp [hG.2.1 v]
  · intro u v
    rw [ov_attach_map_eq emb hemb (ℓs u) (ℓp v) (hs_mem u) (hp_mem v)]
    exact hG.2.2 u v

private theorem compress_alphabet_digraph {n r R : ℕ} (hr : r ≤ R)
    {G : Fin n → Fin n → Prop} {α : Type} {ℓ : Fin n → List α}
    (hinj : Function.Injective ℓ) (hG : IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r) :
    ∃ (ℓ' : Fin n → List (Fin (n * R))),
      Function.Injective ℓ' ∧ IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ' r := by
  classical
  let used : Finset α := Finset.univ.biUnion fun u : Fin n => (ℓ u).toFinset
  have hcard : used.card ≤ n * R := by
    calc used.card
        ≤ ∑ u : Fin n, (ℓ u).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin n, R := Finset.sum_le_sum fun u _ =>
          (List.toFinset_card_le (ℓ u)).trans (by rw [hG.1 u]; exact hr)
      _ = n * R := by simp
  let e : used ≃ Fin used.card := Fintype.equivFinOfCardEq (Fintype.card_coe used)
  let emb : {a : α // a ∈ used} → Fin (n * R) := fun x => Fin.castLE hcard (e x)
  have hemb : Function.Injective emb := (Fin.castLE_injective hcard).comp e.injective
  have hmem : ∀ u a, a ∈ ℓ u → a ∈ used := fun u a ha =>
    Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, List.mem_toFinset.mpr ha⟩
  let ℓ' : Fin n → List (Fin (n * R)) :=
    fun u => (ℓ u).attach.map fun x => emb ⟨x.1, hmem u x.1 x.2⟩
  have hinj' : Function.Injective ℓ' := by
    intro u v huv
    apply hinj
    apply List.ext_getElem?
    intro j
    have hlen_uv : (ℓ u).length = (ℓ v).length := by rw [hG.1 u, hG.1 v]
    by_cases hj : j < (ℓ u).length
    · have hjv : j < (ℓ v).length := by omega
      have hj' := congrArg (fun l => l[j]?) huv
      rw [List.getElem?_eq_getElem
            (by simpa only [ℓ', List.length_map, List.length_attach] using hj),
          List.getElem?_eq_getElem
            (by simpa only [ℓ', List.length_map, List.length_attach] using hjv)] at hj'
      simp only [ℓ', List.getElem_map, List.getElem_attach] at hj'
      have hval := congrArg Subtype.val (hemb (Option.some.inj hj'))
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjv]
      exact congrArg some hval
    · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;> omega
  refine ⟨ℓ', hinj', fun u => by simp [ℓ', hG.1 u], fun u v => ?_⟩
  rw [ov_attach_map_eq emb hemb (ℓ u) (ℓ v) (hmem u) (hmem v)]
  exact hG.2 u v

private theorem exp_decay_bound {n R : ℕ} (hn : 4 ≤ n)
    (hRn : (R : ℝ) ≤ (1 / 100 : ℝ) * n / Real.log n) :
    ((2 * n * R + 1 : ℕ) : ℝ) ^ (2 * n * R) / (2 : ℝ) ^ (n ^ 2) ≤
      Real.exp (-(1 / 4 : ℝ) * n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hR_le_n : (R : ℝ) ≤ n := by
    have h1 : (1 / 100 : ℝ) * n / Real.log n ≤ n / 1 :=
      div_le_div₀ (by positivity) (by nlinarith) zero_lt_one hlog_ge
    linarith
  have hbase_le : ((2 * n * R + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    push_cast
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have h2nR : 2 * (n : ℝ) * R ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hn3 : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hbase_pos : (0 : ℝ) < ((2 * n * R + 1 : ℕ) : ℝ) := by positivity
  have hlog_base : Real.log ((2 * n * R + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log ((2 * n * R + 1 : ℕ) : ℝ)
        ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log hbase_pos hbase_le
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hnum_le : ((2 * n * R + 1 : ℕ) : ℝ) ^ (2 * n * R) ≤
      Real.exp ((6 / 100 : ℝ) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_log (pow_pos hbase_pos _), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have h2nR : ((2 * n * R : ℕ) : ℝ) ≤ (2 / 100 : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hRn (by positivity : (0 : ℝ) ≤ 2 * n)
      convert this using 1; ring
    have hmul := mul_le_mul h2nR hlog_base
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n * R + 1))) (by positivity)
    have hsimp : (2 / 100 : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) * (3 * Real.log (n : ℝ)) =
        (6 / 100 : ℝ) * (n : ℝ) ^ 2 := by
      field_simp [hlog_pos.ne']; ring
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hden_eq : (2 : ℝ) ^ (n ^ 2) = Real.exp ((n : ℝ) ^ 2 * Real.log 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2)), Real.log_pow]
    push_cast; rfl
  rw [div_le_iff₀ (by positivity), hden_eq, ← Real.exp_add]
  refine hnum_le.trans (Real.exp_le_exp.mpr ?_)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- **Almost all bipartite graphs have large readability.**
There is `c > 0` such that the fraction of relations `G : Fin n → Fin n → Prop` with
`bipReadability G < c n / log n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4). -/
public theorem tendsto_card_bipReadability_lt_div_log :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // (bipReadability G : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2)) atTop (𝓝 0) := by
  classical
  refine ⟨1 / 100, by norm_num, ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(1 / 4 : ℝ) * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(1 / 4 : ℝ) * (n : ℝ)) atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
            tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp h1
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 4] with n hn
  let R : ℕ := Nat.floor ((1 / 100 : ℝ) * n / Real.log n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hRn : (R : ℝ) ≤ (1 / 100 : ℝ) * n / Real.log n :=
    Nat.floor_le (by positivity)
  let S := {G : Fin n → Fin n → Prop // (bipReadability G : ℝ) < (1 / 100 : ℝ) * n / Real.log n}
  have hwit : ∀ G : S, ∃ (ℓs ℓp : Fin n → List (Fin (2 * n * R))) (r : ℕ),
      r ≤ R ∧ IsBipOverlapLabeling G.1 ℓs ℓp r := by
    intro G
    obtain ⟨β, ℓs, ℓp, hG⟩ := bipReadability_spec G.1
    have hr : bipReadability G.1 ≤ R := Nat.le_floor G.2.le
    obtain ⟨ℓs', ℓp', hG'⟩ := compress_alphabet_bip hr hG
    exact ⟨ℓs', ℓp', bipReadability G.1, hr, hG'⟩
  choose ℓs ℓp r hr hG using hwit
  let encode : S → (Fin n → Fin R → Option (Fin (2 * n * R))) ×
      (Fin n → Fin R → Option (Fin (2 * n * R))) :=
    fun G => (fun u i => (ℓs G u)[i.val]?, fun v i => (ℓp G v)[i.val]?)
  have hinj : Function.Injective encode := by
    intro G H he
    have hℓs : ℓs G = ℓs H := by
      funext u; apply List.ext_getElem?; intro i
      by_cases hi : i < R
      · exact congrFun (congrFun (Prod.mk.inj he).1 u) ⟨i, hi⟩
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        · exact le_trans ((hG H).1 u ▸ hr H) (by omega)
        · exact le_trans ((hG G).1 u ▸ hr G) (by omega)
    have hℓp : ℓp G = ℓp H := by
      funext v; apply List.ext_getElem?; intro i
      by_cases hi : i < R
      · exact congrFun (congrFun (Prod.mk.inj he).2 v) ⟨i, hi⟩
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        · exact le_trans ((hG H).2.1 v ▸ hr H) (by omega)
        · exact le_trans ((hG G).2.1 v ▸ hr G) (by omega)
    apply Subtype.ext; funext u v
    exact propext (((hG G).2.2 u v).trans (by rw [hℓs, hℓp]; exact ((hG H).2.2 u v).symm))
  have hcard : Nat.card S ≤ (2 * n * R + 1) ^ (2 * n * R) := by
    have h1 := Nat.card_le_card_of_injective encode hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_option, Fintype.card_fin] at h1
    calc Nat.card S
        ≤ ((2 * n * R + 1) ^ R) ^ n * ((2 * n * R + 1) ^ R) ^ n := by
          simpa [Nat.card_eq_fintype_card] using h1
      _ = (2 * n * R + 1) ^ (2 * n * R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hcardR : (Nat.card S : ℝ) ≤ ((2 * n * R + 1 : ℕ) : ℝ) ^ (2 * n * R) := by
    exact_mod_cast hcard
  exact (div_le_div_of_nonneg_right hcardR (by positivity)).trans (exp_decay_bound hn hRn)

/-- **Almost all digraphs have large readability.**
There is `c > 0` such that the fraction of relations `G : Fin n → Fin n → Prop` whose digraph
`⟨G⟩` has `readability ⟨G⟩ < c n / log n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4). -/
public theorem tendsto_card_readability_lt_div_log :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop //
        (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2)) atTop (𝓝 0) := by
  classical
  refine ⟨1 / 100, by norm_num, ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(1 / 4 : ℝ) * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(1 / 4 : ℝ) * (n : ℝ)) atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
            tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp h1
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 4] with n hn
  let R : ℕ := Nat.floor ((1 / 100 : ℝ) * n / Real.log n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hRn : (R : ℝ) ≤ (1 / 100 : ℝ) * n / Real.log n :=
    Nat.floor_le (by positivity)
  let S := {G : Fin n → Fin n → Prop //
    (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < (1 / 100 : ℝ) * n / Real.log n}
  have hwit : ∀ G : S, ∃ (ℓ : Fin n → List (Fin (n * R))) (r : ℕ),
      r ≤ R ∧ Function.Injective ℓ ∧ IsOverlapLabeling (⟨G.1⟩ : Digraph (Fin n)) ℓ r := by
    intro G
    obtain ⟨β, ℓ, hinj, hG⟩ := readability_spec (⟨G.1⟩ : Digraph (Fin n))
    have hr : readability (⟨G.1⟩ : Digraph (Fin n)) ≤ R := Nat.le_floor G.2.le
    obtain ⟨ℓ', hinj', hG'⟩ := compress_alphabet_digraph hr hinj hG
    exact ⟨ℓ', readability (⟨G.1⟩ : Digraph (Fin n)), hr, hinj', hG'⟩
  choose ℓ r hr hinj_ℓ hG using hwit
  let encode : S → Fin n → Fin R → Option (Fin (n * R)) := fun G u i => (ℓ G u)[i.val]?
  have hinj : Function.Injective encode := by
    intro G H he
    have hℓ : ℓ G = ℓ H := by
      funext u; apply List.ext_getElem?; intro i
      by_cases hi : i < R
      · exact congrFun (congrFun he u) ⟨i, hi⟩
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        · exact le_trans ((hG H).1 u ▸ hr H) (by omega)
        · exact le_trans ((hG G).1 u ▸ hr G) (by omega)
    have hlen : r G = r H := by
      rw [← (hG G).1 ⟨0, by omega⟩, ← (hG H).1 ⟨0, by omega⟩, hℓ]
    apply Subtype.ext; funext u v
    exact propext (((hG G).2 u v).trans (by rw [hℓ, hlen]; exact ((hG H).2 u v).symm))
  have hcard : Nat.card S ≤ (2 * n * R + 1) ^ (2 * n * R) := by
    have h1 := Nat.card_le_card_of_injective encode hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_option, Fintype.card_fin] at h1
    have hle_nR : n * R ≤ 2 * n * R := by nlinarith
    calc Nat.card S
        ≤ ((n * R + 1) ^ R) ^ n := by simpa [Nat.card_eq_fintype_card] using h1
      _ = (n * R + 1) ^ (n * R) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (2 * n * R + 1) ^ (n * R) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * n * R + 1) ^ (2 * n * R) :=
          Nat.pow_le_pow_right (by omega) hle_nR
  have hcardR : (Nat.card S : ℝ) ≤ ((2 * n * R + 1 : ℕ) : ℝ) ^ (2 * n * R) := by
    exact_mod_cast hcard
  exact (div_le_div_of_nonneg_right hcardR (by positivity)).trans (exp_decay_bound hn hRn)

end MathlibExt.Combinatorics.Digraph.OverlapReadability
