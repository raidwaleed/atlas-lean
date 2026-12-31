/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RelativeDivergence
import Mathlib.Data.Fin.VecNotation

/-!
**Constructing explanations of relative divergence times.** For a species LCA cluster $C$, insert
later edges at level $2|C|-1$ and equal edges at $2|C|$. The first connection levels yield the
gene tree and a restricted reconciliation with transfer-free witnesses. The nonempty hereditary
property is proved in the companion module. No RAM bound of $O(|L|^4\log |L|)$ is asserted.

Source: the graph article *Graph 3-partitions explained by relaxed scenarios*, citing
[D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorems 10 and 13, Corollaries 7–8)][schaller2023relative] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.RelativeDivergence.Realization

open Phylogenetics.LaterDivergence
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted (lcaCluster lca_spec)

section Necessary

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

private theorem beforeExists (D : Finset ℝ) (t : ℝ) :
    ∃ r, r < t ∧ ∀ s ∈ D, s < t → s < r := by
  classical
  have ne := Finset.insert_nonempty (t - 1) (D.filter (· < t))
  have below : (insert (t - 1) (D.filter (· < t))).max' ne < t := by
    rcases Finset.mem_insert.mp (Finset.max'_mem _ ne) with eq | h
    · rw [eq]
      exact sub_lt_self _ zero_lt_one
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨r, left, right⟩ := exists_between below
  exact ⟨r, right, fun s hs hst => (Finset.le_max' _ s
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, hst⟩))).trans_lt left⟩

private noncomputable def before (D : Finset ℝ) (t : ℝ) := (beforeExists D t).choose

private theorem before_lt_iff {D : Finset ℝ} {s t : ℝ} (hs : s ∈ D) : before D t < s ↔ t ≤ s := by
  constructor
  · intro lt
    exact le_of_not_gt (fun gt => (beforeExists D t).choose_spec.2 s hs gt |>.not_gt lt)
  · exact fun h => (beforeExists D t).choose_spec.1.trans_le h

private noncomputable def dates (T : DatedTree L) (S : DatedTree M) :=
  T.clusters.image T.date ∪ S.clusters.image S.date

private noncomputable def earlier (T : DatedTree L) (S : DatedTree M) : DatedTree L where
  clusters := T.clusters
  hierarchy := T.hierarchy
  date C := if C.card = 1 then T.date C else before (dates T S) (T.date C)
  increasing C hc D hd sub := by
    have hcd := T.increasing C hc D hd sub
    have hle : (if C.card = 1 then T.date C else before (dates T S) (T.date C)) ≤ T.date C := by
      split
      · exact le_rfl
      · exact (beforeExists (dates T S) _).choose_spec.1.le
    apply hle.trans_lt
    split
    · exact hcd
    · exact (beforeExists (dates T S) _).choose_spec.2 _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)) hcd

private theorem singleton_lca (T : DatedTree L) (x : L) : lcaCluster T.clusters x x = {x} := by
  obtain ⟨_, hx, _, hm⟩ := lca_spec T.hierarchy x x
  exact Finset.Subset.antisymm (hm _ (T.hierarchy.2.2.1 _ (Finset.mem_univ _))
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _))
    (Finset.singleton_subset_iff.mpr hx)

private theorem explainingUnion {G : Partition L M} {Q : Scenario G.color}
    (h : Scenario.Explains G Q) :
    Phylogenetics.LaterDivergence.Explains (earlier Q.gene Q.species) Q.species
      (G.later ⊔ G.equal) G.color := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · simpa [earlier] using Q.leafDate x
  · by_cases e : x = y
    · subst y
      simp [DatedTree.divergence, earlier, singleton_lca, Q.leafDate]
    · obtain ⟨_, hx, hy, _⟩ := lca_spec Q.gene.hierarchy x y
      have size : (lcaCluster Q.gene.clusters x y).card ≠ 1 := fun eq =>
        e (Finset.card_le_one.mp eq.le x hx y hy)
      have mem : Q.species.divergence (G.color x) (G.color y) ∈ dates Q.gene Q.species :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (lca_spec Q.species.hierarchy _ _).1)
      change (G.later.Adj x y ∨ G.equal.Adj x y) ↔
        (if (lcaCluster Q.gene.clusters x y).card = 1 then Q.gene.divergence x y
          else before _ (Q.gene.divergence x y)) < _
      rw [ite_eq_right size, before_lt_iff mem, h.1.2, h.2]
      simp [e, le_iff_lt_or_eq]

private theorem dateMono (T : DatedTree L) {A B : Finset L} (ha : A ∈ T.clusters)
    (hb : B ∈ T.clusters) (h : A ⊆ B) : T.date A ≤ T.date B := by
  rcases eq_or_ne A B with rfl | ne
  · exact le_rfl
  · exact (T.increasing _ ha _ hb (Finset.ssubset_iff_subset_ne.mpr ⟨h, ne⟩)).le

private theorem comparableAt (T : DatedTree L) {A B : Finset L} (ha : A ∈ T.clusters)
    (hb : B ∈ T.clusters) {x : L} (hx : x ∈ A) (hy : x ∈ B) : A ⊆ B ∨ B ⊆ A := by
  rcases T.hierarchy.2.2.2 _ ha _ hb with sub | sub | dis
  · exact Or.inl sub
  · exact Or.inr sub
  · exact (Finset.disjoint_left.mp dis hx hy).elim

private theorem outerDate (T : DatedTree L) {x y z : L}
    (lt : T.divergence x z < T.divergence y z) : T.divergence x y = T.divergence y z := by
  obtain ⟨ha, hxa, hza, amin⟩ := lca_spec T.hierarchy x z
  obtain ⟨hb, hyb, hzb, bmin⟩ := lca_spec T.hierarchy y z
  obtain ⟨hc, hxc, hyc, cmin⟩ := lca_spec T.hierarchy x y
  have noBA : ¬ lcaCluster T.clusters y z ⊆ lcaCluster T.clusters x z :=
    fun h => lt.not_ge (dateMono T hb ha h)
  have ab := (comparableAt T ha hb hza hzb).resolve_right noBA
  have ac := (comparableAt T ha hc hxa hxc).resolve_right
    (fun h => noBA (bmin _ ha (h hyc) hza))
  exact congrArg T.date (Finset.Subset.antisymm (cmin _ hb (ab hxa) hyb) (bmin _ hc hyc (ac hza)))

private theorem displayed_lt (T : DatedTree L) {x y z : L}
    (h : DisplaysTriplet T.clusters ⟨x, z, y⟩) : T.divergence x z < T.divergence y z := by
  obtain ⟨C, hc, hx, hz, hy⟩ := h
  obtain ⟨ha, _, _, amin⟩ := lca_spec T.hierarchy x z
  obtain ⟨hb, hyb, hzb, _⟩ := lca_spec T.hierarchy y z
  have cb := (comparableAt T hc hb hz hzb).resolve_right (fun sub => hy (sub hyb))
  exact (dateMono T ha hc (amin _ hc hx hz)).trans_lt (T.increasing _ hc _ hb
    (Finset.ssubset_iff_subset_ne.mpr ⟨cb, fun e => hy (e.ge hyb)⟩))

private theorem excluded {G : Partition L M} {Q : Scenario G.color} (h : Scenario.Explains G Q)
    {x y z : L} (diff : G.color x ≠ G.color y) (xz : G.equal.Adj x z) (yz : G.equal.Adj y z)
    (xy : ¬ G.equal.Adj x y) : ¬ DisplaysTriplet Q.species.clusters
      ⟨G.color x, G.color z, G.color y⟩ := by
  intro disp
  have sxz := displayed_lt Q.species disp
  have gxz := ((h.2 _ _).1 xz).2
  have gyz := ((h.2 _ _).1 yz).2
  have gt := gxz.trans_lt (sxz.trans_eq gyz.symm)
  exact xy ((h.2 x y).2 ⟨fun e => diff (congrArg _ e),
    (outerDate Q.gene gt).trans (gyz.trans (outerDate Q.species sxz).symm)⟩)

private theorem noForbidden {G : Partition L M} {Q : Scenario G.color} (h : Scenario.Explains G Q) :
    ∀ t ∈ G.forbidden, ¬ DisplaysTriplet Q.species.clusters t := by
  rintro ⟨a, b, c⟩ (h₁ | h₂)
  · obtain ⟨x, y, z, eq, d, _, _, xz, yz, xy⟩ := h₁
    cases eq
    exact excluded h d xz yz xy
  · obtain ⟨x, y, z, eq, d, _, _, xz, yz, xy⟩ := h₂
    cases eq
    rintro ⟨C, hc, hz, hx, hy⟩
    exact excluded h d xz yz xy ⟨C, hc, hx, hz, hy⟩

private def pathToComplement : SimpleGraph.pathGraph 4 ↪g (SimpleGraph.pathGraph 4)ᶜ where
  toFun := ![1, 3, 0, 2]
  inj' := by decide
  map_rel_iff' := by decide

private theorem necessaryConditions [Nonempty L] {G : Partition L M} (h : G.Explainable) :
    G.Conditions := by
  obtain ⟨Q, hq⟩ := h
  have u := explainingUnion hq
  have facts := (isLDT_iff _ _).1 ⟨_, _, u⟩
  refine ⟨facts.1, ((isLDT_iff _ _).1 ⟨_, _, hq.1⟩).2.1, ?_, Q.species.clusters,
    Q.species.hierarchy, ?_, noForbidden hq⟩
  · intro path
    apply facts.2.1
    change (SimpleGraph.pathGraph 4).IsIndContained (G.later ⊔ G.equal)ᶜ at path
    exact pathToComplement.isIndContained.trans (by simpa only [compl_compl] using path.compl)
  · intro t ht
    rcases ht with first | second
    · exact hq.1.displays.1 t first
    · exact u.displays.1 t second

private theorem divergenceTriangle (T : DatedTree L) (x y z : L) :
    T.divergence x z ≤ max (T.divergence x y) (T.divergence y z) := by
  obtain ⟨ha, hx, hy, _⟩ := lca_spec T.hierarchy x y
  obtain ⟨hb, hy', hz, _⟩ := lca_spec T.hierarchy y z
  obtain ⟨hc, _, _, least⟩ := lca_spec T.hierarchy x z
  rcases comparableAt T ha hb hy hy' with sub | sub
  · exact le_max_of_le_right (dateMono T hc hb (least _ hb (sub hx) hz))
  · exact le_max_of_le_left (dateMono T hc ha (least _ ha hx (sub hz)))

private def inside (σ : L → M) (C : Finset M) (F : SimpleGraph L) : SimpleGraph L where
  Adj x y := F.Adj x y ∧ σ x ∈ C ∧ σ y ∈ C
  symm.symm _ _ e := ⟨e.1.symm, e.2.2, e.2.1⟩
  loopless.irrefl _ e := e.1.ne rfl

private theorem pathBound {T : DatedTree L} {S : DatedTree M} {F : SimpleGraph L} {σ : L → M}
    (h : Phylogenetics.LaterDivergence.Explains T S F σ) {C : Finset M} (hc : C ∈ S.clusters)
    {a b : L} (p : (inside σ C F).Walk a b) : a = b ∨ T.divergence a b < S.date C := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons x y z step _ ih =>
    obtain ⟨xy, hx, hy⟩ := step
    obtain ⟨hm, _, _, least⟩ := lca_spec S.hierarchy (σ x) (σ y)
    have lt := ((h.2 x y).1 xy).trans_le (dateMono S hm hc (least _ hc hx hy))
    rcases ih with rfl | yz
    · exact Or.inr lt
    · exact Or.inr ((divergenceTriangle T x y z).trans_lt (max_lt lt yz))

private noncomputable abbrev rk (H : Finset (Finset M)) (σ : L → M) (a b : L) :=
  (lcaCluster H (σ a) (σ b)).card

omit [Fintype L] [DecidableEq L] in
private theorem rankSymm {H : Finset (Finset M)} (hH : IsHierarchy Finset.univ H)
    (σ : L → M) (a b : L) : rk H σ a b = rk H σ b a := by
  obtain ⟨ha, hxa, hya, amin⟩ := lca_spec hH (σ a) (σ b)
  obtain ⟨hb, hyb, hxb, bmin⟩ := lca_spec hH (σ b) (σ a)
  exact congrArg Finset.card (Finset.Subset.antisymm (amin _ hb hxb hyb) (bmin _ ha hya hxa))

omit [Fintype L] [DecidableEq L] in
private theorem rankTriangle {H : Finset (Finset M)} (hH : IsHierarchy Finset.univ H)
    (σ : L → M) (x y z : L) : rk H σ x z ≤ max (rk H σ x y) (rk H σ y z) := by
  obtain ⟨ha, hx, hy, _⟩ := lca_spec hH (σ x) (σ y)
  obtain ⟨hb, hy', hz, _⟩ := lca_spec hH (σ y) (σ z)
  obtain ⟨_, _, _, least⟩ := lca_spec hH (σ x) (σ z)
  rcases hH.2.2.2 _ ha _ hb with sub | sub | dis
  · exact le_max_of_le_right (Finset.card_le_card (least _ hb (sub hx) hz))
  · exact le_max_of_le_left (Finset.card_le_card (least _ ha hx (sub hz)))
  · exact (Finset.disjoint_left.mp dis hy hy').elim

private theorem pureSound {T : DatedTree L} {S : DatedTree M} {σ : L → M} {F : SimpleGraph L}
    (h : Phylogenetics.LaterDivergence.Explains T S F σ) {C : Finset M} (hc : C ∈ S.clusters)
    {a b : L} (ha : σ a ∈ C) (hb : σ b ∈ C) (ne : a ≠ b) (eq : C.card ≤ rk S.clusters σ a b)
    (path : (inside σ C F).Reachable a b) : F.Adj a b := by
  obtain ⟨_, _, _, least⟩ := lca_spec S.hierarchy (σ a) (σ b)
  have cluster := Finset.eq_of_subset_of_card_le (least _ hc ha hb) eq
  apply (h.2 a b).2
  exact ((pathBound h hc path.some).resolve_left ne).trans_eq (congrArg S.date cluster).symm

omit [Fintype L] [DecidableEq L] in
private theorem rankSame {H : Finset (Finset M)} (hH : IsHierarchy Finset.univ H) (σ : L → M)
    {a b : L} (e : σ a = σ b) : rk H σ a b = 1 := by
  obtain ⟨_, hx, hy, hm⟩ := lca_spec hH (σ a) (σ b)
  have eq := Finset.Subset.antisymm (hm _ (hH.2.2.1 (σ b) (Finset.mem_univ _))
    (Finset.mem_singleton.mpr e) (Finset.mem_singleton_self _)) (Finset.singleton_subset_iff.mpr hy)
  exact (congrArg Finset.card eq).trans (Finset.card_singleton _)

private def SoundOn (H : Finset (Finset M)) (σ : L → M) (F : SimpleGraph L) : Prop :=
  ∀ C ∈ H, ∀ a b, σ a ∈ C → σ b ∈ C → a ≠ b → C.card ≤ rk H σ a b →
    (inside σ C F).Reachable a b → F.Adj a b

omit [Fintype L] [DecidableEq L] in
private theorem soundOfDisplay [Finite L] [Nonempty L] {H : Finset (Finset M)}
    (tree : IsHierarchy Finset.univ H)
    (F : SimpleGraph L) (σ : L → M) (proper : ∀ a b, F.Adj a b → σ a ≠ σ b)
    (p4 : ¬ (SimpleGraph.pathGraph 4).IsIndContained F)
    (disp : ∀ t ∈ colorTriples F σ, DisplaysTriplet H t) : SoundOn H σ F := by
  classical
  have instFintype : Fintype L := Fintype.ofFinite L
  have ldt := (isLDT_iff F σ).2 ⟨proper, p4, H, tree, disp⟩
  obtain ⟨T, S, rfl, h⟩ := ldt.exists_explainingTrees tree disp
  exact fun _ hc _ _ ha hb ne eq path => pureSound h hc ha hb ne eq path

private structure CutRules (G : Partition L M) (H : Finset (Finset M)) : Prop where
  tree : IsHierarchy Finset.univ H
  proper : ∀ a b, (G.later ⊔ G.equal).Adj a b → G.color a ≠ G.color b
  low : SoundOn H G.color G.later
  high : SoundOn H G.color (G.later ⊔ G.equal)
  avoid : ∀ t ∈ G.forbidden, ¬ DisplaysTriplet H t

omit [Fintype L] [DecidableEq L] in
private theorem cutRules [Finite L] [Nonempty L] {G : Partition L M} (h : G.Conditions) :
    ∃ H, CutRules G H := by
  obtain ⟨proper, p4, comp, H, tree, disp, avoid⟩ := h
  refine ⟨H, tree, proper, soundOfDisplay tree _ _ (fun a b e => proper a b (Or.inl e))
    p4 (fun t ht => disp t (Or.inl ht)), soundOfDisplay tree _ _ proper ?_
    (fun t ht => disp t (Or.inr ht)), avoid⟩
  intro p
  exact comp (pathToComplement.isIndContained.trans p.compl)

omit [Fintype L] [DecidableEq L] in
private theorem propagate {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    {v w z : L} (vw : G.equal.Adj v w) (vz : G.later.Adj v z) (wz : (G.later ⊔ G.equal).Adj w z)
    (small : rk H G.color v w < rk H G.color v z) : G.later.Adj w z := by
  rcases wz with later | eq
  · exact later
  · apply False.elim
    apply rules.avoid ⟨G.color v, G.color w, G.color z⟩ (Or.inl ⟨v, z, w, rfl,
      rules.proper _ _ (Or.inl vz), rules.proper _ _ (Or.inr vw),
      rules.proper _ _ (Or.inr eq.symm), vw, eq.symm, G.apart _ _ vz⟩)
    obtain ⟨hc, hv, hw, _⟩ := lca_spec rules.tree (G.color v) (G.color w)
    exact ⟨_, hc, hv, hw, fun hz => small.not_ge
      (Finset.card_le_card ((lca_spec rules.tree _ _).2.2.2 _ hc hv hz))⟩

private def mixed {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    (C : Finset M) : SimpleGraph L where
  Adj v w := (inside G.color C G.later).Adj v w ∨
    (inside G.color C G.equal).Adj v w ∧ rk H G.color v w < C.card
  symm.symm v w e := e.elim (fun h => Or.inl h.symm) (fun h => Or.inr
    ⟨h.1.symm, (rankSymm rules.tree G.color w v).trans_lt h.2⟩)
  loopless.irrefl _ e := e.elim (fun h => h.ne rfl) (fun h => h.1.ne rfl)

private theorem walkClosed {V : Type*} {F : SimpleGraph V} {P : V → Prop}
    (step : ∀ u v, P u → F.Adj u v → P v) {x y : V} (r : F.Reachable x y) : P x → P y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact id
  | cons e _ ih => exact fun h => ih (step _ _ h e)

omit [Fintype L] [DecidableEq L] in
private theorem spread {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    {C : Finset M} (hc : C ∈ H) (size : 1 < C.card) {a b : L}
    (ab : (inside G.color C G.later).Adj a b) (far : C.card ≤ rk H G.color a b)
    {v w : L} (vconn : (inside G.color C G.later).Reachable a v) (vw : (mixed rules C).Adj v w) :
    (inside G.color C G.later).Reachable a w := by
  rcases vw with direct | ⟨eq, near⟩
  · exact vconn.trans direct.reachable
  have other : ∃ z, G.color z ∈ C ∧ (inside G.color C G.later).Reachable a z ∧
      C.card ≤ rk H G.color v z := by
    rcases le_max_iff.mp (far.trans (rankTriangle rules.tree G.color a v b)) with av | vb
    · exact ⟨a, ab.2.1, .refl _, av.trans_eq (rankSymm rules.tree G.color a v)⟩
    · exact ⟨b, ab.2.2, ab.reachable, vb⟩
  obtain ⟨z, hz, az, vz⟩ := other
  have distinct (u : L) (bound : C.card ≤ rk H G.color u z) : u ≠ z := by
    rintro rfl
    exact size.not_ge (bound.trans_eq (rankSame rules.tree G.color rfl))
  have vzEdge := rules.low C hc v z eq.2.1 hz (distinct _ vz) vz (vconn.symm.trans az)
  have wz : C.card ≤ rk H G.color w z :=
    (le_max_iff.mp (vz.trans (rankTriangle rules.tree G.color v w z))).resolve_left near.not_ge
  have wvStep : (inside G.color C (G.later ⊔ G.equal)).Adj w v :=
    ⟨Or.inr eq.1.symm, eq.2.2, eq.2.1⟩
  have vzStep : (inside G.color C (G.later ⊔ G.equal)).Adj v z := ⟨Or.inl vzEdge, eq.2.1, hz⟩
  have wzEdge := rules.high C hc w z eq.2.2 hz (distinct _ wz) wz
    (wvStep.reachable.trans vzStep.reachable)
  exact az.trans (SimpleGraph.Adj.reachable (G := inside G.color C G.later)
    ⟨(propagate rules eq.1 vzEdge wzEdge (near.trans_le vz)).symm, hz, eq.2.2⟩)

omit [Fintype L] [DecidableEq L] in
private theorem mixedSound {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    {C : Finset M} (hc : C ∈ H) (size : 1 < C.card) {x y : L} (hx : G.color x ∈ C)
    (hy : G.color y ∈ C) (ne : x ≠ y) (far : C.card ≤ rk H G.color x y)
    (path : (mixed rules C).Reachable x y) : G.later.Adj x y := by
  by_cases active : ∃ a b, (mixed rules C).Reachable x a ∧ (inside G.color C G.later).Adj a b ∧
      C.card ≤ rk H G.color a b
  · obtain ⟨a, b, xa, edge, cross⟩ := active
    have flood := fun (v : L) (p : (mixed rules C).Reachable a v) =>
      walkClosed (P := fun u => (inside G.color C G.later).Reachable a u)
        (fun _ _ => spread rules hc size edge cross) p (.refl _)
    exact rules.low C hc x y hx hy ne far
      ((flood x xa.symm).symm.trans (flood y (xa.symm.trans path)))
  · have stay (v w : L) (h : (mixed rules C).Reachable x v ∧ rk H G.color x v < C.card)
        (e : (mixed rules C).Adj v w) :
        (mixed rules C).Reachable x w ∧ rk H G.color x w < C.card := by
      refine ⟨h.1.trans e.reachable,
        (rankTriangle rules.tree G.color x v w).trans_lt (max_lt h.2 ?_)⟩
      rcases e with low | ⟨_, near⟩
      · exact lt_of_not_ge (fun cross => active ⟨v, w, h.1, low, cross⟩)
      · exact near
    have xx : rk H G.color x x = 1 := rankSame rules.tree G.color rfl
    exact (far.not_gt ((walkClosed stay path ⟨.refl _, xx.trans_lt size⟩).2)).elim

omit [Fintype L] [DecidableEq L] in
private theorem within {H : Finset (Finset M)} (hH : IsHierarchy Finset.univ H)
    {C : Finset M} (hc : C ∈ H) (σ : L → M) {a b : L} (ha : σ a ∈ C)
    (bound : rk H σ a b ≤ C.card) : σ b ∈ C := by
  obtain ⟨hd, hx, hy, _⟩ := lca_spec hH (σ a) (σ b)
  rcases hH.2.2.2 _ hd _ hc with sub | sub | dis
  · exact sub hy
  · exact (Finset.eq_of_subset_of_card_le sub bound).ge hy
  · exact (Finset.disjoint_left.mp dis hx ha).elim

private theorem localReach {V : Type*} {E F : SimpleGraph V} {P : V → Prop} {x y : V}
    (step : ∀ u v, P u → E.Adj u v → P v ∧ F.Adj u v) (hx : P x) (p : E.Reachable x y) :
    F.Reachable x y := by
  apply And.right (a := P y)
  apply walkClosed (P := fun v => P v ∧ F.Reachable x v) _ p ⟨hx, .refl _⟩
  intro u v hu e
  obtain ⟨hv, adj⟩ := step u v hu.1 e
  exact ⟨hv, hu.2.trans adj.reachable⟩

private def levelGraph {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    (k : ℕ) : SimpleGraph L where
  Adj a b := (G.later.Adj a b ∧ 2 * rk H G.color a b ≤ k + 1) ∨
    (G.equal.Adj a b ∧ 2 * rk H G.color a b ≤ k)
  symm.symm a b e := by
    rw [rankSymm rules.tree G.color b a]
    exact e.elim (fun h => Or.inl ⟨h.1.symm, h.2⟩) (fun h => Or.inr ⟨h.1.symm, h.2⟩)
  loopless.irrefl _ e := e.elim (fun h => h.1.ne rfl) (fun h => h.1.ne rfl)

omit [Fintype L] [DecidableEq L] in
private theorem reachedHigh {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    {x y : L} (ne : x ≠ y) {k : ℕ} (hk : k ≤ 2 * rk H G.color x y)
    (p : (levelGraph rules k).Reachable x y) : (G.later ⊔ G.equal).Adj x y := by
  obtain ⟨hc, hx, hy, _⟩ := lca_spec rules.tree (G.color x) (G.color y)
  apply rules.high _ hc x y hx hy ne le_rfl
  apply localReach (P := fun v => G.color v ∈ lcaCluster H (G.color x) (G.color y)) _ hx p
  intro u v hu e
  have bound : rk H G.color u v ≤ rk H G.color x y := by
    rcases e with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hv := within rules.tree hc G.color hu bound
  exact ⟨hv, e.elim (fun h => ⟨Or.inl h.1, hu, hv⟩) (fun h => ⟨Or.inr h.1, hu, hv⟩)⟩

omit [Fintype L] [DecidableEq L] in
private theorem reachedLow {H : Finset (Finset M)} {G : Partition L M} (rules : CutRules G H)
    {x y : L} (ne : x ≠ y) {k : ℕ} (hk : k < 2 * rk H G.color x y)
    (p : (levelGraph rules k).Reachable x y) : G.later.Adj x y := by
  obtain ⟨hc, hx, hy, _⟩ := lca_spec rules.tree (G.color x) (G.color y)
  have colors := rules.proper x y (reachedHigh rules ne hk.le p)
  have size : 1 < rk H G.color x y := lt_of_not_ge (fun h => colors
    (Finset.card_le_one.mp h _ hx _ hy))
  apply mixedSound rules hc size hx hy ne le_rfl
  apply localReach (P := fun v => G.color v ∈ lcaCluster H (G.color x) (G.color y)) _ hx p
  intro u v hu e
  rcases e with ⟨low, h⟩ | ⟨eq, h⟩
  · have hv := within rules.tree hc G.color hu (show rk H G.color u v ≤ rk H G.color x y by omega)
    exact ⟨hv, Or.inl ⟨low, hu, hv⟩⟩
  · have small : rk H G.color u v < rk H G.color x y := by omega
    have hv := within rules.tree hc G.color hu small.le
    exact ⟨hv, Or.inr ⟨⟨eq, hu, hv⟩, small⟩⟩

end Necessary

section Metric

variable {L M : Type} [Fintype M] [DecidableEq M] {G : Partition L M}
  {H : Finset (Finset M)} (rules : CutRules G H)

private def joined (x y : L) (k : ℕ) : Prop :=
  2 * Fintype.card M + 1 ≤ k ∨ (levelGraph rules k).Reachable x y

private theorem connects (x y : L) : ∃ k, joined rules x y k := ⟨_, Or.inl le_rfl⟩

private noncomputable def meeting (x y : L) : ℕ := by
  classical
  exact Nat.find (connects rules x y)

private theorem meeting_le {rules : CutRules G H} {x y : L} {k : ℕ} :
    meeting rules x y ≤ k ↔ joined rules x y k := by
  classical
  refine ⟨fun h => ?_, Nat.find_min' (connects rules x y)⟩
  rcases Nat.find_spec (connects rules x y) with top | path
  · exact Or.inl (top.trans h)
  · apply Or.inr (SimpleGraph.Reachable.mono (G := levelGraph rules (meeting rules x y))
      (G' := levelGraph rules k) _ path)
    intro a b e
    exact e.elim (fun hl => Or.inl ⟨hl.1, hl.2.trans (Nat.add_le_add_right h 1)⟩)
      (fun he => Or.inr ⟨he.1, he.2.trans h⟩)

private theorem meetingSymm (x y : L) : meeting rules x y = meeting rules y x := by
  have flip (a b : L) : meeting rules a b ≤ meeting rules b a := by
    apply meeting_le.2
    rcases (meeting_le (rules := rules) (x := b) (y := a)).1 le_rfl with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  exact le_antisymm (flip x y) (flip y x)

private theorem meetingTriangle (x y z : L) :
    meeting rules x z ≤ max (meeting rules x y) (meeting rules y z) := by
  apply meeting_le.2
  rcases meeting_le.1 (le_max_left (meeting rules x y) (meeting rules y z)) with h | h
  · exact Or.inl h
  rcases meeting_le.1 (le_max_right (meeting rules x y) (meeting rules y z)) with h' | h'
  · exact Or.inl h'
  exact Or.inr (h.trans h')

private theorem meetingZero {x y : L} : meeting rules x y = 0 ↔ x = y := by
  constructor
  · intro h
    rcases meeting_le.1 h.le with big | path
    · omega
    have noEdge (u v : L) (e : (levelGraph rules 0).Adj u v) : False := by
      have pos := ((rules.tree.2.1 _ (lca_spec rules.tree (G.color u) (G.color v)).1).1).card_pos
      change 0 < rk H G.color u v at pos
      rcases e with ⟨_, bound⟩ | ⟨_, bound⟩ <;> omega
    obtain ⟨p⟩ := path
    cases p with
    | nil => rfl
    | cons e _ => exact (noEdge _ _ e).elim
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (meeting_le.2 (Or.inr (.refl _)))

private theorem earlyMeeting {x y : L} (ne : x ≠ y) :
    meeting rules x y < 2 * rk H G.color x y ↔ G.later.Adj x y := by
  have bound : rk H G.color x y ≤ Fintype.card M := Finset.card_le_univ _
  constructor
  · intro lt
    rcases (meeting_le (rules := rules) (x := x) (y := y)).1 le_rfl with big | path
    · omega
    · exact reachedLow rules ne lt path
  · intro adj
    have pos := ((rules.tree.2.1 _ (lca_spec rules.tree (G.color x) (G.color y)).1).1).card_pos
    change 0 < rk H G.color x y at pos
    have step : (levelGraph rules (2 * rk H G.color x y - 1)).Adj x y := Or.inl ⟨adj, by omega⟩
    have le := meeting_le.2 (Or.inr step.reachable)
    omega

private theorem inclusiveMeeting {x y : L} (ne : x ≠ y) :
    meeting rules x y ≤ 2 * rk H G.color x y ↔ (G.later ⊔ G.equal).Adj x y := by
  have bound : rk H G.color x y ≤ Fintype.card M := Finset.card_le_univ _
  constructor
  · intro le
    rcases (meeting_le (rules := rules) (x := x) (y := y)).1 le_rfl with big | path
    · omega
    · exact reachedHigh rules ne le path
  · rintro (low | eq)
    · exact ((earlyMeeting rules ne).2 low).le
    · exact meeting_le.2 (Or.inr (SimpleGraph.Adj.reachable
        (G := levelGraph rules (2 * rk H G.color x y)) (Or.inr ⟨eq, le_rfl⟩)))

private theorem sameMeeting {x y : L} (ne : x ≠ y) :
    meeting rules x y = 2 * rk H G.color x y ↔ G.equal.Adj x y := by
  constructor
  · intro eq
    exact ((inclusiveMeeting rules ne).1 eq.le).resolve_left
      (fun low => eq.not_lt ((earlyMeeting rules ne).2 low))
  · intro eq
    exact le_antisymm ((inclusiveMeeting rules ne).2 (Or.inr eq)) (le_of_not_gt
      (fun lt => G.apart _ _ ((earlyMeeting rules ne).1 lt) eq))

private def speciesLevel (n : ℕ) : ℕ := if 1 < n then 2 * n else 0

private def rankedSpecies : DatedTree M where
  clusters := H
  hierarchy := rules.tree
  date C := speciesLevel C.card
  increasing A ha B _ sub := by
    have pos := ((rules.tree.2.1 _ ha).1).card_pos
    have ab := Finset.card_lt_card sub
    apply Nat.cast_lt.mpr
    unfold speciesLevel
    split <;> split <;> omega

private theorem geneTreeExists [Fintype L] [DecidableEq L] [Nonempty L] :
    ∃ T : DatedTree L, (∀ x, T.date {x} = 0) ∧
      ∀ x y, T.divergence x y = (meeting rules x y : ℝ) := by
  have ultra : IsUltrametric (fun x y => (meeting rules x y : ℝ)) := by
    refine ⟨fun x y => congrArg Nat.cast (meetingSymm rules x y), fun x => ?_, fun x y ne => ?_,
      fun x y z => ?_⟩
    · simp [(meetingZero rules (x := x) (y := x)).2 rfl]
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt (meetingZero rules (x := x) (y := y)).1 ne))
    · rcases le_max_iff.mp (meetingTriangle rules x y z) with h | h
      · exact le_max_of_le_left (Nat.cast_le.mpr h)
      · exact le_max_of_le_right (Nat.cast_le.mpr h)
  obtain ⟨HT, date, tree, leaf, inc, pairs⟩ := (isUltrametric_iff_isDatedTreeMetric _).1 ultra
  refine ⟨⟨HT, tree, date, inc⟩, leaf, fun x y => ?_⟩
  obtain ⟨C, hc, hx, hy, heq, least⟩ := pairs x y
  obtain ⟨ha, hxa, hya, amin⟩ := lca_spec tree x y
  exact (congrArg date (Finset.Subset.antisymm (amin _ hc hx hy) (least _ ha hxa hya))).trans
    heq.symm

private theorem fitted [Fintype L] [DecidableEq L] (T : DatedTree L) (leaf : ∀ x, T.date {x} = 0)
    (pairs : ∀ x y, T.divergence x y = (meeting rules x y : ℝ)) :
    Phylogenetics.LaterDivergence.Explains T (rankedSpecies rules) G.later G.color ∧
      ∀ x y, G.equal.Adj x y ↔ x ≠ y ∧ T.divergence x y =
        (rankedSpecies rules).divergence (G.color x) (G.color y) := by
  have comp (x y : L) (ne : x ≠ y) :
      (G.later.Adj x y ↔ meeting rules x y < speciesLevel (rk H G.color x y)) ∧
      (G.equal.Adj x y ↔ meeting rules x y = speciesLevel (rk H G.color x y)) := by
    by_cases e : G.color x = G.color y
    · rw [rankSame rules.tree G.color e]
      change (_ ↔ _ < 0) ∧ (_ ↔ _ = 0)
      exact ⟨iff_of_false (fun h => rules.proper x y (Or.inl h) e) (Nat.not_lt_zero _),
        iff_of_false (fun h => rules.proper x y (Or.inr h) e) (mt (meetingZero rules).1 ne)⟩
    · obtain ⟨_, hx, hy, _⟩ := lca_spec rules.tree (G.color x) (G.color y)
      have size : 1 < rk H G.color x y := lt_of_not_ge (fun le => e
        (Finset.card_le_one.mp le _ hx _ hy))
      simpa [speciesLevel, size] using
        And.intro (earlyMeeting rules ne).symm (sameMeeting rules ne).symm
  refine ⟨⟨fun x => ?_, fun x y => ?_⟩, fun x y => ?_⟩
  · simp [rankedSpecies, speciesLevel, leaf]
  · rw [pairs]
    change _ ↔ (_ : ℝ) < ((speciesLevel (rk H G.color x y) : ℕ) : ℝ)
    rw [Nat.cast_lt]
    by_cases ne : x = y
    · subst y
      simp [rankSame rules.tree G.color (rfl : G.color x = G.color x), speciesLevel]
    · exact (comp x y ne).1
  · rw [pairs]
    change _ ↔ _ ∧ (_ : ℝ) = ((speciesLevel (rk H G.color x y) : ℕ) : ℝ)
    rw [Nat.cast_inj]
    by_cases ne : x = y
    · subst y
      simp
    · exact (comp x y ne).2.trans (and_iff_right ne).symm

private theorem pathRadius {k : ℕ} {x y : L} (p : (levelGraph rules k).Walk x y) :
    x = y ∨ 2 * rk H G.color x y ≤ k + 1 := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c ab _ ih =>
    have bound : 2 * rk H G.color a b ≤ k + 1 :=
      ab.elim And.right (fun h => Nat.le_succ_of_le h.2)
    rcases ih with rfl | bc
    · exact Or.inr bound
    · rcases le_max_iff.mp (rankTriangle rules.tree G.color a b c) with h | h <;>
        exact Or.inr (by omega)

private theorem speciesBound (x y : L) :
    speciesLevel (rk H G.color x y) ≤ meeting rules x y + 1 := by
  have bound : rk H G.color x y ≤ Fintype.card M := Finset.card_le_univ _
  rcases (meeting_le (rules := rules) (x := x) (y := y)).1 le_rfl with big | p
  · unfold speciesLevel
    split <;> omega
  · rcases pathRadius rules p.some with rfl | le
    · rw [rankSame rules.tree G.color (rfl : G.color x = G.color x)]
      exact Nat.zero_le _
    · unfold speciesLevel
      split <;> omega

private theorem changedEdge {V : Type*} {F K : SimpleGraph V} {x y : V} (p : F.Reachable x y)
    (apart : ¬ K.Reachable x y) : ∃ a b, F.Reachable x a ∧ F.Adj a b ∧ ¬ K.Reachable a b := by
  by_contra! unchanged
  apply apart
  exact (walkClosed (P := fun z => F.Reachable x z ∧ K.Reachable x z)
    (fun a b h e => ⟨h.1.trans e.reachable, h.2.trans (unchanged a b h.1 e)⟩) p
    ⟨.refl _, .refl _⟩).2

private theorem spansFrom {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (tree : IsHierarchy Finset.univ F) {A : Finset V} (ha : A ∈ F) {x : V} (hx : x ∈ A) :
    ∃ y ∈ A, lcaCluster F x y = A := by
  classical
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image A (fun z => (lcaCluster F x z).card) ⟨x, hx⟩
  obtain ⟨hd, hxd, _, least⟩ := lca_spec tree x y
  refine ⟨y, hy, Finset.Subset.antisymm (least _ ha hx hy) ?_⟩
  intro z hz
  obtain ⟨he, hxe, hze, _⟩ := lca_spec tree x z
  rcases tree.2.2.2 _ he _ hd with sub | sub | dis
  · exact sub hze
  · exact (Finset.eq_of_subset_of_card_le sub (hmax z hz)).ge hze
  · exact (Finset.disjoint_left.mp dis hxe hxd).elim

private theorem mem_of_div_le {V : Type} [Fintype V] [DecidableEq V] (T : DatedTree V)
    {A : Finset V} (ha : A ∈ T.clusters) {x y : V} (hx : x ∈ A)
    (h : T.divergence x y ≤ T.date A) : y ∈ A := by
  obtain ⟨hc, hxc, hy, _⟩ := lca_spec T.hierarchy x y
  rcases comparableAt T hc ha hxc hx with sub | sub
  · exact sub hy
  · by_contra miss
    exact h.not_gt (T.increasing _ ha _ hc (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun e => miss (e.ge hy)⟩))

private theorem atSpeciesTime [Fintype L] [DecidableEq L] (T : DatedTree L)
    (pairs : ∀ x y, T.divergence x y = (meeting rules x y : ℝ)) {A : Finset L}
    (ha : A ∈ T.clusters) {r : ℕ} (rlo : 1 < r) (rhi : r ≤ Fintype.card M)
    (time : T.date A = ((2 * r : ℕ) : ℝ)) :
    ∃ x y, lcaCluster T.clusters x y = A ∧ x ≠ y ∧
      (rankedSpecies rules).divergence (G.color x) (G.color y) = T.date A := by
  obtain ⟨x, hx⟩ := (T.hierarchy.2.1 _ ha).1
  obtain ⟨y, _, root⟩ := spansFrom T.hierarchy ha hx
  have met : meeting rules x y = 2 * r := Nat.cast_injective (R := ℝ)
    ((pairs x y).symm.trans ((congrArg T.date root).trans time))
  have no : ¬ (levelGraph rules (2 * r - 1)).Reachable x y := by
    intro p
    have le := (meeting_le (rules := rules) (x := x) (y := y)).2 (Or.inr p)
    omega
  have path := ((meeting_le (rules := rules) (x := x) (y := y)).1 met.le).resolve_left (by omega)
  obtain ⟨u, v, xu, edge, diff⟩ := changedEdge path no
  have uvtime : meeting rules u v = 2 * r := by
    have hi := (meeting_le (rules := rules) (x := u) (y := v)).2 (Or.inr edge.reachable)
    have lo : ¬ joined rules u v (2 * r - 1) := by
      rintro (big | reach)
      · omega
      · exact diff reach
    have lower := mt (meeting_le (rules := rules) (x := u) (y := v)).1 lo
    omega
  have rank : rk H G.color u v = r := by
    rcases edge with ⟨early, le⟩ | ⟨eq, le⟩
    · exact (diff (SimpleGraph.Adj.reachable (G := levelGraph rules (2 * r - 1))
        (Or.inl ⟨early, by omega⟩))).elim
    · by_contra nr
      exact diff (SimpleGraph.Adj.reachable (G := levelGraph rules (2 * r - 1))
        (Or.inr ⟨eq, by omega⟩))
  have inA (z : L) (xz : (levelGraph rules (2 * r)).Reachable x z) : z ∈ A := by
    apply mem_of_div_le T ha hx
    rw [pairs, time, Nat.cast_le]
    exact (meeting_le (rules := rules) (x := x) (y := z)).2 (Or.inr xz)
  obtain ⟨hc, _, _, least⟩ := lca_spec T.hierarchy u v
  have sameTime := (pairs u v).trans ((congrArg (fun n : ℕ => (n : ℝ)) uvtime).trans time.symm)
  refine ⟨u, v, ?_, edge.ne, ?_⟩
  · by_contra neq
    exact sameTime.not_lt (T.increasing _ hc _ ha (Finset.ssubset_iff_subset_ne.mpr
      ⟨least _ ha (inA u xu) (inA v (xu.trans edge.reachable)), neq⟩))
  · change ((speciesLevel (rk H G.color u v) : ℕ) : ℝ) = _
    rw [rank, time, speciesLevel, ite_eq_left rlo]

private structure Geometry {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (T : DatedTree V) (S : DatedTree W) (σ : V → W) : Prop where
  leaf : ∀ x, T.date {x} = S.date {σ x}
  below : ∀ A ∈ T.clusters, ∀ B ∈ T.clusters, B ⊂ A →
    ∀ x ∈ B, ∀ y ∈ B, S.divergence (σ x) (σ y) ≤ T.date A
  across : ∀ A ∈ T.clusters, ∀ C ∈ S.clusters, 1 < C.card → T.date A = S.date C →
    ∀ x ∈ A, ∀ y ∈ A, S.divergence (σ x) (σ y) ≤ T.date A
  tight : ∀ A ∈ T.clusters, ∀ C ∈ S.clusters, 1 < C.card → T.date A = S.date C →
    ∃ x y, lcaCluster T.clusters x y = A ∧ x ≠ y ∧ S.divergence (σ x) (σ y) = T.date A

private theorem geometryOfLevels [Fintype L] [DecidableEq L] (T : DatedTree L)
    (leaf : ∀ x, T.date {x} = 0) (pairs : ∀ x y, T.divergence x y = (meeting rules x y : ℝ)) :
    Geometry T (rankedSpecies rules) G.color := by
  have integer (A : Finset L) (ha : A ∈ T.clusters) : ∃ k : ℕ, T.date A = k := by
    obtain ⟨x, hx⟩ := (T.hierarchy.2.1 _ ha).1
    obtain ⟨y, _, root⟩ := spansFrom T.hierarchy ha hx
    exact ⟨_, (congrArg T.date root).symm.trans (pairs x y)⟩
  have bound (A : Finset L) (ha : A ∈ T.clusters) (x y : L) (hx : x ∈ A) (hy : y ∈ A) :
      (meeting rules x y : ℝ) ≤ T.date A := by
    obtain ⟨hc, _, _, least⟩ := lca_spec T.hierarchy x y
    exact (pairs x y).symm.trans_le (dateMono T hc ha (least _ ha hx hy))
  refine ⟨(fitted rules T leaf pairs).1.1, ?_, ?_, ?_⟩
  · intro A ha B hb sub x hx y hy
    obtain ⟨i, hi⟩ := integer B hb
    obtain ⟨j, hj⟩ := integer A ha
    have lt := T.increasing _ hb _ ha sub
    rw [hi, hj, Nat.cast_lt] at lt
    have le := bound B hb x y hx hy
    rw [hi, Nat.cast_le] at le
    rw [hj]
    exact Nat.cast_le.mpr ((speciesBound rules x y).trans (by omega))
  · intro A ha C _ size time x hx y hy
    have age : T.date A = ((2 * C.card : ℕ) : ℝ) := by simpa [rankedSpecies, speciesLevel, size]
      using time
    have le := bound A ha x y hx hy
    rw [age, Nat.cast_le] at le
    rw [age]
    apply Nat.cast_le.mpr
    change speciesLevel (rk H G.color x y) ≤ 2 * C.card
    have sb := speciesBound rules x y
    unfold speciesLevel at sb ⊢
    split at sb <;> split <;> omega
  · intro A ha C _ size time
    apply atSpeciesTime rules T pairs ha size (Finset.card_le_univ C)
    simpa [rankedSpecies, speciesLevel, size] using time

end Metric

section Children

variable {L : Type} [Fintype L] [DecidableEq L]

private theorem childAt (T : DatedTree L) {A : Finset L} (ha : A ∈ T.clusters)
    (size : 1 < A.card) {x : L} (hx : x ∈ A) : ∃ B, IsChild T A B ∧ x ∈ B := by
  classical
  have one : {x} ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx,
    fun eq => size.ne (Eq.trans (Finset.card_singleton x).symm (congrArg Finset.card eq))⟩
  obtain ⟨B, hb, hmax⟩ := Finset.exists_max_image
    (T.clusters.filter fun C => x ∈ C ∧ C ⊂ A) Finset.card
    ⟨{x}, Finset.mem_filter.mpr ⟨T.hierarchy.2.2.1 x (Finset.mem_univ _),
      Finset.mem_singleton_self _, one⟩⟩
  obtain ⟨member, xb, sub⟩ := Finset.mem_filter.mp hb
  refine ⟨B, ⟨ha, member, sub, ?_⟩, xb⟩
  rintro C hc ⟨bc, ca⟩
  exact (Finset.card_lt_card bc).not_ge (hmax C (Finset.mem_filter.mpr ⟨hc, bc.subset xb, ca⟩))

private theorem withinChild (T : DatedTree L) {A B C : Finset L} (child : IsChild T A B)
    (hc : C ∈ T.clusters) {x : L} (xb : x ∈ B) (xc : x ∈ C) (ca : C ⊂ A) : C ⊆ B := by
  rcases comparableAt T hc child.2.1 xc xb with sub | sub
  · exact sub
  · by_contra miss
    exact child.2.2.2 _ hc ⟨Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun e => miss e.ge⟩, ca⟩

private theorem parentUnique (T : DatedTree L) {A B D : Finset L} (c : IsChild T A B)
    (d : IsChild T D B) : A = D := by
  obtain ⟨x, xb⟩ := (T.hierarchy.2.1 _ c.2.1).1
  by_contra ne
  rcases comparableAt T c.1 d.1 (c.2.2.1.subset xb) (d.2.2.1.subset xb) with sub | sub
  · exact d.2.2.2 _ c.1 ⟨c.2.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩⟩
  · exact c.2.2.2 _ d.1 ⟨d.2.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm ne⟩⟩

private theorem differentChildLca (T : DatedTree L) {A B D : Finset L} (c : IsChild T A B)
    (d : IsChild T A D) (diff : B ≠ D) {x y : L} (xb : x ∈ B) (yd : y ∈ D) :
    lcaCluster T.clusters x y = A := by
  obtain ⟨hc, hx, hy, least⟩ := lca_spec T.hierarchy x y
  by_contra ne
  have sub := least _ c.1 (c.2.2.1.subset xb) (d.2.2.1.subset yd)
  have cb := withinChild T c hc xb hx (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  have db := withinChild T c d.2.1 (cb hy) yd d.2.2.1
  have bd := withinChild T d c.2.1 yd (cb hy) c.2.2.1
  exact diff (Finset.Subset.antisymm bd db)

variable {M : Type} [Fintype M] [DecidableEq M]
    (T : DatedTree L) (S : DatedTree M) (σ : L → M)

private def Tight (A : Finset L) (p : L × L) : Prop :=
  lcaCluster T.clusters p.1 p.2 = A ∧ p.1 ≠ p.2 ∧ S.divergence (σ p.1) (σ p.2) = T.date A

private def Demand (B : Finset L) (x : L) : Prop :=
  x ∈ B ∧ ∃ A, IsChild T A B ∧ ∃ h : ∃ p, Tight T S σ A p,
    x = h.choose.1 ∨ x = h.choose.2

private theorem demandUnique {B : Finset L} {x y : L} (hx : Demand T S σ B x)
    (hy : Demand T S σ B y) : x = y := by
  obtain ⟨xb, A, c, h, sel⟩ := hx
  obtain ⟨yb, D, d, h', sel'⟩ := hy
  obtain rfl := parentUnique T c d
  have notBoth (one : h.choose.1 ∈ B) (two : h.choose.2 ∈ B) : False := by
    have le := (lca_spec T.hierarchy _ _).2.2.2 B c.2.1 one two
    exact c.2.2.1.not_ge (h.choose_spec.1 ▸ le)
  rcases sel with rfl | rfl <;> rcases sel' with rfl | rfl
  · rfl
  · exact (notBoth xb yb).elim
  · exact (notBoth yb xb).elim
  · rfl

private noncomputable def markers : (A : Finset L) → A ∈ T.clusters → {x // x ∈ A} := by
  classical
  exact fun B hb => if h : ∃ x, Demand T S σ B x then ⟨h.choose, h.choose_spec.1⟩
    else (T.hierarchy.2.1 B hb).1.to_subtype.some

private theorem selected {B : Finset L} (hb : B ∈ T.clusters) {x : L} (h : Demand T S σ B x) :
    (markers T S σ B hb).val = x := by
  have existsDemand : ∃ z, Demand T S σ B z := ⟨x, h⟩
  simpa only [markers, dite_eq_left existsDemand] using
    demandUnique T S σ existsDemand.choose_spec h

end Children

section Witnesses

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] {σ : L → M}

private def Strong (Q : Scenario σ) (A : Finset L) (x : L) : Prop :=
  x ∈ A ∧ ∀ U ∈ Q.gene.clusters, x ∈ U → U ⊆ A → σ x ∈ Q.anchor U

private theorem strongWitness (Q : Scenario σ) {A : Finset L} {x : L} (h : Strong Q A x) :
    Q.Witness A x := by
  refine ⟨h.1, ?_⟩
  rintro U V ua xv ⟨c, dis⟩
  exact Finset.disjoint_left.mp dis (h.2 U c.1 (c.2.2.1.subset xv) ua)
    (h.2 V c.2.1 xv (c.2.2.1.subset.trans ua))

private theorem liftStrong (Q : Scenario σ) {A B : Finset L} (c : IsChild Q.gene A B)
    (vert : Q.anchor B ⊆ Q.anchor A) {x : L} (w : Strong Q B x) : Strong Q A x := by
  refine ⟨c.2.2.1.subset w.1, fun U hu xu ua => ?_⟩
  rcases eq_or_ne U A with rfl | ne
  · exact vert (w.2 B c.2.1 w.1 le_rfl)
  · exact w.2 U hu xu (withinChild Q.gene c hu w.1 xu (Finset.ssubset_iff_subset_ne.mpr ⟨ua, ne⟩))

private theorem allWitnessed (Q : Scenario σ) (vertical : ∀ A ∈ Q.gene.clusters, 1 < A.card →
    ∃ B, IsChild Q.gene A B ∧ Q.anchor B ⊆ Q.anchor A) (A : Finset L) (ha : A ∈ Q.gene.clusters) :
    ∃ x, Strong Q A x := by
  induction n : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases size : 1 < A.card
    · obtain ⟨B, c, sub⟩ := vertical A ha size
      obtain ⟨x, w⟩ := ih _ ((Finset.card_lt_card c.2.2.1).trans_eq n) B c.2.1 rfl
      exact ⟨x, liftStrong Q c sub w⟩
    · obtain ⟨x, hx⟩ := (Q.gene.hierarchy.2.1 A ha).1
      refine ⟨x, hx, fun U _ xu ua => ?_⟩
      have eq : U = {x} := Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr
        (Finset.card_le_one.mp (le_of_not_gt size) y (ua hy) x hx))
        (Finset.singleton_subset_iff.mpr xu)
      rw [eq, Q.leafAnchor]
      exact Finset.mem_singleton_self _

private theorem endpointContains (Q : Scenario σ) {A : Finset L} (ha : A ∈ Q.gene.clusters)
    {C : Finset M} (hc : C ∈ Q.species.clusters) {z : M} (za : z ∈ Q.anchor A) (zc : z ∈ C)
    (time : Q.species.date C ≤ Q.gene.date A) : C ⊆ Q.anchor A := by
  rcases comparableAt Q.species hc (Q.inSpecies A ha) zc za with sub | sub
  · exact sub
  · by_contra miss
    exact time.not_gt (Q.upper A ha C hc (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun e => miss e.ge⟩))

private theorem endpointLeaf (Q : Scenario σ) {A : Finset L} (ha : A ∈ Q.gene.clusters)
    {u v : M} (hu : u ∈ Q.anchor A) (time : Q.species.divergence u v ≤ Q.gene.date A) :
    v ∈ Q.anchor A := by
  obtain ⟨hc, hx, hy, _⟩ := lca_spec Q.species.hierarchy u v
  exact endpointContains Q ha hc hu hx time hy

variable (Q : Scenario σ) (d : Geometry Q.gene Q.species σ)
    (located : ∀ A (ha : A ∈ Q.gene.clusters), σ (markers Q.gene Q.species σ A ha) ∈ Q.anchor A)

include d located in
private theorem followChild {A B : Finset L} (c : IsChild Q.gene A B)
    (m : (markers Q.gene Q.species σ A c.1).val ∈ B) : Q.anchor B ⊆ Q.anchor A := by
  have hit := endpointLeaf Q c.1 (located _ c.1)
    (d.below A c.1 B c.2.1 c.2.2.1 _ m _ (markers Q.gene Q.species σ B c.2.1).2)
  exact endpointContains Q c.1 (Q.inSpecies B c.2.1) hit (located _ c.2.1)
    ((Q.lower B c.2.1).trans (Q.gene.increasing _ c.2.1 _ c.1 c.2.2.1).le)

include d located in
private theorem witnesses (A : Finset L) (ha : A ∈ Q.gene.clusters) : ∃ x, Strong Q A x := by
  apply allWitnessed Q _ A ha
  intro U hu size
  obtain ⟨B, c, inside⟩ := childAt Q.gene hu size (markers Q.gene Q.species σ U hu).2
  exact ⟨B, c, followChild Q d located c inside⟩

include d located in
private theorem descendant {A : Finset L} (ha : A ∈ Q.gene.clusters)
    (size : 1 < (Q.anchor A).card)
    (time : Q.gene.date A = Q.species.date (Q.anchor A)) {B : Finset L} (c : IsChild Q.gene A B) :
    Q.anchor B ⊂ Q.anchor A := by
  have hit := endpointLeaf Q ha (located _ ha)
    (d.across A ha _ (Q.inSpecies _ ha) size time _ (markers Q.gene Q.species σ A ha).2 _
      (c.2.2.1.subset (markers Q.gene Q.species σ B c.2.1).2))
  have lt := (Q.gene.increasing _ c.2.1 _ ha c.2.2.1).trans_eq time
  have low := Q.lower B c.2.1
  refine Finset.ssubset_iff_subset_ne.mpr ⟨endpointContains Q ha
    (Q.inSpecies B c.2.1) hit (located _ _) (low.trans (lt.le.trans_eq time.symm)), ?_⟩
  exact fun e => (low.trans_lt lt).ne (congrArg Q.species.date e)

private theorem replaceTips (U : DatedTree M) {C B D : Finset M} (hc : C ∈ U.clusters)
    (hb : B ∈ U.clusters) (hd : D ∈ U.clusters) (bc : B ⊂ C) (dc : D ⊂ C) {x y w z : M}
    (xb : x ∈ B) (wb : w ∈ B) (yd : y ∈ D) (zd : z ∈ D) (far : U.divergence x y = U.date C) :
    lcaCluster U.clusters w z = C := by
  have low {R : Finset M} (hr : R ∈ U.clusters) (sub : R ⊂ C) {u v : M} (hu : u ∈ R)
      (hv : v ∈ R) : U.divergence u v < U.date C := by
    obtain ⟨ha, _, _, least⟩ := lca_spec U.hierarchy u v
    exact (dateMono U ha hr (least _ hr hu hv)).trans_lt (U.increasing _ hr _ hc sub)
  obtain ⟨ha, hw, hz, least⟩ := lca_spec U.hierarchy w z
  by_contra ne
  have between := low ha (Finset.ssubset_iff_subset_ne.mpr
    ⟨least _ hc (bc.subset wb) (dc.subset zd), ne⟩) hw hz
  have wy := (divergenceTriangle U w z y).trans_lt (max_lt between (low hd dc zd yd))
  exact far.not_lt ((divergenceTriangle U x w y).trans_lt (max_lt (low hb bc xb wb) wy))

include d located in
private theorem forkWitnesses {A : Finset L} (ha : A ∈ Q.gene.clusters)
    (size : 1 < (Q.anchor A).card) (time : Q.gene.date A = Q.species.date (Q.anchor A)) :
    ∃ x y, Q.Witness A x ∧ Q.Witness A y ∧ lcaCluster Q.gene.clusters x y = A ∧
      lcaCluster Q.species.clusters (σ x) (σ y) = Q.anchor A := by
  have has : ∃ p, Tight Q.gene Q.species σ A p := by
    obtain ⟨x, y, root, ne, age⟩ := d.tight A ha _ (Q.inSpecies _ ha) size time
    exact ⟨(x, y), root, ne, age⟩
  obtain ⟨root, ne, age⟩ := has.choose_spec
  obtain ⟨_, hx, hy, least⟩ := lca_spec Q.gene.hierarchy has.choose.1 has.choose.2
  have big : 1 < A.card := lt_of_not_ge
    (fun le => ne (Finset.card_le_one.mp le _ (root.le hx) _ (root.le hy)))
  obtain ⟨B, b, xb⟩ := childAt Q.gene ha big (root.le hx)
  obtain ⟨D, c, yd⟩ := childAt Q.gene ha big (root.le hy)
  have diff : B ≠ D := fun bd => b.2.2.1.not_ge (root.ge.trans (least _ b.2.1 xb (bd.ge yd)))
  have mb := located _ b.2.1
  have md := located _ c.2.1
  have demandB : Demand Q.gene Q.species σ B has.choose.1 := ⟨xb, A, b, has, Or.inl rfl⟩
  have demandD : Demand Q.gene Q.species σ D has.choose.2 := ⟨yd, A, c, has, Or.inr rfl⟩
  rw [selected Q.gene Q.species σ b.2.1 demandB] at mb
  rw [selected Q.gene Q.species σ c.2.1 demandD] at md
  obtain ⟨w, hw⟩ := witnesses Q d located B b.2.1
  obtain ⟨z, hz⟩ := witnesses Q d located D c.2.1
  have bc := descendant Q d located ha size time b
  have dc := descendant Q d located ha size time c
  exact ⟨w, z, strongWitness _ (liftStrong _ b bc.subset hw),
    strongWitness _ (liftStrong _ c dc.subset hz), differentChildLca Q.gene b c diff hw.1 hz.1,
    replaceTips Q.species (Q.inSpecies _ ha) (Q.inSpecies _ b.2.1)
      (Q.inSpecies _ c.2.1) bc dc mb (hw.2 B b.2.1 hw.1 le_rfl)
      md (hz.2 D c.2.1 hz.1 le_rfl) (age.trans time)⟩

include d located in
private theorem guidedRestricted : Q.Restricted := by
  constructor
  · intro A ha
    obtain ⟨x, hx⟩ := witnesses Q d located A ha
    exact ⟨x, strongWitness _ hx⟩
  · intro A ha size time
    exact ⟨fun _ => descendant Q d located ha size time, forkWitnesses Q d located ha size time⟩

end Witnesses

private theorem restrictedOfConditions {L M : Type} [Fintype L] [DecidableEq L]
    [Nonempty L] [Fintype M] [DecidableEq M] {G : Partition L M} (h : G.Conditions) :
    ∃ Q : Scenario G.color, Q.Restricted ∧ Scenario.Explains G Q := by
  obtain ⟨H, rules⟩ := cutRules h
  obtain ⟨T, leaf, pairs⟩ := geneTreeExists rules
  have geom := geometryOfLevels rules T leaf pairs
  obtain ⟨Q, ht, hs, marks⟩ := exists_reconciliation T (rankedSpecies rules) G.color geom.leaf
    (markers T (rankedSpecies rules) G.color)
  have transfer (U : DatedTree L) (S : DatedTree M) (d : Geometry U S G.color)
      (ht' : Q.gene = U) (hs' : Q.species = S)
      (loc : ∀ A (ha : A ∈ U.clusters), G.color (markers U S G.color A ha) ∈ Q.anchor A) :
      Q.Restricted := by
    subst U
    subst S
    exact guidedRestricted Q d loc
  refine ⟨Q, transfer _ _ geom ht hs marks, ?_⟩
  change _ ∧ _
  simpa only [ht, hs] using fitted rules T leaf pairs

/-- **Characterization of explainability.** A colored three-partition on a finite nonempty gene
set has a relaxed explaining scenario exactly when $G_<$ and $G_=$ are properly colored, $G_<$
and $G_>$ contain no induced $P_4$, and a species hierarchy displays all required triples and
no forbidden triple. The construction uses the first connection levels of gene pairs in nested
graphs, adding later edges just before the species divergence and equal edges at it. This proves
existence and makes no claim about a RAM running-time bound.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorem 10 and Corollary 8)][schaller2023relative] (not read; unverified). -/
public theorem explainable_iff_conditions {L M : Type} [Fintype L] [DecidableEq L]
    [Nonempty L] [Fintype M] [DecidableEq M] {G : Partition L M} :
    G.Explainable ↔ G.Conditions := by
  exact ⟨necessaryConditions, fun h => (restrictedOfConditions h).imp (fun _ w => w.2)⟩

/-- **Equivalence of restricted and relaxed scenarios.** On a finite nonempty gene set,
$\mathscr G$ is explained by some relaxed scenario if and only if it is explained by one in
which every gene vertex has a transfer-free witness, each child of a speciation maps strictly
below its image, and two witnesses realize both least common ancestors at each speciation.
The witnesses and the reconciliation are constructed from the recognition conditions; there is
no assertion here about RAM running time.

Source: [D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorem 13)][schaller2023relative] (not read; unverified). -/
public theorem explainable_iff_restricted {L M : Type} [Fintype L] [DecidableEq L]
    [Nonempty L] [Fintype M] [DecidableEq M] {G : Partition L M} : G.Explainable ↔
    ∃ Q : Scenario G.color, Q.Restricted ∧ Scenario.Explains G Q :=
  ⟨fun h => restrictedOfConditions (necessaryConditions h), fun ⟨Q, _, e⟩ => ⟨Q, e⟩⟩

end Domains.Biology.Phylogenetics.RelativeDivergence.Realization
