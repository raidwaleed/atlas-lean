/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP

/-!
# Rooted subtree prune and regraft distance belongs to NP

The certificate lists intermediate labelled trees together with distance tables for all
vertices of each tree, including the two input trees.
-/

namespace WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Diameter

variable {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Y}

private theorem step_transport {T U T' U' : UnrootedBinaryTree Y}
    (hT : T.Iso T') (hU : U.Iso U') (h : IsRSPRStep ρ T U) : IsRSPRStep ρ T' U' := by
  have eqs {V W : UnrootedBinaryTree Y} (e : V.Iso W) : edgeSplits W = edgeSplits V := by
    rw [← splitSet_eq_edgeSplits V ρ, ← splitSet_eq_edgeSplits W ρ, splitSet, splitSet,
      clusterSet_eq_of_iso e ρ]
  simpa only [IsRSPRStep, RootedRestrictionsAgree, DisplaysQuartet, eqs hT, eqs hU] using h

omit [Fintype Y] [DecidableEq Y] in
private theorem iso_symm {T U : UnrootedBinaryTree Y} (h : T.Iso U) : U.Iso T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x => by rw [← he, RelIso.symm_apply_apply]⟩

private theorem route_cons {T U W : UnrootedBinaryTree Y} {k : ℕ}
    (h : IsRSPRStep ρ T U) (r : RSPRReachIn ρ k U W) : RSPRReachIn ρ (k + 1) T W := by
  obtain ⟨f, h₀, h₁, hf⟩ := r
  refine ⟨Fin.cons T f, Fin.cons_zero .., ?_, ?_⟩
  · rwa [← Fin.succ_last, Fin.cons_succ]
  · intro i
    cases i using Fin.cases with
    | zero => rwa [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h₀]
    | succ i => rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]; exact hf i

private theorem route_snoc {T U W : UnrootedBinaryTree Y} {k : ℕ}
    (r : RSPRReachIn ρ k T U) (h : IsRSPRStep ρ W U) : RSPRReachIn ρ (k + 1) T W := by
  obtain ⟨f, h₀, h₁, hf⟩ := r
  refine ⟨Fin.snoc f W, ?_, ?_, ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h₀]
  · rw [Fin.snoc_last]; exact ⟨RelIso.refl _, fun _ => rfl⟩
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      refine step_transport (iso_symm h₁) ⟨RelIso.refl _, fun _ => rfl⟩ ?_
      obtain ⟨A, ha, hu, hw, h₁, h₂⟩ := h
      exact ⟨A, ha, hw, hu, fun a b c d e f g => (h₁ a b c d e f g).symm,
        fun a b c d e f g => (h₂ a b c d e f g).symm⟩
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hf i

private def withoutLeaf (x : Y) (H : Finset (Finset Y)) :=
  (H.image fun C => C.erase x).filter Finset.Nonempty

omit [Fintype Y] in
private theorem erase_binary {S : Finset Y} {H : Finset (Finset Y)} (h : IsBinaryHierarchy S H)
    {x : Y} (hne : (S.erase x).Nonempty) : IsBinaryHierarchy (S.erase x) (withoutLeaf x H) := by
  have mem {D : Finset Y} : D ∈ withoutLeaf x H ↔ (∃ C ∈ H, C.erase x = D) ∧ D.Nonempty := by
    simp [withoutLeaf]
  refine ⟨mem.mpr ⟨⟨S, h.1, rfl⟩, hne⟩, ?_, ?_, ?_, ?_⟩
  · intro A ha
    obtain ⟨⟨C, hc, rfl⟩, hn⟩ := mem.mp ha
    exact ⟨hn, Finset.erase_subset_erase x (h.2.1 _ hc).2⟩
  · intro a ha
    obtain ⟨hne, has⟩ := Finset.mem_erase.mp ha
    exact mem.mpr ⟨⟨{a}, h.2.2.1 a has, Finset.erase_eq_of_notMem (by simp [Ne.symm hne])⟩,
      Finset.singleton_nonempty a⟩
  · intro A ha B hb
    obtain ⟨⟨C, hc, rfl⟩, -⟩ := mem.mp ha
    obtain ⟨⟨D, hd, rfl⟩, -⟩ := mem.mp hb
    rcases h.2.2.2.1 C hc D hd with hcd | hdc | hdis
    · exact Or.inl (Finset.erase_subset_erase x hcd)
    · exact Or.inr (Or.inl (Finset.erase_subset_erase x hdc))
    · exact Or.inr (Or.inr (hdis.mono (Finset.erase_subset ..) (Finset.erase_subset ..)))
  · intro A ha hlarge
    let F := H.filter fun C => C.erase x = A
    have hf : F.Nonempty := by simpa [F, Finset.Nonempty] using (mem.mp ha).1
    obtain ⟨C, hc, hmin⟩ := Finset.exists_min_image F Finset.card hf
    obtain ⟨hcH, he⟩ := Finset.mem_filter.mp hc
    subst A
    obtain ⟨B, hb, D, hd, hdis, hu⟩ := h.2.2.2.2 _ hcH (hlarge.trans_le Finset.card_erase_le)
    have hcard := Finset.card_union_of_disjoint hdis
    rw [hu] at hcard
    have hb' := Finset.card_pos.mpr (h.2.1 _ hb).1
    have hd' := Finset.card_pos.mpr (h.2.1 _ hd).1
    have heq := congrArg (fun E => E.erase x) hu
    rw [Finset.erase_union_distrib] at heq
    refine ⟨_, mem.mpr ⟨⟨B, hb, rfl⟩, ?_⟩, _, mem.mpr ⟨⟨D, hd, rfl⟩, ?_⟩,
      hdis.mono (Finset.erase_subset ..) (Finset.erase_subset ..), heq⟩
    · by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.empty_union] at heq
      have := hmin D (Finset.mem_filter.mpr ⟨hd, heq⟩)
      omega
    · by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.union_empty] at heq
      have := hmin B (Finset.mem_filter.mpr ⟨hb, heq⟩)
      omega

private def liftLeaf (ρ x : Y) (H : Finset (Finset Y)) :=
  insert (Finset.univ.erase ρ) (withoutLeaf x H ∪ {{x}})

private theorem raise_leaf (hY : 3 ≤ Fintype.card Y) {x : Y} (hx : x ≠ ρ)
    (T : UnrootedBinaryTree Y) : ∃ U, IsRSPRStep ρ T U ∧
      clusterSet U ρ = liftLeaf ρ x (clusterSet T ρ) := by
  have hx' : x ∈ (Finset.univ.erase ρ) := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  have hne : ((Finset.univ.erase ρ).erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx', Finset.card_erase_of_mem
      (Finset.mem_univ ρ), Finset.card_univ]
    omega
  have hH := isBinaryHierarchy_clusterSet T ρ
  have hB := isBinaryHierarchy_combine (erase_binary hH hne) (isBinaryHierarchy_singleton x)
    (by simp) (by rw [Finset.union_singleton, Finset.insert_erase hx'])
  obtain ⟨U, hU⟩ := exists_clusterSet_eq ρ _ hB
  have edge (V : UnrootedBinaryTree Y) : ({x} : Finset Y) ∈ edgeSplits V := by
    rw [← splitSet_eq_edgeSplits V ρ]
    exact Finset.mem_union_left _ ((isBinaryHierarchy_clusterSet V ρ).2.2.1 x hx')
  refine ⟨U, ⟨{x}, by simp [Ne.symm hx], edge T, edge U, ?_, ?_⟩, hU⟩
  · intro a ha b hb c hc hn
    simp only [Finset.mem_compl, Finset.mem_singleton] at ha hb hc
    have hcr : c ≠ ρ := by simp at hn; tauto
    have aux (V : UnrootedBinaryTree Y) : DisplaysQuartet V a b c ρ ↔
        ∃ C ∈ clusterSet V ρ, a ∈ C ∧ b ∈ C ∧ c ∉ C := by
      rw [DisplaysQuartet, ← splitSet_eq_edgeSplits V ρ]
      constructor
      · rintro ⟨C, hm, ha', hb', hc', hr⟩
        rcases Finset.mem_union.mp hm with h | h
        · exact ⟨C, h, ha', hb', hc'⟩
        obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp h
        exact (hr (Finset.mem_compl.mpr (notMem_of_mem_clusterSet V ρ hd))).elim
      · rintro ⟨C, h, ha', hb', hc'⟩
        exact ⟨_, Finset.mem_union_left _ h, ha', hb', hc', notMem_of_mem_clusterSet V ρ h⟩
    rw [aux, aux, hU]
    constructor
    · rintro ⟨C, hm, ha', hb', hc'⟩
      have hax := Finset.mem_erase.mpr ⟨ha, ha'⟩
      exact ⟨C.erase x, Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨C, hm, rfl⟩, a, hax⟩)), hax,
        Finset.mem_erase.mpr ⟨hb, hb'⟩, fun h => hc' (Finset.mem_of_mem_erase h)⟩
    · rintro ⟨C, hm, ha', hb', hc'⟩
      rcases Finset.mem_insert.mp hm with rfl | h
      · exact (hc' (Finset.mem_erase.mpr ⟨hcr, Finset.mem_univ _⟩)).elim
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
        exact ⟨D, hd, Finset.mem_of_mem_erase ha', Finset.mem_of_mem_erase hb',
          fun h => hc' (Finset.mem_erase.mpr ⟨hc, h⟩)⟩
      · rw [Finset.mem_singleton.mp h] at ha'
        exact (ha (Finset.mem_singleton.mp ha')).elim
  · intro a ha b hb c hc hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hn
    exact (hn.1.1 ((ha.resolve_left hn.1.2.2).trans (hb.resolve_left hn.2.1.2).symm)).elim

private def OnlyWithin (A : Finset Y) (H K : Finset (Finset Y)) : Prop :=
  ∀ C ∈ H, C ∉ K → C ⊆ A

private theorem shrink_diff {A : Finset Y} {x : Y} {H K : Finset (Finset Y)}
    (h : OnlyWithin (insert x A) H K) : OnlyWithin A (liftLeaf ρ x H) (liftLeaf ρ x K) := by
  intro C hc hn
  simp only [liftLeaf, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, withoutLeaf,
    Finset.mem_filter, Finset.mem_image] at hc hn
  rcases hc with h | ⟨⟨D, hd, rfl⟩, hne⟩ | h
  · exact (hn (Or.inl h)).elim
  · have hs := h D hd fun hk => hn (Or.inr (Or.inl ⟨⟨D, hk, rfl⟩, hne⟩))
    intro a ha
    exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase ha))).resolve_left
      (Finset.mem_erase.mp ha).1
  · exact (hn (Or.inr (Or.inr h))).elim

private theorem short_route (hY : 3 ≤ Fintype.card Y) (T U : UnrootedBinaryTree Y) :
    ∃ k ≤ 2 * Fintype.card Y, RSPRReachIn ρ k T U := by
  have aux (A : Finset Y) (ha : ρ ∉ A)
      (ht : OnlyWithin A (clusterSet T ρ) (clusterSet U ρ))
      (hu : OnlyWithin A (clusterSet U ρ) (clusterSet T ρ)) :
      ∃ k ≤ 2 * A.card, RSPRReachIn ρ k T U := by
    induction A using Finset.induction_on generalizing T U with
    | empty =>
      have sub {V W : UnrootedBinaryTree Y} (h : OnlyWithin ∅ (clusterSet V ρ) (clusterSet W ρ)) :
          clusterSet V ρ ⊆ clusterSet W ρ := by
        intro C hc
        by_contra hn
        exact ((isBinaryHierarchy_clusterSet V ρ).2.1 _ hc).1.ne_empty
          (Finset.subset_empty.mp (h C hc hn))
      exact ⟨0, Nat.zero_le _, fun _ => T, rfl,
        iso_of_clusterSet_eq ρ (Finset.Subset.antisymm (sub ht) (sub hu)), fun i => i.elim0⟩
    | @insert x A hx ih =>
      simp only [Finset.mem_insert, not_or] at ha
      obtain ⟨V, hv, ev⟩ := raise_leaf hY (Ne.symm ha.1) T
      obtain ⟨W, hw, ew⟩ := raise_leaf hY (Ne.symm ha.1) U
      obtain ⟨k, hk, hr⟩ := ih V W ha.2 (by rw [ev, ew]; exact shrink_diff ht)
        (by rw [ev, ew]; exact shrink_diff hu)
      exact ⟨k + 1 + 1, by rw [Finset.card_insert_of_notMem hx]; omega,
        route_cons hv (route_snoc hr hw)⟩
  obtain ⟨k, hk, hr⟩ := aux (Finset.univ.erase ρ) (by simp)
    (fun C hc _ => ((isBinaryHierarchy_clusterSet T ρ).2.1 C hc).2)
    (fun C hc _ => ((isBinaryHierarchy_clusterSet U ρ).2.1 C hc).2)
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _)), hr⟩

end Diameter

open MetaMathlibExt.Complexity.NPComplete

private abbrev Table := GeodeticSet.Table
private abbrev State := TreeData × Table
private abbrev Cert := Table × Table × List State
private abbrev Tree (m : ℕ) := UnrootedBinaryTree (Fin (m + 1))

private def Correct (s : State) : Prop :=
  GeodeticSet.Levels s.1.1 s.1.2.1 (List.range s.1.1) s.2

private def Represents {m : ℕ} (s : State) (U : Tree m) : Prop :=
  ∃ h : IsPhyloTree (m + 1) s.1, Correct s ∧ (toTree h).Iso U

private def Accepts (i : RSPRDistanceInstance) (c : Cert) : Prop :=
  2 ≤ i.1 ∧ c.2.2.length ≤ i.2.2.2 ∧
    ∃ f : Fin (c.2.2.length + 1) → Tree i.1,
      (∀ j, Represents (((i.2.1, c.1) :: c.2.2).get j) (f j)) ∧
      Represents (i.2.2.1, c.2.1) (f (Fin.last c.2.2.length)) ∧
      ∀ j : Fin c.2.2.length, IsRSPRStep (Fin.last i.1) (f j.castSucc) (f j.succ)

private theorem sound {i : RSPRDistanceInstance} {c : Cert} (h : Accepts i c) :
    2 ≤ i.1 ∧ RSPRDistanceFeasible i := by
  obtain ⟨hm, hk, f, hf, hg, hs⟩ := h
  obtain ⟨h₁, -, hstart⟩ := hf 0
  obtain ⟨h₂, -, hend⟩ := hg
  change IsPhyloTree (i.1 + 1) i.2.1 at h₁
  let g := fun j => if j = 0 then toTree h₁ else f j
  have hgf (j) : (f j).Iso (g j) := by
    unfold g
    split
    · subst j; exact iso_symm hstart
    · exact ⟨RelIso.refl _, fun _ => rfl⟩
  refine ⟨hm, h₁, h₂, le_trans (Nat.sInf_le (m := c.2.2.length) ?_) hk⟩
  refine ⟨g, by simp [g], iso_of_clusterSet_eq (Fin.last i.1) ?_,
    fun j => step_transport (hgf _) (hgf _) (hs j)⟩
  rw [← clusterSet_eq_of_iso (hgf _) _, clusterSet_eq_of_iso hend _]

private theorem present_tree {m : ℕ} (U : Tree m) :
    ∃ t : TreeData, ∃ h : IsPhyloTree (m + 1) t, (toTree h).Iso U := by
  classical
  let n := Fintype.card U.V
  let e : Fin n ≃ U.V := (Fintype.equivFin U.V).symm
  let E := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ U.G.Adj (e p.1) (e p.2)).image fun p => (p.1.val, p.2.val)
  let f (x : Fin (m + 1)) := (e.symm (U.label x)).val
  let t : TreeData := (n, E.toList, List.ofFn f)
  have mem (u v : Fin n) : (u.val, v.val) ∈ E.toList ↔ u < v ∧ U.G.Adj (e u) (e v) := by
    simp [E, Finset.mem_image, Prod.exists, Fin.val_inj]
  have valid (a b : ℕ) (h : (a, b) ∈ E.toList) : a < n ∧ b < n ∧ a < b := by
    obtain ⟨⟨u, v⟩, hp, he⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨u.isLt, v.isLt, (Finset.mem_filter.mp hp).2.1⟩
  have adj (u v : Fin n) : U.G.Adj (e u) (e v) ↔ (graph t).Adj u v := by
    change _ ↔ u ≠ v ∧ ((u.val, v.val) ∈ E.toList ∨ (v.val, u.val) ∈ E.toList)
    rw [mem, mem]
    constructor
    · intro h
      have hne : u ≠ v := fun he => h.ne (congrArg e he)
      exact ⟨hne, (lt_or_gt_of_ne hne).imp (fun hlt => ⟨hlt, h⟩) (fun hgt => ⟨hgt, h.symm⟩)⟩
    · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact h.symm
  let g : graph t ≃g U.G := ⟨e, fun {u v} => adj u v⟩
  have h : IsPhyloTree (m + 1) t := by
    refine ⟨⟨E.nodup_toList, ?_⟩, g.isTree_iff.mpr U.isTree, List.length_ofFn, ?_,
      List.nodup_ofFn.mpr ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb, hl⟩ := valid a b hab
      exact ⟨ha, hb, hl.ne, fun hba => hl.not_gt (valid b a hba).2.2⟩
    · intro v hv
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hv
      exact (e.symm (U.label x)).isLt
    · intro x y hxy
      exact U.label.injective (Subtype.ext (e.symm.injective (Fin.ext hxy)))
    · intro v
      rw [← g.degree_eq v]
      change U.G.degree (e v) = 1 ↔ v.val ∈ List.ofFn f
      rw [List.mem_ofFn]
      constructor
      · intro hv
        refine ⟨U.label.symm ⟨e v, hv⟩, ?_⟩
        simp [f]
      · rintro ⟨x, hx⟩
        have he : e.symm (U.label x) = v := Fin.ext hx
        rw [← he, Equiv.apply_symm_apply]
        exact (U.label x).property
    · intro v
      rw [← g.degree_eq v]
      exact U.degree_eq_three _
  refine ⟨t, h, g, fun x => ?_⟩
  change e (leafOf h x).1 = (U.label x).1
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  change (List.ofFn f)[x.val]'(by rw [List.length_ofFn]; exact x.isLt) = f x
  rw [List.getElem_ofFn]

private theorem vertex_bound {m : ℕ} {t : TreeData} (h : IsPhyloTree (m + 1) t) :
    t.1 ≤ 2 * (m + 1) := by
  let G := graph t
  have hd (v) : G.degree v + 2 * (if G.degree v = 1 then 1 else 0) = 3 := by
    split
    · omega
    · next hn => rw [show G.degree v = 3 from h.three v hn]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hd v)
  have hl : Fintype.card {v // G.degree v = 1} = m + 1 :=
    (Fintype.card_congr (toTree h).label).symm.trans (Fintype.card_fin _)
  rw [Fintype.card_subtype] at hl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, hl,
    G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  have he : G.edgeFinset.card + 1 = t.1 := h.isTree.card_edgeFinset.trans (Fintype.card_fin _)
  omega

private theorem edge_length {m : ℕ} {t : TreeData} (h : IsPhyloTree m t) :
    t.2.1.length + 1 = t.1 := by
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h.isTree).2
  rw [Nat.card_fin, AchromaticNumberTrees.card_edgeSet
    (show AchromaticNumber.WellFormed (t.1, t.2.1, 0) from h.simple)] at hc
  exact hc

private noncomputable def tableOf (t : TreeData) := GeodeticSet.distances t.1 t.2.1

private def tableLimit (n : ℕ) := n * n * (2 * (5 * n + 2) + 1)
private def treeLimit (n : ℕ) := 2 * n + 1 + (2 * (n * (2 * (3 * n + 1) + 1)) + 1 +
  n * (2 * n + 1))
private def stateLimit (n : ℕ) := 2 * treeLimit n + 1 + tableLimit n

private theorem table_bound {m n : ℕ} {t : TreeData} (h : IsPhyloTree (m + 1) t)
    (hn : 2 * (m + 1) ≤ n) : (bitEncode (tableOf t)).length ≤ tableLimit n := by
  have ht := (vertex_bound h).trans hn
  refine (GeodeticSet.distances_length h.isTree.connected).trans ?_
  unfold tableLimit
  gcongr

private theorem tree_bound {m n : ℕ} {t : TreeData} (h : IsPhyloTree (m + 1) t)
    (hn : 2 * (m + 1) ≤ n) : (bitEncode t).length ≤ treeLimit n := by
  have ht := (vertex_bound h).trans hn
  have hl := bounded_nat_list_encode_length_le t.2.2 n (by rw [h.length]; omega)
    (fun v hv => (h.lt v hv).trans_le ht)
  have hs (v : ℕ) (hv : v ≤ t.1) : v.size ≤ n :=
    Nat.size_le.mpr ((hv.trans ht).trans_lt Nat.lt_two_pow_self)
  have he : (bitEncode t.2.1).length ≤ n * (2 * (3 * n + 1) + 1) := by
    refine (MaximumLeafSpanningTree.length_encode_list_le t.2.1 (B := 3 * n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by have := edge_length h; omega))
    intro e he
    have hu := hs e.1 (h.simple.2 e he).1.le
    have hv := hs e.2 (h.simple.2 e he).2.1.le
    rw [PolyRaw.encode_prod, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega
  have := hs _ le_rfl
  rw [PolyRaw.encode_prod, PolyRaw.encode_prod t.2, List.length_append, List.length_append,
    length_delimit, length_delimit, BinaryNatEncoding.length_bitEncode]
  unfold treeLimit
  omega

private noncomputable def budget : Polynomial ℕ :=
  let n := 2 * Polynomial.X
  let d := n * n * (2 * (5 * n + 2) + 1)
  let t := 2 * n + 1 + (2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n * (2 * n + 1))
  2 * d + 1 + (2 * d + 1 + n * (2 * (2 * t + 1 + d) + 1))

private theorem encode_route {i : RSPRDistanceInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hm : 2 ≤ i.1)
    (h : IsPhyloTree (i.1 + 1) i.2.1) (g : IsPhyloTree (i.1 + 1) i.2.2.1)
    {k : ℕ} (hk : k ≤ i.2.2.2) (hs : k ≤ 2 * (i.1 + 1))
    (hr : RSPRReachIn (Fin.last i.1) k (toTree h) (toTree g)) :
    ∃ c, Accepts i c ∧ (bitEncode c).length ≤ budget.eval x.length := by
  classical
  have hn : 2 * (i.1 + 1) ≤ 2 * x.length := by
    obtain ⟨a, b, he, -, hb⟩ := decoded_pair_parts hx
    obtain ⟨d, e, he', hd, -⟩ := decoded_pair_parts hb
    obtain ⟨u, v, he'', -, hv⟩ := decoded_pair_parts hd
    have hl := decoded_snd_list_length_le hv
    rw [h.length] at hl
    simp only [he, he', he'', List.length_append, length_delimit]
    omega
  obtain ⟨f, h₀, he, hf⟩ := hr
  choose t ht hu using fun j : Fin k => present_tree (f j.succ)
  let F (j : Fin k) : State := (t j, tableOf (t j))
  let l := List.ofFn F
  let c : Cert := (tableOf i.2.1, tableOf i.2.2.1, l)
  have hl : l.length = k := List.length_ofFn
  have hrep (j : Fin k) : Represents (l.getD j.val default) (f j.succ) := by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact j.isLt)]
    unfold l
    rw [List.getElem_ofFn]
    exact ⟨ht j, GeodeticSet.distances_levels (ht j).isTree.connected, hu j⟩
  refine ⟨c, ?_, ?_⟩
  · change Accepts i (tableOf i.2.1, tableOf i.2.2.1, l)
    clear_value l
    subst k
    refine ⟨hm, hk, f, ?_, ⟨g, GeodeticSet.distances_levels g.isTree.connected, iso_symm he⟩, hf⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [h₀]
      exact ⟨h, GeodeticSet.distances_levels h.isTree.connected, RelIso.refl _, fun _ => rfl⟩
    | succ j =>
      have hj := hrep j
      rw [List.getD_eq_getElem _ _ j.isLt] at hj
      exact hj
  · let n := 2 * x.length
    have hb : (bitEncode l).length ≤ n * (2 * stateLimit n + 1) := by
      refine (MaximumLeafSpanningTree.length_encode_list_le l (B := stateLimit n) ?_).trans
        (Nat.mul_le_mul_right _ (hl.le.trans (hs.trans hn)))
      intro s hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (tree_bound (ht j) hn)) _)
        (table_bound (ht j) hn)
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod c.2, List.length_append, List.length_append,
      length_delimit, length_delimit]
    have bound := Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (table_bound h hn)) 1)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (table_bound g hn)) 1) hb)
    simpa [c, budget, n, tableLimit, treeLimit, stateLimit] using bound

private theorem complete {i : RSPRDistanceInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hm : 2 ≤ i.1) (hi : RSPRDistanceFeasible i) :
    ∃ c, Accepts i c ∧ (bitEncode c).length ≤ budget.eval x.length := by
  obtain ⟨h, g, hk⟩ := hi
  obtain ⟨k, hb, hr⟩ := short_route (ρ := Fin.last i.1) (by simp; omega) (toTree h) (toTree g)
  rw [Fintype.card_fin] at hb
  let S := {k | RSPRReachIn (Fin.last i.1) k (toTree h) (toTree g)}
  exact encode_route hx hm h g hk ((Nat.sInf_le (show k ∈ S from hr)).trans hb)
    (Nat.sInf_mem (show S.Nonempty from ⟨k, hr⟩))

/-! ### Checks on the decoded fields -/

private def vertices (s : State) := List.range (s.1.2.1.length + 1)
private def labels (s : State) := List.range s.1.2.2.length

private def degreeAt (s : State) (v : ℕ) :=
  ((vertices s).filter fun w => @decide (GeodeticSet.JoinedByEdge s.1.2.1 v w)
    (by unfold GeodeticSet.JoinedByEdge; infer_instance)).length

private def Valid (m : ℕ) (s : State) : Prop :=
  s.1.2.1.length + 1 = s.1.1 ∧ s.1.2.2.length = m + 1 ∧
  AchromaticNumber.WellFormed (s.1.1, s.1.2.1, 0) ∧
  GeodeticSet.Levels s.1.1 s.1.2.1 (vertices s) s.2 ∧
  (∀ a ∈ s.1.2.2, a < s.1.1) ∧ s.1.2.2.Nodup ∧
  ∀ v ∈ vertices s, (degreeAt s v = 1 ↔ v ∈ s.1.2.2) ∧ (degreeAt s v ≠ 1 → degreeAt s v = 3)

private theorem enumerates_range {n : ℕ} (hn : 0 < n) :
    GeodeticSet.Enumerates n (List.range n) := by
  refine ⟨List.mem_range.mpr hn, fun v hv => ⟨List.mem_range.mp hv, ?_⟩⟩
  rcases (show v + 1 ≤ n from List.mem_range.mp hv).eq_or_lt with h | h
  · exact Or.inl h
  · exact Or.inr ⟨v + 1, List.mem_range.mpr h, rfl⟩

private theorem adj_iff {t : TreeData} {u v : Fin t.1} :
    GeodeticSet.JoinedByEdge t.2.1 u.val v.val ↔ (graph t).Adj u v := by
  simp only [GeodeticSet.JoinedByEdge, graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj, Fin.val_inj, ne_eq]

private theorem degree_eq {s : State} (he : s.1.2.1.length + 1 = s.1.1) (v : Fin s.1.1) :
    degreeAt s v = (graph s.1).degree v := by
  unfold degreeAt vertices
  rw [he, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hw, hj⟩
    exact ⟨⟨w, hw⟩, adj_iff.mp hj, rfl⟩
  · rintro ⟨u, ha, rfl⟩
    exact ⟨u.isLt, adj_iff.mpr ha⟩

private theorem valid_iff {m : ℕ} {s : State} :
    Valid m s ↔ IsPhyloTree (m + 1) s.1 ∧ Correct s := by
  constructor
  · rintro ⟨he, hl, hs, ht, hb, hn, hd⟩
    have hv : vertices s = List.range s.1.1 := by rw [vertices, he]
    have hn' : 0 < s.1.1 := by omega
    have hem := enumerates_range hn'
    rw [hv] at ht hd
    have : Nonempty (Fin s.1.1) := ⟨⟨0, hn'⟩⟩
    have hc : (graph s.1).Connected := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨d, hd⟩ := ht.record hem u v
      exact (ht.reach u v hd).1
    have htree : (graph s.1).IsTree := by
      refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩
      rw [Nat.card_fin, AchromaticNumberTrees.card_edgeSet hs, he]
    refine ⟨⟨hs, htree, hl, hb, hn, fun v => ?_, fun v => ?_⟩, ht⟩
    · rw [← degree_eq he v]; exact (hd v (List.mem_range.mpr v.isLt)).1
    · rw [← degree_eq he v]; exact (hd v (List.mem_range.mpr v.isLt)).2
  · rintro ⟨h, ht⟩
    have he := edge_length h
    refine ⟨he, h.length, h.simple, by rw [vertices, he]; exact ht, h.lt, h.nodup, ?_⟩
    intro v hv
    rw [vertices, he] at hv
    let u : Fin s.1.1 := ⟨v, List.mem_range.mp hv⟩
    rw [show degreeAt s v = _ from degree_eq he u]
    exact ⟨h.leaf u, h.three u⟩

private def OnSide (s : State) (u v a : ℕ) : Prop :=
  ∃ r ∈ s.2, ∃ q ∈ s.2, r.1 = s.1.2.2.getD a 0 ∧ q.1 = r.1 ∧ r.2.1 = v ∧ q.2.1 = u ∧
    r.2.2 < q.2.2

private def SomeEdge (s : State) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ u ∈ vertices s, ∃ v ∈ vertices s, GeodeticSet.JoinedByEdge s.1.2.1 u v ∧ P u v

private def Shows (s : State) (a b c d : ℕ) : Prop :=
  SomeEdge s fun u v => OnSide s u v a ∧ OnSide s u v b ∧ ¬ OnSide s u v c ∧ ¬ OnSide s u v d

private def MatchOn (m : ℕ) (s t : State) (P : ℕ → Prop) : Prop :=
  ∀ a ∈ labels s, P a → ∀ b ∈ labels s, P b → ∀ c ∈ labels s, P c → [a, b, c, m].Nodup →
    (Shows s a b c m ↔ Shows t a b c m)

private def Move (m : ℕ) (s t : State) : Prop :=
  SomeEdge s fun u v => SomeEdge t fun w z => ¬ OnSide s u v m ∧
    (∀ a ∈ labels s, OnSide s u v a ↔ OnSide t w z a) ∧
    MatchOn m s t (fun a => ¬ OnSide s u v a) ∧ MatchOn m s t (fun a => a = m ∨ OnSide s u v a)

private def Same (m : ℕ) (s t : State) : Prop :=
  ∀ a ∈ labels s, ∀ b ∈ labels s, ∀ c ∈ labels s, Shows s a b c m ↔ Shows t a b c m

section EdgeChecks

variable {m : ℕ} {s t : State}

private theorem onSide_iff (h : IsPhyloTree (m + 1) s.1) (ht : Correct s)
    (u v : Fin s.1.1) (a : Fin (m + 1)) :
    OnSide s u v a ↔ a ∈ edgeSide (toTree h) u v := by
  let r := (leafOf h a).1
  have he : s.1.2.2.getD a.val 0 = r.val := by
    rw [List.getD_eq_getElem _ _ (by rw [h.length]; exact a.isLt)]; rfl
  have hv := enumerates_range (n := s.1.1) (by have := edge_length h; omega)
  simp only [edgeSide, Finset.mem_filter, Finset.mem_univ, true_and]
  change OnSide s u v a ↔ (graph s.1).dist r v < (graph s.1).dist r u
  unfold OnSide Correct at *
  rw [he]
  constructor
  · rintro ⟨⟨b, x, i⟩, hi, ⟨c, y, j⟩, hj, hb, hc, hx, hy, hlt⟩
    dsimp only at hb hc hx hy hlt
    subst c b x y
    rwa [← ht.exact_dist hv h.isTree.connected r v hi, ← ht.exact_dist hv h.isTree.connected r u hj]
  · intro hl
    obtain ⟨i, hi⟩ := ht.record hv r v
    obtain ⟨j, hj⟩ := ht.record hv r u
    refine ⟨_, hi, _, hj, rfl, rfl, rfl, rfl, ?_⟩
    exact (ht.exact_dist hv h.isTree.connected r v hi).trans_lt
      (hl.trans_eq (ht.exact_dist hv h.isTree.connected r u hj).symm)

private theorem someEdge_iff (h : IsPhyloTree (m + 1) s.1) (ht : Correct s)
    {P : ℕ → ℕ → Prop} {Q : Finset (Fin (m + 1)) → Prop}
    (he : ∀ u v : Fin s.1.1, (∀ a : Fin (m + 1), OnSide s u v a ↔ a ∈ edgeSide (toTree h) u v) →
      (P u v ↔ Q (edgeSide (toTree h) u v))) :
    SomeEdge s P ↔ ∃ A ∈ edgeSplits (toTree h), Q A := by
  unfold SomeEdge vertices
  rw [edge_length h]
  constructor
  · rintro ⟨u, hu, v, hv, ha, hp⟩
    let a : Fin s.1.1 := ⟨u, List.mem_range.mp hu⟩
    let b : Fin s.1.1 := ⟨v, List.mem_range.mp hv⟩
    exact ⟨_, Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
      ⟨by simp, adj_iff.mp ha⟩, rfl⟩, (he a b (onSide_iff h ht a b)).mp hp⟩
  · rintro ⟨A, ha, hq⟩
    obtain ⟨⟨u, v⟩, hm, rfl⟩ := Finset.mem_image.mp ha
    change Fin s.1.1 at u v
    exact ⟨u, List.mem_range.mpr u.isLt, v, List.mem_range.mpr v.isLt,
      adj_iff.mpr (Finset.mem_filter.mp hm).2, (he u v (onSide_iff h ht u v)).mpr hq⟩

private theorem shows_iff (h : IsPhyloTree (m + 1) s.1) (ht : Correct s)
    (a b c d : Fin (m + 1)) : Shows s a b c d ↔ DisplaysQuartet (toTree h) a b c d := by
  unfold Shows DisplaysQuartet
  apply someEdge_iff h ht
  intro u v hv
  simp only [hv]

private theorem allLabels_iff (h : IsPhyloTree (m + 1) s.1) {P : ℕ → Prop} :
    (∀ a ∈ labels s, P a) ↔ ∀ a : Fin (m + 1), P a := by
  rw [labels, h.length]
  exact ⟨fun hp a => hp a (List.mem_range.mpr a.isLt), fun hp a ha => hp ⟨a, List.mem_range.mp ha⟩⟩

private theorem matchOn_iff (h : IsPhyloTree (m + 1) s.1) (hs : Correct s)
    (g : IsPhyloTree (m + 1) t.1) (ht : Correct t) {P : ℕ → Prop} {A : Finset (Fin (m + 1))}
    (hp : ∀ a : Fin (m + 1), P a ↔ a ∈ A) :
    MatchOn m s t P ↔ RootedRestrictionsAgree (Fin.last m) (toTree h) (toTree g) A := by
  unfold MatchOn RootedRestrictionsAgree
  simp only [allLabels_iff h, hp, show m = (Fin.last m).val from rfl,
    shows_iff h hs, shows_iff g ht, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, Fin.val_inj]

private theorem move_iff (h : IsPhyloTree (m + 1) s.1) (hs : Correct s)
    (g : IsPhyloTree (m + 1) t.1) (ht : Correct t) :
    Move m s t ↔ IsRSPRStep (Fin.last m) (toTree h) (toTree g) := by
  have eq : IsRSPRStep (Fin.last m) (toTree h) (toTree g) ↔
      ∃ A ∈ edgeSplits (toTree h), ∃ B ∈ edgeSplits (toTree g), Fin.last m ∉ A ∧ A = B ∧
        RootedRestrictionsAgree (Fin.last m) (toTree h) (toTree g) Aᶜ ∧
        RootedRestrictionsAgree (Fin.last m) (toTree h) (toTree g) (insert (Fin.last m) A) := by
    constructor
    · rintro ⟨A, hρ, ha, hb, h₁, h₂⟩; exact ⟨A, ha, A, hb, hρ, rfl, h₁, h₂⟩
    · rintro ⟨A, ha, B, hb, hρ, rfl, h₁, h₂⟩; exact ⟨A, hρ, ha, hb, h₁, h₂⟩
  rw [eq]
  unfold Move
  apply someEdge_iff h hs
  intro u v huv
  apply someEdge_iff g ht
  intro w z hwz
  refine and_congr (not_congr (huv (Fin.last m))) (and_congr ?_ (and_congr ?_ ?_))
  · rw [allLabels_iff h, Finset.ext_iff]; simp only [huv, hwz]
  · apply matchOn_iff h hs g ht
    intro a; rw [Finset.mem_compl, huv]
  · apply matchOn_iff h hs g ht
    intro a; rw [Finset.mem_insert, huv, ← Fin.val_inj]; rfl

private theorem same_iff (h : IsPhyloTree (m + 1) s.1) (hs : Correct s)
    (g : IsPhyloTree (m + 1) t.1) (ht : Correct t) : Same m s t ↔ (toTree h).Iso (toTree g) := by
  unfold Same
  simp only [allLabels_iff h]
  have key (a b c : Fin (m + 1)) := shows_iff h hs a b c (Fin.last m)
  have key' (a b c : Fin (m + 1)) := shows_iff g ht a b c (Fin.last m)
  simp only [Fin.val_last] at key key'
  simp only [key, key']
  refine ⟨iso_of_displaysQuartet_iff (Fin.last m), fun hiso a b c => ?_⟩
  rw [DisplaysQuartet, DisplaysQuartet, ← splitSet_eq_edgeSplits _ (Fin.last m),
    ← splitSet_eq_edgeSplits _ (Fin.last m), splitSet, splitSet,
    clusterSet_eq_of_iso hiso (Fin.last m)]

end EdgeChecks

private def route (i : RSPRDistanceInstance) (c : Cert) : List State := (i.2.1, c.1) :: c.2.2

private def Checks (i : RSPRDistanceInstance) (c : Cert) : Prop :=
  2 ≤ i.1 ∧ c.2.2.length ≤ i.2.2.2 ∧ Valid i.1 (i.2.2.1, c.2.1) ∧
    (∀ s ∈ route i c, Valid i.1 s) ∧
    Same i.1 ((route i c).getD c.2.2.length default) (i.2.2.1, c.2.1) ∧
    ∀ j ∈ List.range c.2.2.length, Move i.1 ((route i c).getD j default)
      ((route i c).getD (j + 1) default)

private theorem checks_iff {i : RSPRDistanceInstance} {c : Cert} : Checks i c ↔ Accepts i c := by
  let f := (route i c).get
  have get (j : Fin (c.2.2.length + 1)) : (route i c).getD j.val default = f j :=
    List.getD_eq_getElem _ _ j.isLt
  unfold Checks
  rw [List.forall_mem_iff_get, valid_iff, show (route i c).getD c.2.2.length default = _ from
    get (Fin.last _)]
  constructor
  · rintro ⟨hm, hk, ⟨g, hg⟩, hv, he, hs⟩
    have H (j : Fin (c.2.2.length + 1)) := valid_iff.mp (hv j)
    refine ⟨hm, hk, fun j => toTree (H j).1, fun j => ⟨(H j).1, (H j).2, RelIso.refl _,
      fun _ => rfl⟩, ⟨g, hg, iso_symm ((same_iff (H _).1 (H _).2 g hg).mp he)⟩, ?_⟩
    intro j
    exact (move_iff (H j.castSucc).1 (H j.castSucc).2 (H j.succ).1 (H j.succ).2).mp
      (by
        have hstep := hs _ (List.mem_range.mpr j.isLt)
        rw [show (route i c).getD j.val default = _ from get j.castSucc,
          show (route i c).getD (j.val + 1) default = _ from get j.succ] at hstep
        exact hstep)
  · rintro ⟨hm, hk, T, hT, ⟨g, hg, e⟩, hs⟩
    refine ⟨hm, hk, ⟨g, hg⟩, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨h, hc, -⟩ := hT j
      exact valid_iff.mpr ⟨h, hc⟩
    · obtain ⟨h, hc, h'⟩ := hT (Fin.last _)
      apply (same_iff h hc g hg).mpr
      exact iso_of_clusterSet_eq (Fin.last i.1)
        ((clusterSet_eq_of_iso h' _).trans (clusterSet_eq_of_iso e _).symm)
    · intro a ha
      let j : Fin c.2.2.length := ⟨a, List.mem_range.mp ha⟩
      obtain ⟨h₁, hc₁, h₁'⟩ := hT j.castSucc
      obtain ⟨h₂, hc₂, h₂'⟩ := hT j.succ
      rw [show (route i c).getD a default = _ from get j.castSucc,
        show (route i c).getD (a + 1) default = _ from get j.succ]
      exact (move_iff h₁ hc₁ h₂ hc₂).mpr (step_transport (iso_symm h₁') (iso_symm h₂') (hs j))

/-! ### Polynomial-time tests on canonically encoded data -/

section Tests

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Test (P : X → Prop) : Prop := ∃ f : X → Bool, PolyRaw f ∧ ∀ x, f x = true ↔ P x

variable {P Q : X → Prop} {a b : X → ℕ} {l : X → List A}

private theorem Test.congr (h : Test P) (he : ∀ x, P x ↔ Q x) : Test Q := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x => (h x).trans (he x)⟩

private theorem Test.and (h : Test P) (k : Test Q) : Test fun x => P x ∧ Q x := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, k⟩ := k
  exact ⟨_, PolyRaw.boolOp Bool.and hf hg, fun x => by simp only [Bool.and_eq_true, h, k]⟩

private theorem Test.not (h : Test P) : Test fun x => ¬ P x := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, PolyRaw.boolOp (fun b _ => !b) hf hf, fun x => by
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, h]⟩

private theorem Test.or (h : Test P) (k : Test Q) : Test fun x => P x ∨ Q x := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, k⟩ := k
  exact ⟨_, PolyRaw.boolOp Bool.or hf hg, fun x => by simp only [Bool.or_eq_true, h, k]⟩

private theorem Test.imp (h : Test P) (k : Test Q) : Test fun x => P x → Q x :=
  (h.not.or k).congr fun _ => imp_iff_not_or.symm

private theorem Test.iff (h : Test P) (k : Test Q) : Test fun x => P x ↔ Q x :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem Test.eq (h : PolyRaw a) (k : PolyRaw b) : Test fun x => a x = b x :=
  ⟨_, (h.pair k).comp PolyRaw.natEq, fun _ => decide_eq_true_iff⟩

private theorem Test.lt (h : PolyRaw a) (k : PolyRaw b) : Test fun x => a x < b x :=
  ⟨_, (h.pair k).comp PolyRaw.natLt, fun _ => decide_eq_true_iff⟩

private theorem Test.le (h : PolyRaw a) (k : PolyRaw b) : Test fun x => a x ≤ b x :=
  (Test.lt k h).not.congr fun _ => not_lt

private theorem rawFst {p : X → A × B} (h : PolyRaw p) : PolyRaw fun x => (p x).1 :=
  h.comp PolyRaw.fst

private theorem rawSnd {p : X → A × B} (h : PolyRaw p) : PolyRaw fun x => (p x).2 :=
  h.comp PolyRaw.snd

private theorem rawLength (h : PolyRaw l) : PolyRaw fun x => (l x).length := h.comp PolyRaw.length

private theorem rawRange (h : PolyRaw l) : PolyRaw fun x => List.range (l x).length :=
  h.comp PolyRaw.rangeLength

private theorem rawSucc (h : PolyRaw a) : PolyRaw fun x => a x + 1 := h.comp PolyRaw.succ

private theorem rawGet (h : PolyRaw l) (ha : PolyRaw a) (d : A) :
    PolyRaw fun x => (l x).getD (a x) d := by
  have head : PolyRaw (fun xs : List A => xs.headD d) := by
    refine ⟨_, polyIte polyIsEmpty (show IsPolyTime (fun _ : List Bool => bitEncode d) from
      (PolyRaw.const (bitEncode d)).isPolyTime) polyFirstFrame, ?_⟩
    rintro (_ | ⟨x, xs⟩)
    · simp [PolyRaw.encode_nil]
    · simp [PolyRaw.encode_cons, show ∀ y z : List Bool, (delimit y ++ z).isEmpty = false from by
        intro y z; simp [List.isEmpty_iff, show delimit y ≠ [] from fun he => by
          have := congrArg List.length he; simp [length_delimit] at this]]
  refine (((h.pair ha).comp PolyRaw.dropTakeOne).comp head).congr fun x => ?_
  by_cases hx : a x < (l x).length
  · rw [List.take_one_drop_eq_of_lt_length hx, List.getD_eq_getElem _ _ hx]; rfl
  · rw [List.drop_eq_nil_of_le (not_lt.mp hx), List.getD_eq_default _ _ (not_lt.mp hx)]; rfl

private theorem rawFilter {p : X → A → Bool} (hl : PolyRaw l)
    (hp : Test fun x : X × A => p x.1 x.2 = true) : PolyRaw fun x => (l x).filter (p x) := by
  obtain ⟨f, hf, he⟩ := hp
  have h : PolyRaw (fun x : X × A => p x.1 x.2) := hf.congr fun x => Bool.eq_iff_iff.mpr (he x)
  refine (PolyRaw.listFlatMap (f := fun x y => if p x y then [y] else []) hl
    (h.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons a l ih => cases ha : p x a <;> simp [ha, ih]

private theorem Test.all {R : X → A → Prop} (h : PolyRaw l)
    (k : Test fun x : X × A => R x.1 x.2) : Test fun x => ∀ y ∈ l x, R x y := by
  obtain ⟨f, hf, he⟩ := k.not
  have hg := rawFilter (p := fun x y => f (x, y)) h ⟨_, hf, fun _ => Iff.rfl⟩
  refine (Test.eq (rawLength hg) (PolyRaw.const 0)).congr fun x => ?_
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, he, not_not]

private theorem Test.any {R : X → A → Prop} (h : PolyRaw l)
    (k : Test fun x : X × A => R x.1 x.2) : Test fun x => ∃ y ∈ l x, R x y := by
  refine (Test.all (R := fun x y => ¬ R x y) h k.not).not.congr fun x => ?_
  simp

private theorem Test.eqPair {p q : X → ℕ × ℕ} (hp : PolyRaw p) (hq : PolyRaw q) :
    Test fun x => p x = q x :=
  ((Test.eq (rawFst hp) (rawFst hq)).and (Test.eq (rawSnd hp) (rawSnd hq))).congr
    fun _ => Prod.ext_iff.symm

private theorem Test.mem {f : X → A} (h : PolyRaw f) (hl : PolyRaw l)
    (he : ∀ {W : Type} [BitstringEncoding W] {a b : W → A}, PolyRaw a → PolyRaw b →
      Test fun x => a x = b x) : Test fun x => f x ∈ l x := by
  refine (Test.any (R := fun x y => f x = y) hl (he (PolyRaw.fst.comp h) PolyRaw.snd)).congr ?_
  intro x; simp

private theorem Test.nodup [Inhabited A] (hl : PolyRaw l)
    (he : ∀ {W : Type} [BitstringEncoding W] {a b : W → A}, PolyRaw a → PolyRaw b →
      Test fun x => a x = b x) : Test fun x => (l x).Nodup := by
  have h : Test fun x => ∀ i ∈ List.range (l x).length, ∀ j ∈ List.range (l x).length,
      (l x).getD i default = (l x).getD j default → i = j := by
    apply Test.all (rawRange hl)
    apply Test.all (rawRange (PolyRaw.fst.comp hl))
    have hll := PolyRaw.fst.comp (PolyRaw.fst.comp hl) (β := X × ℕ) (α := (X × ℕ) × ℕ)
    exact (he (rawGet hll (rawSnd PolyRaw.fst) default) (rawGet hll PolyRaw.snd default)).imp
      (Test.eq (rawSnd PolyRaw.fst) PolyRaw.snd)
  refine h.congr fun x => ?_
  rw [List.nodup_iff_injective_get]
  constructor
  · intro hi i j hij
    apply Fin.ext
    exact hi _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
      (by rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]; exact hij)
  · intro hi i h₁ j h₂ hij
    rw [List.getD_eq_getElem _ _ (List.mem_range.mp h₁),
      List.getD_eq_getElem _ _ (List.mem_range.mp h₂)] at hij
    exact congrArg Fin.val (@hi ⟨i, List.mem_range.mp h₁⟩ ⟨j, List.mem_range.mp h₂⟩ hij)

private theorem Test.memNat {l : X → List ℕ} (ha : PolyRaw a) (hl : PolyRaw l) :
    Test fun x => a x ∈ l x := Test.mem ha hl Test.eq

private theorem Test.memPair {p : X → ℕ × ℕ} {l : X → List (ℕ × ℕ)} (hp : PolyRaw p)
    (hl : PolyRaw l) : Test fun x => p x ∈ l x := Test.mem hp hl Test.eqPair

private theorem Test.nodupNat {l : X → List ℕ} (hl : PolyRaw l) :
    Test fun x => (l x).Nodup := Test.nodup hl Test.eq

private theorem Test.nodupPair {l : X → List (ℕ × ℕ)} (hl : PolyRaw l) :
    Test fun x => (l x).Nodup := Test.nodup hl Test.eqPair

private theorem Test.ne (h : PolyRaw a) (k : PolyRaw b) : Test fun x => a x ≠ b x :=
  (Test.eq h k).not

private theorem Test.notMemPair {p : X → ℕ × ℕ} {l : X → List (ℕ × ℕ)} (hp : PolyRaw p)
    (hl : PolyRaw l) : Test fun x => p x ∉ l x := (Test.memPair hp hl).not

private theorem Test.joined {E : X → List (ℕ × ℕ)} (hE : PolyRaw E) (ha : PolyRaw a)
    (hb : PolyRaw b) : Test fun x => GeodeticSet.JoinedByEdge (E x) (a x) (b x) :=
  (Test.eq ha hb).not.and ((Test.memPair (ha.pair hb) hE).or (Test.memPair (hb.pair ha) hE))

private theorem rawVertices {s : X → State} (h : PolyRaw s) : PolyRaw fun x => vertices (s x) :=
  rawRange (PolyRaw.cons (PolyRaw.const (0, 0)) (rawFst (rawSnd (rawFst h))))

private theorem rawLabels {s : X → State} (h : PolyRaw s) : PolyRaw fun x => labels (s x) :=
  rawRange (rawSnd (rawSnd (rawFst h)))

private theorem rawDegree {s : X → State} (h : PolyRaw s) (ha : PolyRaw a) :
    PolyRaw fun x => degreeAt (s x) (a x) := by
  unfold degreeAt
  apply rawLength
  apply rawFilter (rawVertices h)
  simp only [decide_eq_true_eq]
  exact Test.joined (PolyRaw.fst.comp (rawFst (rawSnd (rawFst h)))) (PolyRaw.fst.comp ha)
    PolyRaw.snd

private theorem Test.side {s : X → State} {u v : X → ℕ} (hs : PolyRaw s) (hu : PolyRaw u)
    (hv : PolyRaw v) (ha : PolyRaw a) : Test fun x => OnSide (s x) (u x) (v x) (a x) := by
  have hl := rawGet (rawSnd (rawSnd (rawFst hs))) ha 0
  unfold OnSide
  apply Test.any (rawSnd hs)
  apply Test.any (PolyRaw.fst.comp (rawSnd hs))
  let Y := X × (ℕ × ℕ × ℕ)
  have hr : PolyRaw (fun x : Y × (ℕ × ℕ × ℕ) => x.1.2) := rawSnd PolyRaw.fst
  have hq : PolyRaw (fun x : Y × (ℕ × ℕ × ℕ) => x.2) := PolyRaw.snd
  exact (Test.eq (rawFst hr) ((rawFst PolyRaw.fst).comp hl)).and
    ((Test.eq (rawFst hq) (rawFst hr)).and
      ((Test.eq (rawFst (rawSnd hr)) ((rawFst PolyRaw.fst).comp hv)).and
        ((Test.eq (rawFst (rawSnd hq)) ((rawFst PolyRaw.fst).comp hu)).and
          (Test.lt (rawSnd (rawSnd hr)) (rawSnd (rawSnd hq))))))

private theorem Test.edge {s : X → State} {R : X → ℕ → ℕ → Prop} (hs : PolyRaw s)
    (hr : Test fun x : (X × ℕ) × ℕ => R x.1.1 x.1.2 x.2) :
    Test fun x => SomeEdge (s x) (R x) := by
  unfold SomeEdge
  apply Test.any (rawVertices hs)
  apply Test.any (PolyRaw.fst.comp (rawVertices hs))
  exact (Test.joined ((rawFst PolyRaw.fst).comp (rawFst (rawSnd (rawFst hs))))
    (rawSnd PolyRaw.fst) PolyRaw.snd).and hr

private theorem Test.shows {s : X → State} {c d : X → ℕ} (hs : PolyRaw s) (ha : PolyRaw a)
    (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d) :
    Test fun x => Shows (s x) (a x) (b x) (c x) (d x) := by
  unfold Shows
  apply Test.edge hs
  have p : PolyRaw (fun x : (X × ℕ) × ℕ => x.1.1) := rawFst PolyRaw.fst
  have h {i : X → ℕ} (hi : PolyRaw i) :=
    Test.side (p.comp hs) (rawSnd PolyRaw.fst) PolyRaw.snd (p.comp hi)
  exact (h ha).and ((h hb).and ((h hc).not.and (h hd).not))

private theorem Test.same {s t : X → State} (hm : PolyRaw a) (hs : PolyRaw s) (ht : PolyRaw t) :
    Test fun x => Same (a x) (s x) (t x) := by
  unfold Same
  apply Test.all (rawLabels hs)
  apply Test.all (PolyRaw.fst.comp (rawLabels hs))
  apply Test.all ((rawFst PolyRaw.fst).comp (rawLabels hs))
  have p : PolyRaw (fun x : ((X × ℕ) × ℕ) × ℕ => x.1.1.1) := rawFst (rawFst PolyRaw.fst)
  have h {u : X → State} (hu : PolyRaw u) := Test.shows (p.comp hu) (rawSnd (rawFst PolyRaw.fst))
    (rawSnd PolyRaw.fst) PolyRaw.snd (p.comp hm)
  exact (h hs).iff (h ht)

private theorem Test.matchOn {s t : X → State} {R : X → ℕ → Prop} (hm : PolyRaw a)
    (hs : PolyRaw s) (ht : PolyRaw t) (hr : Test fun x : X × ℕ => R x.1 x.2) :
    Test fun x => MatchOn (a x) (s x) (t x) (R x) := by
  have lift {Y : Type} [BitstringEncoding Y] {f : Y → X} {g : Y → ℕ} (hf : PolyRaw f)
      (hg : PolyRaw g) : Test fun x => R (f x) (g x) := by
    obtain ⟨u, hu, he⟩ := hr
    exact ⟨_, (hf.pair hg).comp hu, fun x => he (f x, g x)⟩
  unfold MatchOn
  apply Test.all (rawLabels hs)
  apply Test.imp hr
  apply Test.all (PolyRaw.fst.comp (rawLabels hs))
  apply Test.imp (lift (rawFst PolyRaw.fst) PolyRaw.snd)
  apply Test.all ((rawFst PolyRaw.fst).comp (rawLabels hs))
  have p : PolyRaw (fun x : ((X × ℕ) × ℕ) × ℕ => x.1.1.1) := rawFst (rawFst PolyRaw.fst)
  have hu := rawSnd (rawFst (PolyRaw.fst (α := (X × ℕ) × ℕ) (β := ℕ)))
  have hv := rawSnd (PolyRaw.fst (α := (X × ℕ) × ℕ) (β := ℕ))
  have hw := PolyRaw.snd (α := (X × ℕ) × ℕ) (β := ℕ)
  have h {u : X → State} (h : PolyRaw u) := Test.shows (p.comp h) hu hv hw (p.comp hm)
  exact (lift p hw).imp ((Test.nodupNat (hu.cons (hv.cons (hw.cons (p.comp hm).singleton)))).imp
    ((h hs).iff (h ht)))

private theorem Test.move {s t : X → State} (hm : PolyRaw a) (hs : PolyRaw s) (ht : PolyRaw t) :
    Test fun x => Move (a x) (s x) (t x) := by
  unfold Move
  apply Test.edge hs
  apply Test.edge ((rawFst PolyRaw.fst).comp ht)
  let Y := (((X × ℕ) × ℕ) × ℕ) × ℕ
  have p : PolyRaw (fun x : Y => x.1.1.1.1) := rawFst (rawFst (rawFst PolyRaw.fst))
  have hu : PolyRaw (fun x : Y => x.1.1.1.2) := rawSnd (rawFst (rawFst PolyRaw.fst))
  have hv : PolyRaw (fun x : Y => x.1.1.2) := rawSnd (rawFst PolyRaw.fst)
  have q := PolyRaw.fst (α := Y) (β := ℕ)
  have r := PolyRaw.snd (α := Y) (β := ℕ)
  have hp := Test.side (q.comp (p.comp hs)) (q.comp hu) (q.comp hv) r
  have hp' := Test.side (q.comp (p.comp ht)) (rawSnd (rawFst q)) (rawSnd q) r
  refine (Test.side (p.comp hs) hu hv (p.comp hm)).not.and (Test.and ?_ (Test.and ?_ ?_))
  · apply Test.all (rawLabels (p.comp hs)); exact hp.iff hp'
  · apply Test.matchOn (p.comp hm) (p.comp hs) (p.comp ht); exact hp.not
  · apply Test.matchOn (p.comp hm) (p.comp hs) (p.comp ht)
    exact (Test.eq r (q.comp (p.comp hm))).or hp

private theorem Test.levels {E : X → GeodeticSet.Edges} {V : X → List ℕ} {T : X → Table}
    (hn : PolyRaw a) (he : PolyRaw E) (hv : PolyRaw V) (ht : PolyRaw T) :
    Test fun x => GeodeticSet.Levels (a x) (E x) (V x) (T x) := by
  let R := ℕ × ℕ × ℕ
  have h₁ := PolyRaw.fst (α := X) (β := R)
  have h₂ := PolyRaw.snd (α := X) (β := R)
  have h₃ := PolyRaw.fst (α := X × R) (β := R)
  have h₄ := PolyRaw.snd (α := X × R) (β := R)
  have hrow := h₃.comp h₂
  have hj := Test.joined (h₃.comp (h₁.comp he)) (rawFst (rawSnd hrow)) (rawFst (rawSnd h₄))
  have hd := Test.lt (rawSnd (rawSnd h₄)) (rawSnd (rawSnd hrow))
  unfold GeodeticSet.Levels
  refine Test.and ?_ (Test.and ?_ ?_)
  · apply Test.all hv
    apply Test.all (PolyRaw.fst.comp hv)
    apply Test.any ((rawFst PolyRaw.fst).comp ht)
    exact (Test.eq (rawFst PolyRaw.snd) (rawSnd (rawFst PolyRaw.fst))).and
      (Test.eq (rawFst (rawSnd PolyRaw.snd)) (rawSnd PolyRaw.fst))
  · apply Test.all ht
    have hx := Test.eq (rawFst h₂) (rawFst (rawSnd h₂))
    refine (Test.lt (rawFst h₂) (h₁.comp hn)).and ((Test.lt (rawFst (rawSnd h₂))
      (h₁.comp hn)).and ((hx.and (Test.eq (rawSnd (rawSnd h₂)) (PolyRaw.const 0))).or
        (hx.not.and ?_)))
    apply Test.any (h₁.comp ht)
    exact (Test.eq (rawFst h₄) (rawFst hrow)).and (hj.and hd)
  · apply Test.all ht
    apply Test.all (h₁.comp ht)
    exact (Test.eq (rawFst hrow) (rawFst h₄)).imp (hj.imp (hd.not.or
      (Test.eq (rawSucc (rawSnd (rawSnd h₄))) (rawSnd (rawSnd hrow)))))

private theorem Test.valid {s : X → State} (hm : PolyRaw a) (hs : PolyRaw s) :
    Test fun x => Valid (a x) (s x) := by
  have hn := rawFst (rawFst hs)
  have he := rawFst (rawSnd (rawFst hs))
  have hl := rawSnd (rawSnd (rawFst hs))
  unfold Valid AchromaticNumber.WellFormed
  refine (Test.eq (rawSucc (rawLength he)) hn).and ((Test.eq (rawLength hl) (rawSucc hm)).and
    (Test.and ((Test.nodupPair he).and ?_) ((Test.levels hn he (rawVertices hs) (rawSnd hs)).and
      (Test.and ?_ ((Test.nodupNat hl).and ?_)))))
  · apply Test.all he
    have hp := PolyRaw.snd (α := X) (β := ℕ × ℕ)
    have hf := PolyRaw.fst (α := X) (β := ℕ × ℕ)
    have u := rawFst hp
    have v := rawSnd hp
    exact (Test.lt u (hf.comp hn)).and ((Test.lt v (hf.comp hn)).and ((Test.ne u v).and
      (Test.notMemPair (v.pair u) (hf.comp he))))
  · apply Test.all hl
    exact Test.lt PolyRaw.snd (PolyRaw.fst.comp hn)
  · apply Test.all (rawVertices hs)
    have hd := rawDegree (PolyRaw.fst.comp hs) (PolyRaw.snd (β := ℕ))
    exact ((Test.eq hd (PolyRaw.const 1)).iff (Test.memNat PolyRaw.snd (PolyRaw.fst.comp hl))).and
      ((Test.ne hd (PolyRaw.const 1)).imp (Test.eq hd (PolyRaw.const 3)))

private theorem testChecks : Test fun x : RSPRDistanceInstance × Cert => Checks x.1 x.2 := by
  have hi := PolyRaw.fst (α := RSPRDistanceInstance) (β := Cert)
  have hc := PolyRaw.snd (α := RSPRDistanceInstance) (β := Cert)
  have hm := rawFst hi
  have hl := rawSnd (rawSnd hc)
  have hs := ((rawFst (rawSnd hi)).pair (rawFst hc)).cons hl
  have ht := (rawFst (rawSnd (rawSnd hi))).pair (rawFst (rawSnd hc))
  unfold Checks route
  refine (Test.le (PolyRaw.const 2) hm).and ((Test.le (rawLength hl)
    (rawSnd (rawSnd (rawSnd hi)))).and ((Test.valid hm ht).and (Test.and ?_
      ((Test.same hm (rawGet hs (rawLength hl) default) ht).and ?_))))
  · apply Test.all hs
    exact Test.valid (PolyRaw.fst.comp hm) PolyRaw.snd
  · apply Test.all (rawRange hl)
    exact Test.move (PolyRaw.fst.comp hm) (rawGet (PolyRaw.fst.comp hs) PolyRaw.snd default)
      (rawGet (PolyRaw.fst.comp hs) (rawSucc PolyRaw.snd) default)

end Tests

private instance instJoined (es : GeodeticSet.Edges) (u v : ℕ) :
    Decidable (GeodeticSet.JoinedByEdge es u v) := by
  unfold GeodeticSet.JoinedByEdge
  infer_instance

private instance instValid (m : ℕ) (s : State) : Decidable (Valid m s) := by
  unfold Valid GeodeticSet.Levels AchromaticNumber.WellFormed
  infer_instance

private instance instSide (s : State) (u v a : ℕ) : Decidable (OnSide s u v a) := by
  unfold OnSide
  infer_instance

private instance instEdge (s : State) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    Decidable (SomeEdge s P) := by
  unfold SomeEdge
  infer_instance

private instance instShows (s : State) (a b c d : ℕ) : Decidable (Shows s a b c d) := by
  unfold Shows
  infer_instance

private instance instMatch (m : ℕ) (s t : State) (P : ℕ → Prop) [DecidablePred P] :
    Decidable (MatchOn m s t P) := by
  unfold MatchOn
  infer_instance

private instance instMove (m : ℕ) (s t : State) : Decidable (Move m s t) := by
  unfold Move
  infer_instance

private instance instSame (m : ℕ) (s t : State) : Decidable (Same m s t) := by
  unfold Same
  infer_instance

private instance instChecks (i : RSPRDistanceInstance) (c : Cert) : Decidable (Checks i c) := by
  unfold Checks
  infer_instance

private def checkPair (p : RSPRDistanceInstance × Cert) := decide (Checks p.1 p.2)

private def verify (q : List Bool × List Bool) :=
  (bitDecode (α := RSPRDistanceInstance × Cert) (delimit q.1 ++ q.2)).elim false checkPair

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨f, hf, he⟩ := testChecks
  have hp : PolyRaw checkPair := hf.congr fun x => by
    rw [Bool.eq_iff_iff, checkPair, decide_eq_true_eq, he]
  have hc : PolyCanonical (RSPRDistanceInstance × Cert) := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hd : PolyDecodable (RSPRDistanceInstance × Cert) := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (hx.comp (PolyRaw.decodeElim hc hd hp false)) ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem verify_iff (x w : List Bool) :
    verify (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accepts i c := by
  rw [verify, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := RSPRDistanceInstance) x <;> cases hw : bitDecode (α := Cert) w <;>
    simp [hx, hw, checkPair, checks_iff]

/-- **rSPR DISTANCE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem rsprDistance_mem_NP :
    rsprDistanceDec ∈ Cslib.Complexity.NP := by
  classical
  have hv := verify_iff
  refine ⟨budget, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RSPRDistanceInstance) x with
  | none => simp [rsprDistanceDec, hx, hv]
  | some i =>
    simp only [rsprDistanceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hi⟩
      obtain ⟨c, hc, hb⟩ := complete hx hm hi
      exact ⟨bitEncode c, hb, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (hv _ _).mp hw
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact sound hc

end WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted
