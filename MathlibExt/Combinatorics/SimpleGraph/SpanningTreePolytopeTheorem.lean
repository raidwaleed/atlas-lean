/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Combinatorics.Matroid.Basic
public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope

import Mathlib.Analysis.Convex.Topology
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' spanning tree polytope theorem

Proves Jack Edmonds' (1971) spanning tree polytope theorem for a finite connected loopless
edge-indexed multigraph $G = (V, E)$ with $|V| \ge 2$:

1. The spanning tree polytope $P(G)$ equals the convex hull of the indicator vectors of all
   indexed spanning trees of $G$.
2. The graphic matroid $M(G)$ on $E$ (independent sets = acyclic sets without parallel pairs)
   has bases precisely the spanning trees of $G$, so $P(G)$ is the base polytope of $M(G)$.
3. For every cost vector $c : E \to \mathbb{R}$, a Kruskal greedy spanning tree $T$ minimizes
   $c$ over both spanning trees and $P(G)$, proved via connected-component counting and Abel
   summation, from which $P(G) \subseteq \operatorname{conv}\{\mathbf{1}_T\}$ follows by
   Hahn–Banach separation.

## References

* Jack Edmonds, *Matroids and the Greedy Algorithm*, Mathematical Programming 1 (1971), 127–136.
* Anna R. Karlin, Nathan Klein, and Shayan Oveis Gharan, *A (Slightly) Improved Approximation
  Algorithm for Metric TSP*, STOC (2021), §2.2, equation (2).
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph.EdgeIndexedMultigraph

private lemma exists_ends_eq {V E : Type*} (G : EdgeIndexedMultigraph V E) (e : E) :
    ∃ u v : V, G.ends e = s(u, v) := by
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (G.ends e)
  exact ⟨u, v, huv.symm⟩

private lemma ends_not_isDiag {V E : Type*} (G : EdgeIndexedMultigraph V E) (e : E) :
    ¬ (G.ends e).IsDiag := by
  intro h
  obtain ⟨u, v, huv⟩ := G.exists_ends_eq e
  rw [huv] at h
  have h1 : u = v := Sym2.mk_isDiag_iff.mp h
  subst h1
  exact G.loopless e u huv

private lemma edgeSet_fromEdgeSet_ends {V E : Type*} (G : EdgeIndexedMultigraph V E)
    (F : Set E) : (fromEdgeSet (G.ends '' F)).edgeSet = G.ends '' F := by
  rw [edgeSet_fromEdgeSet]
  ext x
  constructor
  · exact fun h => h.1
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he, rfl⟩, fun hd => G.ends_not_isDiag e hd⟩

private lemma ncard_edgeSet_fromEdgeSet_ends {V E : Type*} (G : EdgeIndexedMultigraph V E)
    {F : Set E} (hinj : Set.InjOn G.ends F) :
    (fromEdgeSet (G.ends '' F)).edgeSet.ncard = F.ncard := by
  rw [G.edgeSet_fromEdgeSet_ends]
  simp only [Set.ncard, hinj.encard_image]

private def GraphicIndep {V E : Type*} (G : EdgeIndexedMultigraph V E) (F : Set E) : Prop :=
  Set.InjOn G.ends F ∧ (fromEdgeSet (G.ends '' F)).IsAcyclic

private lemma fromEdgeSet_ends_adj {V E : Type*} (G : EdgeIndexedMultigraph V E) (F : Set E)
    {u v : V} : (fromEdgeSet (G.ends '' F)).Adj u v ↔ ∃ e ∈ F, G.ends e = s(u, v) := by
  rw [fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, _⟩
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    refine ⟨⟨e, he, h⟩, ?_⟩
    intro huv
    subst huv
    exact G.loopless e u h

private lemma graphicIndep_insert_iff {V E : Type*} (G : EdgeIndexedMultigraph V E)
    {F : Set E} (hF : G.GraphicIndep F) {e : E} (heF : e ∉ F) {u v : V}
    (he : G.ends e = s(u, v)) :
    G.GraphicIndep (insert e F) ↔ ¬ (fromEdgeSet (G.ends '' F)).Reachable u v := by
  set H := fromEdgeSet (G.ends '' F)
  set H' := fromEdgeSet (G.ends '' insert e F)
  have hH_le : H ≤ H' := fromEdgeSet_mono (Set.image_mono (Set.subset_insert e F))
  constructor
  · rintro ⟨hinj', hacyc'⟩ hreach
    have hne : G.ends e ∉ G.ends '' F := by
      rintro ⟨e', he', h⟩
      exact heF (hinj' (Set.mem_insert e F) (Set.mem_insert_of_mem e he') h.symm ▸ he')
    have hle_del : H ≤ H'.deleteEdges {s(u, v)} := by
      intro a b hab
      rw [deleteEdges_adj]
      refine ⟨hH_le hab, fun heq => ?_⟩
      rcases (G.fromEdgeSet_ends_adj F).mp hab with ⟨e', he'F, h'⟩
      exact hne ⟨e', he'F, h'.trans (heq.trans he.symm)⟩
    have hadj' : H'.Adj u v := (G.fromEdgeSet_ends_adj _).mpr ⟨e, Set.mem_insert e F, he⟩
    have hmem' : s(u, v) ∈ H'.edgeSet := by rw [mem_edgeSet]; exact hadj'
    have hbr : H'.IsBridge s(u, v) :=
      (isBridge_iff_forall_cycle_notMem hmem').mpr fun _ p hp => (hacyc' p hp).elim
    exact isBridge_iff.mp hbr (hreach.mono hle_del)
  · intro hnotreach
    have hne : G.ends e ∉ G.ends '' F := by
      rintro ⟨e', he', h⟩
      have hadj : H.Adj u v := (G.fromEdgeSet_ends_adj F).mpr ⟨e', he', h.trans he⟩
      exact hnotreach hadj.reachable
    have hinj' : Set.InjOn G.ends (insert e F) := by
      rw [Set.injOn_insert heF]
      exact ⟨hF.1, hne⟩
    have hdel_le : H'.deleteEdges {s(u, v)} ≤ H := by
      intro a b hab
      rw [deleteEdges_adj] at hab
      rcases (G.fromEdgeSet_ends_adj _).mp hab.1 with ⟨e', he', h'⟩
      rcases Set.mem_insert_iff.mp he' with rfl | he'F
      · exact False.elim (hab.2 (Set.mem_singleton_iff.mpr (h'.symm.trans he)))
      · exact (G.fromEdgeSet_ends_adj F).mpr ⟨e', he'F, h'⟩
    have hadj' : H'.Adj u v := (G.fromEdgeSet_ends_adj _).mpr ⟨e, Set.mem_insert e F, he⟩
    have hmem' : s(u, v) ∈ H'.edgeSet := by rw [mem_edgeSet]; exact hadj'
    have hbr : H'.IsBridge s(u, v) :=
      isBridge_iff.mpr fun hr => hnotreach (hr.mono hdel_le)
    refine ⟨hinj', fun w c hc => ?_⟩
    have hnotmem : s(u, v) ∉ c.edges :=
      (isBridge_iff_forall_cycle_notMem hmem').mp hbr c hc
    have hdisj : ∀ x ∈ c.edges, x ∉ ({s(u, v)} : Set (Sym2 V)) := by
      intro x hx hmem
      exact hnotmem (by simpa [Set.mem_singleton_iff] using hmem ▸ hx)
    let cDel := c.toDeleteEdges {s(u, v)} hdisj
    have hcDel : cDel.IsCycle := by
      have hmap : cDel.mapLe (deleteEdges_le {s(u, v)}) = c :=
        Walk.mapLe_toDeleteEdges_eq {s(u, v)} hdisj
      exact (Walk.isCycle_map_iff_of_injective Function.injective_id).mp (hmap.symm ▸ hc)
    exact hF.2 (cDel.map (Hom.ofLE hdel_le)) (hcDel.map Function.injective_id)

private noncomputable def graphicMatroid {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) : Matroid E :=
  (IndepMatroid.ofFinitaryCardAugment
    (E := Set.univ)
    (Indep := G.GraphicIndep)
    (indep_empty := ⟨Set.injOn_empty _, by simp⟩)
    (indep_subset := fun _ _ hJ hIJ =>
      ⟨hJ.1.mono hIJ, hJ.2.anti (fromEdgeSet_mono (Set.image_mono hIJ))⟩)
    (indep_aug := fun I J hI _ hJ _ hlt => by
      classical
      set HI := fromEdgeSet (G.ends '' I)
      set HJ := fromEdgeSet (G.ends '' J)
      have hcardI : I.ncard + Nat.card HI.ConnectedComponent = Nat.card V := by
        rw [← G.ncard_edgeSet_fromEdgeSet_ends hI.1]
        exact hI.2.ncard_edgeSet_add_card_connectedComponent
      have hcardJ : J.ncard + Nat.card HJ.ConnectedComponent = Nat.card V := by
        rw [← G.ncard_edgeSet_fromEdgeSet_ends hJ.1]
        exact hJ.2.ncard_edgeSet_add_card_connectedComponent
      have hcc_lt : Nat.card HJ.ConnectedComponent < Nat.card HI.ConnectedComponent := by omega
      have hex : ∃ e ∈ J, ∃ u v, G.ends e = s(u, v) ∧ ¬ HI.Reachable u v := by
        by_contra hall
        push Not at hall
        have hle_reach : ∀ u v, HJ.Reachable u v → HI.Reachable u v := by
          intro u v ⟨p⟩
          induction p with
          | nil => exact Reachable.refl _
          | @cons a b c hab _ ih =>
              rcases (G.fromEdgeSet_ends_adj J).mp hab with ⟨e, heJ, he⟩
              exact (hall e heJ a b he).trans ih
        let f : HJ.ConnectedComponent → HI.ConnectedComponent :=
          Quot.lift (fun v => HI.connectedComponentMk v) fun a b h =>
            ConnectedComponent.eq.mpr (hle_reach a b h)
        have hsurj : Function.Surjective f := fun c => by
          obtain ⟨v, rfl⟩ := c.exists_rep
          exact ⟨HJ.connectedComponentMk v, rfl⟩
        have : Fintype HJ.ConnectedComponent := Fintype.ofFinite _
        have : Fintype HI.ConnectedComponent := Fintype.ofFinite _
        have hle := Fintype.card_le_of_surjective f hsurj
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcc_lt
        omega
      rcases hex with ⟨e, heJ, u, v, he, hnotreach⟩
      have heI : e ∉ I := fun hmem =>
        hnotreach ((G.fromEdgeSet_ends_adj I).mpr ⟨e, hmem, he⟩).reachable
      exact ⟨e, heJ, heI, (G.graphicIndep_insert_iff hI heI he).mpr hnotreach⟩)
    (indep_compact := fun I h => h I Set.Subset.rfl (Set.toFinite I))
    (subset_ground := fun _ _ => Set.subset_univ _)).matroid

private lemma graphicMatroid_E {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) : G.graphicMatroid.E = Set.univ := rfl

private lemma graphicMatroid_indep {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (F : Set E) :
    G.graphicMatroid.Indep F ↔ G.GraphicIndep F := Iff.rfl

private lemma graphicMatroid_isBase_iff {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected) (T : Set E) :
    G.graphicMatroid.IsBase T ↔ G.IsSpanningTree T := by
  have : Nonempty V := hconn.nonempty
  have h_ind : G.graphicMatroid.Indep = G.GraphicIndep := rfl
  rw [Matroid.isBase_iff_maximal_indep, h_ind]
  constructor
  · rintro ⟨hT, hmax⟩
    set HT := fromEdgeSet (G.ends '' T)
    have hHT_conn : HT.Connected := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨p⟩ := hconn u v
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
          rcases G.underlying_adj.mp hab with ⟨e, he⟩
          have hr : HT.Reachable a b := by
            by_cases heT : e ∈ T
            · exact ((G.fromEdgeSet_ends_adj T).mpr ⟨e, heT, he⟩).reachable
            · by_contra hnr
              have hins : G.GraphicIndep (insert e T) :=
                (G.graphicIndep_insert_iff hT heT he).mpr hnr
              exact heT (hmax hins (Set.subset_insert e T) (Set.mem_insert e T))
          exact hr.trans ih
    have htree : HT.IsTree := ⟨hHT_conn, hT.2⟩
    have hcard : T.ncard = Fintype.card V - 1 := by
      have h1 := htree.ncard_edgeSet_add_one
      rw [G.ncard_edgeSet_fromEdgeSet_ends hT.1, Nat.card_eq_fintype_card] at h1
      omega
    exact ⟨hT.1, htree, hcard⟩
  · rintro ⟨hinj, htree, hcard⟩
    refine ⟨⟨hinj, htree.isAcyclic⟩, fun J hJ hTJ => ?_⟩
    have hle : J.ncard ≤ T.ncard := by
      have h1 := hJ.2.ncard_edgeSet_add_one_le_card
      rw [G.ncard_edgeSet_fromEdgeSet_ends hJ.1, Nat.card_eq_fintype_card] at h1
      omega
    exact (Set.eq_of_subset_of_ncard_le hTJ hle (Set.toFinite J)).symm.subset

private lemma edgeSum_univ {E : Type*} [Fintype E] (z : E → ℝ) :
    edgeSum z Set.univ = ∑ e : E, z e := by
  classical
  unfold edgeSum
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp

private lemma indicator_mem_spanningTreePolytope {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) {T : Set E} (hT : G.IsSpanningTree T) :
    T.indicator (fun _ => (1 : ℝ)) ∈ G.spanningTreePolytope := by
  classical
  refine ⟨fun e => by by_cases h : e ∈ T <;> simp [h], ?_, fun S hSne hSss => ?_⟩
  · rw [edgeSum_univ]
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
    have hV : 1 ≤ Fintype.card V := by
      have : Nonempty V := hT.2.1.connected.nonempty
      exact Fintype.card_pos
    have hTcard : (Finset.univ.filter (fun e => e ∈ T)).card = T.ncard := by
      rw [Set.ncard_eq_toFinset_card' T]
      congr 1; ext e; simp
    rw [hTcard, hT.2.2, Nat.cast_sub hV, Nat.cast_one]
  · unfold edgeSum
    have hsum : ∑ e ∈ (G.edgesWithin S).toFinset, T.indicator (fun _ => (1 : ℝ)) e =
        ((T ∩ G.edgesWithin S).ncard : ℝ) := by
      simp only [Set.indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Set.ncard_eq_toFinset_card' (T ∩ G.edgesWithin S)]
      congr 2
      ext e
      simp [and_comm]
    rw [hsum]
    set F := T ∩ G.edgesWithin S
    have hF_acyc : ((fromEdgeSet (G.ends '' F)).induce S).IsAcyclic := by
      intro v c hc
      have hle : fromEdgeSet (G.ends '' F) ≤ fromEdgeSet (G.ends '' T) :=
        fromEdgeSet_mono (Set.image_mono Set.inter_subset_left)
      let φ : ((fromEdgeSet (G.ends '' F)).induce S) →g fromEdgeSet (G.ends '' T) :=
        (Hom.ofLE hle).comp (Embedding.induce S).toHom
      exact hT.2.1.isAcyclic (c.map φ) (hc.map Subtype.val_injective)
    have : Nonempty S := hSne.to_subtype
    have hcard_ind : ((fromEdgeSet (G.ends '' F)).induce S).edgeSet.ncard + 1 ≤ Nat.card S :=
      hF_acyc.ncard_edgeSet_add_one_le_card
    have hF_le : F.ncard ≤ ((fromEdgeSet (G.ends '' F)).induce S).edgeSet.ncard := by
      let f : F → ((fromEdgeSet (G.ends '' F)).induce S).edgeSet := fun ⟨e, he⟩ =>
        let u := (G.exists_ends_eq e).choose
        let v := (G.exists_ends_eq e).choose_spec.choose
        let huv : G.ends e = s(u, v) := (G.exists_ends_eq e).choose_spec.choose_spec
        have huS : u ∈ S := he.2 u ((G.inc_iff u e).mpr (by simp [huv]))
        have hvS : v ∈ S := he.2 v ((G.inc_iff v e).mpr (by simp [huv]))
        ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), by
          rw [mem_edgeSet, induce_adj]
          exact (G.fromEdgeSet_ends_adj F).mpr ⟨e, he, huv⟩⟩
      have hfinj : Function.Injective f := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h => by
        have heq : G.ends e₁ = G.ends e₂ := by
          have hval := congr_arg (Sym2.map Subtype.val ∘ Subtype.val) h
          dsimp only [f, Function.comp_apply] at hval
          have he1 := (G.exists_ends_eq e₁).choose_spec.choose_spec
          have he2 := (G.exists_ends_eq e₂).choose_spec.choose_spec
          change s(_, _) = s(_, _) at hval
          exact he1.trans (hval.trans he2.symm)
        exact Subtype.ext (hT.1 he₁.1 he₂.1 heq)
      have : Fintype F := Fintype.ofFinite _
      have : Fintype ((fromEdgeSet (G.ends '' F)).induce S).edgeSet := Fintype.ofFinite _
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
        Set.toFinset_card, Set.toFinset_card]
      exact hle
    have hScard : Nat.card S = S.ncard := Nat.card_coe_set_eq S
    have hnat : F.ncard + 1 ≤ S.ncard := by omega
    have hreal : (F.ncard : ℝ) + 1 ≤ (S.ncard : ℝ) := by exact_mod_cast hnat
    linarith

private lemma convex_spanningTreePolytope {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) : Convex ℝ G.spanningTreePolytope := by
  classical
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hedge : ∀ F : Set E, edgeSum (a • z₁ + b • z₂) F = a * edgeSum z₁ F + b * edgeSum z₂ F :=
    fun F => by
      simp only [edgeSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  refine ⟨fun e => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz₁.1 e)) (mul_nonneg hb (hz₂.1 e)), ?_, fun S hS hSs => ?_⟩
  · rw [hedge, hz₁.2.1, hz₂.2.1]
    calc a * ((Fintype.card V : ℝ) - 1) + b * ((Fintype.card V : ℝ) - 1)
        = (a + b) * ((Fintype.card V : ℝ) - 1) := by ring
      _ = (Fintype.card V : ℝ) - 1 := by rw [hab, one_mul]
  · rw [hedge]
    calc a * edgeSum z₁ (G.edgesWithin S) + b * edgeSum z₂ (G.edgesWithin S)
        ≤ a * ((S.ncard : ℝ) - 1) + b * ((S.ncard : ℝ) - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁.2.2 S hS hSs) ha)
            (mul_le_mul_of_nonneg_left (hz₂.2.2 S hS hSs) hb)
      _ = (a + b) * ((S.ncard : ℝ) - 1) := by ring
      _ = (S.ncard : ℝ) - 1 := by rw [hab, one_mul]

private lemma abel_nonneg_of_nonpos {m : ℕ} {c d : Fin m → ℝ}
    (hc : Monotone c) (hc0 : ∀ j, c j ≤ 0)
    (hpref : ∀ k ≤ m, ∑ j : Fin m, (if (j : ℕ) < k then d j else 0) ≤ 0) :
    0 ≤ ∑ j : Fin m, c j * d j := by
  induction m with
  | zero => simp
  | succ m ih =>
      let c' : Fin m → ℝ := fun j => c j.castSucc - c (Fin.last m)
      have hc'_mono : Monotone c' := fun i j hij => by
        dsimp only [c']
        linarith [hc (Fin.castSucc_le_castSucc_iff.mpr hij)]
      have hc'_nonpos : ∀ j : Fin m, c' j ≤ 0 := fun j => by
        dsimp only [c']
        linarith [hc (Fin.le_last j.castSucc)]
      have hpref' : ∀ k ≤ m, ∑ j : Fin m, (if (j : ℕ) < k then d j.castSucc else 0) ≤ 0 := by
        intro k hk
        have h := hpref k (by omega)
        rw [Fin.sum_univ_castSucc] at h
        have hnot : ¬ (m : ℕ) < k := by omega
        simpa [Fin.val_last, hnot] using h
      have h1 : 0 ≤ ∑ j : Fin m, c' j * d j.castSucc := ih hc'_mono hc'_nonpos hpref'
      have h2 : ∑ j : Fin (m + 1), d j ≤ 0 := by
        have h := hpref (m + 1) le_rfl
        have hsum : ∑ j : Fin (m + 1), (if (j : ℕ) < m + 1 then d j else 0) =
            ∑ j : Fin (m + 1), d j :=
          Finset.sum_congr rfl fun j _ => by simp [j.is_lt]
        linarith
      have h3 : 0 ≤ c (Fin.last m) * ∑ j : Fin (m + 1), d j :=
        mul_nonneg_of_nonpos_of_nonpos (hc0 (Fin.last m)) h2
      have hsplit : ∑ j : Fin (m + 1), c j * d j =
          (∑ j : Fin m, c' j * d j.castSucc) + c (Fin.last m) * ∑ j : Fin (m + 1), d j := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        simp only [c', sub_mul, Finset.sum_sub_distrib]
        ring
      linarith

private lemma abel_summation_le {m : ℕ} {c a b : Fin m → ℝ}
    (hc : Monotone c)
    (hpref : ∀ k ≤ m,
      ∑ j : Fin m, (if (j : ℕ) < k then a j else 0) ≤
        ∑ j : Fin m, (if (j : ℕ) < k then b j else 0))
    (heq : ∑ j : Fin m, a j = ∑ j : Fin m, b j) :
    ∑ j : Fin m, c j * b j ≤ ∑ j : Fin m, c j * a j := by
  cases m with
  | zero => simp
  | succ m =>
      let d : Fin (m + 1) → ℝ := fun j => a j - b j
      have hd_pref : ∀ k ≤ m + 1, ∑ j : Fin (m + 1), (if (j : ℕ) < k then d j else 0) ≤ 0 := by
        intro k hk
        have h := hpref k hk
        have hsub : ∑ j : Fin (m + 1), (if (j : ℕ) < k then d j else 0) =
            (∑ j : Fin (m + 1), if (j : ℕ) < k then a j else 0) -
              ∑ j : Fin (m + 1), if (j : ℕ) < k then b j else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp [d]
        linarith
      have hd_sum : ∑ j : Fin (m + 1), d j = 0 := by
        simp only [d, Finset.sum_sub_distrib]
        linarith
      have hnonneg : 0 ≤ ∑ j : Fin (m + 1), (c j - c (Fin.last m)) * d j :=
        abel_nonneg_of_nonpos (fun i j hij => by linarith [hc hij])
          (fun j => by linarith [hc (Fin.le_last j)]) hd_pref
      have hshift : ∑ j : Fin (m + 1), (c j - c (Fin.last m)) * d j =
          ∑ j : Fin (m + 1), c j * a j - ∑ j : Fin (m + 1), c j * b j := by
        simp only [d, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [heq]; ring
      linarith

private lemma edgeSum_eq_sum_indicator {E : Type*} [Fintype E] (c : E → ℝ) (T : Set E) :
    edgeSum c T = ∑ e : E, c e * T.indicator (fun _ => (1 : ℝ)) e := by
  classical
  unfold edgeSum
  let hf : T.Finite := Set.finite_univ.subset (Set.subset_univ _)
  let s : Finset E := hf.toFinset
  have hs : T.toFinset = s := by ext e; simp [s]
  rw [hs, ← Finset.sum_subset (Finset.subset_univ s) (fun e _ he => by
    rw [Set.indicator_of_notMem (by simpa [s] using he), mul_zero])]
  exact Finset.sum_congr rfl fun e he => by
    rw [Set.indicator_of_mem (by simpa [s] using he), mul_one]

open Classical in
private lemma exists_greedy_spanningTree_le {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected)
    (c : E → ℝ) :
    ∃ T : Set E, G.IsSpanningTree T ∧
      ∀ z ∈ G.spanningTreePolytope, edgeSum c T ≤ ∑ e : E, c e * z e := by
  have : Nonempty V := hconn.nonempty
  let m := Fintype.card E
  let e0 : Fin m ≃ E := (Fintype.equivFin E).symm
  let σ : Equiv.Perm (Fin m) := Tuple.sort (c ∘ e0)
  let ord : Fin m ≃ E := σ.trans e0
  have hmono : Monotone (c ∘ ord) := Tuple.monotone_sort (c ∘ e0)
  let step : ℕ → Set E → Set E := fun k S =>
    if hk : k < m then
      let ek := ord ⟨k, hk⟩
      if G.GraphicIndep (insert ek S) then insert ek S else S
    else S
  let F : ℕ → Set E := Nat.rec ∅ step
  have hF_indep : ∀ k, G.GraphicIndep (F k) := by
    intro k
    induction k with
    | zero => exact ⟨Set.injOn_empty _, by change (fromEdgeSet (G.ends '' ∅)).IsAcyclic; simp⟩
    | succ k ih =>
        dsimp only [F, step]
        split_ifs with hk hins
        · exact hins
        · exact ih
        · exact ih
  have hF_mono : Monotone F := by
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp only [F, step]
    split_ifs
    · exact Set.subset_insert _ _
    · exact Set.Subset.rfl
    · exact Set.Subset.rfl
  have hF_sub : ∀ k, F k ⊆ {e : E | (ord.symm e : ℕ) < k} := by
    intro k
    induction k with
    | zero => simp [F]
    | succ k ih =>
        dsimp only [F, step]
        split_ifs with hk hins
        · intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · simp
          · exact Nat.lt_succ_of_lt (ih hx')
        · intro x hx; exact Nat.lt_succ_of_lt (ih hx)
        · intro x hx; exact Nat.lt_succ_of_lt (ih hx)
  have hF_mem_iff : ∀ k, k ≤ m → ∀ j : Fin m, (j : ℕ) < k → (ord j ∈ F k ↔ ord j ∈ F m) := by
    intro k hk j hj
    constructor
    · exact fun h => hF_mono hk h
    · intro hm
      by_contra hnot
      have hbad : ∀ r, k ≤ r → ord j ∉ F r := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => exact hnot
        | succ r hr ih =>
            dsimp only [F, step]
            split_ifs with hrm hins
            · intro hmem
              rcases Set.mem_insert_iff.mp hmem with heq | hmem'
              · have hjeq : j = ⟨r, hrm⟩ := ord.injective heq
                have hval : (j : ℕ) = r := congr_arg Fin.val hjeq
                omega
              · exact ih hmem'
            · exact ih
            · exact ih
      exact hbad m hk hm
  have hF_reach : ∀ k, k ≤ m → ∀ j : Fin m, (j : ℕ) < k →
      ∀ u v, G.ends (ord j) = s(u, v) → (fromEdgeSet (G.ends '' F k)).Reachable u v := by
    intro k hk j hj u v he
    have hstep : (fromEdgeSet (G.ends '' F ((j : ℕ) + 1))).Reachable u v := by
      have hj_lt : (j : ℕ) < m := j.2
      have hFj : F ((j : ℕ) + 1) = if G.GraphicIndep (insert (ord j) (F j)) then
          insert (ord j) (F j) else F j := by
        change step j (F j) = _
        simp [step, hj_lt]
      by_cases hins : G.GraphicIndep (insert (ord j) (F j))
      · simp only [hFj, hins, ↓reduceIte]
        exact ((G.fromEdgeSet_ends_adj _).mpr ⟨ord j, Set.mem_insert _ _, he⟩).reachable
      · simp only [hFj, hins, ↓reduceIte]
        have hnotmem : ord j ∉ F j := fun hmem => by
          have hsub := hF_sub j hmem
          simp at hsub
        by_contra hnr
        exact hins ((G.graphicIndep_insert_iff (hF_indep j) hnotmem he).mpr hnr)
    have hle : (j : ℕ) + 1 ≤ k := Nat.succ_le_of_lt hj
    exact hstep.mono (fromEdgeSet_mono (Set.image_mono (hF_mono hle)))
  let T : Set E := F m
  have hT_conn : (fromEdgeSet (G.ends '' T)).Connected := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
        rcases G.underlying_adj.mp hab with ⟨e, he⟩
        have h1 := hF_reach m le_rfl (ord.symm e) (ord.symm e).2 a b (by simpa using he)
        exact h1.trans ih
  have hT_tree : (fromEdgeSet (G.ends '' T)).IsTree := ⟨hT_conn, (hF_indep m).2⟩
  have hT_card : T.ncard = Fintype.card V - 1 := by
    have h1 := (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mp hT_tree).2
    rw [G.ncard_edgeSet_fromEdgeSet_ends (hF_indep m).1, Nat.card_eq_fintype_card] at h1
    exact Nat.eq_sub_of_add_eq h1
  have hT : G.IsSpanningTree T := ⟨(hF_indep m).1, hT_tree, hT_card⟩
  refine ⟨T, hT, fun z hz => ?_⟩
  have hpref : ∀ k ≤ m,
      ∑ j : Fin m, (if (j : ℕ) < k then z (ord j) else 0) ≤
        ∑ j : Fin m, (if (j : ℕ) < k then T.indicator (fun _ => (1 : ℝ)) (ord j) else 0) := by
    intro k hk
    set Hk := fromEdgeSet (G.ends '' F k)
    have : Fintype Hk.ConnectedComponent := Fintype.ofFinite _
    let prefFinset : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => (j : ℕ) < k)
    have hLHS : ∑ j : Fin m, (if (j : ℕ) < k then z (ord j) else 0) =
        ∑ j ∈ prefFinset, z (ord j) := by
      rw [Finset.sum_filter]
    have hRHS : ∑ j : Fin m, (if (j : ℕ) < k then T.indicator (fun _ => (1 : ℝ)) (ord j) else 0) =
        ((F k).ncard : ℝ) := by
      classical
      have h1 : ∀ j : Fin m,
          (if (j : ℕ) < k then T.indicator (fun _ => (1 : ℝ)) (ord j) else 0) =
            (F k).indicator (fun _ => (1 : ℝ)) (ord j) := fun j => by
        by_cases hj : (j : ℕ) < k
        · simp only [hj, ↓reduceIte, Set.indicator_apply, T, hF_mem_iff k hk j hj]
        · have hnot : ord j ∉ F k := fun hmem => hj (by simpa using hF_sub k hmem)
          simp [hj, hnot]
      have hsum_eq : (∑ j : Fin m,
          (if (j : ℕ) < k then T.indicator (fun _ => (1 : ℝ)) (ord j) else 0)) =
          ∑ j : Fin m, (F k).indicator (fun _ => (1 : ℝ)) (ord j) :=
        Finset.sum_congr rfl fun j _ => h1 j
      have hsum_ind : (∑ e : E, (F k).indicator (fun _ => (1 : ℝ)) e) = ((F k).ncard : ℝ) := by
        let hf : (F k).Finite := Set.finite_univ.subset (Set.subset_univ _)
        let s : Finset E := hf.toFinset
        rw [← Finset.sum_subset (Finset.subset_univ s)
          (fun e _ he => Set.indicator_of_notMem (by simpa [s] using he) _)]
        have h1 : ∀ e ∈ s, (F k).indicator (fun _ => (1 : ℝ)) e = 1 :=
          fun e he => Set.indicator_of_mem (by simpa [s] using he) _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Set.ncard_eq_toFinset_card (F k) hf]
      rw [hsum_eq, Equiv.sum_comp ord ((F k).indicator (fun _ => (1 : ℝ))), hsum_ind]
    rw [hLHS, hRHS]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Hk.ConnectedComponent))
        (fun C : Hk.ConnectedComponent => (G.edgesWithin C.supp).toFinset) := by
      intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [Set.mem_toFinset] at he₁ he₂
      obtain ⟨u, v, huv⟩ := G.exists_ends_eq e
      have hu₁ : Hk.connectedComponentMk u = C₁ := he₁ u ((G.inc_iff u e).mpr (by simp [huv]))
      have hu₂ : Hk.connectedComponentMk u = C₂ := he₂ u ((G.inc_iff u e).mpr (by simp [huv]))
      exact hne (hu₁.symm.trans hu₂)
    have hsub_biUnion : prefFinset.image ord ⊆
        Finset.univ.biUnion (fun C : Hk.ConnectedComponent => (G.edgesWithin C.supp).toFinset) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
      have hjk : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
      obtain ⟨u, v, huv⟩ := G.exists_ends_eq (ord j)
      refine Finset.mem_biUnion.mpr ⟨Hk.connectedComponentMk u, Finset.mem_univ _, ?_⟩
      rw [Set.mem_toFinset]
      intro w hw
      rw [G.inc_iff, huv, Sym2.mem_iff] at hw
      rcases hw with hwu | hwv
      · rw [hwu]; exact rfl
      · rw [hwv]; exact ConnectedComponent.eq.mpr (hF_reach k hk j hjk u v huv).symm
    have hsum_le : ∑ j ∈ prefFinset, z (ord j) ≤
        ∑ C : Hk.ConnectedComponent, edgeSum z (G.edgesWithin C.supp) := by
      have h1 : ∑ j ∈ prefFinset, z (ord j) = ∑ e ∈ prefFinset.image ord, z e :=
        (Finset.sum_image fun _ _ _ _ h => ord.injective h).symm
      rw [h1]
      calc ∑ e ∈ prefFinset.image ord, z e
          ≤ ∑ e ∈ Finset.univ.biUnion
              (fun C : Hk.ConnectedComponent => (G.edgesWithin C.supp).toFinset), z e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion fun e _ _ => hz.1 e
        _ = ∑ C : Hk.ConnectedComponent, ∑ e ∈ (G.edgesWithin C.supp).toFinset, z e :=
            Finset.sum_biUnion hdisj
        _ = ∑ C : Hk.ConnectedComponent, edgeSum z (G.edgesWithin C.supp) := rfl
    have hcomp_le : ∀ C : Hk.ConnectedComponent,
        edgeSum z (G.edgesWithin C.supp) ≤ (C.supp.ncard : ℝ) - 1 := fun C => by
      by_cases hall : C.supp = Set.univ
      · have hW : G.edgesWithin C.supp = Set.univ := by
          ext e; simp [edgesWithin, hall]
        rw [hW, hall, hz.2.1, Set.ncard_univ, Nat.card_eq_fintype_card]
      · exact hz.2.2 C.supp C.nonempty_supp (lt_of_le_of_ne (Set.subset_univ _) hall)
    have hcomp_sum : ∑ C : Hk.ConnectedComponent, ((C.supp.ncard : ℝ) - 1) = ((F k).ncard : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      have hVsum : ∑ C : Hk.ConnectedComponent, C.supp.ncard = Fintype.card V := by
        simpa [Nat.card_eq_fintype_card] using Hk.sum_connectedComponent_ncard_supp
      have hacyc := (hF_indep k).2.ncard_edgeSet_add_card_connectedComponent
      rw [G.ncard_edgeSet_fromEdgeSet_ends (hF_indep k).1, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at hacyc
      have hcast : ∑ C : Hk.ConnectedComponent, (C.supp.ncard : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hVsum
      have hacyc_r : ((F k).ncard : ℝ) + (Fintype.card Hk.ConnectedComponent : ℝ) =
          (Fintype.card V : ℝ) := by exact_mod_cast hacyc
      linarith
    calc ∑ j ∈ prefFinset, z (ord j)
        ≤ ∑ C : Hk.ConnectedComponent, edgeSum z (G.edgesWithin C.supp) := hsum_le
      _ ≤ ∑ C : Hk.ConnectedComponent, ((C.supp.ncard : ℝ) - 1) :=
          Finset.sum_le_sum fun C _ => hcomp_le C
      _ = ((F k).ncard : ℝ) := hcomp_sum
  have heq_total : ∑ j : Fin m, z (ord j) =
      ∑ j : Fin m, T.indicator (fun _ => (1 : ℝ)) (ord j) := by
    have h1 : ∑ j : Fin m, z (ord j) = edgeSum z Set.univ := by
      rw [edgeSum_univ]
      exact Equiv.sum_comp ord z
    have h2 : ∑ j : Fin m, T.indicator (fun _ => (1 : ℝ)) (ord j) =
        edgeSum (T.indicator (fun _ => (1 : ℝ))) Set.univ := by
      rw [edgeSum_univ]
      exact Equiv.sum_comp ord _
    rw [h1, h2, hz.2.1, (G.indicator_mem_spanningTreePolytope hT).2.1]
  have habel := abel_summation_le hmono hpref heq_total
  have hL : ∑ j : Fin m, (c ∘ ord) j * T.indicator (fun _ => (1 : ℝ)) (ord j) = edgeSum c T := by
    have h1 : ∑ j : Fin m, c (ord j) * T.indicator (fun _ => (1 : ℝ)) (ord j) =
        ∑ e : E, c e * T.indicator (fun _ => (1 : ℝ)) e :=
      Equiv.sum_comp ord (fun e => c e * T.indicator (fun _ => (1 : ℝ)) e)
    rw [show (∑ j : Fin m, (c ∘ ord) j * T.indicator (fun _ => (1 : ℝ)) (ord j)) =
      ∑ e : E, c e * T.indicator (fun _ => (1 : ℝ)) e from h1, ← edgeSum_eq_sum_indicator]
  have hR : ∑ j : Fin m, (c ∘ ord) j * z (ord j) = ∑ e : E, c e * z e :=
    Equiv.sum_comp ord (fun e => c e * z e)
  linarith

/-- **Edmonds' spanning tree polytope theorem.** For a finite connected loopless
edge-indexed multigraph with at least two vertices, the spanning tree polytope is the
convex hull of its spanning-tree indicator vectors. It is also the base polytope
(the convex hull of base indicators) of the graphic matroid: its independent sets
are forests with no parallel pair, and its bases are precisely the spanning trees.
For every real cost vector, a spanning tree attains the minimum cost both among
spanning trees and over the polytope. Both the vertex and edge types are finite;
parallel edges retain their distinct identities.

Sources: Jack Edmonds, "Matroids and the Greedy Algorithm", Mathematical Programming
(1971); Anna R. Karlin, Nathan Klein and Shayan Oveis Gharan, "A (Slightly) Improved
Approximation Algorithm for Metric TSP", STOC (2021), arXiv:2007.01409, §2.2, equation (2). -/
theorem spanningTreePolytope_eq_convexHull {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) (hconn : G.underlying.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (G.spanningTreePolytope = convexHull ℝ
      ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) ''
        {T | G.IsSpanningTree T})) ∧
    (∃ M : Matroid E, M.E = Set.univ ∧
      (∀ F : Set E, M.Indep F ↔
        Set.InjOn G.ends F ∧ (fromEdgeSet (G.ends '' F)).IsAcyclic) ∧
      (∀ T : Set E, M.IsBase T ↔ G.IsSpanningTree T) ∧
      G.spanningTreePolytope = convexHull ℝ
        ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) '' {T | M.IsBase T})) ∧
    ∀ c : E → ℝ, ∃ T : Set E, G.IsSpanningTree T ∧
      IsLeast {a : ℝ | ∃ U : Set E, G.IsSpanningTree U ∧ a = edgeSum c U}
        (edgeSum c T) ∧
      IsLeast {a : ℝ | ∃ z ∈ G.spanningTreePolytope, a = ∑ e, c e * z e}
        (edgeSum c T) := by
  classical
  have _ := hcard
  set K := convexHull ℝ
    ((fun T : Set E => T.indicator (fun _ => (1 : ℝ))) '' {T | G.IsSpanningTree T})
  have hK_sub : K ⊆ G.spanningTreePolytope := by
    refine convexHull_min ?_ (G.convex_spanningTreePolytope)
    rintro _ ⟨T, hT, rfl⟩
    exact G.indicator_mem_spanningTreePolytope hT
  have hP_sub : G.spanningTreePolytope ⊆ K := by
    intro z hz
    by_contra hzK
    have hK_closed : IsClosed K := (Set.toFinite _).isClosed_convexHull ℝ
    obtain ⟨f, t, hKt, htz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      hK_closed hzK
    let c : E → ℝ := fun e => -f (Pi.single e 1)
    have hf_eq : ∀ y : E → ℝ, ∑ e : E, c e * y e = -f y := fun y => by
      have hy : y = ∑ e : E, y e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [c]; ring
    obtain ⟨T, hT, hmin⟩ := G.exists_greedy_spanningTree_le hconn c
    have hle := hmin z hz
    have hT_mem : T.indicator (fun _ => (1 : ℝ)) ∈ K :=
      subset_convexHull ℝ _ ⟨T, hT, rfl⟩
    have hT_lt : f (T.indicator (fun _ => (1 : ℝ))) < t := hKt _ hT_mem
    have hT_sum : edgeSum c T = ∑ e : E, c e * T.indicator (fun _ => (1 : ℝ)) e :=
      edgeSum_eq_sum_indicator c T
    rw [hT_sum, hf_eq, hf_eq] at hle
    linarith
  have hPK : G.spanningTreePolytope = K := Set.Subset.antisymm hP_sub hK_sub
  refine ⟨hPK, ?_, fun c => ?_⟩
  · refine ⟨G.graphicMatroid, G.graphicMatroid_E, fun F => G.graphicMatroid_indep F,
      G.graphicMatroid_isBase_iff hconn, ?_⟩
    have hset : {T | G.IsSpanningTree T} = {T | G.graphicMatroid.IsBase T} :=
      Set.ext fun T => (G.graphicMatroid_isBase_iff hconn T).symm
    rw [hPK]
    dsimp only [K]
    rw [hset]
  · obtain ⟨T, hT, hmin⟩ := G.exists_greedy_spanningTree_le hconn c
    refine ⟨T, hT, ⟨⟨T, hT, rfl⟩, ?_⟩, ⟨⟨T.indicator (fun _ => (1 : ℝ)),
        G.indicator_mem_spanningTreePolytope hT, ?_⟩, ?_⟩⟩
    · rintro _ ⟨U, hU, rfl⟩
      have h1 := hmin (U.indicator (fun _ => (1 : ℝ))) (G.indicator_mem_spanningTreePolytope hU)
      have hU_sum : ∑ e : E, c e * U.indicator (fun _ => (1 : ℝ)) e = edgeSum c U :=
        (edgeSum_eq_sum_indicator c U).symm
      linarith
    · exact edgeSum_eq_sum_indicator c T
    · rintro _ ⟨z, hz, rfl⟩
      exact hmin z hz

end SimpleGraph.EdgeIndexedMultigraph
