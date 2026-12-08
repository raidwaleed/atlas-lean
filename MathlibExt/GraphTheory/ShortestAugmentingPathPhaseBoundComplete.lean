/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.ShortAugmentingPath
public import MathlibExt.Combinatorics.HopcroftKarpAugmentingPathsLengthAddCardInterLe
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.Combinatorics.Matching

open MetaMathlibExt SimpleGraph
open scoped symmDiff

/-- An augmenting walk of minimum edge length among all augmenting walks for `M`. -/
@[expose] public def IsShortestAugmentingWalk {V : Type*} {G : SimpleGraph V}
    (M : Finset (Sym2 V)) {u v : V} (p : G.Walk u v) : Prop :=
  IsAugmentingWalk M p ∧
    ∀ (a b : V) (q : G.Walk a b), IsAugmentingWalk M q → p.length ≤ q.length

/-- Simultaneous augmentation along an inclusion-maximal family of vertex-disjoint shortest
augmenting walks. The empty family is admissible exactly when there is no shortest augmenting walk;
in that case the matching is unchanged, extending a terminated run without adding augmentation
phases. -/
@[expose] public def IsShortestAugmentingPhase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V)) : Prop :=
  ∃ (k : ℕ) (paths : Fin k → (u : V) × (v : V) × G.Walk u v),
    (∀ i, IsShortestAugmentingWalk M (paths i).2.2) ∧
    (∀ i j, i ≠ j → List.Disjoint (paths i).2.2.support (paths j).2.2.support) ∧
    (∀ (u v : V) (p : G.Walk u v), IsShortestAugmentingWalk M p →
      ∃ i, ¬ List.Disjoint p.support (paths i).2.2.support) ∧
    M' = M ∆ (Finset.univ.biUnion fun i => (paths i).2.2.edges.toFinset)

section PrivateHelpers

attribute [local instance] Classical.propDecidable

private lemma card_symmDiff_add_twice_inter {α : Type*} [DecidableEq α]
    (s t : Finset α) : (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  have hdis : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun e he hf =>
    (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  have hcard : (s ∆ t).card = (s \ t).card + (t \ s).card :=
    Finset.card_union_of_disjoint hdis
  omega

private lemma symmDiff_union_of_disjoint {α : Type*} [DecidableEq α]
    (M s t : Finset α) (h : Disjoint s t) :
    M ∆ (s ∪ t) = (M ∆ s) ∆ t := by
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  have hst : ¬ (e ∈ s ∧ e ∈ t) := fun ⟨hs, ht⟩ => Finset.disjoint_left.mp h hs ht
  tauto

private lemma odd_length_of_chain_alternating {α : Type*} (P : α → Prop) :
    ∀ (l : List α) (hne : l ≠ []),
      List.IsChain (fun a b => P a ≠ P b) l →
      ¬ P (l.head hne) → ¬ P (l.getLast hne) → Odd l.length
  | [], hne, _, _, _ => (hne rfl).elim
  | [_], _, _, _, _ => ⟨0, rfl⟩
  | [a, b], _, hch, hhead, hlast => by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hhead hlast
    exact (hch (propext ⟨fun ha => (hhead ha).elim, fun hb => (hlast hb).elim⟩)).elim
  | a :: b :: c :: rest, _, hch, hhead, hlast => by
    simp only [List.isChain_cons_cons] at hch
    obtain ⟨hab, hbc, hrest⟩ := hch
    simp only [List.head_cons] at hhead
    have hb : P b := by
      by_contra hnb
      exact hab (propext ⟨fun ha => (hhead ha).elim, fun hb => (hnb hb).elim⟩)
    have hc : ¬ P c := fun hc => hbc (propext ⟨fun _ => hc, fun _ => hb⟩)
    have hlast' : ¬ P ((c :: rest).getLast (List.cons_ne_nil c rest)) := by
      simpa only [List.getLast_cons_cons] using hlast
    obtain ⟨m, hm⟩ :=
      odd_length_of_chain_alternating P (c :: rest) (List.cons_ne_nil c rest) hrest hc hlast'
    exact ⟨m + 1, by simp only [List.length_cons] at hm ⊢; omega⟩

private lemma start_mem_head_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : p.edges ≠ []) : u ∈ p.edges.head hne := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h p' => simp

private lemma end_mem_getLast_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hne : p.edges ≠ []), v ∈ p.edges.getLast hne
  | _, _, .nil, hne => (hne rfl).elim
  | _, _, .cons _ .nil, _ => by simp
  | _, _, .cons _ (.cons h' p''), hne => by
    have hne' : (Walk.cons h' p'').edges ≠ [] := by simp
    simpa only [Walk.edges_cons, List.getLast_cons_cons] using
      end_mem_getLast_edges (.cons h' p'') hne'

private lemma odd_length_of_isAugmentingWalk {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {u v : V} {p : G.Walk u v} (hp : IsAugmentingWalk M p) :
    Odd p.length := by
  have hne : p.edges ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [Walk.length_edges, List.length_nil] at this
    exact Nat.ne_of_gt hp.2.2.2.2.2 this
  have hhead : p.edges.head hne ∉ M := fun hM =>
    hp.2.2.1 _ hM (start_mem_head_edges p hne)
  have hlast : p.edges.getLast hne ∉ M := fun hM =>
    hp.2.2.2.1 _ hM (end_mem_getLast_edges p hne)
  rw [← Walk.length_edges]
  exact odd_length_of_chain_alternating (· ∈ M) p.edges hne hp.2.2.2.2.1 hhead hlast

/-- An interior vertex of a walk is incident to two consecutive edges of the walk. -/
private lemma exists_consecutive_edges_of_interior {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {x : V},
      x ∈ p.support → x ≠ u → x ≠ v →
      ∃ e₁ e₂ : Sym2 V, e₁ ∈ p.edges ∧ e₂ ∈ p.edges ∧ x ∈ e₁ ∧ x ∈ e₂ ∧
        ∀ R : Sym2 V → Sym2 V → Prop, List.IsChain R p.edges → R e₁ e₂
  | _, _, .nil, _, hx, hxu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | u, v, .cons (v := w) h p', x, hx, hxu, hxv => by
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact (hxu rfl).elim
    · by_cases hxw : x = w
      · subst hxw
        cases p' with
        | nil => exact (hxv rfl).elim
        | cons h' p'' =>
          rename_i z
          refine ⟨s(u, x), s(x, z), by simp, by simp, by simp, by simp, ?_⟩
          intro R hR
          simp only [Walk.edges_cons, List.isChain_cons_cons] at hR
          exact hR.1
      · obtain ⟨e₁, e₂, he₁, he₂, hx₁, hx₂, hch⟩ :=
          exists_consecutive_edges_of_interior p' hx' hxw hxv
        refine ⟨e₁, e₂, List.mem_cons_of_mem _ he₁, List.mem_cons_of_mem _ he₂, hx₁, hx₂, ?_⟩
        intro R hR
        exact hch R (List.IsChain.tail hR)

/-- Every vertex on an `M`-augmenting walk is incident to an edge of the walk outside `M`. -/
private lemma exists_edge_not_mem_of_mem_support {V : Type*}
    {G : SimpleGraph V} {M : Finset (Sym2 V)} {u v : V} {p : G.Walk u v}
    (hp : IsAugmentingWalk M p) {x : V} (hx : x ∈ p.support) :
    ∃ e ∈ p.edges, x ∈ e ∧ e ∉ M := by
  have hne : p.edges ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [Walk.length_edges, List.length_nil] at this
    exact Nat.ne_of_gt hp.2.2.2.2.2 this
  by_cases hxu : x = u
  · subst hxu
    exact ⟨p.edges.head hne, List.head_mem hne, start_mem_head_edges p hne,
      fun hM => hp.2.2.1 _ hM (start_mem_head_edges p hne)⟩
  · by_cases hxv : x = v
    · subst hxv
      exact ⟨p.edges.getLast hne, List.getLast_mem hne, end_mem_getLast_edges p hne,
        fun hM => hp.2.2.2.1 _ hM (end_mem_getLast_edges p hne)⟩
    · obtain ⟨e₁, e₂, he₁, he₂, hx₁, hx₂, hch⟩ :=
        exists_consecutive_edges_of_interior p hx hxu hxv
      have hneM := hch _ hp.2.2.2.2.1
      by_cases h1 : e₁ ∈ M
      · refine ⟨e₂, he₂, hx₂, fun h2 => hneM (propext ⟨fun _ => h2, fun _ => h1⟩)⟩
      · exact ⟨e₁, he₁, hx₁, h1⟩

/-- Every interior vertex of an `M`-augmenting walk is incident to an edge of the walk in `M`. -/
private lemma exists_edge_mem_of_interior {V : Type*}
    {G : SimpleGraph V} {M : Finset (Sym2 V)} {u v : V} {p : G.Walk u v}
    (hp : IsAugmentingWalk M p) {x : V} (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ e ∈ p.edges, x ∈ e ∧ e ∈ M := by
  obtain ⟨e₁, e₂, he₁, he₂, hx₁, hx₂, hch⟩ :=
    exists_consecutive_edges_of_interior p hx hxu hxv
  have hneM := hch _ hp.2.2.2.2.1
  by_cases h1 : e₁ ∈ M
  · exact ⟨e₁, he₁, hx₁, h1⟩
  · refine ⟨e₂, he₂, hx₂, ?_⟩
    by_contra h2
    exact hneM (propext ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩)

private lemma disjoint_edges_of_disjoint_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V} {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (hdisj : List.Disjoint p₁.support p₂.support) :
    Disjoint p₁.edges.toFinset p₂.edges.toFinset := by
  refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
  have h1 : e ∈ p₁.edges := List.mem_toFinset.mp he₁
  have h2 : e ∈ p₂.edges := List.mem_toFinset.mp he₂
  induction e using Sym2.ind with
  | _ a b =>
    exact hdisj (Walk.fst_mem_support_of_mem_edges p₁ h1)
      (Walk.fst_mem_support_of_mem_edges p₂ h2)

/-- Simultaneous augmentation along a finite subset of pairwise vertex-disjoint augmenting
walks yields a matching of size `M.card + s.card`. -/
private lemma symmDiff_biUnion_isMatching {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    {k : ℕ} (paths : Fin k → (u : V) × (v : V) × G.Walk u v)
    (haug : ∀ i, IsAugmentingWalk M (paths i).2.2)
    (hdisj : ∀ i j, i ≠ j → List.Disjoint (paths i).2.2.support (paths j).2.2.support) :
    ∀ s : Finset (Fin k),
      let Ms := M ∆ (s.biUnion fun i => (paths i).2.2.edges.toFinset)
      (∀ e ∈ Ms, e ∈ G.edgeSet) ∧
      (∀ e₁ ∈ Ms, ∀ e₂ ∈ Ms, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂) ∧
      Ms.card = M.card + s.card := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.card_empty, add_zero]
    have hbot : M ∆ (∅ : Finset (Sym2 V)) = M := symmDiff_bot M
    rw [hbot]
    exact ⟨hMG, hM, rfl⟩
  | @insert j s hj ih =>
    obtain ⟨hMsG, hMs, hMscard⟩ := ih
    set Es := s.biUnion fun i => (paths i).2.2.edges.toFinset
    set Ej := (paths j).2.2.edges.toFinset
    have hdisj_j : Disjoint Es Ej := by
      refine Finset.disjoint_left.mpr fun e heEs heEj => ?_
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heEs
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact Finset.disjoint_left.mp (disjoint_edges_of_disjoint_support (hdisj i j hij)) hei heEj
    have hnotmem_Es : ∀ e ∈ Es, ∀ x ∈ (paths j).2.2.support, x ∉ e := by
      intro e he x hxj hxe
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have hxi : x ∈ (paths i).2.2.support :=
        Walk.mem_support_of_mem_edges (List.mem_toFinset.mp hei) hxe
      exact hdisj i j hij hxi hxj
    have hmem_iff : ∀ e ∈ (paths j).2.2.edges, e ∈ M ∆ Es ↔ e ∈ M := by
      intro e he
      have heEj : e ∈ Ej := List.mem_toFinset.mpr he
      have heEs : e ∉ Es := Finset.disjoint_right.mp hdisj_j heEj
      simp [Finset.mem_symmDiff, heEs]
    have haug_j : IsAugmentingWalk (M ∆ Es) (paths j).2.2 := by
      have hj0 := haug j
      refine ⟨hj0.1, hj0.2.1, ?_, ?_, ?_, hj0.2.2.2.2.2⟩
      · intro e he hxe
        rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨heEs, _⟩
        · exact hj0.2.2.1 e heM hxe
        · exact hnotmem_Es e heEs _ (paths j).2.2.start_mem_support hxe
      · intro e he hxe
        rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨heEs, _⟩
        · exact hj0.2.2.2.1 e heM hxe
        · exact hnotmem_Es e heEs _ (paths j).2.2.end_mem_support hxe
      · exact hj0.2.2.2.2.1.imp_of_mem_imp fun e₁ e₂ he₁ he₂ hne => by
          simpa only [hmem_iff e₁ he₁, hmem_iff e₂ he₂] using hne
    have hEq : M ∆ ((insert j s).biUnion fun i => (paths i).2.2.edges.toFinset) =
        (M ∆ Es) ∆ Ej := by
      rw [Finset.biUnion_insert, Finset.union_comm]
      exact symmDiff_union_of_disjoint M Es Ej hdisj_j
    obtain ⟨hG', hM', hcard'⟩ := haug_j.symmDiff_isMatching hMsG hMs
    rw [hEq, Finset.card_insert_of_notMem hj]
    exact ⟨hG', hM', by dsimp only [Ej] at *; omega⟩

/-- **Hopcroft–Karp Theorem 3**: after augmenting along an inclusion-maximal family of
vertex-disjoint shortest `M`-augmenting walks, every augmenting walk for the new matching is
strictly longer. -/
private lemma shortest_phase_strict_increase {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hphase : IsShortestAugmentingPhase G M M')
    {u v a b : V} (p : G.Walk u v) (q : G.Walk a b)
    (hp : IsShortestAugmentingWalk M p) (hq : IsAugmentingWalk M' q) :
    p.length < q.length := by
  let := Fintype.ofFinite V
  obtain ⟨k, paths, hshort, hdisj, hmaxP, hM'eq⟩ := hphase
  set Ep := Finset.univ.biUnion fun i => (paths i).2.2.edges.toFinset
  have haugP : ∀ i, IsAugmentingWalk M (paths i).2.2 := fun i => (hshort i).1
  obtain ⟨hM'G, hM', hM'card⟩ :=
    symmDiff_biUnion_isMatching G M hMG hM paths haugP hdisj Finset.univ
  rw [← hM'eq] at hM'G hM' hM'card
  rw [Finset.card_univ, Fintype.card_fin] at hM'card
  obtain ⟨hNG, hN, hNcard⟩ := hq.symmDiff_isMatching hM'G hM'
  set N' := M' ∆ q.edges.toFinset
  have hN'gap : N'.card - M.card = k + 1 := by omega
  obtain ⟨R, hRaug, hRdisj⟩ :=
    exists_disjoint_augmentingWalks G M N' hMG hM hNG hN
  have hMN' : M ∆ N' = Ep ∆ q.edges.toFinset := by
    simp only [N', hM'eq, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
  have hEp_card : Ep.card = k * p.length := by
    have hpd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i => (paths i).2.2.edges.toFinset) := fun i _ j _ hij =>
      disjoint_edges_of_disjoint_support (hdisj i j hij)
    rw [Finset.card_biUnion hpd]
    have hlen : ∀ i : Fin k, (paths i).2.2.edges.toFinset.card = p.length := fun i => by
      rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup (haugP i).2.1),
        Walk.length_edges]
      exact le_antisymm ((hshort i).2 u v p hp.1) (hp.2 _ _ (paths i).2.2 (haugP i))
    simp [hlen]
  have hq_card : q.edges.toFinset.card = q.length := by
    rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hq.2.1),
      Walk.length_edges]
  have hR_sum : (k + 1) * p.length ≤ (Ep ∆ q.edges.toFinset).card := by
    set Er := Finset.univ.biUnion fun i : Fin (N'.card - M.card) => (R i).2.2.edges.toFinset
    have hpd : ((Finset.univ : Finset (Fin (N'.card - M.card))) :
        Set (Fin (N'.card - M.card))).PairwiseDisjoint
        (fun i => (R i).2.2.edges.toFinset) := fun i _ j _ hij =>
      disjoint_edges_of_disjoint_support (hRdisj i j hij)
    have hsub : Er ⊆ Ep ∆ q.edges.toFinset := by
      refine Finset.biUnion_subset.mpr fun i _ e he => ?_
      rw [← hMN']
      exact (hRaug i).2 e (List.mem_toFinset.mp he)
    calc (k + 1) * p.length
        = ∑ _i : Fin (N'.card - M.card), p.length := by
          simp [hN'gap]
      _ ≤ ∑ i : Fin (N'.card - M.card), (R i).2.2.edges.toFinset.card := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup (hRaug i).1.2.1),
            Walk.length_edges]
          exact hp.2 _ _ (R i).2.2 (hRaug i).1
      _ = Er.card := (Finset.card_biUnion hpd).symm
      _ ≤ (Ep ∆ q.edges.toFinset).card := Finset.card_le_card hsub
  have hsym := card_symmDiff_add_twice_inter Ep q.edges.toFinset
  rw [hEp_card, hq_card] at hsym
  by_cases hinter : 0 < (Ep ∩ q.edges.toFinset).card
  · have : (k + 1) * p.length + 2 * (Ep ∩ q.edges.toFinset).card ≤ k * p.length + q.length := by
      omega
    nlinarith
  · have hinter0 : (Ep ∩ q.edges.toFinset).card = 0 := Nat.eq_zero_of_not_pos hinter
    have hdisj_eq : Disjoint Ep q.edges.toFinset :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
    -- Show `q` is vertex-disjoint from every `paths i`.
    have hq_vdisj : ∀ i, List.Disjoint q.support (paths i).2.2.support := by
      intro i
      refine List.disjoint_left.mpr fun x hxq hxi => ?_
      obtain ⟨e, heP, hxe, henotM⟩ :=
        exists_edge_not_mem_of_mem_support (haugP i) hxi
      have heEp : e ∈ Ep :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr heP⟩
      have heM' : e ∈ M' := by
        rw [hM'eq, Finset.mem_symmDiff]
        exact Or.inr ⟨heEp, henotM⟩
      have hxa : x ≠ a := fun h => hq.2.2.1 e heM' (h ▸ hxe)
      have hxb : x ≠ b := fun h => hq.2.2.2.1 e heM' (h ▸ hxe)
      obtain ⟨e', he'q, hxe', he'M'⟩ := exists_edge_mem_of_interior hq hxq hxa hxb
      have heq : e = e' := by
        by_contra hne
        exact hM' e heM' e' he'M' hne x hxe hxe'
      exact Finset.disjoint_left.mp hdisj_eq heEp (heq ▸ List.mem_toFinset.mpr he'q)
    -- Hence `q` is an `M`-augmenting walk.
    have hq_M : IsAugmentingWalk M q := by
      have hnot_Ep : ∀ e ∈ Ep, ∀ x ∈ q.support, x ∉ e := by
        intro e he x hxq hxe
        obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
        exact hq_vdisj i hxq
          (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp hei) hxe)
      have hmem_iff : ∀ e ∈ q.edges, e ∈ M' ↔ e ∈ M := by
        intro e he
        have heEp : e ∉ Ep := Finset.disjoint_right.mp hdisj_eq (List.mem_toFinset.mpr he)
        simp [hM'eq, Finset.mem_symmDiff, heEp]
      refine ⟨hq.1, hq.2.1, ?_, ?_, ?_, hq.2.2.2.2.2⟩
      · intro e heM hxa
        have heEp : e ∉ Ep := fun h => hnot_Ep e h a q.start_mem_support hxa
        exact hq.2.2.1 e (hM'eq ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨heM, heEp⟩)) hxa
      · intro e heM hxb
        have heEp : e ∉ Ep := fun h => hnot_Ep e h b q.end_mem_support hxb
        exact hq.2.2.2.1 e (hM'eq ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨heM, heEp⟩)) hxb
      · exact hq.2.2.2.2.1.imp_of_mem_imp fun e₁ e₂ he₁ he₂ hne => by
          simpa only [hmem_iff e₁ he₁, hmem_iff e₂ he₂] using hne
    have hle : p.length ≤ q.length := hp.2 a b q hq_M
    by_contra hnotlt
    have heq : q.length = p.length := le_antisymm (Nat.le_of_not_lt hnotlt) hle
    have hq_short : IsShortestAugmentingWalk M q :=
      ⟨hq_M, fun c d r hr => heq.symm ▸ hp.2 c d r hr⟩
    obtain ⟨i, hi⟩ := hmaxP a b q hq_short
    exact hi (hq_vdisj i)

/-- Every matching of `G` uses at most `Fintype.card V` vertices, so `2 * N.card ≤ card V`. -/
private lemma two_mul_card_matching_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N : Finset (Sym2 V))
    (hNG : ∀ e ∈ N, e ∈ G.edgeSet)
    (hN : ∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂) :
    2 * N.card ≤ Fintype.card V := by
  classical
  have hd : (N : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := fun a ha b hb hne =>
    Finset.disjoint_left.mpr fun x hx hy =>
      hN a ha b hb hne x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy)
  calc 2 * N.card
      = ∑ e ∈ N, e.toFinset.card := by
        rw [Finset.sum_const_nat (m := 2), Nat.mul_comm]
        exact fun e he => e.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet (hNG e he))
    _ = (N.biUnion Sym2.toFinset).card := (Finset.card_biUnion hd).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-- If a matching admits some augmenting walk, it admits a shortest augmenting walk. -/
private lemma exists_shortest_of_exists_augmenting {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)}
    (hex : ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk M p) :
    ∃ (u v : V) (p : G.Walk u v), IsShortestAugmentingWalk M p := by
  have hne : ∃ n : ℕ, ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk M p ∧ p.length = n := by
    obtain ⟨u, v, p, hp⟩ := hex
    exact ⟨p.length, u, v, p, hp, rfl⟩
  let m := Nat.find hne
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.find_spec hne
  refine ⟨u, v, p, hp, fun a b q hq => ?_⟩
  rw [hlen]
  exact Nat.find_min' hne ⟨a, b, q, hq, rfl⟩

/-- Elementary ceiling-floor square inequality: `s ≤ (⌈√s⌉ + 1) * ⌊√s⌋`. -/
private lemma le_ceil_add_one_mul_floor_sqrt (s : ℕ) :
    s ≤ (Nat.ceil (Real.sqrt (s : ℝ)) + 1) * Nat.floor (Real.sqrt (s : ℝ)) := by
  by_cases hs : s = 0
  · subst hs; simp
  set r := Nat.floor (Real.sqrt (s : ℝ))
  set c := Nat.ceil (Real.sqrt (s : ℝ))
  have hr_le : (r : ℝ) ≤ Real.sqrt (s : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hlt_r1 : Real.sqrt (s : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_ge : r * r ≤ s := by
    have h1 : ((r : ℝ) ^ 2) ≤ (Real.sqrt (s : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    rw [Real.sq_sqrt (Nat.cast_nonneg s)] at h1
    exact_mod_cast (show ((r * r : ℕ) : ℝ) ≤ (s : ℝ) by push_cast; nlinarith)
  have hs_lt : s < (r + 1) * (r + 1) := by
    have h1 : (Real.sqrt (s : ℝ)) ^ 2 < ((r : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (s : ℝ)]
    rw [Real.sq_sqrt (Nat.cast_nonneg s)] at h1
    exact_mod_cast (show (s : ℝ) < (((r + 1) * (r + 1) : ℕ) : ℝ) by push_cast; nlinarith)
  by_cases heq : s = r * r
  · have hrc : r ≤ c := by
      have : (r : ℝ) ≤ c := hr_le.trans (Nat.le_ceil _)
      exact_mod_cast this
    calc s = r * r := heq
      _ ≤ (c + 1) * r := Nat.mul_le_mul_right r (by omega)
  · have hlt : r * r < s := lt_of_le_of_ne hs_ge (Ne.symm heq)
    have hr_lt_sq : (r : ℝ) < Real.sqrt (s : ℝ) := by
      have h1 : (r : ℝ) * (r : ℝ) < (Real.sqrt (s : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg s)]
        exact_mod_cast hlt
      nlinarith [Real.sqrt_nonneg (s : ℝ), Nat.cast_nonneg (α := ℝ) r]
    have hr_lt_c : r < c := Nat.lt_ceil.mpr hr_lt_sq
    have hs_le : s ≤ (r + 2) * r := by nlinarith
    exact hs_le.trans (Nat.mul_le_mul_right r (by omega))

/-- For all `n ≥ 3`, `√(2n) + 1 ≤ 2√n`. -/
private lemma sqrt_two_mul_add_one_le_two_sqrt {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (2 * (n : ℝ)) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt2 : Real.sqrt 2 < 71 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrtn : (173 / 100 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  rw [hs2]
  nlinarith

end PrivateHelpers

/-- **Hopcroft–Karp phase bound in finite general graphs.** A run starting with the empty
matching and taking inclusion-maximal families of vertex-disjoint shortest augmenting paths
strictly increases shortest augmenting length after each active phase. With `s = N.card` the
matching number and `n = Fintype.card V`, it reaches a maximum matching within
`⌈√s⌉ + ⌊√s⌋` augmentation phases, bounded by `2√s + 1 ≤ √(2n) + 1`. In bipartite graphs it
reaches a maximum matching within `2√n` phases. Length counts edges. Runs are extended by
stationary steps after termination; strict increase compares only existing augmenting paths.
In particular, graphs of matching number zero require zero augmentation phases.

Sources: J. E. Hopcroft and R. M. Karp, *An n^{5/2} algorithm for maximum matchings in bipartite
 graphs*, SIAM Journal on Computing 2 (1973), §2; N. Blum, *Maximum Matching in General Graphs
Without Explicit Consideration of Blossoms Revisited*, https://arxiv.org/abs/1509.04927, §3;
U. Zwick, *Lecture notes on: Maximum matching in bipartite and non-bipartite graphs*, §5;
S. Micali and V. V. Vazirani, *An O(sqrt(|V|) |E|) algorithm for finding maximum matching in
 general graphs*, FOCS (1980).
-/
public theorem shortest_augmenting_path_phase_bound {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (N : Finset (Sym2 V))
    (hNG : ∀ e ∈ N, e ∈ G.edgeSet)
    (hN : ∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hmax : ∀ N' : Finset (Sym2 V), (∀ e ∈ N', e ∈ G.edgeSet) →
      (∀ e₁ ∈ N', ∀ e₂ ∈ N', e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂) → N'.card ≤ N.card)
    (M : ℕ → Finset (Sym2 V))
    (hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet)
    (hM : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hstart : M 0 = ∅)
    (hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1))) :
    (∀ (i : ℕ) (u v a b : V) (p : G.Walk u v) (q : G.Walk a b),
      IsShortestAugmentingWalk (M i) p → IsAugmentingWalk (M (i + 1)) q →
        p.length < q.length) ∧
    (∃ t : ℕ, t ≤ Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t) ∧
    ((Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) : ℕ) : ℝ) ≤
      2 * Real.sqrt (N.card : ℝ) + 1 ∧
    2 * Real.sqrt (N.card : ℝ) + 1 ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) + 1 ∧
    (G.IsBipartite → ∃ t : ℕ, (t : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t) := by
  -- Part 1: strict increase of shortest augmenting length.
  have hstrict : ∀ (i : ℕ) (u v a b : V) (p : G.Walk u v) (q : G.Walk a b),
      IsShortestAugmentingWalk (M i) p → IsAugmentingWalk (M (i + 1)) q →
        p.length < q.length :=
    fun i _ _ _ _ p q hp hq =>
      shortest_phase_strict_increase G (M i) (M (i + 1)) (hMG i) (hM i) (hphase i) p q hp hq
  -- Cardinality evolution per phase: active phases increase card by ≥ 1; inactive stay fixed.
  have hstep_active : ∀ i,
      (∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M i) p) →
      (M i).card + 1 ≤ (M (i + 1)).card := by
    intro i hex
    obtain ⟨u, v, p, hp⟩ := exists_shortest_of_exists_augmenting hex
    obtain ⟨k, paths, hshort, hdisj, hmaxP, hM'eq⟩ := hphase i
    obtain ⟨j, _⟩ := hmaxP u v p hp
    have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos j).ne')
    obtain ⟨_, _, hcard⟩ := symmDiff_biUnion_isMatching G (M i) (hMG i) (hM i) paths
      (fun m => (hshort m).1) hdisj Finset.univ
    rw [← hM'eq, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hstep_inactive : ∀ i,
      (¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M i) p) →
      M (i + 1) = M i := by
    intro i hno
    obtain ⟨k, paths, hshort, _, _, hM'eq⟩ := hphase i
    have hk : k = 0 := by
      by_contra hne
      have hpos : 0 < k := Nat.pos_of_ne_zero hne
      exact hno ⟨(paths ⟨0, hpos⟩).1, (paths ⟨0, hpos⟩).2.1, (paths ⟨0, hpos⟩).2.2,
        (hshort ⟨0, hpos⟩).1⟩
    subst hk
    rw [Finset.univ_eq_empty, Finset.biUnion_empty] at hM'eq
    exact hM'eq.trans (symmDiff_bot (M i))
  have hstay : ∀ t, (¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M t) p) →
      ∀ i, t ≤ i → M i = M t := by
    intro t hno i hti
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hti
    induction d with
    | zero => rfl
    | succ d ih =>
      have ih' := ih (Nat.le_add_right t d)
      rw [← Nat.add_assoc, hstep_inactive (t + d) (ih' ▸ hno), ih']
  have hcard_max_iff : ∀ i,
      (¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M i) p) ↔ (M i).card = N.card := by
    intro i
    constructor
    · intro hno
      have hge : N.card ≤ (M i).card :=
        ((berge_iff_not_exists_isAugmentingWalk G (M i) (hMG i) (hM i)).mpr hno) N hNG hN
      have hle : (M i).card ≤ N.card := hmax (M i) (hMG i) (hM i)
      omega
    · intro hcard ⟨u, v, p, hp⟩
      obtain ⟨hG', hM', hcard'⟩ := hp.symmDiff_isMatching (hMG i) (hM i)
      have hle := hmax _ hG' hM'
      omega
  -- Termination: there exists a step where `M t` has no augmenting walk.
  have hex_term : ∃ t, ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M t) p := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ i, i ≤ (M i).card := by
      intro i
      induction i with
      | zero => simp [hstart]
      | succ i ih => exact Nat.le_trans (Nat.add_le_add_right ih 1) (hstep_active i (hno i))
    have hle := hmax (M (N.card + 1)) (hMG _) (hM _)
    have hge := hgrow (N.card + 1)
    omega
  -- Let `t` be the first step with no augmenting walk.
  let := Classical.decPred
    (fun t => ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M t) p)
  let t := Nat.find hex_term
  have ht_no : ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M t) p := Nat.find_spec hex_term
  have ht_card : (M t).card = N.card := (hcard_max_iff t).mp ht_no
  have ht_stay : ∀ i, t ≤ i → M i = M t := hstay t ht_no
  have ht_active : ∀ i < t, ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk (M i) p := by
    intro i hi
    by_contra hno
    exact Nat.find_min hex_term hi hno
  -- Lower bound on augmenting path length at phase `i < t`: length is at least `2 * i + 1`.
  have hlen_lb : ∀ i < t, ∀ (u v : V) (q : G.Walk u v),
      IsAugmentingWalk (M i) q → 2 * i + 1 ≤ q.length := by
    intro i
    induction i with
    | zero =>
      intro _ u v q hq
      exact hq.2.2.2.2.2
    | succ i ih =>
      intro hi u v q hq
      obtain ⟨a, b, p, hp⟩ := exists_shortest_of_exists_augmenting (ht_active i (by omega))
      have hp_lb : 2 * i + 1 ≤ p.length := ih (by omega) a b p hp.1
      have hp_lt : p.length < q.length := hstrict i a b u v p q hp hq
      have hp_odd : Odd p.length := odd_length_of_isAugmentingWalk hp.1
      have hq_odd : Odd q.length := odd_length_of_isAugmentingWalk hq
      obtain ⟨kp, hkp⟩ := hp_odd
      obtain ⟨kq, hkq⟩ := hq_odd
      omega
  -- Phase growth between `c` and `t`: `t - c ≤ (M t).card - (M c).card`.
  have hgap_le : ∀ i ≤ t, t - i ≤ (M t).card - (M i).card := by
    intro i hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have hstep : ∀ k, i + k ≤ t → (M i).card + k ≤ (M (i + k)).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 := hstep_active (i + k) (ht_active (i + k) (by omega))
        have h3 : i + (k + 1) = i + k + 1 := (Nat.add_assoc i k 1).symm
        rw [h3]
        omega
    have hMt := hstep d (by omega)
    rw [← hd] at hMt
    omega
  -- Part 2: `t ≤ ⌈√s⌉ + ⌊√s⌋`.
  set s := N.card
  set c := Nat.ceil (Real.sqrt (s : ℝ))
  set r := Nat.floor (Real.sqrt (s : ℝ))
  have ht_le : t ≤ c + r := by
    by_cases htc : t ≤ c
    · omega
    · have hct : c < t := Nat.lt_of_not_ge htc
      have hMc_lt : (M c).card < s := by
        have hle := hmax (M c) (hMG c) (hM c)
        have hne : (M c).card ≠ s := fun heq =>
          ((hcard_max_iff c).mpr heq) (ht_active c hct)
        omega
      obtain ⟨u, v, q, hq, hqlen⟩ :=
        exists_isAugmentingWalk_length_le G (M c) N (hMG c) (hM c) hNG hN hMc_lt
      have hlb : 2 * c + 1 ≤ q.length := hlen_lb c hct u v q hq
      have hdiv : c ≤ (M c).card / (s - (M c).card) := by
        dsimp only [s] at hqlen ⊢
        omega
      have hmul : c * (s - (M c).card) ≤ (M c).card :=
        (Nat.le_div_iff_mul_le (by omega)).mp hdiv
      have hmul' : (c + 1) * (s - (M c).card) ≤ s := by
        have : (c + 1) * (s - (M c).card) = c * (s - (M c).card) + (s - (M c).card) := by ring
        omega
      have hs_le : s ≤ (c + 1) * r := le_ceil_add_one_mul_floor_sqrt s
      have hc1_pos : 0 < c + 1 := Nat.succ_pos c
      have hdiff_le : s - (M c).card ≤ r :=
        Nat.le_of_mul_le_mul_left (hmul'.trans hs_le) hc1_pos
      have hgap := hgap_le c (le_of_lt hct)
      rw [ht_card] at hgap
      omega
  -- Part 3: `⌈√s⌉ + ⌊√s⌋ ≤ 2√s + 1`.
  have hpart3 : ((c + r : ℕ) : ℝ) ≤ 2 * Real.sqrt (s : ℝ) + 1 := by
    push_cast
    have hc_le : (c : ℝ) ≤ Real.sqrt (s : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
    have hr_le : (r : ℝ) ≤ Real.sqrt (s : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    linarith
  -- Part 4: `2√s + 1 ≤ √(2n) + 1`.
  have hpart4 : 2 * Real.sqrt (s : ℝ) + 1 ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) + 1 := by
    have h2s : 2 * s ≤ Fintype.card V := two_mul_card_matching_le G N hNG hN
    have h4s : 4 * (s : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 4 * s ≤ 2 * Fintype.card V)
    have hsq : 2 * Real.sqrt (s : ℝ) = Real.sqrt (4 * (s : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [Real.sqrt_le_sqrt h4s]
  -- Part 5: bipartite `2√n` bound (in fact holds for every finite graph).
  have hpart5 : G.IsBipartite → ∃ t' : ℕ, (t' : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) ∧
      (M t').card = N.card ∧ ∀ i, t' ≤ i → M i = M t' := by
    intro _
    refine ⟨t, ?_, ht_card, ht_stay⟩
    by_cases hn : 3 ≤ Fintype.card V
    · have ht_real : (t : ℝ) ≤ ((c + r : ℕ) : ℝ) := by exact_mod_cast ht_le
      linarith [hpart3, hpart4, sqrt_two_mul_add_one_le_two_sqrt hn]
    · have h2s : 2 * s ≤ Fintype.card V := two_mul_card_matching_le G N hNG hN
      have hn_cases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
      rcases hn_cases with hn' | hn' | hn'
      · have hs0 : s = 0 := by omega
        have ht0 : t = 0 := by
          have : c = 0 := by simp [c, hs0]
          have : r = 0 := by simp [r, hs0]
          omega
        simp [ht0, hn']
      · have hs0 : s = 0 := by omega
        have ht0 : t = 0 := by
          have : c = 0 := by simp [c, hs0]
          have : r = 0 := by simp [r, hs0]
          omega
        simp [ht0, hn']
      · have hs_cases : s = 0 ∨ s = 1 := by omega
        have hcr : c + r ≤ 2 := by
          rcases hs_cases with hs' | hs'
          · simp [c, r, hs']
          · simp [c, r, hs']
        have ht2 : (t : ℝ) ≤ 2 := by exact_mod_cast (ht_le.trans hcr)
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        rw [hn']
        push_cast
        linarith
  exact ⟨hstrict, ⟨t, ht_le, ht_card, ht_stay⟩, hpart3, hpart4, hpart5⟩

end MathlibExt.Combinatorics.Matching
