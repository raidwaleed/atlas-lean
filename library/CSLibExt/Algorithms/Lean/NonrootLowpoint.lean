/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedLowlink
public import CSLibExt.Algorithms.Lean.Graph.UndirectedDepthFirstSearch
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

/-!
# The nonroot articulation test for undirected depth-first search

Pairs in `parents` point from child to parent, whereas `fronds` records each frond
from its tail to its head. The return edge to the father is not a frond.
-/

namespace Cslib.Algorithms.Lean.UndirectedDepthFirstSearch

open DepthFirstSearch StronglyConnectedLowlink Relation

variable {V : Type*} {G : SimpleGraph V} {adj : DirectedAdjacency V}
  {σ ρ τ : SearchState V} {s a v x y : V}

/-- The low point of `v` is the least of its discovery number and the numbers reached
by following zero or more tree arcs from `v` and then a single recorded frond. -/
@[expose] public noncomputable def SearchState.lowpt (τ : SearchState V) (v : V) : ℕ :=
  sInf {k | k = τ.number v ∨ ∃ x y, TreeAncestor τ.parents v x ∧
    (x, y) ∈ τ.fronds ∧ k = τ.number y}

/-! ## Invariants of the recursive scan -/

private structure Sound (G : SimpleGraph V) (σ : SearchState V) : Prop where
  bound : ∀ x, σ.number x ≤ σ.counter
  arc : ∀ {x y}, ParentRel σ.parents x y ∨ (x, y) ∈ σ.fronds →
    G.Adj x y ∧ σ.number y ≠ 0 ∧ σ.number y < σ.number x
  unique : Relator.RightUnique (ParentRel σ.parents)

private def Covered (τ : SearchState V) (x y : V) : Prop :=
  τ.number y ≠ 0 ∧ (TreeAncestor τ.parents x y ∨ ParentRel τ.parents x y ∨ (x, y) ∈ τ.fronds)

private structure Growth (σ τ : SearchState V) : Prop where
  old : ∀ x, σ.number x ≠ 0 → τ.number x = σ.number x
  parents : σ.parents ⊆ τ.parents
  fronds : σ.fronds ⊆ τ.fronds

private lemma Growth.trans (h : Growth σ ρ) (k : Growth ρ τ) : Growth σ τ :=
  ⟨fun x hx => (k.old x (by rwa [h.old x hx])).trans (h.old x hx),
    List.Subset.trans h.parents k.parents, List.Subset.trans h.fronds k.fronds⟩

private lemma Growth.anc (h : Growth σ τ) (p : TreeAncestor σ.parents x y) :
    TreeAncestor τ.parents x y :=
  ReflTransGen.mono (r := fun u v => ParentRel σ.parents v u)
    (p := fun u v => ParentRel τ.parents v u) (fun _ _ e => h.parents e) _ _ p

private lemma Growth.cover (h : Growth σ τ) (p : Covered σ x y) : Covered τ x y :=
  ⟨by rw [h.old y p.1]; exact p.1,
    p.2.imp h.anc (Or.imp (fun e => h.parents e) (fun e => h.fronds e))⟩

-- All vertices first reached during this segment lie below v and finish their own scans.
private structure Progress (G : SimpleGraph V) (v : V) (σ τ : SearchState V) : Prop
    extends Growth σ τ where
  valid : Sound G τ
  fresh : ∀ x, σ.number x = 0 → τ.number x ≠ 0 →
    TreeAncestor τ.parents v x ∧ ∀ y, G.Adj x y → Covered τ x y

private lemma Progress.trans (p : Progress G v σ ρ) (q : Progress G v ρ τ) :
    Progress G v σ τ where
  toGrowth := p.toGrowth.trans q.toGrowth
  valid := q.valid
  fresh x hx hx' := by
    by_cases h : ρ.number x = 0
    · exact q.fresh x h hx'
    obtain ⟨ha, hc⟩ := p.fresh x hx h
    exact ⟨q.toGrowth.anc ha, fun y hy => q.toGrowth.cover (hc y hy)⟩

section Execution

variable [DecidableEq V]

private def enter (σ : SearchState V) (v : V) : SearchState V :=
  { σ with number := Function.update σ.number v (σ.counter + 1), counter := σ.counter + 1 }

private lemma Sound.child {w : V} (h : Sound G σ) (hv : σ.number v ≠ 0)
    (hw : σ.number w = 0) (e : G.Adj v w) :
    Sound G (enter {σ with parents := σ.parents ++ [(w, v)]} w) := by
  have old {x : V} (hx : σ.number x ≠ 0) :
      Function.update σ.number w (σ.counter + 1) x = σ.number x :=
    Function.update_of_ne (fun he : x = w => hx ((congrArg σ.number he).trans hw)) ..
  constructor
  · intro x
    by_cases hx : x = w
    · simp [enter, hx]
    · simpa only [enter, Function.update_of_ne hx] using (h.bound x).trans (Nat.le_succ _)
  · intro x y he
    simp only [enter, ParentRel, List.mem_append, List.mem_singleton, Prod.mk.injEq] at he ⊢
    rcases or_assoc.mp (he.imp Or.symm id) with h | he
    · obtain ⟨rfl, rfl⟩ := h
      rw [Function.update_self, old hv]
      exact ⟨e.symm, hv, Nat.lt_succ_of_le (h.bound _)⟩
    · obtain ⟨a, b, c⟩ := h.arc he
      rw [old b, old (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) c))]
      exact ⟨a, b, c⟩
  · intro x y z hy hz
    have ne : ∀ p, ParentRel σ.parents w p → False := fun p hp =>
      (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (h.arc (.inl hp)).2.2)) hw
    simp only [enter, ParentRel, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hy hz
    rcases hy with hy | ⟨hx, hy⟩ <;> rcases hz with hz | ⟨hx', hz⟩
    · exact h.unique hy hz
    · exact (ne y (hx' ▸ hy)).elim
    · exact (ne z (hx ▸ hz)).elim
    · exact hy.trans hz.symm

private def ScanSpec (G : SimpleGraph V) (v : V) (u : Option V) (L : List V)
    (σ τ : SearchState V) : Prop :=
  Sound G σ → σ.number v ≠ 0 → (∀ p, some p = u → ParentRel σ.parents v p) →
    (∀ z, σ.number v ≤ σ.number z → TreeAncestor σ.parents v z) →
    (∀ z ∈ L, G.Adj v z) → Progress G v σ τ ∧ ∀ z ∈ L, Covered τ v z

private lemma scan_spec (ha : IsAdjacencyStructure G adj) {u : Option V} {L : List V}
    (h : Scan adj v u L σ τ) : ScanSpec G v u L σ τ := by
  refine Scan.rec (motive_1 := fun v u σ τ _ => ScanSpec G v u (adj.adjacency v) (enter σ v) τ)
    (motive_2 := fun v u L σ τ _ => ScanSpec G v u L σ τ) ?_ ?_ ?_ ?_ ?_ h
  · intros _ _ _ _ _ ih
    exact ih
  · intro v u σ hs _ _ _ _
    exact ⟨⟨⟨fun _ _ => rfl, fun _ h => h, fun _ h => h⟩, hs,
      fun x hx hx' => (hx' hx).elim⟩, by simp⟩
  · intro v u w rest σ ρ τ hw _ _ child tail hs hv father above edges
    let δ := enter {σ with parents := σ.parents ++ [(w, v)]} w
    have he : G.Adj v w := edges _ List.mem_cons_self
    have hd : Sound G δ := hs.child hv hw he
    have hw' : δ.number w ≠ 0 := by simp [δ, enter]
    have hp : ParentRel δ.parents w v := by simp [δ, enter, ParentRel]
    have grow : Growth σ δ := by
      refine ⟨fun x hx => ?_, List.subset_append_left .., fun _ h => h⟩
      exact Function.update_of_ne (fun e : x = w => hx ((congrArg σ.number e).trans hw)) ..
    have top (z) (hz : δ.number w ≤ δ.number z) : TreeAncestor δ.parents w z := by
      by_cases hzw : z = w
      · subst z; exact .refl
      simp only [δ, enter, Function.update_self, Function.update_of_ne hzw] at hz
      exact (Nat.not_succ_le_self _ (hz.trans (hs.bound z))).elim
    obtain ⟨pc, done⟩ := child hd hw' (by simpa using hp) top
      (fun z hz => (ha.edge_iff _ _).mp hz)
    have pw : ParentRel ρ.parents w v := pc.parents hp
    have marked : ρ.number w ≠ 0 := by rwa [pc.old w hw']
    have first : Progress G v σ ρ := by
      refine ⟨grow.trans pc.toGrowth, pc.valid, ?_⟩
      intro x hx hx'
      by_cases hxe : x = w
      · subst x
        exact ⟨.single pw, fun y hy => done y ((ha.edge_iff _ _).mpr hy)⟩
      obtain ⟨a, b⟩ := pc.fresh x (by simpa [enter, Function.update_of_ne hxe] using hx) hx'
      exact ⟨.head pw a, b⟩
    have top' (z) (hz : ρ.number v ≤ ρ.number z) : TreeAncestor ρ.parents v z := by
      rw [first.old v hv] at hz
      by_cases h : σ.number z = 0
      · exact (first.fresh z h (fun e => hv (Nat.eq_zero_of_le_zero (e ▸ hz)))).1
      rw [first.old z h] at hz
      exact first.toGrowth.anc (above z hz)
    obtain ⟨pr, cov⟩ := tail pc.valid (by rwa [first.old v hv])
      (fun p h => first.parents (father p h)) top'
      (fun z hz => edges z (List.mem_cons_of_mem _ hz))
    refine ⟨first.trans pr, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact pr.toGrowth.cover ⟨marked, .inl (.single pw)⟩
    · exact cov z hz
  · intro v u w rest σ τ hw lt _ _ tail hs hv father above edges
    let δ := {σ with fronds := σ.fronds ++ [(v, w)]}
    have hd : Sound G δ := by
      refine ⟨hs.bound, ?_, hs.unique⟩
      intro x y he
      rcases he with he | he
      · exact hs.arc (.inl he)
      rcases List.mem_append.mp he with he | he
      · exact hs.arc (.inr he)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp he)
      exact ⟨edges _ List.mem_cons_self, hw, lt⟩
    obtain ⟨pr, cov⟩ := tail hd hv father above (fun z hz => edges z (List.mem_cons_of_mem _ hz))
    refine ⟨⟨⟨pr.old, pr.parents, List.Subset.trans (List.subset_append_left ..) pr.fronds⟩,
      pr.valid, pr.fresh⟩, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact pr.toGrowth.cover ⟨hw, .inr (.inr (by simp))⟩
    · exact cov z hz
  · intro v u w rest σ τ hw no _ tail hs hv father above edges
    obtain ⟨pr, cov⟩ := tail hs hv father above (fun z hz => edges z (List.mem_cons_of_mem _ hz))
    refine ⟨pr, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · apply pr.toGrowth.cover
      refine ⟨hw, ?_⟩
      by_cases h : some z = u
      · exact .inr (.inl (father _ h))
      · exact .inl (above _ (le_of_not_gt fun lt => no ⟨lt, h⟩))
    · exact cov z hz

private lemma search_spec (ha : IsAdjacencyStructure G adj) (hc : G.Connected)
    (run : IsSearchResult adj s τ) : Sound G τ ∧ (∀ x, TreeAncestor τ.parents s x) ∧
      ∀ x y, G.Adj x y → Covered τ x y := by
  cases run with
  | intro scan =>
    let init : SearchState V := ⟨fun _ => 0, 0, [], []⟩
    have hs : Sound G (enter init s) := by
      constructor
      · intro x
        by_cases h : x = s <;> simp [enter, init, h]
      · simp [init, enter, ParentRel]
      · simp [Relator.RightUnique, init, enter, ParentRel]
    have hroot : (enter init s).number s ≠ 0 := by simp [init, enter]
    have top (z) (hz : (enter init s).number s ≤ (enter init s).number z) :
        TreeAncestor (enter init s).parents s z := by
      by_cases h : z = s
      · subst z; exact .refl
      · simp [init, enter, h] at hz
    obtain ⟨pr, cov⟩ := scan_spec ha scan hs hroot (by simp) top
      (fun y hy => (ha.edge_iff _ _).mp hy)
    have done (x) (hx : τ.number x ≠ 0) : TreeAncestor τ.parents s x ∧
        ∀ y, G.Adj x y → Covered τ x y := by
      by_cases h : x = s
      · subst x
        exact ⟨.refl, fun y hy => cov y ((ha.edge_iff _ _).mpr hy)⟩
      · exact pr.fresh x (by simp [Function.update_of_ne h]) hx
    have all (x) : τ.number x ≠ 0 := by
      have p := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc.preconnected s x)
      induction p with
      | refl => rw [pr.old s hroot]; exact hroot
      | tail _ e ih => exact ((done _ ih).2 _ e).1
    exact ⟨pr.valid, fun x => (done x (all x)).1, fun x => (done x (all x)).2⟩

end Execution

/-! ## Edges leaving a child subtree -/

private lemma Sound.le (h : Sound G τ) (p : TreeAncestor τ.parents x y) :
    τ.number x ≤ τ.number y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (h.arc (.inl e)).2.2.le

private lemma lowpt_test (h : Sound G τ) (e : ParentRel τ.parents v a) :
    τ.number a ≤ τ.lowpt v ↔ ∀ x y, TreeAncestor τ.parents v x → (x, y) ∈ τ.fronds →
      τ.number a ≤ τ.number y := by
  unfold SearchState.lowpt
  constructor
  · exact fun hl x y p f => hl.trans (Nat.sInf_le (.inr ⟨x, y, p, f, rfl⟩))
  · intro hf
    apply le_csInf
    · exact ⟨τ.number v, Or.inl rfl⟩
    rintro _ (rfl | ⟨x, y, p, f, rfl⟩)
    · exact (h.arc (.inl e)).2.2.le
    · exact hf x y p f

-- A frond leaving v's subtree goes to the parent a or to a proper ancestor of a.
private lemma subtree_closed (h : Sound G τ) (cov : ∀ x y, G.Adj x y → Covered τ x y)
    (e : ParentRel τ.parents v a) (hl : τ.number a ≤ τ.lowpt v)
    (hx : TreeAncestor τ.parents v x) (hy : y ≠ a) (he : G.Adj x y) :
    TreeAncestor τ.parents v y := by
  rcases (cov x y he).2 with p | p | f
  · exact hx.trans p
  · rcases hx.cases_tail with rfl | ⟨z, hz, hzx⟩
    · exact (hy (h.unique p e)).elim
    · exact h.unique hzx p ▸ hz
  have hyx : TreeAncestor τ.parents y x := by
    rcases (cov y x he.symm).2 with p | p
    · exact p
    · exact (lt_asymm (h.arc (.inr f)).2.2 (h.arc p).2.2).elim
  have hxv : ReflTransGen (ParentRel τ.parents) x v := reflTransGen_swap.mp hx
  have hxy : ReflTransGen (ParentRel τ.parents) x y := reflTransGen_swap.mp hyx
  rcases ReflTransGen.total_of_right_unique h.unique hxv hxy with hvy | hyv
  · have hyv' : TreeAncestor τ.parents y v := reflTransGen_swap.mpr hvy
    rcases hyv'.cases_tail with rfl | ⟨z, hz, hzv⟩
    · exact .refl
    have hya : TreeAncestor τ.parents y a := h.unique hzv e ▸ hz
    rcases hya.cases_tail with ha | ⟨w, hw, hwa⟩
    · exact (hy ha.symm).elim
    exact (not_lt_of_ge ((lowpt_test h e).mp hl x y hx f)
      ((h.le hw).trans_lt (h.arc (.inl hwa)).2.2)).elim
  · exact reflTransGen_swap.mpr hyv

private lemma subtree_walk (h : Sound G τ) (hav : τ.number a < τ.number v)
    (p : TreeAncestor τ.parents v x) (hv : v ≠ a) (hx : x ≠ a) :
    (G.induce {a}ᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
  induction p with
  | refl => exact .refl _
  | @tail b c path e ih =>
    have hb : b ≠ a := fun eq => (hav.trans_le (h.le path)).ne (congrArg τ.number eq.symm)
    exact (ih hb).trans (SimpleGraph.induce_adj.mpr (h.arc (.inl e)).1.symm).reachable

/-- In a connected simple graph given by finite adjacency lists, run undirected depth-first
search from `s` in any list order. A vertex `a` other than `s` is a cut vertex exactly when
some tree child `v` of `a` has low point at least the discovery number of `a`. Equality
suffices, and a nonroot leaf cannot be a cut vertex. -/
public theorem IsSearchResult.isCutVertex_iff_lowpt [DecidableEq V] (run : IsSearchResult adj s τ)
    (ha : IsAdjacencyStructure G adj) (hc : G.Connected) (hne : a ≠ s) :
    G.IsCutVertex a ↔ ∃ v, ParentRel τ.parents v a ∧ τ.number a ≤ τ.lowpt v := by
  obtain ⟨h, rooted, cov⟩ := search_spec ha hc run
  constructor
  · rintro ⟨x, y, _, hcut⟩
    by_contra no
    -- Every child then has a frond bypassing a. Route each survivor to the root.
    have reach (z : V) (hz : z ≠ a) : (G.induce {a}ᶜ).Reachable ⟨z, hz⟩ ⟨s, hne.symm⟩ := by
      induction z using WellFounded.induction (measure τ.number).wf with
      | h z ih =>
        rcases (rooted z).cases_tail with rfl | ⟨p, _, e⟩
        · exact .refl _
        obtain ⟨edge, _, hlt⟩ := h.arc (.inl e)
        by_cases hp : p = a
        · subst p
          have bad : ¬ τ.number a ≤ τ.lowpt z := fun he => no ⟨z, e, he⟩
          rw [lowpt_test h e] at bad
          push Not at bad
          obtain ⟨d, w, hd, f, hw⟩ := bad
          have hd' : d ≠ a := fun eq => (hlt.trans_le (h.le hd)).ne (congrArg τ.number eq.symm)
          have hw' : w ≠ a := fun eq => hw.ne (congrArg τ.number eq)
          exact (subtree_walk h hlt hd hz hd').trans
            ((SimpleGraph.induce_adj.mpr (h.arc (.inr f)).1).reachable.trans
              (ih w (hw.trans hlt) hw'))
        · exact (SimpleGraph.induce_adj.mpr edge).reachable.trans (ih p hlt hp)
    exact hcut ((reach x x.property).trans (reach y y.property).symm)
  · rintro ⟨v, e, hl⟩
    have hva : v ≠ a := (h.arc (.inl e)).1.ne
    refine ⟨⟨v, hva⟩, ⟨s, hne.symm⟩, hc.preconnected v s, ?_⟩
    intro path
    have closed (z : ↥({a}ᶜ : Set V))
        (p : ReflTransGen (G.induce {a}ᶜ).Adj ⟨v, hva⟩ z) : TreeAncestor τ.parents v z := by
      induction p with
      | refl => exact .refl
      | @tail b c _ edge ih => exact subtree_closed h cov e hl ih c.property edge
    have hvs := closed _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp path)
    exact (not_lt_of_ge ((h.le hvs).trans (h.le (rooted a)))) (h.arc (.inl e)).2.2

end Cslib.Algorithms.Lean.UndirectedDepthFirstSearch
