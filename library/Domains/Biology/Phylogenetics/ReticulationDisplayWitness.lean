/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.LevelOneDisplayHypercubes

/-!
**Two distinct displays from a highest reticulation.** Pick a reticulation with no reticulation
among its proper ancestors. If the parents are comparable, triangle-freeness gives an internal
vertex on the path between them. Retaining both children of this vertex reveals the effect of
changing the incoming arc. No restrictions on the remaining reticulations are needed.

Source: independent argument for the bound in [ATLAS, *Sharp lower bound on the number of trees
displayed by a tree-child network* (Theorem, two-reticulation case)][atlasTreeChildDisplayCounts].
-/

public section

namespace Domains.Biology.Phylogenetics.ReticulationDisplayWitness

open SimpleGraph Domains.Biology.Phylogenetics.TreeOfBlobs

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

private abbrev Adj := N.toDigraph.Adj
private abbrev Reach (s : N.Switching) := Relation.ReflTransGen (N.switchedDigraph s).Adj
private abbrev Simple := Function.Injective fun f => (N.src f, N.tgt f)
/-- **Highest reticulation.** A reticulation $r$ is highest if there is no directed path
of positive length $a\leadsto r$ from any reticulation $a$.
Thus $r$ is highest exactly if $\forall a\in\mathcal R,\ \neg(a\leadsto^+ r)$ for the
reticulation set $\mathcal R$.

Source: defined here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Expansion)][atlasTreeChildDisplayCounts]. -/
@[expose] def IsHighest (r : N.Reticulation) : Prop :=
  ∀ a : N.Reticulation, ¬ Relation.TransGen N.toDigraph.Adj a.val r.val

private abbrev Highest := IsHighest N
private abbrev TriangleFree :=
  ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3

private theorem not_adj_parents {p q r : V} (noTri : TriangleFree N) (pr : Adj N p r)
    (qr : Adj N q r) : ¬ Adj N p q := by
  intro pq
  have underlying {a b : V} (h : Adj N a b) :
      N.toGraph.toSimpleGraph.Adj ⟨a, trivial⟩ ⟨b, trivial⟩ := by
    obtain ⟨e, hs, ht⟩ := h
    refine ⟨?_, e, Or.inl ⟨hs, ht⟩⟩
    intro he
    exact N.isAcyclic a (.single ⟨e, hs, ht.trans (congrArg Subtype.val he).symm⟩)
  have ab := underlying pq
  have ac := underlying pr
  have bc := underlying qr
  apply noTri _ (.cons ab (.cons bc (.cons ac.symm .nil))) _ rfl
  simp [Walk.isCycle_def, Walk.isTrail_def, ab.ne, ab.ne.symm, ac.ne, ac.ne.symm, bc.ne]

private theorem kept_into_ancestor {r : N.Reticulation} (hr : Highest N r) (s : N.Switching)
    {a b : V} (he : Adj N a b) (hbr : Relation.TransGen (Adj N) b r.val) :
    (N.switchedDigraph s).Adj a b := by
  obtain ⟨e, h₁, h₂⟩ := he
  exact ⟨e, h₁, h₂, fun h => (hr ⟨b, h⟩ hbr).elim⟩

private theorem second_child (hs : Simple N) {a q : V} (haq : Adj N a q)
    (tree : Nat.card {e // N.tgt e = a} ≠ 2) : ∃ e, N.src e = a ∧ N.tgt e ≠ q := by
  obtain ⟨f, hfs, hft⟩ := haq
  have card : Nat.card {e // N.src e = a} = 2 := by
    by_cases ha : a = N.root
    · exact ha ▸ N.outdeg_root
    rcases N.degree_cases a ha with hl | ht | hr
    · have pos := (Nat.card_pos_iff (α := {e // N.src e = a})).mpr ⟨⟨⟨f, hfs⟩⟩, inferInstance⟩
      omega
    · exact ht.2
    · exact (tree hr.1).elim
  obtain ⟨e, hne, _⟩ := (Nat.card_eq_two_iff' (⟨f, hfs⟩ : {e // N.src e = a})).mp card
  exact ⟨e, e.property, fun h => hne (Subtype.ext (hs (Prod.ext (e.property.trans hfs.symm)
    (h.trans hft.symm))))⟩

private theorem no_backtrack (s : N.Switching) {a b : V} (p : Relation.TransGen (Adj N) a b) :
    ¬ Reach N s b a :=
  fun h => N.acyclic a (p.trans_left (h.mono (fun _ _ e => N.switchedAdj_le s e) _ _))

private theorem not_to_child (s : N.Switching) {a b c : V} (e : (N.switchedDigraph s).Adj b c)
    (hne : a ≠ c) (hn : ¬ Reach N s a b) : ¬ Reach N s a c := by
  intro h
  rcases h.cases_tail with he | ⟨w, hw, hwe⟩
  · exact hne he.symm
  · exact hn (N.switched_parent_unique hwe e ▸ hw)

private theorem cluster_separate (s : N.Switching) {a b : V} (hab : ¬ Reach N s a b)
    (hba : ¬ Reach N s b a) {x : X} (ha : x ∈ N.switchedCluster s a) : x ∉ N.switchedCluster s b :=
  fun hb => (N.switchedAncestors_comparable s ha hb).elim hab hba

private theorem distinguish {s t : N.Switching} {a b : V} {x y z : X}
    (hx : x ∈ N.switchedCluster s a) (hx' : x ∉ N.switchedCluster t b)
    (hy : y ∈ N.switchedCluster t b) (hy' : y ∉ N.switchedCluster s a)
    (hz : z ∈ N.switchedCluster s a) (hz' : z ∈ N.switchedCluster t b) :
    N.displayedClusters s ≠ N.displayedClusters t := by
  intro he
  obtain ⟨_, w, hw⟩ : N.switchedCluster t b ∈ N.displayedClusters s :=
    he ▸ (show N.switchedCluster t b ∈ N.displayedClusters t from ⟨⟨z, hz'⟩, b, rfl⟩)
  rcases N.switchedAncestors_comparable s hz (show z ∈ N.switchedCluster s w from hw ▸ hz') with
    h | h
  · exact hy' (h.trans (show y ∈ N.switchedCluster s w from hw ▸ hy))
  · exact hx' (hw ▸ (show x ∈ N.switchedCluster s w from h.trans hx))

private noncomputable def keep (s : N.Switching) (e : E) : N.Switching := by
  classical
  exact fun r => if h : r.val = N.tgt e then ⟨e, h.symm⟩ else s r

private theorem keep_adj (s : N.Switching) (e : E) :
    (N.switchedDigraph (keep N s e)).Adj (N.src e) (N.tgt e) :=
  ⟨e, rfl, rfl, fun _ => by simp [keep]⟩

private theorem keep_other {s : N.Switching} {e : E} {a b : V} (hne : b ≠ N.tgt e)
    (he : (N.switchedDigraph s).Adj a b) : (N.switchedDigraph (keep N s e)).Adj a b := by
  obtain ⟨f, hs, ht, on⟩ := he
  exact ⟨f, hs, ht, fun h => by simpa [keep, hne] using on h⟩

private theorem neq_of_path {a b : V} (p : Relation.TransGen (Adj N) a b) : a ≠ b :=
  fun h => N.acyclic a (h ▸ p)

private theorem fork_witness (tc : N.IsTreeChild) (s t : N.Switching) {p q a w r : V}
    (hpa : Relation.TransGen (Adj N) p a) (hwq : w ≠ q)
    (aqs : (N.switchedDigraph s).Adj a q) (aqt : (N.switchedDigraph t).Adj a q)
    (aws : (N.switchedDigraph s).Adj a w) (awt : (N.switchedDigraph t).Adj a w)
    (prs : (N.switchedDigraph s).Adj p r) (qrt : (N.switchedDigraph t).Adj q r) :
    N.displayedClusters s ≠ N.displayedClusters t := by
  have har := (Relation.TransGen.single (N.switchedAdj_le s aqs)).tail (N.switchedAdj_le t qrt)
  obtain ⟨x, hx⟩ := tc.exists_persistent_leaf w
  obtain ⟨y, hy⟩ := tc.exists_persistent_leaf r
  obtain ⟨z, hz⟩ := tc.exists_persistent_leaf q
  refine distinguish N ((hx s).head aws) ?_ ((hy t).head qrt) ?_ ((hz s).head aqs) (hz t)
  · apply cluster_separate N t _ _ (hx t)
    · exact not_to_child N t aqt hwq (no_backtrack N t (.single (N.switchedAdj_le t awt)))
    · exact not_to_child N t awt hwq.symm (no_backtrack N t (.single (N.switchedAdj_le t aqt)))
  · exact cluster_separate N s (no_backtrack N s har)
      (not_to_child N s prs (neq_of_path N har) (no_backtrack N s hpa)) (hy s)

private abbrev InArc (r : N.Reticulation) := {e // N.tgt e = r.val}

private theorem parent_dichotomy {r : N.Reticulation} {e f : InArc N r} (hef : e ≠ f)
    {w : V} (hw : Adj N w r.val) : w = N.src e.val ∨ w = N.src f.val := by
  obtain ⟨g, hs, ht⟩ := hw
  obtain ⟨_, _, unique⟩ := (Nat.card_eq_two_iff' e).mp r.property
  by_cases hg : (⟨g, ht⟩ : InArc N r) = e
  · exact Or.inl (hs.symm.trans (congrArg (fun a : InArc N r => N.src a.1) hg))
  · exact Or.inr (hs.symm.trans (congrArg (fun a : InArc N r => N.src a.1)
      ((unique _ hg).trans (unique _ hef.symm).symm)))

private theorem follows_keep (s : N.Switching) {r : N.Reticulation} (e : InArc N r) :
    (N.switchedDigraph (keep N s e.val)).Adj (N.src e.val) r.val := by
  simpa only [e.property] using keep_adj N s e.val

private theorem keep_agree (s : N.Switching) {r : N.Reticulation} (e f : InArc N r)
    (j : N.Reticulation) (hj : j ≠ r) : keep N s e.val j = keep N s f.val j := by
  have hv : j.val ≠ r.val := fun h => hj (Subtype.ext h)
  simp [keep, e.property, f.property, hv]

private theorem witness_ordered (hs : Simple N) (tc : N.IsTreeChild) (nt : TriangleFree N)
    {r : N.Reticulation} (highest : Highest N r) (e f : InArc N r) (hef : e ≠ f)
    (base : N.Switching) (path : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val)) :
    ∃ s t : N.Switching, N.displayedClusters s ≠ N.displayedClusters t ∧ ∀ j ≠ r, s j = t j := by
  have pr : Adj N (N.src e.val) r.val := ⟨e.val, rfl, e.property⟩
  have qr : Adj N (N.src f.val) r.val := ⟨f.val, rfl, f.property⟩
  rcases path.cases_tail with he | ⟨a, hpa, aq⟩
  · exact (hef (Subtype.ext (hs (Prod.ext he.symm (e.property.trans f.property.symm))))).elim
  have hap : a ≠ N.src e.val := fun he => not_adj_parents N nt pr qr (he ▸ aq)
  have hp := (Relation.reflTransGen_iff_eq_or_transGen.mp hpa).resolve_left hap
  have har := (Relation.TransGen.single aq).tail qr
  obtain ⟨g, hgs, hwq⟩ := second_child N hs aq fun h => highest ⟨a, h⟩ har
  have hgr : N.tgt g ≠ r.val := by
    intro hg
    exact (parent_dichotomy N hef ⟨g, hgs, hg⟩).elim hap (neq_of_path N (.single aq))
  have side := keep_adj N base g
  rw [hgs] at side
  refine ⟨keep N (keep N base g) e.val, keep N (keep N base g) f.val, ?_, keep_agree N _ e f⟩
  exact fork_witness N tc _ _ hp hwq (kept_into_ancestor N highest _ aq (.single qr))
    (kept_into_ancestor N highest _ aq (.single qr))
    (keep_other N (e := e.val) (by rwa [e.property]) side)
    (keep_other N (e := f.val) (by rwa [f.property]) side)
    (follows_keep N _ e) (follows_keep N _ f)

/-- **A highest reticulation changes a displayed tree.** In a rooted binary tree-child network
with neither parallel arcs nor underlying triangles, each highest reticulation $r$ admits two
switchings $s,t$ that agree away from $r$ and display distinct leaf-labelled trees.
The witnesses satisfy $T(s)\ne T(t)$ and $s(j)=t(j)$ for every $j\ne r$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, two-reticulation case)][atlasTreeChildDisplayCounts]. -/
theorem exists_distinct_displays_at_highest (hs : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle → p.length ≠ 3) (r : N.Reticulation) (high : IsHighest N r) :
    ∃ s t : N.Switching, N.displayedClusters s ≠ N.displayedClusters t ∧ ∀ j ≠ r, s j = t j := by
  obtain ⟨base⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  obtain ⟨e, f, hef, _⟩ := Nat.card_eq_two_iff.mp r.property
  by_cases h₁ : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val)
  · exact witness_ordered N hs tc nt high e f hef base h₁
  by_cases h₂ : Relation.ReflTransGen (Adj N) (N.src f.val) (N.src e.val)
  · exact witness_ordered N hs tc nt high f e hef.symm base h₂
  refine ⟨keep N base e.val, keep N base f.val, ?_, keep_agree N base e f⟩
  apply N.displayedClusters_ne_of_incomparable_parents tc _ _ r
  · simpa [keep, e.property, f.property] using h₁
  · simpa [keep, e.property, f.property] using h₂

/-- **A reticulate triangle-free tree-child network displays at least two trees.** If the
number $k$ of reticulations is positive, then $|T|\ge 2$. In particular this proves the sharp
lower inequality $|T|\ge 2^{2/2}$ for every admissible two-reticulation network, without
classifying equality. The hypotheses exclude parallel arcs as well as underlying triangles.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, two-reticulation bound)][atlasTreeChildDisplayCounts]; proof derived here. -/
theorem two_le_displayCount_of_pos (hs : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle → p.length ≠ 3) (hk : 0 < Nat.card N.Reticulation) :
    2 ≤ (Set.range N.displayedClusters).ncard := by
  obtain ⟨r⟩ := (Nat.card_pos_iff.mp hk).1
  obtain ⟨v, hv, hmin⟩ := N.wellFounded_adj.transGen.has_min
    {w | Nat.card {e // N.tgt e = w} = 2} ⟨r.val, r.property⟩
  obtain ⟨s, t, hst, _⟩ := exists_distinct_displays_at_highest N hs tc nt ⟨v, hv⟩
    (fun q => hmin q.val q.property)
  exact (Set.one_lt_ncard (Set.finite_range _)).mpr
    ⟨_, Set.mem_range_self s, _, Set.mem_range_self t, hst⟩

private theorem tree_child_arc (tc : N.IsTreeChild) {v w : V} (he : Adj N v w) :
    ∃ f, N.src f = v ∧ Nat.card {g // N.tgt g = N.tgt f} = 1 := by
  obtain ⟨e, hs, _⟩ := he
  obtain ⟨z, ⟨f, hf, hz⟩, hd⟩ := tc v (fun ⟨x, hx⟩ => N.src_ne_leaf x e (hs.trans hx.symm))
  exact ⟨f, hf, hz ▸ hd⟩

private theorem parent_not_retic (tc : N.IsTreeChild) {v : V} {r : N.Reticulation}
    (hr : Adj N v r.val) : Nat.card {e // N.tgt e = v} ≠ 2 := by
  intro hv
  have hn : v ≠ N.root := fun he => by simp [he, N.indeg_root] at hv
  obtain ⟨a, ha, ha'⟩ := tree_child_arc N tc hr
  obtain ⟨b, hb, hb'⟩ := hr
  have card : Nat.card {e // N.src e = v} = 1 := by
    rcases N.degree_cases v hn with h | h | h <;> omega
  obtain ⟨sub, _⟩ := Nat.card_eq_one_iff_unique.mp card
  have eq := congrArg (fun e : {e // N.src e = v} => N.tgt e.val) (sub.elim ⟨a, ha⟩ ⟨b, hb⟩)
  change N.tgt a = N.tgt b at eq
  rw [eq, hb', r.property] at ha'
  contradiction

private theorem retic_children_eq (tc : N.IsTreeChild) {v : V} {r j : N.Reticulation}
    (hr : Adj N v r.val) (hj : Adj N v j.val) : r = j := by
  classical
  obtain ⟨f, hf, hf'⟩ := tree_child_arc N tc hr
  obtain ⟨a, ha, ha'⟩ := hr
  obtain ⟨b, hb, hb'⟩ := hj
  by_contra hn
  have fa : f ≠ a := by rintro rfl; rw [ha', r.property] at hf'; contradiction
  have fb : f ≠ b := by rintro rfl; rw [hb', j.property] at hf'; contradiction
  have ab : a ≠ b := fun h => hn (Subtype.ext (ha'.symm.trans ((congrArg N.tgt h).trans hb')))
  have card := (Set.two_lt_ncard (s := {e | N.src e = v})).mpr
    ⟨f, hf, a, ha, b, hb, fa, fb, ab⟩
  rw [← Nat.card_coe_set_eq] at card
  exact (not_lt_of_ge (N.outdeg_le_two v)) card

private theorem kept_fixed {a b : V} (he : Adj N a b) (hb : Nat.card {f // N.tgt f = b} ≠ 2)
    (s : N.Switching) : (N.switchedDigraph s).Adj a b := by
  obtain ⟨e, h₁, h₂⟩ := he
  exact ⟨e, h₁, h₂, fun hr => (hb hr).elim⟩

private theorem kept_chosen (s : N.Switching) {r : N.Reticulation} {e : InArc N r}
    (h : s r = e) : (N.switchedDigraph s).Adj (N.src e.val) r.val :=
  ⟨e.val, rfl, e.property, fun _ => congrArg Subtype.val h.symm⟩

private theorem fork_chain (tc : N.IsTreeChild) (s t : N.Switching) {p q a b w r : V}
    (hpa : Relation.TransGen (Adj N) p a) (hwb : w ≠ b)
    (absw : (N.switchedDigraph s).Adj a b) (abt : (N.switchedDigraph t).Adj a b)
    (bqs : Reach N s b q) (bqt : Reach N t b q) (aws : (N.switchedDigraph s).Adj a w)
    (awt : (N.switchedDigraph t).Adj a w) (prs : (N.switchedDigraph s).Adj p r)
    (qrt : (N.switchedDigraph t).Adj q r) : N.displayedClusters s ≠ N.displayedClusters t := by
  have har := ((Relation.TransGen.single (N.switchedAdj_le t abt)).trans_left
    (bqt.mono (fun _ _ e => N.switchedAdj_le t e) _ _)).tail (N.switchedAdj_le t qrt)
  obtain ⟨x, hx⟩ := tc.exists_persistent_leaf w
  obtain ⟨y, hy⟩ := tc.exists_persistent_leaf r
  obtain ⟨z, hz⟩ := tc.exists_persistent_leaf q
  refine distinguish N ((hx s).head aws) ?_ ((hy t).head qrt) ?_ ((bqs.trans (hz s)).head absw)
    (hz t)
  · intro hxq
    apply cluster_separate N t _ _ (hx t) (bqt.trans hxq)
    · exact not_to_child N t abt hwb (no_backtrack N t (.single (N.switchedAdj_le t awt)))
    · exact not_to_child N t awt hwb.symm (no_backtrack N t (.single (N.switchedAdj_le t abt)))
  · exact cluster_separate N s (no_backtrack N s har)
      (not_to_child N s prs (neq_of_path N har) (no_backtrack N s hpa)) (hy s)

private abbrev Kept (s : N.Switching) (g : E) := (N.switchedDigraph s).Adj (N.src g) (N.tgt g)

private theorem ordered_guard (simple : Simple N) (tc : N.IsTreeChild) (nt : TriangleFree N)
    {r : N.Reticulation} (e f : InArc N r) (hef : e ≠ f)
    (path : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val)) :
    ∃ g : E, N.tgt g ≠ r.val ∧ ∀ s t : N.Switching, Kept N s g → Kept N t g →
      s r = e → t r = f → N.displayedClusters s ≠ N.displayedClusters t := by
  have pr : Adj N (N.src e.val) r.val := ⟨e.val, rfl, e.property⟩
  have qr : Adj N (N.src f.val) r.val := ⟨f.val, rfl, f.property⟩
  have qTree := parent_not_retic N tc qr
  rcases path.cases_tail with he | ⟨z, pz, zq⟩
  · exact (hef (Subtype.ext (simple (Prod.ext he.symm (e.property.trans f.property.symm))))).elim
  have hzp : z ≠ N.src e.val := fun he => not_adj_parents N nt pr qr (he ▸ zq)
  have hpz := (Relation.reflTransGen_iff_eq_or_transGen.mp pz).resolve_left hzp
  have hzr := (Relation.TransGen.single zq).tail qr
  have hsub (s : N.Switching) := kept_fixed N zq qTree s
  by_cases hz : Nat.card {i // N.tgt i = z} = 2
  · rcases pz.cases_tail with he | ⟨a, pa, az⟩
    · exact (hzp he).elim
    have hap : a ≠ N.src e.val := by
      intro he
      have j : (⟨z, hz⟩ : N.Reticulation) = r := retic_children_eq N tc (he ▸ az) pr
      exact neq_of_path N hzr (congrArg Subtype.val j)
    obtain ⟨w, hws, hwcard⟩ := tree_child_arc N tc az
    obtain ⟨g, hgs, hgt⟩ := az
    have hwz : N.tgt w ≠ z := fun h => by rw [h, hz] at hwcard; contradiction
    have hw (s : N.Switching) : (N.switchedDigraph s).Adj a (N.tgt w) :=
      kept_fixed N ⟨w, hws, rfl⟩ (by omega) s
    refine ⟨g, hgt ▸ neq_of_path N hzr, ?_⟩
    intro s t hs ht he hf
    have hs' : (N.switchedDigraph s).Adj a z := by simpa only [Kept, hgs, hgt] using hs
    have ht' : (N.switchedDigraph t).Adj a z := by simpa only [Kept, hgs, hgt] using ht
    exact fork_chain N tc s t ((Relation.reflTransGen_iff_eq_or_transGen.mp pa).resolve_left hap)
      hwz hs' ht' (.single (hsub s)) (.single (hsub t)) (hw s) (hw t) (kept_chosen N s he)
      (kept_chosen N t hf)
  · obtain ⟨g, hgs, hwq⟩ := second_child N simple zq hz
    have hgr : N.tgt g ≠ r.val := fun hg =>
      (parent_dichotomy N hef ⟨g, hgs, hg⟩).elim hzp (neq_of_path N (.single zq))
    refine ⟨g, hgr, ?_⟩
    intro s t hs ht he hf
    exact fork_witness N tc s t hpz hwq (hsub s) (hsub t)
      (by simpa only [Kept, hgs] using hs) (by simpa only [Kept, hgs] using ht)
      (kept_chosen N s he) (kept_chosen N t hf)

private abbrev Sep (r : N.Reticulation) (P : N.Switching → Prop) :=
  ∀ s t : N.Switching, P s → P t → s r ≠ t r → N.displayedClusters s ≠ N.displayedClusters t

private theorem two_way {r : N.Reticulation} {P : N.Switching → Prop} {e f : InArc N r}
    (hef : e ≠ f)
    (one : ∀ s t, P s → P t → s r = e → t r = f → N.displayedClusters s ≠ N.displayedClusters t) :
    Sep N r P := by
  obtain ⟨_, _, uniq⟩ := (Nat.card_eq_two_iff' e).mp r.property
  have either (s : N.Switching) : s r = e ∨ s r = f :=
    (eq_or_ne (s r) e).imp_right fun h => (uniq _ h).trans (uniq _ hef.symm).symm
  intro s t ps pt hst
  rcases either s with h | h <;> rcases either t with j | j
  · exact (hst (h.trans j.symm)).elim
  · exact one s t ps pt h j
  · exact (one t s pt ps j h).symm
  · exact (hst (h.trans j.symm)).elim

private theorem arc_separation (simple : Simple N) (tc : N.IsTreeChild) (nt : TriangleFree N)
    {r : N.Reticulation} {e f : InArc N r} (hef : e ≠ f)
    (path : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val)) :
    Sep N r (fun _ => True) ∨ ∃ j : N.Reticulation, j ≠ r ∧ ∃ b : InArc N j,
      Sep N r (fun s => s j = b) := by
  obtain ⟨g, hgr, pred⟩ := ordered_guard N simple tc nt e f hef path
  by_cases hr : Nat.card {i // N.tgt i = N.tgt g} = 2
  · refine Or.inr ⟨⟨N.tgt g, hr⟩, fun he => hgr (congrArg Subtype.val he), ⟨g, rfl⟩, ?_⟩
    apply two_way N hef
    exact fun s t h₁ h₂ => pred s t (kept_chosen N s h₁) (kept_chosen N t h₂)
  · apply Or.inl (two_way N hef ?_)
    exact fun s t _ _ => pred s t (kept_fixed N ⟨g, rfl, rfl⟩ hr s)
      (kept_fixed N ⟨g, rfl, rfl⟩ hr t)

/-- **One auxiliary choice suffices to distinguish a reticulation.** Fix a reticulation $r$ of a
simple triangle-free tree-child network. Either every two switchings differing at $r$ display
different trees, or there is another reticulation $j$ and an incoming arc $b$ of $j$ such that
the same assertion holds among all switchings retaining $b$. Nothing else is held fixed.
In the second case the sufficient condition is $s(j)=t(j)=b\land s(r)\ne t(r)\Rightarrow T(s)\ne
T(t)$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem)][atlasTreeChildDisplayCounts]. -/
theorem reticulation_single_guard (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle → p.length ≠ 3) (r : N.Reticulation) :
    (∀ s t : N.Switching, s r ≠ t r → N.displayedClusters s ≠ N.displayedClusters t) ∨
      ∃ j : N.Reticulation, j ≠ r ∧ ∃ b : {e // N.tgt e = j.val},
        ∀ s t : N.Switching, s j = b → t j = b → s r ≠ t r →
          N.displayedClusters s ≠ N.displayedClusters t := by
  obtain ⟨e, f, hef, _⟩ := Nat.card_eq_two_iff.mp r.property
  suffices h : Sep N r (fun _ => True) ∨ ∃ j : N.Reticulation, j ≠ r ∧ ∃ b : InArc N j,
      Sep N r (fun s => s j = b) from h.imp_left fun h s t => h s t trivial trivial
  by_cases h₁ : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val)
  · exact arc_separation N simple tc nt hef h₁
  by_cases h₂ : Relation.ReflTransGen (Adj N) (N.src f.val) (N.src e.val)
  · exact arc_separation N simple tc nt hef.symm h₂
  apply Or.inl (two_way N hef ?_)
  intro s t _ _ he hf
  exact N.displayedClusters_ne_of_incomparable_parents tc s t r (by rwa [he, hf]) (by rwa [hf, he])

private theorem two_guard_chain {i j k : N.Reticulation} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (b : InArc N j) (c : InArc N k) (hi : Sep N i (fun s => s j = b))
    (hj : Sep N j (fun s => s k = c)) : 3 ≤ (Set.range N.displayedClusters).ncard := by
  classical
  obtain ⟨base⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  obtain ⟨a, ha, _⟩ := (Nat.card_eq_two_iff' (base i)).mp i.property
  obtain ⟨d, hd, _⟩ := (Nat.card_eq_two_iff' b).mp j.property
  obtain ⟨s, si, sj, sk⟩ : ∃ s : N.Switching, s i = base i ∧ s j = b ∧ s k = c :=
    ⟨Function.update (Function.update base k c) j b, by simp [hij, hik], by simp,
      by simp [hjk.symm]⟩
  obtain ⟨t, ti, tj, tk⟩ : ∃ t : N.Switching, t i = a ∧ t j = b ∧ t k = c :=
    ⟨Function.update s i a, by simp, by simp [hij.symm, sj], by simp [hik.symm, sk]⟩
  obtain ⟨u, uj, uk⟩ : ∃ u : N.Switching, u j = d ∧ u k = c :=
    ⟨Function.update s j d, by simp, by simp [hjk.symm, sk]⟩
  apply (Set.two_lt_ncard (Set.finite_range _)).mpr
  exact ⟨_, Set.mem_range_self s, _, Set.mem_range_self t, _, Set.mem_range_self u,
    hi s t sj tj (by rwa [si, ti, ne_comm]), hj s u sk uk (by rwa [sj, uj, ne_comm]),
    hj t u tk uk (by rwa [tj, uj, ne_comm])⟩

/-- **Lower bound for three reticulations.** A simple triangle-free tree-child network with
exactly three reticulations displays at least three distinct leaf-labelled trees. When each
reticulation is assigned an auxiliary one, some three distinct reticulations form a chain of
two such assignments. Fixing the third and varying the first two gives three different trees.
In symbols, $k=3\Rightarrow |T|\ge3$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, three-reticulation bound)][atlasTreeChildDisplayCounts]; proof derived here. -/
theorem three_le_displayCount_of_three (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle → p.length ≠ 3) (hk : Nat.card N.Reticulation = 3) :
    3 ≤ (Set.range N.displayedClusters).ncard := by
  classical
  have instR : Fintype N.Reticulation := Fintype.ofFinite _
  have idx := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hk)
  have der : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i := by decide
  have H (r : N.Reticulation) : ∃ j : N.Reticulation, j ≠ r ∧ ∃ b : InArc N j,
      Sep N r (fun s => s j = b) := by
    rcases reticulation_single_guard N simple tc nt r with free | guarded
    · obtain ⟨p, hp⟩ := der (idx r)
      obtain ⟨b, _, _, _⟩ := Nat.card_eq_two_iff.mp (idx.symm p).property
      refine ⟨idx.symm p, ?_, b, fun s t _ _ => free s t⟩
      exact fun he => hp (by simpa only [Equiv.apply_symm_apply] using congrArg idx he)
    · exact guarded
  choose g hne val vis using H
  have chain : ∀ f : Fin 3 → Fin 3, (∀ v, f v ≠ v) → ∃ i, f (f i) ≠ i := by decide
  obtain ⟨n, hn⟩ := chain (fun v => idx (g (idx.symm v))) (fun v hv =>
    hne _ (idx.injective (hv.trans (idx.apply_symm_apply v).symm)))
  simp only [Equiv.symm_apply_apply] at hn
  have different : g (g (idx.symm n)) ≠ idx.symm n := fun he => hn
    ((congrArg idx he).trans (idx.apply_symm_apply n))
  exact two_guard_chain N (hne _).symm (hne _).symm different.symm _ _ (vis _) (vis _)

private abbrev Stable :=
  Relation.ReflTransGen (fun a b => Adj N a b ∧ Nat.card {e // N.tgt e = b} ≠ 2)

private theorem stable_kept (s : N.Switching) {a b : V} (h : Stable N a b) : Reach N s a b :=
  h.mono (fun _ _ e => kept_fixed N e.1 e.2 s) _ _

private theorem stable_full {a b : V} (h : Stable N a b) : Relation.ReflTransGen (Adj N) a b :=
  h.mono (fun _ _ e => e.1) _ _

private theorem last_retic {a b : V} (h : Relation.ReflTransGen (Adj N) a b) : Stable N a b ∨
    ∃ j : N.Reticulation, Relation.ReflTransGen (Adj N) a j.val ∧ Stable N j.val b := by
  induction h with
  | refl => exact .inl .refl
  | @tail u v walk he ih =>
    by_cases ret : Nat.card {e // N.tgt e = v} = 2
    · exact .inr ⟨⟨v, ret⟩, walk.tail he, .refl⟩
    · exact ih.elim (fun p => .inl (p.tail ⟨he, ret⟩)) (fun ⟨j, hj, path⟩ =>
        .inr ⟨j, hj, path.tail ⟨he, ret⟩⟩)

private theorem stable_dominates {a b u : V} (h : Stable N a b)
    (p : Relation.ReflTransGen (Adj N) u b) :
    Relation.ReflTransGen (Adj N) u a ∨ Stable N a u ∧ Stable N u b := by
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  induction h with
  | refl => exact .inl p
  | @tail y z prior edge ih =>
    rcases p.cases_tail with hz | ⟨w, pw, hw⟩
    · subst z; exact .inr ⟨prior.tail edge, .refl⟩
    · have eq := N.switched_parent_unique (kept_fixed N hw edge.2 s)
        (kept_fixed N edge.1 edge.2 s)
      exact (ih (eq ▸ pw)).imp_right fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.tail edge⟩

private theorem disjoint_skipped (s : N.Switching) {p a r : V} (pa : Relation.TransGen (Adj N) p a)
    (ar : Relation.TransGen (Adj N) a r) (pr : (N.switchedDigraph s).Adj p r)
    {x : X} (hr : x ∈ N.switchedCluster s r) : x ∉ N.switchedCluster s a :=
  cluster_separate N s (no_backtrack N s ar)
    (not_to_child N s pr (neq_of_path N ar) (no_backtrack N s pa)) hr

private theorem choices_exhaust {r : N.Reticulation} {e f : InArc N r} (ne : e ≠ f)
    (a : InArc N r) : a = e ∨ a = f := by
  obtain ⟨_, _, u⟩ := (Nat.card_eq_two_iff' e).mp r.property
  exact (eq_or_ne a e).imp_right fun h => (u _ h).trans (u _ ne.symm).symm

private abbrev NotFree := ∀ r : N.Reticulation, ¬ ∀ s t : N.Switching,
  s r ≠ t r → N.displayedClusters s ≠ N.displayedClusters t

private theorem ordered_parents (tc : N.IsTreeChild) (nf : NotFree N) (r : N.Reticulation) :
    ∃ e f : InArc N r, e ≠ f ∧ Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val) := by
  obtain ⟨e, f, ne, _⟩ := Nat.card_eq_two_iff.mp r.property
  by_cases ab : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src f.val)
  · exact ⟨e, f, ne, ab⟩
  by_cases ba : Relation.ReflTransGen (Adj N) (N.src f.val) (N.src e.val)
  · exact ⟨f, e, ne.symm, ba⟩
  have observable := two_way N (P := fun _ => True) ne (fun s t _ _ hs ht =>
    N.displayedClusters_ne_of_incomparable_parents tc s t r (by rwa [hs, ht]) (by rwa [ht, hs]))
  exact (nf r (fun s t => observable s t trivial trivial)).elim

private theorem source_distinct {i j : N.Reticulation} (tc : N.IsTreeChild) (ne : i ≠ j)
    (a : InArc N i) (b : InArc N j) : N.src a.val ≠ N.src b.val := by
  intro eq
  exact ne (retic_children_eq N tc ⟨a.val, rfl, a.property⟩ ⟨b.val, eq.symm, b.property⟩)

private theorem straddle (tc : N.IsTreeChild) {i j : N.Reticulation} (diff : i ≠ j)
    (e f : InArc N i) (ef : e ≠ f) (P Q : InArc N j) (PQ : P ≠ Q)
    (pQ : Stable N (N.src P.val) (N.src Q.val))
    (reach : Relation.ReflTransGen (Adj N) (N.src e.val) j.val)
    (below : Stable N j.val (N.src f.val)) :
    ∀ s t : N.Switching, s i ≠ t i → N.displayedClusters s ≠ N.displayedClusters t := by
  have pe := source_distinct N tc diff e P
  have qe := source_distinct N tc diff e Q
  have nr : N.src e.val ≠ j.val := fun h => parent_not_retic N tc
    (show Adj N (N.src e.val) i.val from ⟨e.val, rfl, e.property⟩) (h ▸ j.property)
  have pp : Relation.ReflTransGen (Adj N) (N.src e.val) (N.src Q.val) := by
    rcases reach.cases_tail with he | ⟨w, h, edge⟩
    · exact (nr he.symm).elim
    · rcases parent_dichotomy N PQ edge with he | he
      · exact (show Relation.ReflTransGen (Adj N) (N.src e.val) (N.src P.val) from he ▸ h).trans
          (stable_full N pQ)
      · exact he ▸ h
  have before := (Relation.reflTransGen_iff_eq_or_transGen.mp pp).resolve_left qe.symm
  have Qj : Adj N (N.src Q.val) j.val := ⟨Q.val, rfl, Q.property⟩
  have fi : Adj N (N.src f.val) i.val := ⟨f.val, rfl, f.property⟩
  have ji := Relation.TransGen.tail' (stable_full N below) fi
  obtain ⟨g, gs, deg⟩ := tree_child_arc N tc Qj
  have gw : Adj N (N.src Q.val) (N.tgt g) := ⟨g, gs, rfl⟩
  have gj : N.tgt g ≠ j.val := fun h => by rw [h, j.property] at deg; contradiction
  obtain ⟨x, hx⟩ := tc.exists_persistent_leaf (N.tgt g)
  obtain ⟨y, hy⟩ := tc.exists_persistent_leaf (N.src f.val)
  obtain ⟨z, hz⟩ := tc.exists_persistent_leaf i.val
  have side (s : N.Switching) := kept_fixed N gw (show Nat.card {a // N.tgt a = N.tgt g} ≠ 2 by
    omega) s
  have xout (s : N.Switching) : x ∉ N.switchedCluster s (N.src f.val) := by
    intro hf
    have no : ¬ Reach N s j.val (N.tgt g) := not_to_child N s (side s) gj.symm
      (no_backtrack N s (.single Qj))
    have no' : ¬ Reach N s (N.tgt g) j.val := by
      rcases choices_exhaust N PQ (s j) with h | h
      · exact not_to_child N s (kept_chosen N s h) gj
          (no_backtrack N s (Relation.TransGen.tail' (stable_full N pQ) gw))
      · exact not_to_child N s (kept_chosen N s h) gj (no_backtrack N s (.single gw))
    exact cluster_separate N s no' no (hx s) ((stable_kept N s below).trans hf)
  have sep : Sep N i (fun _ => True) := by
    apply two_way N ef
    intro s t _ _ hs ht
    have xQ := (hx s).head (side s)
    have yj := (stable_kept N s below).trans (hy s)
    have zq := (hz t).head (kept_chosen N t ht)
    rcases choices_exhaust N PQ (s j) with sj | sj
    · rcases stable_dominates N pQ pp with h | ⟨above, tail⟩
      · have lt := (Relation.reflTransGen_iff_eq_or_transGen.mp h).resolve_left pe.symm
        have xP := (stable_kept N s pQ).trans xQ
        have yP := yj.head (kept_chosen N s sj)
        have Pi := (Relation.TransGen.single (show Adj N (N.src P.val) j.val from
          ⟨P.val, rfl, P.property⟩)).trans ji
        exact distinguish N xP (xout t) zq
          (disjoint_skipped N s lt Pi (kept_chosen N s hs) (hz s)) yP (hy t)
      · have lt := (Relation.reflTransGen_iff_eq_or_transGen.mp
          (stable_full N above)).resolve_left pe
        have pj := (Relation.reflTransGen_iff_eq_or_transGen.mp reach).resolve_left nr.symm
        exact distinguish N ((stable_kept N s tail).trans xQ) (xout t) (hy t)
          (disjoint_skipped N s lt pj (kept_chosen N s sj) yj) ((hz s).head (kept_chosen N s hs)) zq
    · exact distinguish N xQ (xout t) zq
        (disjoint_skipped N s before ((Relation.TransGen.single Qj).trans ji) (kept_chosen N s hs)
          (hz s)) (yj.head (kept_chosen N s sj)) (hy t)
  exact fun s t => sep s t trivial trivial

private theorem all_stable (tc : N.IsTreeChild) (nf : NotFree N) (r : N.Reticulation) :
    ∃ e f : InArc N r, e ≠ f ∧ Stable N (N.src e.val) (N.src f.val) := by
  classical
  set bad : Set V := {w | ∃ i : N.Reticulation, i.val = w ∧
    ¬ ∃ e f : InArc N i, e ≠ f ∧ Stable N (N.src e.val) (N.src f.val)} with hbad
  by_contra hn
  obtain ⟨v, hv, minimal⟩ := N.wellFounded_adj.transGen.has_min bad ⟨r.val, r, rfl, hn⟩
  obtain ⟨i, rfl, notGood⟩ := hv
  obtain ⟨e, f, ef, path⟩ := ordered_parents N tc nf i
  rcases last_retic N path with h | ⟨j, reach, below⟩
  · exact notGood ⟨e, f, ef, h⟩
  · have ji := Relation.TransGen.tail' (stable_full N below)
      (show Adj N (N.src f.val) i.val from ⟨f.val, rfl, f.property⟩)
    have notBad : j.val ∉ bad := fun h => minimal _ h ji
    have good : ∃ a b : InArc N j, a ≠ b ∧ Stable N (N.src a.val) (N.src b.val) := by
      by_contra ngh
      exact notBad ⟨j, rfl, ngh⟩
    obtain ⟨P, Q, ne, stable⟩ := good
    have distinct : i ≠ j := fun h => neq_of_path N ji (congrArg Subtype.val h.symm)
    exact nf i (straddle N tc distinct e f ef P Q ne stable reach below)

/-- **Reticulation parent.** A vertex $u$ is a port when it has an arc $u\to r$ to a
reticulation $r$. Tree-childness then ensures that its other child has indegree one.
Thus $P(u)\iff\exists r\in\mathcal R,\ u\to r$, where $\mathcal R$ is the set of vertices of
indegree two.

Source: defined here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts]. -/
@[expose] def IsPort (u : V) : Prop := ∃ r : N.Reticulation, N.toDigraph.Adj u r.val

/-- **Path of consecutive attachment positions.** Write $u\preceq v$ when a directed path
from $u$ to $v$, possibly empty, uses only arcs $a\to b$ with $a$ a reticulation parent and
$b$ not a reticulation. For two ports this is movement along a single spine, not movement
through a reticulation or through a vertex with two non-reticulate children.
Equivalently, $\preceq$ is the reflexive transitive closure of $\{(a,b):a\to b,\ P(a),\
\deg^-(b)\ne2\}$.

Source: defined here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts]. -/
@[expose] def PortPath (u v : V) : Prop := Relation.ReflTransGen
  (fun a b => N.toDigraph.Adj a b ∧ Nat.card {e // N.tgt e = b} ≠ 2 ∧ IsPort N a) u v

private theorem unbranched_or_fork {p q : V} (path : Stable N p q) : PortPath N p q ∨
    ∃ a b, Stable N p a ∧ ¬ IsPort N a ∧ Adj N a b ∧ Nat.card {e // N.tgt e = b} ≠ 2 ∧
      Stable N b q := by
  induction path with
  | refl => exact .inl .refl
  | @tail u v prev edge ih =>
    rcases ih with h | ⟨a, b, pa, no, ab, deg, bu⟩
    · by_cases port : IsPort N u
      · exact .inl (h.tail ⟨edge.1, edge.2, port⟩)
      · exact .inr ⟨u, v, prev, port, edge.1, edge.2, .refl⟩
    · exact .inr ⟨a, b, pa, no, ab, deg, bu.tail edge⟩

/-- **Unobservable choices lie on spines.** Suppose no reticulation of a simple tree-child
network has a choice distinguished by every display. For each reticulation there is a positive
path from one parent to the other, along consecutive reticulation-parent positions alone and
without passing through another reticulation. Thus every reticulation reads two positions on
one spine. This assertion does not assume a ladder decomposition.
The conclusion for each $r$ is $p\ne q\land p\preceq q$ for a suitable ordering of its parents.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, characterization of equality)][atlasTreeChildDisplayCounts]. -/
theorem parents_on_one_spine (tc : N.IsTreeChild) (simple : Function.Injective fun e =>
    (N.src e, N.tgt e)) (no : ∀ r : N.Reticulation, ¬ ∀ s t : N.Switching, s r ≠ t r →
    N.displayedClusters s ≠ N.displayedClusters t) (r : N.Reticulation) :
    ∃ e f : {a // N.tgt a = r.val}, e ≠ f ∧ N.src e.val ≠ N.src f.val ∧
      PortPath N (N.src e.val) (N.src f.val) := by
  obtain ⟨e, f, ef, path⟩ := all_stable N tc no r
  have en : N.src e.val ≠ N.src f.val := fun eq => ef (Subtype.ext
    (simple (Prod.ext eq (e.property.trans f.property.symm))))
  rcases unbranched_or_fork N path with h | ⟨a, b, pa, noA, ab, bTree, bq⟩
  · exact ⟨e, f, ef, en, h⟩
  · have ne : N.src e.val ≠ a := fun he => noA ⟨r, e.val, he, e.property⟩
    have lt := (Relation.reflTransGen_iff_eq_or_transGen.mp (stable_full N pa)).resolve_left ne.symm
    have aTree : Nat.card {i // N.tgt i = a} ≠ 2 := by
      rcases pa.cases_tail with he | ⟨_, _, edge⟩
      · exact (ne he.symm).elim
      · exact edge.2
    obtain ⟨g, gs, gb⟩ := second_child N simple ab aTree
    have gTree : Nat.card {i // N.tgt i = N.tgt g} ≠ 2 := fun h => noA ⟨⟨N.tgt g, h⟩, g, gs, rfl⟩
    have obs := two_way N (P := fun _ => True) ef (fun s t _ _ hs ht =>
      fork_chain N tc s t lt gb (kept_fixed N ab bTree s) (kept_fixed N ab bTree t)
        (stable_kept N s bq) (stable_kept N t bq) (kept_fixed N ⟨g, gs, rfl⟩ gTree s)
        (kept_fixed N ⟨g, gs, rfl⟩ gTree t) (kept_chosen N s hs) (kept_chosen N t ht))
    exact (no r (fun s t => obs s t trivial trivial)).elim

/-- **Another port separates the two parents on a port path.** With no underlying triangle,
any positive port path between the two parents of a reticulation contains an interior vertex
which is itself a reticulation parent.
There exists $z\notin\{u,v\}$ with $u\preceq z\preceq v$ and $P(z)$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, absence of triangles)][atlasTreeChildDisplayCounts]. -/
theorem interior_parent {u v : V} (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
    p.IsCycle → p.length ≠ 3) {r : N.Reticulation} (ur : N.toDigraph.Adj u r.val)
    (vr : N.toDigraph.Adj v r.val) (uv : u ≠ v) (path : PortPath N u v) :
    ∃ z, IsPort N z ∧ PortPath N u z ∧ PortPath N z v ∧ z ≠ u ∧ z ≠ v := by
  rcases path.cases_tail with he | ⟨z, uz, hz⟩
  · exact (uv he.symm).elim
  · exact ⟨z, hz.2.2, uz, .single hz, fun he => not_adj_parents N nt ur vr (he ▸ hz.1),
      neq_of_path N (.single hz.1)⟩

end Domains.Biology.Phylogenetics.ReticulationDisplayWitness
