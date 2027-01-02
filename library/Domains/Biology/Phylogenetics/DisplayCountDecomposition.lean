/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.LevelOneDisplayHypercubes

/-!
**Counting displays by parent choices and cuts.** Splitting the switchings at a reticulation
covers the display set by two sets of trees, which need not be disjoint. The overlap has an
exact correction term. In a tree-child network, $m$ reticulations with incomparable parents
distinguish at least $2^m$ trees. A bridge separates the cluster families into two independently
realizable records; their counts multiply.

Source: the splitting argument is derived here for the displayed-tree problem described in
[ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Expansion)][atlasTreeChildDisplayCounts].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.DisplayCountDecomposition

open Domains.Biology.Phylogenetics.TreeOfBlobs

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

/-- **Displays retaining a specified arc.** For a reticulation $r$ and an incoming arc $e$,
$D_r(e)=\{T(s):s(r)=e\}$, where $T(s)$ is the leaf-cluster family of switching $s$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
 tree-child network* (Expansion)][atlasTreeChildDisplayCounts]. -/
def displaysAt (r : N.Reticulation) (e : {f // N.tgt f = r.1}) : Set (Set (Set X)) :=
  N.displayedClusters '' {s : N.Switching | s r = e}

private theorem display_split (r : N.Reticulation) {a b : {f // N.tgt f = r.1}} (hab : a ≠ b) :
    Set.range N.displayedClusters = displaysAt N r a ∪ displaysAt N r b := by
  obtain ⟨c, _, unique⟩ := (Nat.card_eq_two_iff' a).mp r.property
  refine Set.Subset.antisymm ?_ (Set.union_subset (Set.image_subset_range ..)
    (Set.image_subset_range ..))
  rintro _ ⟨s, rfl⟩
  by_cases hs : s r = a
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨s, (unique _ hs).trans (unique _ hab.symm).symm, rfl⟩

/-- **Parent-choice counting with overlap.** At a reticulation with distinct incoming arcs
$a,b$, the total number of displayed trees satisfies
$|T|+|D_r(a)\cap D_r(b)|=|D_r(a)|+|D_r(b)|$. No tree-child assumption is needed.

Source: inclusion–exclusion applied here to [ATLAS, *Sharp lower bound on the number of trees
 displayed by a tree-child network* (Expansion)][atlasTreeChildDisplayCounts]. -/
theorem displayCount_add_overlap (r : N.Reticulation) {a b : {f // N.tgt f = r.1}} (hab : a ≠ b) :
    (Set.range N.displayedClusters).ncard + (displaysAt N r a ∩ displaysAt N r b).ncard =
      (displaysAt N r a).ncard + (displaysAt N r b).ncard := by
  rw [display_split N r hab]
  exact Set.ncard_union_add_ncard_inter _ _ ((Set.toFinite _).image _) ((Set.toFinite _).image _)

/-- **A disjoint split at incomparable parents.** In a tree-child network, if neither parent of
$r$ reaches the other, then $|T|=|D_r(a)|+|D_r(b)|$. Choices at other reticulations are free.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
 tree-child network* (Expansion)][atlasTreeChildDisplayCounts]. -/
theorem displayCount_eq_add_of_incomparable (hN : N.IsTreeChild) (r : N.Reticulation)
    {a b : {f // N.tgt f = r.1}}
    (hab : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src a.1) (N.src b.1))
    (hba : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src b.1) (N.src a.1)) :
    (Set.range N.displayedClusters).ncard =
      (displaysAt N r a).ncard + (displaysAt N r b).ncard := by
  have hne : a ≠ b := fun he => hab (he ▸ Relation.ReflTransGen.refl)
  rw [display_split N r hne]
  apply Set.ncard_union_eq _ ((Set.toFinite _).image _) ((Set.toFinite _).image _)
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  change s r = a at hs
  change t r = b at ht
  exact N.displayedClusters_ne_of_incomparable_parents hN s t r (by rwa [hs, ht])
    (by rwa [hs, ht]) he.symm

private abbrev Reach (s : N.Switching) := Relation.ReflTransGen (N.switchedDigraph s).Adj

private theorem opposing_paths {s t : N.Switching} {a b : V}
    (hs : Reach N s a b) (ht : Reach N t b a) : a = b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hs with he | hp
  · exact he.symm
  · exact (N.acyclic a ((hp.mono (fun _ _ h => N.switchedAdj_le s h) _ _).trans_left
      (ht.mono (fun _ _ h => N.switchedAdj_le t h) _ _))).elim

private abbrev Below (v w : V) := ∀ s : N.Switching, Reach N s v w

private theorem below_of_reach (hN : N.IsTreeChild) {C : Set X} {v w : V}
    (lock : ∀ t, N.switchedCluster t v = C) {s : N.Switching} (h : Reach N s v w) :
    Below N v w := by
  intro t
  obtain ⟨x, hx⟩ := hN.exists_persistent_leaf w
  have hxv : x ∈ N.switchedCluster t v := (lock t).trans (lock s).symm ▸ h.trans (hx s)
  rcases N.switchedAncestors_comparable t hxv (hx t) with h₁ | h₂
  · exact h₁
  · exact opposing_paths N h h₂ ▸ Relation.ReflTransGen.refl

private abbrev StrictlyBelow (v w : V) := Below N v w ∧ v ≠ w

private theorem strict_next (hN : N.IsTreeChild) {C : Set X} {v a b : V}
    (lock : ∀ t, N.switchedCluster t v = C) {s : N.Switching}
    (ha : Below N v a) (he : (N.switchedDigraph s).Adj a b) : StrictlyBelow N v b := by
  refine ⟨below_of_reach N hN lock ((ha s).tail he), ?_⟩
  rintro rfl
  exact N.acyclic v ((Relation.TransGen.tail' (ha s) he).mono
    (fun _ _ h => N.switchedAdj_le s h) _ _)

private noncomputable def splice (v : V) (inner outer : N.Switching) : N.Switching := by
  classical
  exact fun r => if StrictlyBelow N v r.1 then inner r else outer r

private theorem adj_agrees {s t : N.Switching} {a b : V}
    (agree : ∀ hr, s ⟨b, hr⟩ = t ⟨b, hr⟩) (he : (N.switchedDigraph s).Adj a b) :
    (N.switchedDigraph t).Adj a b := by
  obtain ⟨e, h₁, h₂, h₃⟩ := he
  exact ⟨e, h₁, h₂, fun hr => (h₃ hr).trans (congrArg Subtype.val (agree hr))⟩

private theorem replay_inside (hN : N.IsTreeChild) {C : Set X} {v a b : V}
    (lock : ∀ t, N.switchedCluster t v = C) {s t : N.Switching}
    (agree : ∀ r : N.Reticulation, StrictlyBelow N v r.1 → s r = t r)
    (ha : Below N v a) (p : Reach N s a b) : Reach N t a b := by
  induction p with
  | refl => exact .refl
  | @tail y z path edge ih =>
    have hy := below_of_reach N hN lock ((ha s).trans path)
    exact ih.tail (adj_agrees N (fun hr => agree ⟨z, hr⟩ (strict_next N hN lock hy edge)) edge)

private theorem replay_to_outside (hN : N.IsTreeChild) {C : Set X} {v a b : V}
    (lock : ∀ t, N.switchedCluster t v = C) {s t : N.Switching}
    (agree : ∀ r : N.Reticulation, ¬ StrictlyBelow N v r.1 → s r = t r)
    (p : Reach N s a b) (hb : ¬ StrictlyBelow N v b) : Reach N t a b := by
  induction p with
  | refl => exact .refl
  | @tail y z _ edge ih =>
    have hy : ¬ StrictlyBelow N v y := fun h => hb (strict_next N hN lock h.1 edge)
    exact (ih hy).tail (adj_agrees N (fun hr => agree ⟨z, hr⟩ hb) edge)

private theorem outer_cluster_le (hN : N.IsTreeChild) {C : Set X} {v a : V}
    (lock : ∀ t, N.switchedCluster t v = C) {s t : N.Switching}
    (agree : ∀ r : N.Reticulation, ¬ StrictlyBelow N v r.1 → s r = t r)
    (ha : ¬ Below N v a) : N.switchedCluster s a ⊆ N.switchedCluster t a := by
  intro x hx
  by_cases hleaf : StrictlyBelow N v (N.leaf x)
  · rcases N.switchedAncestors_comparable s hx (hleaf.1 s) with path | path
    · exact (replay_to_outside N hN lock agree path (fun h => h.2 rfl)).trans (hleaf.1 t)
    · exact (ha (below_of_reach N hN lock path)).elim
  · exact replay_to_outside N hN lock agree hx hleaf

private theorem inner_mem_transfer (hN : N.IsTreeChild) {C : Set X} {v : V}
    (lock : ∀ t, N.switchedCluster t v = C) {s t : N.Switching}
    (eqs : ∀ w, Below N v w → N.switchedCluster s w = N.switchedCluster t w)
    {A : Set X} (hA : A ⊆ C) (hm : A ∈ N.displayedClusters s) : A ∈ N.displayedClusters t := by
  obtain ⟨hne, w, rfl⟩ := hm
  obtain ⟨x, hx⟩ := hne
  have hv : x ∈ N.switchedCluster s v := lock s ▸ hA hx
  rcases N.switchedAncestors_comparable s hx hv with hwv | hvw
  · refine ⟨⟨x, hx⟩, v, (lock t).trans (Set.Subset.antisymm ?_ hA)⟩
    exact fun y hy => hwv.trans (show y ∈ N.switchedCluster s v from lock s ▸ hy)
  · exact ⟨⟨x, hx⟩, w, (eqs w (below_of_reach N hN lock hvw)).symm⟩

private theorem outer_mem_transfer {C : Set X} {v : V} (lock : ∀ t, N.switchedCluster t v = C)
    {s t : N.Switching}
    (eqs : ∀ w, ¬ Below N v w → N.switchedCluster s w = N.switchedCluster t w)
    {A : Set X} (hA : ¬ A ⊆ C) (hm : A ∈ N.displayedClusters s) : A ∈ N.displayedClusters t := by
  obtain ⟨hne, w, rfl⟩ := hm
  refine ⟨hne, w, (eqs w ?_).symm⟩
  intro hw
  exact hA (fun y hy => lock s ▸ (show y ∈ N.switchedCluster s v from (hw s).trans hy))

private theorem splice_families (hN : N.IsTreeChild) {C : Set X} {v : V}
    (lock : ∀ t, N.switchedCluster t v = C) (s t : N.Switching) :
    N.displayedClusters (splice N v s t) ∩ {A | A ⊆ C} = N.displayedClusters s ∩ {A | A ⊆ C} ∧
    N.displayedClusters (splice N v s t) \ {A | A ⊆ C} = N.displayedClusters t \ {A | A ⊆ C} := by
  have hinner (r : N.Reticulation) (hr : StrictlyBelow N v r.val) : (splice N v s t) r = s r := by
    simp [splice, hr]
  have houter (r : N.Reticulation) (hr : ¬ StrictlyBelow N v r.val) : (splice N v s t) r = t r := by
    simp [splice, hr]
  have eqi (w : V) (hw : Below N v w) :
      N.switchedCluster (splice N v s t) w = N.switchedCluster s w := Set.ext fun _ =>
    ⟨replay_inside N hN lock hinner hw, replay_inside N hN lock (fun r hr => (hinner r hr).symm) hw⟩
  have eqo (w : V) (hw : ¬ Below N v w) :
      N.switchedCluster (splice N v s t) w = N.switchedCluster t w :=
    Set.Subset.antisymm (outer_cluster_le N hN lock houter hw)
      (outer_cluster_le N hN lock (fun r hr => (houter r hr).symm) hw)
  constructor
  · ext A
    exact ⟨fun h => ⟨inner_mem_transfer N hN lock eqi h.2 h.1, h.2⟩,
      fun h => ⟨inner_mem_transfer N hN lock (fun w hw => (eqi w hw).symm) h.2 h.1, h.2⟩⟩
  · ext A
    exact ⟨fun h => ⟨outer_mem_transfer N lock eqo h.2 h.1, h.2⟩,
      fun h => ⟨outer_mem_transfer N lock (fun w hw => (eqo w hw).symm) h.2 h.1, h.2⟩⟩

/-- **Independent counts at a fixed descendant cluster.** Suppose a vertex $v$ of a tree-child
network has the same set of descendant labels $C$ in every switching. For each displayed family
$F$, record separately the clusters contained in $C$ and the remaining clusters. Every pair of
records is realizable and determines $F$, so the two numbers of distinct records multiply.
With $I(F)=F\cap\mathcal P(C)$ and $O(F)=F\setminus\mathcal P(C)$, this gives $|T|=|\{I(F):F\in
T\}|\,|\{O(F):F\in T\}|$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
 tree-child network* (Expansion, multiplicative count)][atlasTreeChildDisplayCounts]. -/
theorem displayCount_eq_mul_at_fixed_cluster (hN : N.IsTreeChild) {v : V} {C : Set X}
    (lock : ∀ t, N.switchedCluster t v = C) :
    (Set.range N.displayedClusters).ncard =
      (Set.range fun s => N.displayedClusters s ∩ {A | A ⊆ C}).ncard *
        (Set.range fun t => N.displayedClusters t \ {A | A ⊆ C}).ncard := by
  rw [← Set.ncard_prod]
  apply Set.BijOn.ncard_eq (f := fun F => (F ∩ {A | A ⊆ C}, F \ {A | A ⊆ C}))
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨⟨s, rfl⟩, ⟨s, rfl⟩⟩
  · intro F _ H _ h
    simpa only [Set.inter_union_sdiff] using congrArg (fun p => p.1 ∪ p.2) h
  · rintro ⟨_, _⟩ ⟨⟨s, rfl⟩, t, rfl⟩
    obtain ⟨hi, ho⟩ := splice_families N hN lock s t
    exact ⟨_, Set.mem_range_self (splice N v s t), Prod.ext hi ho⟩

/-- **Product rule at a bridge.** For a directed arc $u\to v$ whose undirected edge is a
bridge of a tree-child network, let $C$ consist of the labels on the $v$-side of the cut.
The display count is the product of the numbers of distinct inner and outer cluster families,
where a cluster is inner exactly when it is contained in $C$.
With $I_C=\{F\cap\mathcal P(C):F\in T\}$ and $O_C=\{F\setminus\mathcal P(C):F\in T\}$, the
formula is $|T|=|I_C|\,|O_C|$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
 tree-child network* (Expansion, multiplicative count)][atlasTreeChildDisplayCounts]. -/
theorem displayCount_eq_mul_at_bridge (hN : N.IsTreeChild) {u v : V} (huv : N.toDigraph.Adj u v)
    (bridge : N.toGraph.toSimpleGraph.IsBridge s(⟨u, trivial⟩, ⟨v, trivial⟩)) (base : N.Switching) :
    (Set.range N.displayedClusters).ncard =
      (Set.range fun s => N.displayedClusters s ∩ {A | A ⊆ N.switchedCluster base v}).ncard *
        (Set.range fun t => N.displayedClusters t \ {A | A ⊆ N.switchedCluster base v}).ncard :=
  displayCount_eq_mul_at_fixed_cluster N hN fun t =>
    (N.switchedCluster_eq_bridgeSide huv bridge t).trans (N.switchedCluster_eq_bridgeSide huv
      bridge base).symm

private noncomputable def extendChoices (R : Set N.Reticulation) (base : N.Switching)
    (a : (r : R) → {e // N.tgt e = r.val.val}) : N.Switching := by
  classical
  exact fun r => if hr : r ∈ R then a ⟨r, hr⟩ else base r

/-- **Independent distinctions at normal reticulations.** In a tree-child network, let $R$ be
any set of reticulations whose two parent vertices are incomparable under directed reachability.
Their choices alone give $|T|\ge 2^{|R|}$ distinct trees, even if other reticulations have
shortcuts. Incomparability is required of the two distinct incoming arcs at each member of $R$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
 tree-child network* (Expansion, normal reticulations)][atlasTreeChildDisplayCounts]. -/
theorem two_pow_ncard_le_displayCount (hN : N.IsTreeChild) (R : Set N.Reticulation)
    (inc : ∀ r ∈ R, ∀ a b : {e // N.tgt e = r.val}, a ≠ b →
      ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src a.val) (N.src b.val)) :
    2 ^ R.ncard ≤ (Set.range N.displayedClusters).ncard := by
  classical
  obtain ⟨base⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  have inj : Function.Injective (fun a => N.displayedClusters (extendChoices N R base a)) := by
    intro a b he
    funext r
    by_contra hne
    have ha : extendChoices N R base a r.val = a r := by simp [extendChoices, r.property]
    have hb : extendChoices N R base b r.val = b r := by simp [extendChoices, r.property]
    exact N.displayedClusters_ne_of_incomparable_parents hN _ _ r.val
      (by rw [ha, hb]; exact inc _ r.property _ _ hne)
      (by rw [hb, ha]; exact inc _ r.property _ _ (Ne.symm hne)) he
  have instR : Fintype R := Fintype.ofFinite _
  have two (r : R) : Nat.card {e // N.tgt e = r.val.val} = 2 := r.val.property
  calc
    2 ^ R.ncard = Nat.card ((r : R) → {e // N.tgt e = r.val.val}) := by
      rw [Nat.card_pi]
      simp only [two, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    _ = (Set.range fun a => N.displayedClusters (extendChoices N R base a)).ncard :=
      (Set.ncard_range_of_injective inj).symm
    _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.mpr fun _ => Set.mem_range_self _)
      (Set.finite_range _)

end Domains.Biology.Phylogenetics.DisplayCountDecomposition
