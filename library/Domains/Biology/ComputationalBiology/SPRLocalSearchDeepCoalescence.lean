/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SPRLocalSearch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The deep coalescence cost and the duplication--loss cost

For a uniquely leaf-labelled gene tree `G` whose label set is the leaf set of the species tree `S`,
the deep coalescence cost of the LCA reconciliation `M` equals the number of losses minus twice the
number of duplications (`dc_eq_totalLoss_sub_two_dup`): Zhang's identity, as quoted by Bansal,
Burleigh and Eulenstein at the end of their section on the deep coalescence cost model. The proof
counts, for each non-root species vertex `e`, the gene edges whose image path contains `e`: there
is at least one (`exists_crossing`), so the extra lineages at `e` are the number of crossings minus
one; the crossings sum to the total length of the image paths (`sum_crossing`), which is also the
sum of the losses plus twice the difference between the number of internal gene vertices
and the number of duplications
(`nodeLoss_eq`); finally a rooted binary tree with `ℓ` leaves has `2ℓ - 1` vertices
(`card_vertices_add_one`).

Also here: the path from a vertex up to an ancestor has `depth v - depth u` edges
(`card_pathEdges`), the leaf-induced distance is the distance of `S` when all leaves of `S` are
labels (`inducedDist_eq`), and a tree reconciled with itself has cost zero (`dlCost_self`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SPRLocalSearch

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

section Tree

variable {V : Type*} [Fintype V] (T : RootedBinTree V)

/-- The vertex `c` is a child of `u` exactly when the parent of `c` is `u`. -/
private theorem mem_children {u c : V} : c ∈ T.children u ↔ T.parent c = some u := by
  classical
  simp [RootedBinTree.children]

/-- The vertex `c` names an edge of the path from `v` up to `u` exactly when `c` is an
ancestor-or-self of `v`, `u` is an ancestor-or-self of `c`, and `c ≠ u`. -/
private theorem mem_pathEdges {u v c : V} :
    c ∈ T.pathEdges u v ↔ T.Le v c ∧ T.Le c u ∧ c ≠ u := by
  classical
  simp [RootedBinTree.pathEdges]

/-- Induction up the tree: if `P` holds at `v`, and passes from every ancestor-or-self `t` of `v`
to each `u` that has `t` as a child, then `P` holds at every ancestor-or-self of `v`. -/
private theorem le_induction {v : V} {P : V → Prop} (base : P v)
    (step : ∀ t u, T.Le v t → t ∈ T.children u → P t → P u) {u : V} (h : T.Le v u) : P u := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing u with
  | zero => exact Option.some.inj hk ▸ base
  | succ k ih =>
    rw [ancestor_succ, Option.bind_eq_some_iff] at hk
    obtain ⟨t, ht, hu⟩ := hk
    exact step t u ⟨k, ht⟩ ((mem_children T).mpr hu) (ih ht)

/-- The distance from `v` up to its ancestor-or-self `u` is `depth v - depth u`. -/
theorem dist_eq_depth_sub {u v : V} (h : T.Le v u) : T.dist u v = depth T v - depth T u := by
  obtain ⟨k, hk⟩ := h
  have hd := depth_of_ancestor T v u k hk
  have hmem : T.dist u v ∈ {k | T.ancestor k v = some u} := Nat.sInf_mem ⟨k, hk⟩
  have hd' := depth_of_ancestor T v u (T.dist u v) hmem
  omega

/-- The path `pathEdges u v` from `v` up to its ancestor-or-self `u` has `depth v - depth u`
edges. -/
theorem card_pathEdges {u v : V} (h : T.Le v u) :
    (T.pathEdges u v).card = depth T v - depth T u := by
  classical
  rw [← Nat.card_Ioc (depth T u) (depth T v)]
  refine Finset.card_bij (fun c _ => depth T c) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hvc, hcu, hne⟩ := (mem_pathEdges T).mp hc
    have h1 := le_depth T hvc
    have h2 := le_depth T hcu
    have h3 : depth T u ≠ depth T c := fun he => hne (eq_of_le_depth T hcu he.symm)
    simp only [Finset.mem_Ioc]
    omega
  · intro c hc c' hc' he
    rcases ancestors_comparable T ((mem_pathEdges T).mp hc).1 ((mem_pathEdges T).mp hc').1
      with h1 | h1
    · exact eq_of_le_depth T h1 he
    · exact (eq_of_le_depth T h1 he.symm).symm
  · intro j hj
    rw [Finset.mem_Ioc] at hj
    refine le_induction T (P := fun u => depth T u < j → ∃ c, ∃ _ : c ∈ T.pathEdges u v,
      depth T c = j) (fun _ => by omega) (fun t u hvt htu ih hu => ?_) h hj.1
    have hd := depth_child T htu
    by_cases hjt : j = depth T t
    · exact ⟨t, (mem_pathEdges T).mpr ⟨hvt, child_le T htu, by rintro rfl; omega⟩, hjt.symm⟩
    · obtain ⟨c, hc, hcj⟩ := ih (by omega)
      obtain ⟨hvc, hct, -⟩ := (mem_pathEdges T).mp hc
      exact ⟨c, (mem_pathEdges T).mpr
        ⟨hvc, le_trans T hct (child_le T htu), by rintro rfl; omega⟩, hcj⟩

/-- The root is an ancestor of every vertex. -/
theorem le_root (v : V) : T.Le v T.root := ⟨depth T v, ancestor_depth T v⟩

/-- Every vertex has a leaf below it. -/
theorem exists_leaf_le (u : V) : ∃ l, T.IsLeaf l ∧ T.Le l u := by
  refine descendants_induction T (fun u => ∃ l, T.IsLeaf l ∧ T.Le l u) ?_ u
  intro u ih
  by_cases hu : T.IsLeaf u
  · exact ⟨u, hu, le_refl T u⟩
  · obtain ⟨c, hc⟩ : (T.children u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hu
    obtain ⟨l, hl, hlc⟩ := ih c hc
    exact ⟨l, hl, le_trans T hlc (child_le T hc)⟩

/-- A vertex `u` that is not a leaf has exactly two children. -/
private theorem children_card_eq_two {u : V} (hu : ¬ T.IsLeaf u) : (T.children u).card = 2 :=
  (T.binary u).resolve_left fun h => hu (Finset.card_eq_zero.mp h)

/-- The sum of `h g c` over all vertices `g` and children `c` of `g` is the sum, over the vertices
`c` that have a parent `g`, of `h g c`. -/
private theorem sum_children_eq {α : Type*} [AddCommMonoid α] (h : V → V → α) :
    ∑ g, ∑ c ∈ T.children g, h g c = ∑ c, (T.parent c).elim 0 (fun g => h g c) := by
  classical
  simp only [RootedBinTree.children, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases T.parent c <;> simp

open Classical in
/-- The number of vertices other than the root, plus one, is the number of vertices. -/
private theorem card_ne_root_add_one :
    (Finset.univ.filter (· ≠ T.root)).card + 1 = Fintype.card V := by
  rw [Finset.filter_ne', Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]

private theorem sum_children_card_add_one : ∑ u, (T.children u).card + 1 = Fintype.card V := by
  classical
  simp only [← card_ne_root_add_one T, Finset.card_eq_sum_ones, sum_children_eq T,
    Finset.sum_filter]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun c _ => ?_)
  by_cases hc : c = T.root
  · simp [hc, T.parent_root]
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (T.parent_isSome c hc)
    simp [hc, hw]

open Classical in
/-- A rooted binary tree has one internal vertex fewer than it has leaves. -/
theorem card_internal_add_one :
    (Finset.univ.filter fun u => ¬ T.IsLeaf u).card + 1 = (Finset.univ.filter T.IsLeaf).card := by
  have hsum : ∑ u, (T.children u).card = 2 * (Finset.univ.filter fun u => ¬ T.IsLeaf u).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : T.IsLeaf u
    · simp [hu, show T.children u = ∅ from hu]
    · simp [hu, children_card_eq_two T hu]
  have h1 := sum_children_card_add_one T
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) T.IsLeaf
  rw [Finset.card_univ] at h2
  omega

open Classical in
/-- A rooted binary tree with `ℓ` leaves has `2ℓ - 1` vertices. -/
theorem card_vertices_add_one : Fintype.card V + 1 = 2 * (Finset.univ.filter T.IsLeaf).card := by
  have h1 := card_internal_add_one T
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) T.IsLeaf
  rw [Finset.card_univ] at h2
  omega

/-- A vertex that is above every leaf is the root. -/
theorem eq_root_of_forall_leaf_le {e : V} (h : ∀ l, T.IsLeaf l → T.Le l e) : e = T.root := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_isSome e hne)
  have hep : e ∈ T.children p := (mem_children T).mpr hp
  have hcard := children_card_eq_two T (child_internal T hep)
  obtain ⟨e', he', hne'⟩ := Finset.exists_mem_ne (by omega : 1 < (T.children p).card) e
  obtain ⟨l, hl, hle'⟩ := exists_leaf_le T e'
  have hd : depth T e' = depth T e := by rw [depth_child T hep, depth_child T he']
  rcases ancestors_comparable T hle' (h l hl) with h1 | h1
  · exact hne' (eq_of_le_depth T h1 hd)
  · exact hne' (eq_of_le_depth T h1 hd.symm).symm

end Tree

section Reconciliation

variable {G S : Type*} [Fintype G] [Fintype S]

open Classical in
private theorem dist_pos_of_ne (T : RootedBinTree S) {x y : S} (h : T.Le y x) (hne : y ≠ x) :
    0 < T.dist x y := by
  rw [dist_eq_depth_sub T h]
  have h1 := le_depth T h
  have h2 : depth T x ≠ depth T y := fun he => hne (eq_of_le_depth T h he.symm)
  omega

open Classical in
private theorem dist_self' (T : RootedBinTree S) (x : S) : T.dist x x = 0 := by
  rw [dist_eq_depth_sub T (le_refl T x)]
  simp

open Classical in
/-- When every leaf of the species tree `TS` labels a leaf of the gene tree `TG`, every vertex of
`TS` is a vertex of the leaf-induced subtree, so the induced distance `d_{S'}` is the distance of
`TS`. -/
theorem inducedDist_eq (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s) {x y : S} (h : TS.Le y x) :
    inducedDist TS (labelSet TG lab) x y = TS.dist x y := by
  have hall : ∀ w, IsInduced TS (labelSet TG lab) w := by
    intro w
    by_cases hw : TS.IsLeaf w
    · left
      exact ⟨hw, hsurj w hw⟩
    · right
      refine ⟨hw, fun c _ => ?_⟩
      obtain ⟨l, hl, hlc⟩ := exists_leaf_le TS c
      obtain ⟨z, hz, hzl⟩ := hsurj l hl
      exact ⟨l, ⟨z, hz, hzl⟩, hl, hlc⟩
  have hset : (Finset.univ.filter fun w => TS.Le y w ∧ TS.Le w x ∧
      IsInduced TS (labelSet TG lab) w) = insert x (TS.pathEdges x y) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_pathEdges,
      hall w, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr ⟨h1, h2, hwx⟩
    · rintro (rfl | ⟨h1, h2, _⟩)
      · exact ⟨h, le_refl TS _⟩
      · exact ⟨h1, h2⟩
  have hnot : x ∉ TS.pathEdges x y := fun hx => ((mem_pathEdges TS).mp hx).2.2 rfl
  unfold inducedDist
  rw [hset, Finset.card_insert_of_notMem hnot, card_pathEdges TS h, dist_eq_depth_sub TS h]
  omega

open Classical in
/-- The loss at an internal vertex `g` of Definition 4: when every leaf of `TS` labels a leaf of
`TG` and `M` maps each gene edge to a path upward in `TS`, `Loss(G, S, g)` is the sum of the lengths
of the paths from `M g` to the images of the two children, less `2` unless `g` is a duplication. -/
theorem nodeLoss_eq (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S) (M : G → S)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s)
    (hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u)) {g : G} (hg : ¬ TG.IsLeaf g) :
    (nodeLoss TG TS lab M g : ℤ) =
      (∑ c ∈ TG.children g, (TS.dist (M g) (M c) : ℤ)) - (if g ∈ dupSet TG M then 0 else 2) := by
  obtain ⟨c1, c2, hc12, hch⟩ := Finset.card_eq_two.mp (children_card_eq_two TG hg)
  have hm1 : c1 ∈ TG.children g := by rw [hch]; simp
  have hm2 : c2 ∈ TG.children g := by rw [hch]; simp
  have hdup : g ∈ dupSet TG M ↔ M c1 = M g ∨ M c2 = M g := by simp [dupSet, hg, hch]
  unfold nodeLoss
  rw [Finset.sum_congr rfl fun c hc => by
    rw [inducedDist_eq TG TS lab hsurj (hedge g c hc)]]
  simp only [hdup, hch, Finset.sum_pair hc12, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq]
  have hk1 : ∀ d : ℕ, 1 ≤ d → Int.natAbs ((d : ℤ) - 1) = d - 1 := by
    intro d hd
    omega
  have hk0 : Int.natAbs (((0 : ℕ) : ℤ) - 1) = 1 := by decide
  by_cases e1 : M c1 = M g <;> by_cases e2 : M c2 = M g
  · simp [e1, e2, dist_self']
  · have h2 := dist_pos_of_ne TS (hedge g c2 hm2) e2
    simp only [e1, e2, and_false, or_false, ↓reduceIte, dist_self', hk0, hk1 _ h2]
    omega
  · have h1 := dist_pos_of_ne TS (hedge g c1 hm1) e1
    simp only [e1, e2, false_and, false_or, ↓reduceIte, dist_self', hk0, hk1 _ h1]
    omega
  · have h1 := dist_pos_of_ne TS (hedge g c1 hm1) e1
    have h2 := dist_pos_of_ne TS (hedge g c2 hm2) e2
    simp only [e1, e2, and_self, or_self, ↓reduceIte, hk1 _ h1, hk1 _ h2]
    omega

open Classical in
private theorem mono_anc (TG : RootedBinTree G) (TS : RootedBinTree S) (M : G → S)
    (hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u)) :
    ∀ v u, TG.Le v u → TS.Le (M v) (M u) := fun v _ h =>
  le_induction TG (P := fun u => TS.Le (M v) (M u)) (le_refl TS _)
    (fun t u _ htu ih => le_trans TS ih (hedge u t htu)) h

open Classical in
private theorem exists_crossing (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (M : G → S)
    (hM : IsLCAReconciliation TG TS lab M)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s) {e : S} (he : e ≠ TS.root) :
    ∃ c u, TG.parent c = some u ∧ e ∈ TS.pathEdges (M u) (M c) := by
  have hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u) :=
    fun u c hc => (hM.2 u (child_internal TG hc)).1 c hc
  obtain ⟨s, hs, hse⟩ := exists_leaf_le TS e
  obtain ⟨x, hx, hxs⟩ := hsurj s hs
  have hMx : M x = s := by rw [hM.1 x hx, hxs]
  by_contra hno
  push Not at hno
  have hroot : TS.Le (M TG.root) e := by
    refine le_induction TG (P := fun g => TS.Le (M g) e) (hMx ▸ hse) (fun t g _ htg ih => ?_)
      (le_root TG x)
    rcases ancestors_comparable TS ih (hedge g t htg) with h3 | h3
    · have heq : e = M g := by
        by_contra hne
        exact hno t g ((mem_children TG).mp htg) ((mem_pathEdges TS).mpr ⟨ih, h3, hne⟩)
      exact heq ▸ le_refl TS _
    · exact h3
  apply he
  apply eq_root_of_forall_leaf_le TS
  intro l hl
  obtain ⟨y, hy, hyl⟩ := hsurj l hl
  have h1 : TS.Le (M y) (M TG.root) := mono_anc TG TS M hedge y TG.root (le_root TG y)
  rw [hM.1 y hy, hyl] at h1
  exact le_trans TS h1 hroot

open Classical in
private theorem sum_crossing (TG : RootedBinTree G) (TS : RootedBinTree S) (M : G → S)
    (hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u)) :
    ∑ e ∈ Finset.univ.filter (· ≠ TS.root),
      (Finset.univ.filter fun c => ∃ u, TG.parent c = some u ∧
        e ∈ TS.pathEdges (M u) (M c)).card =
    ∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases hc : TG.parent c with
  | none => simp
  | some u =>
    have hle := hedge u c ((mem_children TG).mpr hc)
    have hsub : ∀ e, e ∈ TS.pathEdges (M u) (M c) → e ≠ TS.root := by
      rintro e he rfl
      obtain ⟨_, h2, h3⟩ := (mem_pathEdges TS).mp he
      exact h3 (le_antisymm TS h2 (le_root TS _))
    have h1 : (∑ e ∈ Finset.univ.filter (· ≠ TS.root),
        if ∃ u', some u = some u' ∧ e ∈ TS.pathEdges (M u') (M c) then 1 else 0) =
        (TS.pathEdges (M u) (M c)).card := by
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
        exists_eq_left']
      exact ⟨fun h => h.2, fun h => ⟨hsub e h, h⟩⟩
    simp only [Option.elim_some]
    rw [dist_eq_depth_sub TS hle, ← card_pathEdges TS hle, ← h1]

open Classical in
/-- **The deep coalescence cost as losses minus twice the duplications** (Zhang 2000; stated in
Bansal, Burleigh and Eulenstein 2010, section "The deep coalescence cost model"). Let `TG` be a
uniquely leaf-labelled gene tree with `Le(G) = Le(S)`: the labelling `lab` maps the gene leaves
bijectively onto the leaves of the species tree `TS`. For the LCA reconciliation `M`, the deep
coalescence cost `dc` (Wu and Zhang 2011, a sum over the species edges of the extra lineages) is
`Loss(G, S) - 2 |Dup(G, S)|`.

Sources: Zhang, "Inferring a species tree from gene trees under the deep coalescence cost", in
RECOMB 2000, pp. 192--193, as cited by Bansal, Burleigh and Eulenstein (2010), BMC Bioinformatics 11
(Suppl. 1) S42, doi:10.1186/1471-2105-11-s1-s42; the deep coalescence cost is that of Wu and Zhang,
BMC Bioinformatics 12 (Suppl. 9) (2011) S7, doi:10.1186/1471-2105-12-s9-s7. The proof here is
not taken from a source. -/
theorem dc_eq_totalLoss_sub_two_dup (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (hlab : ∀ x, TG.IsLeaf x → TS.IsLeaf (lab x))
    (hinj : ∀ x y, TG.IsLeaf x → TG.IsLeaf y → lab x = lab y → x = y)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s)
    (M : G → S) (hM : IsLCAReconciliation TG TS lab M) :
    (dc TG TS M : ℤ) = (totalLoss TG TS lab M : ℤ) - 2 * (dupSet TG M).card := by
  have hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u) :=
    fun u c hc => (hM.2 u (child_internal TG hc)).1 c hc
  -- the leaves
  have hleaves : (Finset.univ.filter TG.IsLeaf).card = (Finset.univ.filter TS.IsLeaf).card := by
    refine Finset.card_bij (fun x _ => lab x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hlab x hx
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hinj x y hx hy hxy
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨x, hx, hxs⟩ := hsurj s hs
      exact ⟨x, by simpa using hx, hxs⟩
  have hVS := card_vertices_add_one TS
  have hIG := card_internal_add_one TG
  -- the number of non-root species vertices
  have hE := card_ne_root_add_one TS
  -- the deep coalescence side: each non-root species vertex is crossed at least once
  have hdc : dc TG TS M + (Finset.univ.filter (· ≠ TS.root)).card =
      ∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) := by
    unfold dc
    rw [← sum_crossing TG TS M hedge, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => Nat.sub_add_cancel ?_
    obtain ⟨c, u, hu, hmem⟩ := exists_crossing TG TS lab M hM hsurj (Finset.mem_filter.mp he).2
    exact Finset.card_pos.mpr ⟨c, by simpa using ⟨u, hu, hmem⟩⟩
  -- the loss side
  have hsub : dupSet TG M ⊆ Finset.univ.filter fun u => ¬ TG.IsLeaf u :=
    Finset.monotone_filter_right _ fun _ _ hg => hg.1
  have hD : ∑ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
      ∑ c ∈ TG.children g, (TS.dist (M g) (M c) : ℤ) =
      ((∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) : ℕ) : ℤ) := by
    rw [Finset.sum_filter_of_ne (p := fun g => ¬ TG.IsLeaf g) fun g _ hne hg =>
        hne (by rw [show TG.children g = ∅ from hg, Finset.sum_empty]),
      sum_children_eq TG (fun g c => (TS.dist (M g) (M c) : ℤ)), Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases TG.parent c <;> simp
  generalize (∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) : ℕ) = D at hdc hD
  have hite : ∑ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
      (if g ∈ dupSet TG M then (0 : ℤ) else 2) =
      2 * (Finset.univ.filter fun u => ¬ TG.IsLeaf u).card - 2 * (dupSet TG M).card := by
    have h1 : ∀ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
        (if g ∈ dupSet TG M then (0 : ℤ) else 2) = 2 - (if g ∈ dupSet TG M then 2 else 0) := by
      intro g _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hsub]
    simp
    omega
  have hloss : (totalLoss TG TS lab M : ℤ) - 2 * (dupSet TG M).card =
      (D : ℤ) - 2 * (Finset.univ.filter fun u => ¬ TG.IsLeaf u).card := by
    unfold totalLoss
    rw [Nat.cast_sum, Finset.sum_congr rfl
      (fun g hg => nodeLoss_eq TG TS lab M hsurj hedge (Finset.mem_filter.mp hg).2),
      Finset.sum_sub_distrib, hD, hite]
    ring
  omega

open Classical in
/-- A tree reconciled with itself has no duplication and no loss: for the species tree `T`, the
gene tree `T` with the identity labelling and the identity mapping, `Δ = 0`. -/
theorem dlCost_self {V : Type*} [Fintype V] (T : RootedBinTree V) :
    dlCost T T id id = 0 := by
  have hsurj : ∀ s, T.IsLeaf s → ∃ x, T.IsLeaf x ∧ (id x : V) = s := fun s hs => ⟨s, hs, rfl⟩
  have hedge : ∀ u c, c ∈ T.children u → T.Le (id c) (id u) := fun u c hc => child_le T hc
  have hdup : dupSet T id = ∅ := by
    ext g
    simp only [dupSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, not_exists, id_eq]
    intro _ c hc hcg
    have := depth_child T hc
    rw [hcg] at this
    omega
  have hloss : ∀ g ∈ Finset.univ.filter (fun g : V => ¬ T.IsLeaf g), nodeLoss T T id id g = 0 := by
    intro g hg
    have hg' : ¬ T.IsLeaf g := (Finset.mem_filter.mp hg).2
    have h := nodeLoss_eq T T id id hsurj hedge hg'
    have hnd : g ∉ dupSet T id := by rw [hdup]; exact Finset.notMem_empty g
    have hcard := children_card_eq_two T hg'
    have hd : ∀ c ∈ T.children g, (T.dist (id g) (id c) : ℤ) = 1 := by
      intro c hc
      have := dist_eq_depth_sub T (child_le T hc)
      have h2 := depth_child T hc
      simp only [id_eq] at this ⊢
      omega
    rw [Finset.sum_congr rfl hd] at h
    simp only [eq_false hnd, ↓reduceIte] at h
    simp only [Finset.sum_const, hcard] at h
    simp only [nsmul_eq_mul] at h
    omega
  unfold dlCost totalLoss
  rw [hdup, Finset.sum_eq_zero hloss]
  simp

end Reconciliation

end Domains.Biology.ComputationalBiology.SPRLocalSearch
