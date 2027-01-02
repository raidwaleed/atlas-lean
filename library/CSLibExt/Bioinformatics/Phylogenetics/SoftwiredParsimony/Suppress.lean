/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Switching

/-!
# Suppression in a switching

Suppress precisely the nonroots with one child in the selected tree. Keeping an arbitrary
subset of these vertices temporarily gives an intermediate parent table. Its arcs go to the
next retained ancestor. A single deletion replaces one child at a surviving parent by another,
so the choice of a deletion order cannot change the final table.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset Relation

variable {V : Type} [DecidableEq V]

/-- Children in a table whose nonroots are `B`. -/
def children (B : Finset V) (p : V → V) (x : V) := B.filter (fun y => p y = x)

/-- Follow parents until reaching `r` or a member of `B`. Stop early if the next rank is not
strictly smaller; this guard never intervenes when parents decrease rank off the root. -/
def climb (r : V) (p : V → V) (h : V → ℕ) (B : Finset V) (v : V) : V :=
  if _hv : v ∉ insert r B ∧ h (p v) < h v then climb r p h B (p v) else v
termination_by h v
decreasing_by exact _hv.2

/-- Start at the old parent and apply `climb`. When rank decreases off the root,
this gives the first ancestor in `insert r B`, starting with the old parent itself. -/
def jump (r : V) (p : V → V) (h : V → ℕ) (B : Finset V) (v : V) := climb r p h B (p v)

variable [Fintype V] (r : V) (p : V → V) (h : V → ℕ)

/-- Nonroots that must survive: precisely those with zero or at least two selected children. -/
def retained := (univ.erase r).filter fun x => (children (univ.erase r) p x).card ≠ 1

omit [Fintype V] in
private theorem climb_fixed {B : Finset V} {v : V} (hv : v ∈ insert r B) :
    climb r p h B v = v := by
  rw [climb, dite_eq_right (fun h' => h'.1 hv)]

omit [Fintype V] in
private theorem climb_spec (hp : ∀ v, v ≠ r → h (p v) < h v) (B : Finset V) (v : V) :
    climb r p h B v ∈ insert r B ∧ h (climb r p h B v) ≤ h v := by
  induction v using climb.induct r p h B with
  | case1 x he ih =>
    rw [climb, dite_eq_left he]
    exact ⟨ih.1, ih.2.trans he.2.le⟩
  | case2 x he =>
    rw [climb, dite_eq_right he]
    refine ⟨?_, le_rfl⟩
    by_contra hn
    exact he ⟨hn, hp x (fun h' => hn (mem_insert.mpr (Or.inl h')))⟩

omit [Fintype V] in
private theorem climb_comp {B C : Finset V} (hs : C ⊆ B) (v : V) :
    climb r p h C v = climb r p h C (climb r p h B v) := by
  induction v using climb.induct r p h B with
  | case1 x he ih =>
    have hc : x ∉ insert r C := fun hx => he.1 (insert_subset_insert r hs hx)
    rw [climb.eq_1 r p h B x, dite_eq_left he, climb.eq_1 r p h C x, dite_eq_left ⟨hc, he.2⟩]
    exact ih
  | case2 x he => rw [climb.eq_1 r p h B x, dite_eq_right he]

omit [Fintype V] in
private theorem reroute (hp : ∀ v, v ≠ r → h (p v) < h v) {B : Finset V}
    (hr : r ∉ B) {x : V} (hx : x ∈ B) (v : V) :
    jump r p h (B.erase x) v =
      if jump r p h B v = x then jump r p h B x else jump r p h B v := by
  have hxr : x ≠ r := by rintro rfl; contradiction
  have stay (z : V) (hz : z ∈ insert r B) (hn : z ≠ x) : climb r p h (B.erase x) z = z := by
    apply climb_fixed
    rcases mem_insert.mp hz with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hn, h⟩)
  have h₁ := climb_spec r p h hp B (p x)
  have hn : climb r p h B (p x) ≠ x :=
    fun he => (h₁.2.trans_lt (hp x hxr)).ne (congrArg h he)
  unfold jump
  rw [climb_comp r p h (erase_subset x B) (p v)]
  split
  next he =>
    rw [he, climb, dite_eq_left ⟨by simp [hxr], hp x hxr⟩,
      climb_comp r p h (erase_subset x B) (p x)]
    exact stay _ h₁.1 hn
  next he => exact stay _ (climb_spec r p h hp B (p v)).1 he

omit [Fintype V] in
/-- Intermediate parent tables are ranked whenever the original parent map decreases off
the root and the retained nonroots exclude the root. -/
theorem jump_ranked (hp : ∀ v, v ≠ r → h (p v) < h v) (B : Finset V) (hr : r ∉ B) :
    Ranked r B (jump r p h B) h := by
  refine ⟨hr, fun v hv => ?_⟩
  have hc := climb_spec r p h hp B (p v)
  exact ⟨hc.1, hc.2.trans_lt (hp v (fun he => hr (he ▸ hv)))⟩

omit [Fintype V] in
/-- Let `h` decrease from each vertex other than `r` to its parent, and let `r ∉ B`. If `y` is the
only child of `x` in the table on `B`, then a vertex is in `B` with parent `x` exactly when it is
`y`, and `y ≠ x`. -/
private theorem only_child (hp : ∀ v, v ≠ r → h (p v) < h v) {B : Finset V} (hr : r ∉ B)
    {x y : V} (hy : children B (jump r p h B) x = {y}) :
    (∀ u, u ∈ B ∧ jump r p h B u = x ↔ u = y) ∧ y ≠ x := by
  have hh (u) : u ∈ B ∧ jump r p h B u = x ↔ u = y := by
    rw [← mem_singleton (a := y), ← hy, children, mem_filter]
  obtain ⟨hm, hx⟩ := (hh y).mpr rfl
  refine ⟨hh, fun e => ((jump_ranked r p h hp B hr).2 y hm).2.ne ?_⟩
  rw [hx, e]

omit [Fintype V] in
/-- Let `h` decrease from each vertex other than `r` to its parent, and let `r ∉ B`. Deleting an
`x ∈ B` whose only child is `y` keeps the number of children of every `z ≠ x`, since `y` takes the
place of `x`. -/
private theorem count_step (hp : ∀ v, v ≠ r → h (p v) < h v) {B : Finset V}
    (hr : r ∉ B) {x y : V} (hx : x ∈ B) (hy : children B (jump r p h B) x = {y})
    {z : V} (hz : z ≠ x) :
    (children (B.erase x) (jump r p h (B.erase x)) z).card =
      (children B (jump r p h B) z).card := by
  obtain ⟨hh, hne⟩ := only_child r p h hp hr hy
  refine card_equiv (Equiv.swap x y) fun u => ?_
  simp only [children, mem_filter, mem_erase, reroute r p h hp hr hx, Equiv.swap_apply_def]
  have := hh u
  have := hh y
  grind

/-- Before any nonroot has been removed the parent map is unchanged. -/
theorem jump_all : jump r p h (univ.erase r) = p := by
  funext v
  exact climb_fixed r p h (by simp)

/-- Let `P` hold for the set of all nonroots, and pass from `B` to `B.erase x` whenever `B` contains
`retained` but not `r`, and `x ∈ B` is outside `retained`. Then `P` holds for every set containing
`retained` but not `r`. -/
private theorem erase_induction {P : Finset V → Prop} (h₀ : P (univ.erase r))
    (hs : ∀ B, retained r p ⊆ B → r ∉ B → ∀ x ∈ B, x ∉ retained r p → P B → P (B.erase x))
    {B : Finset V} (hb : retained r p ⊆ B) (hr : r ∉ B) : P B := by
  refine B.strongDownwardInductionOn (p := fun B => retained r p ⊆ B → r ∉ B → P B)
    (fun B ih _ hb hr => ?_) (card_le_univ B) hb hr
  obtain rfl | ht := (subset_erase.mpr ⟨subset_univ B, hr⟩).eq_or_ssubset
  · exact h₀
  obtain ⟨x, hx, hn⟩ := exists_of_ssubset ht
  have hb' := hb.trans (subset_insert x B)
  have hr' : r ∉ insert x B := by simp [hr, (ne_of_mem_erase hx).symm]
  rw [← erase_eq_of_notMem hn, ← erase_insert_eq_erase]
  exact hs _ hb' hr' x (mem_insert_self ..) (fun h => hn (hb h))
    (ih (card_le_univ _) (ssubset_insert hn) hb' hr')

/-- For a decreasing parent table and any intermediate set between `retained` and all
nonroots, every surviving vertex has its original number of children. -/
theorem children_preserved (hp : ∀ v, v ≠ r → h (p v) < h v) {B : Finset V}
    (hb : retained r p ⊆ B) (hr : r ∉ B) {x : V} (hx : x ∈ insert r B) :
    (children B (jump r p h B) x).card = (children (univ.erase r) p x).card := by
  refine erase_induction r p (P := fun B => ∀ x ∈ insert r B, (children B (jump r p h B) x).card =
    (children (univ.erase r) p x).card) (by simp [jump_all]) ?_ hb hr x hx
  intro B _ hr x hx hn ih z hz
  rw [← erase_insert_of_ne (ne_of_mem_of_not_mem hx hr).symm, mem_erase] at hz
  have h₁ : (children (univ.erase r) p x).card = 1 := by
    simpa [retained, ne_of_mem_of_not_mem hx hr] using hn
  obtain ⟨y, hy⟩ := card_eq_one.mp ((ih x (mem_insert_of_mem hx)).trans h₁)
  exact (count_step r p h hp hr hx hy hz.1).trans (ih z hz.2)

omit [Fintype V] in
/-- For a parent map decreasing off the root, removing a nonroot with exactly one current
child leaves all nonincident arcs and joins the parent directly to the child. -/
theorem splice (hp : ∀ v, v ≠ r → h (p v) < h v) {B : Finset V} (hr : r ∉ B)
    {x y : V} (hx : x ∈ B) (hy : children B (jump r p h B) x = {y}) :
    arcs (B.erase x) (jump r p h (B.erase x)) =
      insert (jump r p h B x, y) ((arcs B (jump r p h B)).filter
        fun e => e.1 ≠ x ∧ e.2 ≠ x) := by
  obtain ⟨hh, hne⟩ := only_child r p h hp hr hy
  ext ⟨a, b⟩
  simp only [mem_arcs, mem_erase, mem_insert, Prod.mk.injEq, mem_filter, reroute r p h hp hr hx]
  specialize hh b
  grind

variable (G : Digraph V) [DecidableRel G.Adj]

/-- A displayed tree is recorded by its surviving vertices and directed edges. -/
abbrev Display (V : Type) := Finset V × Finset (V × V)

omit [Fintype V] in
/-- The parent table defines a digraph on precisely the surviving vertices. -/
def tableGraph (B : Finset V) (p : V → V) : Digraph ↥(insert r B) where
  Adj u v := (u.val, v.val) ∈ arcs B p

omit [Fintype V] in
/-- A ranked parent table gives a rooted tree on its retained vertex set. -/
theorem table_rooted {B : Finset V} (hr : Ranked r B p h) :
    (tableGraph r B p).IsRootedTree ⟨r, mem_insert_self ..⟩ := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨fun u hu => hr.1 (mem_arcs.mp hu).1, ?_, ?_⟩
  · intro v hv
    have hm := (mem_insert.mp v.property).resolve_left (fun e => hv (Subtype.ext e))
    refine ⟨⟨p v, (hr.2 v hm).1⟩, mem_arcs.mpr ⟨hm, rfl⟩, ?_⟩
    exact fun u hu => Subtype.ext (mem_arcs.mp hu).2.symm
  · intro v
    induction v using (measure (fun v : ↥(insert r B) => h v.val)).wf.induction with
    | h v ih =>
      rcases mem_insert.mp v.property with e | hm
      · have hv : v = ⟨r, mem_insert_self ..⟩ := Subtype.ext e
        rw [hv]
      · have hx := hr.2 _ hm
        exact (ih ⟨p v, hx.1⟩ hx.2).tail (mem_arcs.mpr ⟨hm, rfl⟩)

/-- The vertices `insert r B` and the arcs given by `jump` on `B`. For a parent map
of decreasing rank off `r` and `r ∉ B`, this bypasses vertices outside `insert r B`. -/
def intermediate (B : Finset V) : Display V := (insert r B, arcs B (jump r p h B))

/-- One legal suppression removes a nonroot with a unique parent and a unique child,
replacing its two incident arcs by the direct arc. -/
def Bypass (T U : Display V) : Prop :=
  ∃ x ∈ T.1, x ≠ r ∧ ∃ a y,
    (∀ u, (u, x) ∈ T.2 ↔ u = a) ∧ (∀ v, (x, v) ∈ T.2 ↔ v = y) ∧
    U = (T.1.erase x, insert (a, y) (T.2.filter fun e => e.1 ≠ x ∧ e.2 ≠ x))

private theorem step_iff (hp : ∀ v, v ≠ r → h (p v) < h v) {B : Finset V}
    (hb : retained r p ⊆ B) (hr : r ∉ B) (U : Display V) :
    Bypass r (intermediate r p h B) U ↔
      ∃ x ∈ B, x ∉ retained r p ∧ U = intermediate r p h (B.erase x) := by
  have hc (x) (hx : x ∈ B) : x ∉ retained r p ↔ (children B (jump r p h B) x).card = 1 := by
    rw [children_preserved r p h hp hb hr (mem_insert_of_mem hx)]
    simp [retained, ne_of_mem_of_not_mem hx hr]
  have he (x y) (hx : x ∈ B) (hy : children B (jump r p h B) x = {y}) :
      intermediate r p h (B.erase x) = ((insert r B).erase x,
        insert (jump r p h B x, y) ((arcs B (jump r p h B)).filter
          fun e => e.1 ≠ x ∧ e.2 ≠ x)) := by
    rw [intermediate, splice r p h hp hr hx hy,
      erase_insert_of_ne (ne_of_mem_of_not_mem hx hr).symm]
  have hs (x y) : (∀ v, (x, v) ∈ arcs B (jump r p h B) ↔ v = y) ↔
      children B (jump r p h B) x = {y} := by
    simp only [Finset.ext_iff, mem_arcs, children, mem_filter, mem_singleton]
  constructor
  · rintro ⟨x, hx, hxr, a, y, ha, hv, rfl⟩
    have hm := (mem_insert.mp hx).resolve_left hxr
    obtain rfl := (ha _).mp (mem_arcs.mpr ⟨hm, rfl⟩)
    have hh := (hs x y).mp hv
    exact ⟨x, hm, (hc x hm).mpr (card_eq_one.mpr ⟨y, hh⟩), (he x y hm hh).symm⟩
  · rintro ⟨x, hx, hn, rfl⟩
    obtain ⟨y, hh⟩ := card_eq_one.mp ((hc x hx).mp hn)
    exact ⟨x, mem_insert_of_mem hx, ne_of_mem_of_not_mem hx hr, jump r p h B x, y,
      fun u => by simp [intermediate, mem_arcs, hx, eq_comm], (hs x y).mpr hh, he x y hx hh⟩

/-- With rank strictly decreasing to each parent away from `r`, successive legal bypasses
from the original parent table give exactly the tables whose nonroot set excludes `r` and
contains every nonroot whose original child count is not one. -/
theorem reductions (hp : ∀ v, v ≠ r → h (p v) < h v) (T : Display V) :
    ReflTransGen (Bypass r) (univ, arcs (univ.erase r) p) T ↔
      ∃ B, r ∉ B ∧ retained r p ⊆ B ∧ T = intermediate r p h B := by
  have start : (univ, arcs (univ.erase r) p) = intermediate r p h (univ.erase r) := by
    simp [intermediate, jump_all]
  constructor
  · intro ht
    induction ht with
    | refl => exact ⟨_, notMem_erase _ _, filter_subset .., start⟩
    | tail _ hs ih =>
      obtain ⟨B, hr, hb, rfl⟩ := ih
      obtain ⟨x, hx, hn, rfl⟩ := (step_iff r p h hp hb hr _).mp hs
      exact ⟨B.erase x, fun e => hr (mem_of_mem_erase e), fun v hv => mem_erase.mpr
        ⟨fun e => hn (e ▸ hv), hb hv⟩, rfl⟩
  · rintro ⟨B, hr, hb, rfl⟩
    refine erase_induction r p (P := fun B => ReflTransGen _ _ (intermediate r p h B))
      (by rw [start]) (fun B hb hr x hx hn ih => ?_) hb hr
    exact ih.tail ((step_iff r p h hp hb hr _).mpr ⟨x, hx, hn, rfl⟩)

/-- If rank decreases to the parent of every nonroot, a display is reachable by unary
bypasses and admits no further bypass exactly when its vertices and arcs are those of the
intermediate table keeping the root and all nonroots of original child count other than one. -/
theorem terminal_iff (hp : ∀ v, v ≠ r → h (p v) < h v) (T : Display V) :
    (ReflTransGen (Bypass r) (univ, arcs (univ.erase r) p) T ∧ ¬∃ U, Bypass r T U) ↔
      T = intermediate r p h (retained r p) := by
  rw [reductions r p h hp]
  constructor
  · rintro ⟨⟨B, hr, hb, rfl⟩, hn⟩
    have eq : B = retained r p := by
      refine Subset.antisymm (fun v hv => ?_) hb
      by_contra he
      exact hn ⟨_, (step_iff r p h hp hb hr _).mpr ⟨v, hv, he, rfl⟩⟩
    rw [eq]
  · rintro rfl
    have hr : r ∉ retained r p := by simp [retained]
    refine ⟨⟨_, hr, Subset.rfl, rfl⟩, ?_⟩
    rintro ⟨U, hu⟩
    obtain ⟨x, hx, hn, _⟩ := (step_iff r p h hp Subset.rfl hr U).mp hu
    exact hn hx

/-- Suppress the unary nonroots after selecting one parent for each nonroot. -/
noncomputable def displayed (hd : G.IsAcyclic) (s : Switch G r) : Display V :=
  let p := parent G r s
  let B := retained r p
  (insert r B, arcs B (jump r p (level G hd) B))

/-- Every original leaf survives suppression, even if other vertices have become leaves. -/
theorem leaf_retained (hd : G.IsAcyclic) (s : Switch G r) (v : ↥G.leaves) :
    v.val ∈ (displayed r G hd s).1 := by
  by_cases hv : v.val = r
  · exact mem_insert.mpr (.inl hv)
  have he : children (univ.erase r) (parent G r s) v.val = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hu
    have h₃ := parent_adj G r s (mem_erase.mp h₁).1
    rw [h₂] at h₃
    exact Digraph.mem_leaves.mp v.property u h₃
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hv, mem_univ _⟩, by simp [he]⟩)

/-- The distinct displayed trees, identifying switchings with identical vertices and edges. -/
noncomputable def displays (hd : G.IsAcyclic) := univ.image (displayed r G hd)

/-- By `Finset.card_image_le` and `card_switch`, the number of displayed trees of a finite
acyclic graph reachable from `r` is at most the product of indegrees at vertices with
at least two parents. -/
theorem card_displays_le (hd : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v) :
    (displays r G hd).card ≤ switchBound G := by
  rw [← card_switch G r hd hr, ← card_univ]
  exact card_image_le

/-- A finite acyclic graph's displayed trees arise from precisely the final displays obtained
by bypassing one unary nonroot at a time until none remains. The starting arcs are the selected
incoming arcs, oriented from parent to child. -/
theorem mem_displays_iff (hd : G.IsAcyclic) (T : Display V) :
    T ∈ displays r G hd ↔ ∃ s : Switch G r,
      ReflTransGen (Bypass r) (univ, arcs (univ.erase r) (parent G r s)) T ∧
        ¬∃ U, Bypass r T U := by
  simp only [displays, mem_image, mem_univ, true_and]
  apply exists_congr
  intro s
  rw [terminal_iff r (parent G r s) (level G hd) (fun _ => parent_lt G r hd s), eq_comm]
  rfl

/-- Each member of the displayed-tree set has a retained root and defines a rooted tree on
its surviving vertices, including a possible singleton tree. -/
theorem displayed_rooted (hd : G.IsAcyclic) {T : Display V} (ht : T ∈ displays r G hd) :
    ∃ hr : r ∈ T.1, (Digraph.mk (fun u v : ↥T.1 => (u.val, v.val) ∈ T.2)).IsRootedTree ⟨r, hr⟩ := by
  obtain ⟨s, _, rfl⟩ := mem_image.mp ht
  let B := retained r (parent G r s)
  have h := jump_ranked r (parent G r s) (level G hd) (fun _ => parent_lt G r hd s)
    B (by simp [B, retained])
  exact ⟨mem_insert_self .., table_rooted r _ _ h⟩

end Cslib.Bioinformatics.Phylogenetics.Parsimony
