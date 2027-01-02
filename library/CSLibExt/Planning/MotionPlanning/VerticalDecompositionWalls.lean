/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.PolygonalWorkspace
public import CSLibExt.Planning.MotionPlanning.VerticalCells

@[expose] public section

/-!
# Vertical decomposition: boundary and vertex walls

For a bounded polygonal workspace `W` (PolygonalWorkspace) in general position
(pairwise distinct vertex x-coordinates), the walls of LaValle's vertical
decomposition (Planning Algorithms, Sec. 6.2.2) are the nonempty maximal upward
and downward free extensions of the input vertices, stopping at the first
outer/hole boundary point. This module defines them index-free (`IsUpExt`,
`IsDownExt`), constructs them (`upExt`, `downExt` via `sSup`/`sInf`), and lists
them (`wallList`). The counting content proved here is the per-cycle edge
counts `length_cyclicEdgesAux`, `length_cyclicEdges` and
`map_length_cyclicEdges`, the edge and vertex counts `length_edges` and
`length_allVertices` (both n), the wall bounds `length_vertexWalls_le` (at
most two per vertex) and `length_wallList_le` (at most 2n) and, in general
position, the incidence bound `length_filter_incident_edges_le` (at most
two edges per vertex); the module also proves
existence and uniqueness of the extensions, endpoint and boundary facts,
disjointness of distinct walls, and, in general position, that the wall list
has no duplicates.
-/

namespace Cslib.Planning.MotionPlanning.VerticalDecomposition

open Set
open PolygonalWorkspace VerticalCells

/-! ## Boundary of a workspace -/

/-- DEFINITIONAL: all directed edges of `W`: the outer cycle, then each hole cycle. -/
def edges (W : Workspace) : List (plane × plane) :=
  cyclicEdges W.outer.vertices ++ (W.holes.map fun h => cyclicEdges h.vertices).flatten

/-- DEFINITIONAL: the workspace boundary: union of the closed edge segments of
the outer chain and of every hole chain. -/
def boundary (W : Workspace) : Set plane :=
  {p | ∃ e ∈ edges W, p ∈ segment ℝ e.1 e.2}

/-- Auxiliary cyclic edges preserve length. -/
theorem length_cyclicEdgesAux (first : plane) (vs : List plane) :
    (cyclicEdgesAux first vs).length = vs.length := by
  induction vs with
  | nil => simp [cyclicEdgesAux]
  | cons v tl ih => cases tl <;> simp_all [cyclicEdgesAux]

theorem length_cyclicEdges (vs : List plane) : (cyclicEdges vs).length = vs.length := by
  cases vs <;> simp [cyclicEdges, length_cyclicEdgesAux]

/-- Mapping edge-count over holes agrees with mapping vertex-count. -/
theorem map_length_cyclicEdges (l : List Poly) :
    List.map (List.length ∘ fun h => cyclicEdges h.vertices) l
      = List.map (List.length ∘ Poly.vertices) l :=
  List.map_congr_left fun h _ => length_cyclicEdges h.vertices

private theorem mem_edges_iff {W : Workspace} {e : plane × plane} : e ∈ edges W ↔
    e ∈ cyclicEdges W.outer.vertices ∨ ∃ h ∈ W.holes, e ∈ cyclicEdges h.vertices := by
  simp [edges]

private theorem mem_allVertices_iff {W : Workspace} {v : plane} : v ∈ W.allVertices ↔
    v ∈ W.outer.vertices ∨ ∃ h ∈ W.holes, v ∈ h.vertices := by
  simp [Workspace.allVertices]

/-- The number of directed edges equals the vertex count. -/
theorem length_edges (W : Workspace) : (edges W).length = W.vertexCount := by
  simp only [edges, Workspace.vertexCount, vertexCountOf, List.length_append,
    List.length_flatten, List.map_map, length_cyclicEdges, map_length_cyclicEdges]

theorem length_allVertices (W : Workspace) : W.allVertices.length = W.vertexCount := by
  simp [Workspace.allVertices, Workspace.vertexCount, vertexCountOf, List.length_flatten]

/-- Endpoints of auxiliary cyclic edges lie among the vertices. -/
theorem mem_cyclicEdgesAux_endpoints (first : plane) (vs : List plane) (e : plane × plane)
    (he : e ∈ cyclicEdgesAux first vs) : e.1 ∈ vs ∧ e.2 ∈ first :: vs := by
  induction vs with
  | nil => simp [cyclicEdgesAux] at he
  | cons v tl ih =>
    cases tl with
    | nil => simp_all [cyclicEdgesAux]
    | cons v₂ rest =>
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · have := ih he
        simp only [List.mem_cons] at this ⊢
        tauto

/-- Endpoints of a cyclic edge lie among the vertices. -/
theorem mem_cyclicEdges_endpoints (vs : List plane) (e : plane × plane)
    (he : e ∈ cyclicEdges vs) : e.1 ∈ vs ∧ e.2 ∈ vs := by
  cases vs with
  | nil => simp [cyclicEdges] at he
  | cons v rest => simpa using mem_cyclicEdgesAux_endpoints v (v :: rest) e he

theorem mem_allVertices_of_mem_edges {W : Workspace} {e : plane × plane}
    (he : e ∈ edges W) : e.1 ∈ W.allVertices ∧ e.2 ∈ W.allVertices := by
  simp only [mem_allVertices_iff]
  rcases mem_edges_iff.mp he with he | ⟨h, hh, he⟩
  · exact (mem_cyclicEdges_endpoints _ _ he).imp Or.inl Or.inl
  · exact (mem_cyclicEdges_endpoints _ _ he).imp (Or.inr ⟨h, hh, ·⟩) (Or.inr ⟨h, hh, ·⟩)

/-- First components of auxiliary cyclic edges recover the vertices. -/
theorem map_fst_cyclicEdgesAux (first : plane) (vs : List plane) :
    (cyclicEdgesAux first vs).map Prod.fst = vs := by
  induction vs with
  | nil => simp [cyclicEdgesAux]
  | cons v tl ih => cases tl <;> simp_all [cyclicEdgesAux]

/-- First components of cyclic edges recover the vertex list. -/
theorem map_fst_cyclicEdges (vs : List plane) :
    (cyclicEdges vs).map Prod.fst = vs := by
  cases vs <;> simp [cyclicEdges, map_fst_cyclicEdgesAux]

/-- An equality filter of a duplicate-free list has length at most one. -/
private theorem length_filter_eq_le_one_of_nodup {α : Type*}
    [DecidableEq α] {l : List α} (h : l.Nodup) (v : α) :
    (l.filter (fun u => u = v)).length ≤ 1 := by
  simpa only [List.filter_eq, List.length_replicate] using
    (List.nodup_iff_count_le_one.mp h v)

/-- An `∨`-filter length is bounded by the sum of the two filter lengths. -/
private theorem length_filter_or_le {α : Type*} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (l : List α) :
    (l.filter (fun a => p a ∨ q a)).length ≤
      (l.filter p).length + (l.filter q).length := by
  have h := congrArg Multiset.card
    (Multiset.filter_add_filter p q (l : Multiset α))
  simp only [Multiset.card_add, Multiset.filter_coe, Multiset.coe_card] at h
  omega

/-- For nonempty `vs`, second components of `cyclicEdgesAux` are the tail followed by `first`. -/
theorem map_snd_cyclicEdgesAux (first : plane) :
    ∀ vs : List plane, vs ≠ [] →
      (cyclicEdgesAux first vs).map Prod.snd = vs.tail ++ [first] := by
  intro vs
  induction vs with
  | nil => intro h; exact absurd rfl h
  | cons v vs ih =>
    cases vs with
    | nil => simp [cyclicEdgesAux]
    | cons w ws => simp [cyclicEdgesAux, ih]

/-- Hole-cycle edges lie among the workspace edges. -/
theorem mem_edges_of_mem_hole {W : Workspace} {h : Poly} {e : plane × plane}
    (hh : h ∈ W.holes) (he : e ∈ cyclicEdges h.vertices) : e ∈ edges W :=
  mem_edges_iff.mpr (Or.inr ⟨h, hh, he⟩)

theorem mem_boundary_of_mem_allVertices {W : Workspace} {v : plane}
    (hv : v ∈ W.allVertices) : v ∈ boundary W := by
  have key (vs : List plane) (hmem : v ∈ vs) (hsub : ∀ e ∈ cyclicEdges vs, e ∈ edges W) :
      v ∈ boundary W := by
    rw [← map_fst_cyclicEdges vs] at hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact ⟨e, hsub e he, left_mem_segment ℝ e.1 e.2⟩
  rcases mem_allVertices_iff.mp hv with hv | ⟨h, hh, hv⟩
  · exact key _ hv fun e he => mem_edges_iff.mpr (Or.inl he)
  · exact key _ hv fun e he => mem_edges_of_mem_hole hh he

/-- The boundary is the outer frontier plus the hole frontiers (via `Poly.boundary_eq`). -/
theorem boundary_eq (W : Workspace) :
    boundary W = frontier W.outer.region ∪ ⋃ h ∈ W.holes, frontier h.region := by
  ext p
  simp only [boundary, mem_edges_iff, Poly.boundary_eq, boundarySet, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_iUnion, or_and_right, exists_or, exists_prop]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨e, ⟨h, hh, he⟩, hp⟩
    exact ⟨h, hh, e, he, hp⟩
  · rintro ⟨h, hh, e, he, hp⟩
    exact ⟨e, ⟨h, hh, he⟩, hp⟩

/-- A hole region lies in the hole union. -/
theorem subset_holeUnion_of_mem {l : List Poly} {h : Poly} (hh : h ∈ l) :
    h.region ⊆ holeUnion l := by
  induction l with
  | nil => simp at hh
  | cons h' t ih =>
    rcases List.mem_cons.mp hh with rfl | hh
    · exact Set.subset_union_left
    · exact (ih hh).trans Set.subset_union_right

/-- The hole union is disjoint from the free space. -/
theorem disjoint_holeUnion_freeSpace (W : Workspace) :
    Disjoint (holeUnion W.holes) W.freeSpace :=
  Set.disjoint_sdiff_right

theorem disjoint_boundary_freeSpace (W : Workspace) : Disjoint (boundary W) W.freeSpace := by
  simp only [boundary_eq, Set.disjoint_union_left, Set.disjoint_iUnion_left]
  exact ⟨disjoint_interior_frontier.symm.mono_right Set.sdiff_subset, fun h hh =>
    (disjoint_holeUnion_freeSpace W).mono_left
      (h.closed_region.frontier_subset.trans (subset_holeUnion_of_mem hh))⟩

/-- Frontier of a hole union lies in the union of hole frontiers. -/
theorem frontier_holeUnion_subset (l : List Poly) :
    frontier (holeUnion l) ⊆ ⋃ h ∈ l, frontier h.region := by
  induction l with
  | nil => simp [holeUnion_nil]
  | cons h t ih =>
    intro x hx
    simp only [Set.mem_iUnion, List.mem_cons, exists_eq_or_imp, exists_prop] at ih ⊢
    exact (frontier_union_subset _ _ hx).imp (·.1) fun hx => by simpa using ih hx.2

theorem frontier_freeSpace_subset (W : Workspace) : frontier W.freeSpace ⊆ boundary W := by
  change frontier (interior W.outer.region \ holeUnion W.holes) ⊆ boundary W
  rw [boundary_eq, Set.sdiff_eq]
  refine (frontier_inter_subset _ _).trans (Set.union_subset_union ?_ ?_)
  · exact Set.inter_subset_left.trans frontier_interior_subset
  · rw [frontier_compl]
    exact Set.inter_subset_right.trans (frontier_holeUnion_subset _)

theorem isBounded_freeSpace (W : Workspace) : Bornology.IsBounded W.freeSpace :=
  W.outer.bounded.subset (Set.sdiff_subset.trans interior_subset)

/-! ## General-position consequences -/

theorem allVertices_nodup_of_gp {W : Workspace} (hGP : W.GeneralPosition) :
    W.allVertices.Nodup :=
  List.Nodup.of_map _ (List.nodup_iff_pairwise_ne.mpr hGP)

theorem eq_of_x_eq_of_gp {W : Workspace} (hGP : W.GeneralPosition) {v w : plane}
    (hv : v ∈ W.allVertices) (hw : w ∈ W.allVertices) (hx : v 0 = w 0) : v = w :=
  (List.nodup_map_iff_inj_on (allVertices_nodup_of_gp hGP)).mp
    (List.nodup_iff_pairwise_ne.mpr hGP) v hv w hw hx

/-- First-endpoint filter length over `cyclicEdges` matches the vertices. -/
private theorem length_filter_fst_cyclicEdges (vs : List plane)
    (v : plane) :
    ((cyclicEdges vs).filter (fun e => e.1 = v)).length =
      (vs.filter (fun u => u = v)).length := by
  simp only [← List.countP_eq_length_filter]
  conv_rhs => rw [← map_fst_cyclicEdges vs]
  exact (List.countP_map (p := fun u => decide (u = v)) (f := Prod.fst)).symm

/-- Second-endpoint filter length over `cyclicEdges` matches the vertices. -/
private theorem length_filter_snd_cyclicEdges (vs : List plane)
    (v : plane) :
    ((cyclicEdges vs).filter (fun e => e.2 = v)).length =
      (vs.filter (fun u => u = v)).length := by
  cases vs with
  | nil => simp [cyclicEdges]
  | cons v₀ vs' =>
    simp only [← List.countP_eq_length_filter]
    have hMap : ((cyclicEdges (v₀ :: vs')).map Prod.snd) = vs' ++ [v₀] :=
      map_snd_cyclicEdgesAux v₀ (v₀ :: vs') (List.cons_ne_nil _ _)
    have hCount : List.countP (fun e => e.2 = v) (cyclicEdges (v₀ :: vs')) =
        List.countP (fun u => u = v)
          ((cyclicEdges (v₀ :: vs')).map Prod.snd) :=
      (List.countP_map (p := fun u => decide (u = v)) (f := Prod.snd)).symm
    rw [hCount, hMap]
    exact (List.perm_append_singleton v₀ vs').countP_eq _

/-- At most two edges are incident to a vertex in general position. -/
theorem length_filter_incident_edges_le {W : Workspace}
    (hGP : W.GeneralPosition) (v : plane) :
    ((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).length ≤ 2 := by
  have hOr := length_filter_or_le (fun e : plane × plane => e.1 = v)
    (fun e => e.2 = v) (edges W)
  have h1 : ((W.allVertices).filter (fun u => u = v)).length ≤ 1 :=
    length_filter_eq_le_one_of_nodup (allVertices_nodup_of_gp hGP) v
  simp only [edges, Workspace.allVertices, List.filter_append,
    List.length_append, List.filter_flatten, List.length_flatten,
    List.map_map, Function.comp_def, length_filter_fst_cyclicEdges,
    length_filter_snd_cyclicEdges] at hOr h1 ⊢
  omega

/-- Under general position no edge is vertical. -/
theorem edge_x_ne_of_gp {W : Workspace} (hGP : W.GeneralPosition) {e : plane × plane}
    (he : e ∈ edges W) : e.1 0 ≠ e.2 0 := by
  intro hcon
  have hmem := mem_allVertices_of_mem_edges he
  have heq := eq_of_x_eq_of_gp hGP hmem.1 hmem.2 hcon
  rcases mem_edges_iff.mp he with he | ⟨h, -, he⟩
  · exact W.outer.simple.2.2.1 e he heq
  · exact h.simple.2.2.1 e he heq

/-! ## Maximal vertical free extensions (index-free specification) -/

/-- `s` is the maximal upward free extension of `v`: it starts at `v`, its
carrier lies in `F`, and its top endpoint is not in `F`. That the top
endpoint lies on the polygonal boundary is proved separately in
`IsUpExt.top_mem_boundary`. -/
def IsUpExt (W : Workspace) (v : plane) (s : VSeg) : Prop :=
  s.x = v 0 ∧ s.y₁ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
    (!₂[v 0, s.y₂] : plane) ∉ W.freeSpace

/-- `s` is the maximal downward free extension of `v`: it ends at `v`, its
carrier lies in `F`, and its bottom endpoint is not in `F`. That the bottom
endpoint lies on the polygonal boundary is proved separately in
`IsDownExt.bot_mem_boundary`. -/
def IsDownExt (W : Workspace) (v : plane) (s : VSeg) : Prop :=
  s.x = v 0 ∧ s.y₂ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
    (!₂[v 0, s.y₁] : plane) ∉ W.freeSpace

/-- The upward direction at `v` is not blocked: points just above `v` are free. -/
def UpFree (W : Workspace) (v : plane) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, v 1 < y → y < v 1 + ε → (!₂[v 0, y] : plane) ∈ W.freeSpace

/-- The downward direction at `v` is not blocked. -/
def DownFree (W : Workspace) (v : plane) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, v 1 - ε < y → y < v 1 → (!₂[v 0, y] : plane) ∈ W.freeSpace

/-- Supremum of the heights `y` above `v` whose open vertical interval from
`v` stays free. For the constructed extension `upExt`, the top endpoint
lies on the polygonal boundary by `isUpExt_upExt` and
`IsUpExt.top_mem_boundary`. -/
noncomputable def upTop (W : Workspace) (v : plane) : ℝ :=
  sSup {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y → (!₂[v 0, t] : plane) ∈ W.freeSpace}

/-- Infimum of the heights `y` below `v` whose open vertical interval to
`v` stays free. For the constructed extension `downExt`, the bottom
endpoint lies on the polygonal boundary by `isDownExt_downExt` and
`IsDownExt.bot_mem_boundary`. -/
noncomputable def downBot (W : Workspace) (v : plane) : ℝ :=
  sInf {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 → (!₂[v 0, t] : plane) ∈ W.freeSpace}

/-- Free points have y-coordinate below a uniform bound. -/
theorem free_ycoord_bound (W : Workspace) : ∃ R : ℝ, ∀ p ∈ W.freeSpace, p 1 < R := by
  obtain ⟨R, hR⟩ := (isBounded_freeSpace W).subset_ball (0 : plane)
  exact ⟨R, fun p hp => ((le_abs_self _).trans (PiLp.norm_apply_le p 1)).trans_lt
    (mem_ball_zero_iff.mp (hR hp))⟩

/-- Free points have y-coordinate above a uniform bound. -/
theorem free_ycoord_lower (W : Workspace) : ∃ R : ℝ, ∀ p ∈ W.freeSpace, R < p 1 := by
  obtain ⟨R, hR⟩ := (isBounded_freeSpace W).subset_ball (0 : plane)
  exact ⟨-R, fun p hp => (abs_lt.mp ((PiLp.norm_apply_le p 1).trans_lt
    (mem_ball_zero_iff.mp (hR hp)))).1⟩

/-- The upward free-height set is bounded above. -/
theorem upSet_bddAbove (W : Workspace) (v : plane) :
    BddAbove {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
      (!₂[v 0, t] : plane) ∈ W.freeSpace} := by
  obtain ⟨R, hR⟩ := free_ycoord_bound W
  refine ⟨2 * R - v 1, fun y ⟨hvy, hfree⟩ => ?_⟩
  have hlt := hR _ (hfree ((v 1 + y) / 2) (by linarith) (by linarith))
  simp at hlt
  linarith

/-- The downward free-height set is bounded below. -/
theorem downSet_bddBelow (W : Workspace) (v : plane) :
    BddBelow {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace} := by
  obtain ⟨R, hR⟩ := free_ycoord_lower W
  refine ⟨2 * R - v 1, fun y ⟨hvy, hfree⟩ => ?_⟩
  have hlt := hR _ (hfree ((y + v 1) / 2) (by linarith) (by linarith))
  simp at hlt
  linarith

/-- The upward free-height set is nonempty under `UpFree`. -/
theorem upSet_nonempty {W : Workspace} {v : plane} (h : UpFree W v) :
    {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
      (!₂[v 0, t] : plane) ∈ W.freeSpace}.Nonempty := by
  obtain ⟨ε, hε, hfree⟩ := h
  exact ⟨v 1 + ε / 2, by linarith, fun t ht1 ht2 => hfree t ht1 (by linarith)⟩

/-- The downward free-height set is nonempty under `DownFree`. -/
theorem downSet_nonempty {W : Workspace} {v : plane} (h : DownFree W v) :
    {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace}.Nonempty := by
  obtain ⟨ε, hε, hfree⟩ := h
  exact ⟨v 1 - ε / 2, by linarith, fun t ht1 ht2 => hfree t (by linarith) ht2⟩

theorem lt_upTop {W : Workspace} {v : plane} (h : UpFree W v) : v 1 < upTop W v := by
  obtain ⟨y, hy⟩ := upSet_nonempty h
  exact hy.1.trans_le (le_csSup (upSet_bddAbove W v) hy)

theorem downBot_lt {W : Workspace} {v : plane} (h : DownFree W v) : downBot W v < v 1 := by
  obtain ⟨y, hy⟩ := downSet_nonempty h
  exact (csInf_le (downSet_bddBelow W v) hy).trans_lt hy.1

/-- The upward extension from the point `v`; it is a decomposition wall when
`v ∈ W.allVertices`. -/
noncomputable def upExt (W : Workspace) (v : plane) (h : UpFree W v) : VSeg :=
  ⟨v 0, v 1, upTop W v, lt_upTop h⟩

/-- The downward extension from the point `v`; it is a decomposition wall
when `v ∈ W.allVertices`. -/
noncomputable def downExt (W : Workspace) (v : plane) (h : DownFree W v) : VSeg :=
  ⟨v 0, downBot W v, v 1, downBot_lt h⟩

private theorem carrier_subset_iff {s : VSeg} {F : Set plane} :
    s.carrier ⊆ F ↔ ∀ t, s.y₁ < t → t < s.y₂ → (!₂[s.x, t] : plane) ∈ F := by
  constructor
  · exact fun h t h₁ h₂ => h (by simpa [VSeg.carrier] using ⟨h₁, h₂⟩)
  · rintro h p ⟨hx, h₁, h₂⟩
    rw [mkPoint_eq_self p, hx]
    exact h _ h₁ h₂

/-- At a free point of a polygonal workspace, an open interval of heights around the point
on the same vertical line lies in free space. -/
private theorem exists_free_nhds {W : Workspace} {x y : ℝ}
    (h : (!₂[x, y] : plane) ∈ W.freeSpace) :
    ∃ l u, l < y ∧ y < u ∧ ∀ t, l < t → t < u → (!₂[x, t] : plane) ∈ W.freeSpace := by
  have hc : Continuous fun t : ℝ => (!₂[x, t] : plane) := by fun_prop
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((W.isOpen_freeSpace.preimage hc).mem_nhds h)
  exact ⟨l, u, hl, hu, fun t h₁ h₂ => hsub ⟨h₁, h₂⟩⟩

/-- The constructed upward extension is an up-extension. -/
theorem isUpExt_upExt {W : Workspace} {v : plane} (h : UpFree W v) :
    IsUpExt W v (upExt W v h) := by
  have hfree : ∀ t, v 1 < t → t < upTop W v → (!₂[v 0, t] : plane) ∈ W.freeSpace := by
    intro t h₁ h₂
    obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup (upSet_nonempty h) h₂
    exact hy.2 t h₁ hty
  refine ⟨rfl, rfl, carrier_subset_iff.mpr hfree, fun htop => ?_⟩
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_free_nhds htop
  exact hu.not_ge (le_csSup (upSet_bddAbove W v) ⟨(lt_upTop h).trans hu, fun t h₁ h₂ =>
    (lt_or_ge t (upTop W v)).elim (hfree t h₁) fun h₃ => hlu t (hl.trans_le h₃) h₂⟩)

/-- The constructed downward extension is a down-extension. -/
theorem isDownExt_downExt {W : Workspace} {v : plane} (h : DownFree W v) :
    IsDownExt W v (downExt W v h) := by
  have hfree : ∀ t, downBot W v < t → t < v 1 → (!₂[v 0, t] : plane) ∈ W.freeSpace := by
    intro t h₁ h₂
    obtain ⟨y, hy, hty⟩ := exists_lt_of_csInf_lt (downSet_nonempty h) h₁
    exact hy.2 t hty h₂
  refine ⟨rfl, rfl, carrier_subset_iff.mpr hfree, fun hbot => ?_⟩
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_free_nhds hbot
  exact hl.not_ge (csInf_le (downSet_bddBelow W v) ⟨hl.trans (downBot_lt h), fun t h₁ h₂ =>
    (lt_or_ge (downBot W v) t).elim (hfree t · h₂) fun h₃ => hlu t h₁ (h₃.trans_lt hu)⟩)

/-- Upward freeness is equivalent to the existence of an up-extension. -/
theorem upFree_iff {W : Workspace} {v : plane} : UpFree W v ↔ ∃ s, IsUpExt W v s := by
  refine ⟨fun h => ⟨upExt W v h, isUpExt_upExt h⟩, ?_⟩
  rintro ⟨s, hx, hy, hsub, -⟩
  rw [carrier_subset_iff, hx, hy] at hsub
  exact ⟨s.y₂ - v 1, by linarith [s.y₁_lt_y₂], fun t h₁ h₂ => hsub t h₁ (by linarith)⟩

/-- Downward freeness is equivalent to the existence of a down-extension. -/
theorem downFree_iff {W : Workspace} {v : plane} : DownFree W v ↔ ∃ s, IsDownExt W v s := by
  refine ⟨fun h => ⟨downExt W v h, isDownExt_downExt h⟩, ?_⟩
  rintro ⟨s, hx, hy, hsub, -⟩
  rw [carrier_subset_iff, hx, hy] at hsub
  exact ⟨v 1 - s.y₁, by linarith [s.y₁_lt_y₂], fun t h₁ h₂ => hsub t (by linarith) h₂⟩

/-- If the carrier of the vertical segment `t` lies in `F` and the point `(x, y)` on the
line `t.x = x` is not in `F`, then `y` is outside the open interval `(t.y₁, t.y₂)`. -/
private lemma le_y₁_or_y₂_le_of_carrier_subset {F : Set plane} {t : VSeg}
    (ht : t.carrier ⊆ F) {x y : ℝ} (hx : t.x = x) (hy : (!₂[x, y] : plane) ∉ F) :
    y ≤ t.y₁ ∨ t.y₂ ≤ y := by
  subst hx
  by_contra! h
  exact hy (carrier_subset_iff.mp ht y h.1 h.2)

/-- Up-extensions from the same point are unique. -/
theorem IsUpExt.unique {W : Workspace} {v : plane} {s t : VSeg}
    (hs : IsUpExt W v s) (ht : IsUpExt W v t) : s = t := by
  obtain ⟨hsx, hsy1, hssub, hstop⟩ := hs
  obtain ⟨htx, hty1, htsub, httop⟩ := ht
  have h2 : s.y₂ = t.y₂ := le_antisymm
    ((le_y₁_or_y₂_le_of_carrier_subset hssub hsx httop).resolve_left
      (not_le.mpr (by linarith [t.y₁_lt_y₂])))
    ((le_y₁_or_y₂_le_of_carrier_subset htsub htx hstop).resolve_left
      (not_le.mpr (by linarith [s.y₁_lt_y₂])))
  cases s
  cases t
  simp_all

/-- Down-extensions from the same point are unique. -/
theorem IsDownExt.unique {W : Workspace} {v : plane} {s t : VSeg}
    (hs : IsDownExt W v s) (ht : IsDownExt W v t) : s = t := by
  obtain ⟨hsx, hsy2, hssub, hsbot⟩ := hs
  obtain ⟨htx, hty2, htsub, htbot⟩ := ht
  have h1 : s.y₁ = t.y₁ := le_antisymm
    ((le_y₁_or_y₂_le_of_carrier_subset htsub htx hsbot).resolve_right
      (not_le.mpr (by linarith [s.y₁_lt_y₂])))
    ((le_y₁_or_y₂_le_of_carrier_subset hssub hsx htbot).resolve_right
      (not_le.mpr (by linarith [t.y₁_lt_y₂])))
  cases s
  cases t
  simp_all

/-- Maximality reading of the specification (uses `isOpen_freeSpace`). -/
theorem isUpExt_iff_maximal {W : Workspace} {v : plane} {s : VSeg} :
    IsUpExt W v s ↔ s.x = v 0 ∧ s.y₁ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
      ∀ s' : VSeg, s'.x = v 0 → s'.y₁ = v 1 → s'.carrier ⊆ W.freeSpace → s'.y₂ ≤ s.y₂ := by
  refine and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun hsub =>
    ⟨fun htop s' hx' hy' hsub' => (le_y₁_or_y₂_le_of_carrier_subset hsub' hx' htop).resolve_left
      (not_le.mpr (by linarith [s.y₁_lt_y₂])), fun hmax htop => ?_⟩
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_free_nhds htop
  rw [carrier_subset_iff, hx, hy] at hsub
  exact hu.not_ge (hmax ⟨v 0, v 1, u, by linarith [s.y₁_lt_y₂]⟩ rfl rfl
    (carrier_subset_iff.mpr fun t h₁ h₂ =>
      (lt_or_ge t s.y₂).elim (hsub t h₁) fun h₃ => hlu t (hl.trans_le h₃) h₂))

/-- A down-extension is exactly a maximal downward free segment ending at the point. -/
theorem isDownExt_iff_maximal {W : Workspace} {v : plane} {s : VSeg} :
    IsDownExt W v s ↔ s.x = v 0 ∧ s.y₂ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
      ∀ s' : VSeg, s'.x = v 0 → s'.y₂ = v 1 → s'.carrier ⊆ W.freeSpace → s.y₁ ≤ s'.y₁ := by
  refine and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun hsub =>
    ⟨fun hbot s' hx' hy' hsub' => (le_y₁_or_y₂_le_of_carrier_subset hsub' hx' hbot).resolve_right
      (not_le.mpr (by linarith [s.y₁_lt_y₂])), fun hmax hbot => ?_⟩
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_free_nhds hbot
  rw [carrier_subset_iff, hx, hy] at hsub
  exact hl.not_ge (hmax ⟨v 0, l, v 1, by linarith [s.y₁_lt_y₂]⟩ rfl rfl
    (carrier_subset_iff.mpr fun t h₁ h₂ =>
      (lt_or_ge s.y₁ t).elim (hsub t · h₂) fun h₃ => hlu t h₁ (h₃.trans_lt hu)))

/-- If the open carrier of a nondegenerate vertical segment lies in the workspace's free space,
then any point of the closed segment outside free space lies on the workspace boundary. -/
private theorem mem_boundary_of_mem_Icc {W : Workspace} {s : VSeg}
    (hsub : s.carrier ⊆ W.freeSpace) {y : ℝ} (hy : y ∈ Set.Icc s.y₁ s.y₂)
    (hn : (!₂[s.x, y] : plane) ∉ W.freeSpace) : (!₂[s.x, y] : plane) ∈ boundary W := by
  apply frontier_freeSpace_subset
  rw [W.isOpen_freeSpace.frontier_eq]
  rw [← closure_Ioo s.y₁_lt_y₂.ne] at hy
  exact ⟨map_mem_closure (f := fun t : ℝ => (!₂[s.x, t] : plane)) (by fun_prop) hy
    fun t ht => carrier_subset_iff.mp hsub t ht.1 ht.2, hn⟩

/-- The top endpoint of an up-extension lies on the boundary. -/
theorem IsUpExt.top_mem_boundary {W : Workspace} {v : plane} {s : VSeg}
    (h : IsUpExt W v s) : (!₂[v 0, s.y₂] : plane) ∈ boundary W := by
  obtain ⟨hx, -, hsub, htop⟩ := h
  rw [← hx] at htop ⊢
  exact mem_boundary_of_mem_Icc hsub (Set.right_mem_Icc.mpr s.y₁_lt_y₂.le) htop

/-- The bottom endpoint of a down-extension lies on the boundary. -/
theorem IsDownExt.bot_mem_boundary {W : Workspace} {v : plane} {s : VSeg}
    (h : IsDownExt W v s) : (!₂[v 0, s.y₁] : plane) ∈ boundary W := by
  obtain ⟨hx, -, hsub, hbot⟩ := h
  rw [← hx] at hbot ⊢
  exact mem_boundary_of_mem_Icc hsub (Set.left_mem_Icc.mpr s.y₁_lt_y₂.le) hbot

/-- In general position, a boundary point `(v 0, y)` on the vertical line through a
vertex `v`, with `y ≠ v 1`, lies in the open segment of some edge. -/
private lemma exists_mem_openSegment_of_mem_boundary {W : Workspace}
    (hGP : W.GeneralPosition) {v : plane} (hv : v ∈ W.allVertices) {y : ℝ} (hy : y ≠ v 1)
    (hmem : (!₂[v 0, y] : plane) ∈ boundary W) :
    ∃ e ∈ edges W, (!₂[v 0, y] : plane) ∈ openSegment ℝ e.1 e.2 := by
  obtain ⟨e, he, hseg⟩ := hmem
  have hne : ∀ w ∈ W.allVertices, (!₂[v 0, y] : plane) ≠ w := by
    rintro w hw rfl
    have hwv : (!₂[v 0, y] : plane) = v := eq_of_x_eq_of_gp hGP hw hv (by simp)
    exact hy (by simpa using congrArg (fun p : plane => p 1) hwv)
  obtain ⟨hv₁, hv₂⟩ := mem_allVertices_of_mem_edges he
  exact ⟨e, he, mem_openSegment_of_ne_left_right (hne e.1 hv₁).symm (hne e.2 hv₂).symm hseg⟩

/-- Under GP the terminal hit of an upward vertex wall lies in an edge's relative interior. -/
theorem IsUpExt.top_mem_openSegment {W : Workspace} (hGP : W.GeneralPosition)
    {v : plane} (hv : v ∈ W.allVertices) {s : VSeg} (h : IsUpExt W v s) :
    ∃ e ∈ edges W, (!₂[v 0, s.y₂] : plane) ∈ openSegment ℝ e.1 e.2 := by
  have hy : s.y₂ ≠ v 1 := by
    rw [← h.2.1]
    exact s.y₁_lt_y₂.ne'
  exact exists_mem_openSegment_of_mem_boundary hGP hv hy h.top_mem_boundary

/-- In general position, the bottom endpoint of a down-extension from a vertex
lies in the interior of an edge. -/
theorem IsDownExt.bot_mem_openSegment {W : Workspace} (hGP : W.GeneralPosition)
    {v : plane} (hv : v ∈ W.allVertices) {s : VSeg} (h : IsDownExt W v s) :
    ∃ e ∈ edges W, (!₂[v 0, s.y₁] : plane) ∈ openSegment ℝ e.1 e.2 := by
  have hy : s.y₁ ≠ v 1 := by
    rw [← h.2.1]
    exact s.y₁_lt_y₂.ne
  exact exists_mem_openSegment_of_mem_boundary hGP hv hy h.bot_mem_boundary

/-! ## The wall set and its list -/

/-- Index-free wall specification: maximal up/down extensions of input vertices. -/
def wallSet (W : Workspace) : Set VSeg :=
  {s | ∃ v ∈ W.allVertices, IsUpExt W v s ∨ IsDownExt W v s}

open scoped Classical in
/-- The (at most two) extensions from the point `v`, up then down; blocked
directions give none. For `v ∈ W.allVertices` these are the walls at that
vertex. -/
noncomputable def vertexWalls (W : Workspace) (v : plane) : List VSeg :=
  (if h : UpFree W v then [upExt W v h] else []) ++
    (if h : DownFree W v then [downExt W v h] else [])

/-- All walls, vertex by vertex in `allVertices` order. -/
noncomputable def wallList (W : Workspace) : List VSeg :=
  W.allVertices.flatMap (vertexWalls W)

/-- Membership in the extensions from one point, without `dite`. -/
theorem mem_vertexWalls {W : Workspace} {v : plane} {s : VSeg} :
    s ∈ vertexWalls W v ↔ (∃ h : UpFree W v, s = upExt W v h) ∨
      (∃ h : DownFree W v, s = downExt W v h) := by
  rw [vertexWalls, List.mem_append]
  apply or_congr <;> split <;> simp [*]

/-- Extensions from `v` lie on the vertical line through `v`. -/
theorem vertexWalls_mem_x {W : Workspace} {v : plane} {s : VSeg}
    (hmem : s ∈ vertexWalls W v) : s.x = v 0 := by
  rw [mem_vertexWalls] at hmem
  rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rfl

/-- Membership in the wall list is membership in the wall set. -/
theorem mem_wallList_iff {W : Workspace} {s : VSeg} : s ∈ wallList W ↔ s ∈ wallSet W := by
  simp only [wallList, List.mem_flatMap, wallSet, Set.mem_ofPred_eq, mem_vertexWalls]
  refine exists_congr fun v => and_congr_right fun _ => or_congr ⟨?_, fun h => ?_⟩ ⟨?_, fun h => ?_⟩
  · rintro ⟨h, rfl⟩
    exact isUpExt_upExt h
  · have hu := upFree_iff.mpr ⟨s, h⟩
    exact ⟨hu, h.unique (isUpExt_upExt hu)⟩
  · rintro ⟨h, rfl⟩
    exact isDownExt_downExt h
  · have hd := downFree_iff.mpr ⟨s, h⟩
    exact ⟨hd, h.unique (isDownExt_downExt hd)⟩

theorem length_vertexWalls_le (W : Workspace) (v : plane) : (vertexWalls W v).length ≤ 2 := by
  unfold vertexWalls
  split <;> split <;> simp

/-- The wall list has at most twice as many walls as vertices. -/
theorem length_wallList_le (W : Workspace) : (wallList W).length ≤ 2 * W.vertexCount := by
  rw [wallList, List.length_flatMap, ← length_allVertices, mul_comm, ← smul_eq_mul]
  simpa using List.sum_le_length_nsmul (W.allVertices.map fun v => (vertexWalls W v).length) 2
    (by simpa using fun v _ => length_vertexWalls_le W v)

/-- In general position, the wall list has no duplicates. -/
theorem wallList_nodup {W : Workspace} (hGP : W.GeneralPosition) : (wallList W).Nodup := by
  rw [wallList, List.nodup_flatMap]
  constructor
  · intro v _
    have hne (hu : UpFree W v) (hd : DownFree W v) : upExt W v hu ≠ downExt W v hd :=
      fun heq => (downBot_lt hd).ne' (congrArg VSeg.y₁ heq)
    unfold vertexWalls
    split <;> split <;> simp [hne]
  · apply (allVertices_nodup_of_gp hGP).pairwise_of_forall_ne
    intro a ha b hb hab s hsa hsb
    refine hab (eq_of_x_eq_of_gp hGP ha hb ?_)
    exact (vertexWalls_mem_x hsa).symm.trans (vertexWalls_mem_x hsb)

/-- Wall carriers lie in free space. -/
theorem wallSet_carrier_subset {W : Workspace} {s : VSeg} (hs : s ∈ wallSet W) :
    s.carrier ⊆ W.freeSpace := by
  obtain ⟨v, -, h | h⟩ := hs <;> exact h.2.2.1

/-- Both endpoints of a wall's open carrier lie outside free space. -/
theorem wallSet_endpoints_not_mem {W : Workspace} {s : VSeg} (hs : s ∈ wallSet W) :
    (!₂[s.x, s.y₁] : plane) ∉ W.freeSpace ∧ (!₂[s.x, s.y₂] : plane) ∉ W.freeSpace := by
  obtain ⟨v, hv, h⟩ := hs
  have hvF : (!₂[v 0, v 1] : plane) ∉ W.freeSpace := by
    rw [← mkPoint_eq_self v]
    exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) (mem_boundary_of_mem_allVertices hv)
  rcases h with ⟨hx, hy, -, h⟩ | ⟨hx, hy, -, h⟩ <;> rw [hx, hy]
  exacts [⟨hvF, h⟩, ⟨h, hvF⟩]

/-- Distinct walls are disjoint. -/
theorem wallSet_disjoint {W : Workspace} {s t : VSeg}
    (hs : s ∈ wallSet W) (ht : t ∈ wallSet W) (hne : s ≠ t) :
    Disjoint s.carrier t.carrier := by
  refine Set.disjoint_left.mpr fun p ⟨hsx, hs1, hs2⟩ ⟨htx, ht1, ht2⟩ => hne ?_
  have hx : s.x = t.x := hsx.symm.trans htx
  have hS {y : ℝ} := le_y₁_or_y₂_le_of_carrier_subset (y := y) (wallSet_carrier_subset hs) hx
  have hT {y : ℝ} := le_y₁_or_y₂_le_of_carrier_subset (y := y) (wallSet_carrier_subset ht) hx.symm
  obtain ⟨hsbot, hstop⟩ := wallSet_endpoints_not_mem hs
  obtain ⟨htbot, httop⟩ := wallSet_endpoints_not_mem ht
  have hst := (hs1.trans ht2).not_ge
  have hts := (ht1.trans hs2).not_ge
  have hy1 : s.y₁ = t.y₁ := le_antisymm
    ((hT hsbot).resolve_right hst) ((hS htbot).resolve_right hts)
  have hy2 : s.y₂ = t.y₂ := le_antisymm
    ((hS httop).resolve_left hst) ((hT hstop).resolve_left hts)
  cases s
  cases t
  simp_all

end Cslib.Planning.MotionPlanning.VerticalDecomposition
