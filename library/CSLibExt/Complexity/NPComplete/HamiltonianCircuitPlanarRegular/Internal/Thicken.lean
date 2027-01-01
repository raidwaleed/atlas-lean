/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.EdgeGadget
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.EdgeGadgetHamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.TwoFactor

/-!
# Regular planar graphs from graphs with vertices of degree two and three

The input is the table of neighbours `N` of a bipartite graph in which every vertex has degree two
or three, and in which exactly one neighbour of every vertex of degree three, the first one of its
list, has degree two (`IsTable`). For `k = 4` and `k = 5` this module puts a small gadget, called a
piece, on every edge with an end of degree two (`IsTable.thick`). The new graph

* is regular of degree `k` (`IsTable.thick_ncard`);
* is planar if the old graph has three vertex orders (`IsTable.thick_isPlanar`);
* is Hamiltonian if and only if the old graph is (`IsTable.thick_isHamiltonian_iff`);
* has the table of neighbours `thickNbrs k N`, on the labels `IsTable.label`
  (`IsTable.mem_thickNbrs_label`).

There are three pieces: the octahedron without one vertex for `k = 4`, and the icosahedron without
one vertex, or without two edges of a triangle, for `k = 5`. A vertex is joined to `k - 2` vertices
of the piece on the edge to its first neighbour, and to two vertices of the piece on the edge to
its second neighbour if it has degree two. If this gives `3` at both ends of an edge, then the piece
only provides two of the three edges, and the old edge stays as the third.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

/-! ### The pieces -/

/- The number of vertices of a piece. -/
def size (k : ℕ) (f g : Bool) : ℕ := if k = 4 then 5 else if f = g then 12 else 11

/- The edges of a piece. -/
def edges (k : ℕ) (f g : Bool) : List (ℕ × ℕ) :=
  if k = 4 then [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] else
  if f = g then [(0, 1), (0, 2), (0, 9), (1, 2), (1, 7), (1, 8), (1, 9), (2, 3), (2, 7), (2, 11),
    (3, 4), (3, 6), (3, 7), (3, 11), (4, 5), (4, 6), (4, 10), (4, 11), (5, 6), (5, 8), (5, 9),
    (5, 10), (6, 7), (6, 8), (7, 8), (8, 9), (9, 10), (10, 11)] else
  [(0, 1), (0, 5), (0, 9), (0, 10), (1, 2), (1, 4), (1, 5), (1, 9), (2, 3), (2, 4), (2, 8), (2, 9),
    (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (5, 6), (6, 7), (7, 8), (7, 10), (8, 9),
    (8, 10), (9, 10)]

/- The vertices of a piece that are joined to the first end. -/
def left (k : ℕ) (f g : Bool) : List ℕ :=
  if k = 4 then [0, 1] else if f = g then [0, 10] else if f then [0, 5, 6] else [0, 5]

/- The vertices of a piece that are joined to the second end. -/
def right (k : ℕ) (f g : Bool) : List ℕ :=
  if k = 4 then [2, 4] else if f = g then [0, 11] else if f then [7, 10] else [6, 7, 10]

/- The piece as a gadget. -/
def piece (k : ℕ) (f g : Bool) : Gadget where
  size := size k f g
  adj i j := (i, j) ∈ edges k f g
  left i := i ∈ left k f g
  right i := i ∈ right k f g

/- The neighbours of a vertex inside its piece. -/
def inner (k : ℕ) (f g : Bool) (i : ℕ) : List ℕ :=
  (edges k f g).flatMap fun e =>
    (if e.1 = i then [e.2] else []) ++ if e.2 = i then [e.1] else []

/- Three vertex orders of the pieces. -/
private def ranks (k : ℕ) (f g : Bool) (l : Fin 3) (i : ℕ) : ℕ :=
  (if k = 4 then [[4, 0, 1, 2, 3], [0, 1, 4, 2, 3], [2, 4, 0, 3, 1]].getD l [] else
    if f = g then [[2, 4, 11, 10, 9, 8, 7, 6, 5, 3, 0, 1], [0, 2, 1, 4, 6, 7, 5, 3, 8, 9, 10, 11],
      [11, 10, 1, 2, 3, 5, 8, 9, 7, 6, 4, 0]].getD l [] else
    [[10, 9, 8, 3, 2, 1, 0, 4, 5, 7, 6], [0, 2, 4, 5, 3, 1, 10, 9, 6, 7, 8],
      [3, 5, 6, 8, 9, 10, 0, 1, 7, 4, 2]].getD l []).getD i 0

section Pieces

variable {k : ℕ} (hk : k = 4 ∨ k = 5) (f g : Bool)

include hk

private theorem piece_isOrdered : (piece k f g).IsOrdered (ranks k f g) := by
  have h : ∀ e ∈ edges k f g, ∀ i < size k f g, i = e.1 ∨ i = e.2 ∨
      ∃ l, max (ranks k f g l e.1) (ranks k f g l e.2) < ranks k f g l i := by
    rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide
  refine ⟨?_, fun i _ j _ hij m hm hi hj => ?_, ?_, ?_⟩
  · unfold piece
    dsimp only
    rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide
  · exact (((h _ hij m hm).resolve_left hi).resolve_left hj).imp fun _ => max_lt_iff.mp
  all_goals
    unfold piece
    dsimp only
    rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide

private theorem piece_path (i : ℕ) (hi : i + 1 < size k f g) : (i, i + 1) ∈ edges k f g := by
  revert i
  rcases hk with rfl | rfl <;> cases f <;> cases g <;>
    exact fun i hi => (by decide : ∀ i < 11, i + 1 < _ → (i, i + 1) ∈ _) i (by
      simp [size] at hi; omega) hi

private theorem piece_ends : 0 < size k f g ∧ 0 ∈ left k f g ∧ size k f g - 1 ∈ right k f g := by
  rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide

/- Every vertex of a piece gets `k` neighbours. -/
private theorem piece_degree (i : ℕ) (hi : i < size k f g) : (inner k f g i).Nodup ∧
    (∀ j, j ∈ inner k f g i ↔ i ≠ j ∧ j < size k f g ∧
      ((i, j) ∈ edges k f g ∨ (j, i) ∈ edges k f g)) ∧
    (if i ∈ left k f g then 1 else 0) + (if i ∈ right k f g then 1 else 0) +
      (inner k f g i).length = k := by
  have h₂ (j) : (i, j) ∈ edges k f g ∨ (j, i) ∈ edges k f g → i ≠ j ∧ j < size k f g := by
    have : ∀ e ∈ edges k f g, e.1 ≠ e.2 ∧ e.1 < size k f g ∧ e.2 < size k f g := by
      rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide
    rintro (h | h)
    exacts [⟨(this _ h).1, (this _ h).2.2⟩, ⟨(this _ h).1.symm, (this _ h).2.1⟩]
  refine ⟨?_, fun j => ?_, ?_⟩
  · clear h₂
    revert i
    rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide
  · have : j ∈ inner k f g i ↔ (i, j) ∈ edges k f g ∨ (j, i) ∈ edges k f g := by
      simp only [inner, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right,
        List.mem_singleton, Prod.exists]
      grind
    rw [this]
    exact ⟨fun h => ⟨(h₂ j h).1, (h₂ j h).2, h⟩, fun h => h.2.2⟩
  · clear h₂
    revert i
    rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide

private theorem piece_links : (left k f g).Nodup ∧ (right k f g).Nodup ∧
    (∀ i ∈ left k f g, i < size k f g) ∧ (∀ i ∈ right k f g, i < size k f g) := by
  rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide

/- An end gets `k - 2` new neighbours from the edge to its first neighbour, and two from another
edge; the edge itself counts if it stays. -/
private theorem piece_ends_degree :
    (left k f g).length + (if k = 5 ∧ f = true ∧ g = true then 1 else 0) =
      (if f then k - 2 else 2) ∧
    (right k f g).length + (if k = 5 ∧ f = true ∧ g = true then 1 else 0) =
      if g then k - 2 else 2 := by
  rcases hk with rfl | rfl <;> cases f <;> cases g <;> decide

end Pieces

/-! ### The graph -/

variable {α : Type} [DecidableEq α] {S : α → Prop} {N : α → List α} {color : α → Bool} {k : ℕ}

/- The table `N` lists the neighbours of the elements of `S` in a bipartite graph with the classes
`color`. Every vertex has degree two or three, and at a vertex of degree three the first neighbour,
and only this one, has degree two. -/
structure IsTable (S : α → Prop) (N : α → List α) (color : α → Bool) : Prop where
  symm : ∀ {u v}, S u → v ∈ N u → S v ∧ u ∈ N v
  color : ∀ {u v}, v ∈ N u → color v = !color u
  nodup : ∀ u, (N u).Nodup
  two_or_three : ∀ {u}, S u → (∃ a b, N u = [a, b]) ∨
    ∃ a b c, N u = [a, b, c] ∧ (N a).length = 2 ∧ (N b).length = 3 ∧ (N c).length = 3

/- The graph of a table. -/
def IsTable.graph (h : IsTable S N color) : SimpleGraph {v // S v} where
  Adj u v := v.1 ∈ N u.1
  symm := ⟨fun u _ h' => (h.symm u.2 h').2⟩
  loopless := ⟨fun _ h' => by simpa using h.color h'⟩

/- `v` is the first neighbour of `u`. -/
def isFirst (N : α → List α) (u v : α) : Bool := decide ((N u).take 1 = [v])

/- The edge from `u` to its neighbour `v` has an end of degree two. -/
def forced (N : α → List α) (u v : α) : Bool := decide ((N u).length = 2) || isFirst N u v

/- The edge from `u` to its neighbour `v` stays when the pieces are added. -/
def kept (k : ℕ) (N : α → List α) (u v : α) : Bool :=
  !forced N u v || decide (k = 5) && isFirst N u v && isFirst N v u

/- The neighbours that `u` gets from the edge to its neighbour `v`. A vertex of the graph has the
label `(u, u, 0)`, and `(u, v, i + 1)` is the vertex `i` of the piece for the edge from `u` to `v`,
where `u` is the end in the class `false`. -/
def link (k : ℕ) (N : α → List α) (color : α → Bool) (u v : α) : List (α × α × ℕ) :=
  (if kept k N u v then [(v, v, 0)] else []) ++ if forced N u v then
    if color u then (right k (isFirst N v u) (isFirst N u v)).map fun i => (v, u, i + 1)
    else (left k (isFirst N u v) (isFirst N v u)).map fun i => (u, v, i + 1) else []

/- The table of neighbours of the new graph. -/
def thickNbrs (k : ℕ) (N : α → List α) (color : α → Bool) (x : α × α × ℕ) : List (α × α × ℕ) :=
  let f := isFirst N x.1 x.2.1
  let g := isFirst N x.2.1 x.1
  if x.2.2 = 0 then (N x.1).flatMap (link k N color x.1) else
    (if x.2.2 - 1 ∈ left k f g then [(x.1, x.1, 0)] else []) ++
    (if x.2.2 - 1 ∈ right k f g then [(x.2.1, x.2.1, 0)] else []) ++
    (inner k f g (x.2.2 - 1)).map fun j => (x.1, x.2.1, j + 1)

/- The edges that get a piece, written from the class `false` to the class `true`. -/
def Slot (S : α → Prop) (N : α → List α) (color : α → Bool) : Type :=
  {e : α × α // S e.1 ∧ color e.1 = false ∧ e.2 ∈ N e.1 ∧ forced N e.1 e.2 = true}

namespace IsTable

private theorem forced_comm (h : IsTable S N color) {u v : α} (hu : S u) (hv : v ∈ N u) :
    forced N v u = forced N u v := by
  obtain ⟨hSv, hv'⟩ := h.symm hu hv
  have hd := h.nodup u
  have hd' := h.nodup v
  rcases h.two_or_three hu with ⟨a, b, e⟩ | ⟨a, b, c, e, ha, hb, hc⟩ <;>
    rcases h.two_or_three hSv with ⟨a', b', e'⟩ | ⟨a', b', c', e', ha', hb', hc'⟩ <;>
    rw [e] at hv hd <;> rw [e'] at hv' hd' <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons] at hv hv' hd hd' <;>
    simp only [forced, isFirst, e, e'] <;> grind

variable (h : IsTable S N color) (k)

/- The first end, the second end and the piece of a slot. -/
def fst (_ : IsTable S N color) (e : Slot S N color) : {v // S v} := ⟨e.1.1, e.2.1⟩
def snd (h : IsTable S N color) (e : Slot S N color) : {v // S v} :=
  ⟨e.1.2, (h.symm e.2.1 e.2.2.2.1).1⟩
def slotPiece (_ : IsTable S N color) (k : ℕ) (e : Slot S N color) : Gadget :=
  piece k (isFirst N e.1.1 e.1.2) (isFirst N e.1.2 e.1.1)

/- The edges that stay. -/
def rest : SimpleGraph {v // S v} where
  Adj u v := v.1 ∈ N u.1 ∧ kept k N u.1 v.1 = true
  symm := ⟨fun u v ⟨h₁, h₂⟩ => ⟨(h.symm u.2 h₁).2, by
    simp only [kept, h.forced_comm u.2 h₁] at h₂ ⊢
    revert h₂
    cases forced N u.1 v.1 <;> cases isFirst N u.1 v.1 <;> cases isFirst N v.1 u.1 <;> simp⟩⟩
  loopless := ⟨fun _ h' => by simpa using h.color h'.1⟩

/- The new graph. -/
def thick : SimpleGraph ({v // S v} ⊕ Σ e, Fin (h.slotPiece k e).size) :=
  addGadgets (h.rest k) h.fst h.snd (h.slotPiece k)

/- The label of a vertex of the new graph. -/
def label : ({v // S v} ⊕ Σ e, Fin (h.slotPiece k e).size) → α × α × ℕ :=
  Sum.elim (fun v => (v.1, v.1, 0)) fun x => (x.1.1.1, x.1.1.2, x.2 + 1)

theorem label_injective : Function.Injective (h.label k) := by
  rintro (u | ⟨⟨e, he⟩, i⟩) (v | ⟨⟨e', he'⟩, j⟩) hx <;>
    simp only [label, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hx
  · exact congrArg _ (Subtype.ext hx.1)
  · omega
  · omega
  · obtain rfl : e = e' := Prod.ext hx.1 hx.2.1
    obtain rfl : i = j := Fin.ext (by omega)
    rfl

private theorem slot_ne (e : Slot S N color) : h.fst e ≠ h.snd e := fun he => by
  have h₁ := h.color e.2.2.2.1
  rw [← show e.1.1 = e.1.2 from congrArg Subtype.val he] at h₁
  simp at h₁

private theorem slot_injective : Function.Injective fun e => s(h.fst e, h.snd e) := by
  intro e e' he
  have c := h.color e.2.2.2.1
  have c' := h.color e'.2.2.2.1
  have hc := e.2.2.1
  have hc' := e'.2.2.1
  simp only [fst, snd, Sym2.eq_iff, Subtype.mk.injEq] at he
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · rw [h₁, h₂, hc'] at c
    rw [h₁, c', hc'] at hc
    simp at hc

variable {k} (hk : k = 4 ∨ k = 5)

/- An edge with an end of degree two is one of the slots. -/
private theorem exists_slot {u v : {v // S v}} (huv : v.1 ∈ N u.1) (hf : forced N u.1 v.1 = true) :
    ∃ e, u = h.fst e ∧ v = h.snd e ∨ u = h.snd e ∧ v = h.fst e := by
  cases hc : color u.1 with
  | false => exact ⟨⟨(u.1, v.1), u.2, hc, huv, hf⟩, .inl ⟨rfl, rfl⟩⟩
  | true =>
    exact ⟨⟨(v.1, u.1), v.2, by simp [h.color huv, hc], (h.symm u.2 huv).2,
      by rw [h.forced_comm u.2 huv, hf]⟩, .inr ⟨rfl, rfl⟩⟩

include hk in
/- The new graph is planar if the old one has three vertex orders. -/
theorem thick_isPlanar [Finite {v // S v}] {r : Fin 3 → {v // S v} → ℕ}
    (hr : IsThreeOrder h.graph r) : (h.thick k).IsPlanar :=
  isPlanar_addGadgets hr (fun _ _ h' => h'.1) (fun e => e.2.2.2.1) h.slot_injective
    fun _ => ⟨_, piece_isOrdered hk _ _⟩

include hk in
/- The new graph is Hamiltonian if and only if the old one is. -/
theorem thick_isHamiltonian_iff [Fintype {v // S v}]
    [Fintype ({v // S v} ⊕ Σ e, Fin (h.slotPiece k e).size)]
    [DecidableEq ({v // S v} ⊕ Σ e, Fin (h.slotPiece k e).size)]
    (h3 : 3 ≤ Fintype.card {v // S v}) :
    (h.thick k).IsHamiltonian ↔ h.graph.IsHamiltonian := by
  classical
  rw [thick, isHamiltonian_addGadgets_iff h3 h.slot_injective h.slot_ne
    (fun _ => (piece_ends hk _ _).1) (fun _ => piece_path hk _ _) (fun _ => (piece_ends hk _ _).2.1)
    (fun _ => (piece_ends hk _ _).2.2),
    isHamiltonian_iff_exists_two_factor h3]
  constructor
  · rintro ⟨H, hc, h2, hst, hH⟩
    refine ⟨H, fun u v huv => ?_, hc, h2⟩
    rcases hH u v huv with h' | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [h'.1, e.2.2.2.1, (h.symm e.2.1 e.2.2.2.1).2]
  · rintro ⟨H, hle, hc, h2⟩
    -- a vertex of degree two uses both of its edges
    have two {u v : {v // S v}} (hu : (N u.1).length = 2) (hv : v.1 ∈ N u.1) : H.Adj u v := by
      have hs : Subtype.val '' H.neighborSet u ⊆ (N u.1).toFinset := by
        rintro _ ⟨w, hw, rfl⟩
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hle hw))
      have he := Set.eq_of_subset_of_ncard_le hs (by
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (h.nodup _), hu,
          Set.ncard_image_of_injective _ Subtype.val_injective, h2])
      obtain ⟨w, hw, hwv⟩ : v.1 ∈ Subtype.val '' H.neighborSet u := by
        rw [he]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hv)
      rwa [← Subtype.ext hwv]
    refine ⟨H, hc, h2, fun e => ?_, fun u v huv => ?_⟩
    · obtain ⟨⟨u, v⟩, hu, -, hv, hf⟩ := e
      obtain ⟨hSv, hvu⟩ := h.symm hu hv
      rcases h.two_or_three hu with ⟨a, b, e⟩ | ⟨a, b, c, e, ha, -⟩
      · exact two (u := ⟨u, hu⟩) (v := ⟨v, hSv⟩) (by simp [e]) hv
      · obtain rfl : a = v := by simpa [forced, isFirst, e] using hf
        exact (two (u := ⟨a, hSv⟩) (v := ⟨u, hu⟩) ha hvu).symm
    · cases hf : forced N u.1 v.1 with
      | false => exact .inl ⟨hle huv, by simp [kept, hf]⟩
      | true => exact .inr (h.exists_slot (hle huv) hf)

private theorem mem_link {u v : α} {x : α × α × ℕ} : x ∈ link k N color u v ↔
    x = (v, v, 0) ∧ kept k N u v = true ∨ forced N u v = true ∧
      (color u = true ∧ (∃ i ∈ right k (isFirst N v u) (isFirst N u v), x = (v, u, i + 1)) ∨
        color u = false ∧ ∃ i ∈ left k (isFirst N u v) (isFirst N v u), x = (u, v, i + 1)) := by
  cases hc : color u <;> cases hf : forced N u v <;> cases hK : kept k N u v <;>
    simp [link, hc, hf, hK, eq_comm]

include hk in
/- The table describes the new graph, and it lists only labels. -/
theorem mem_thickNbrs_label (x : {v // S v} ⊕ Σ e, Fin (h.slotPiece k e).size) (y : α × α × ℕ) :
    y ∈ thickNbrs k N color (h.label k x) ↔ ∃ z, h.label k z = y ∧ (h.thick k).Adj x z := by
  rcases x with u | ⟨e, i⟩
  · simp only [label, Sum.elim_inl, thickNbrs, ite_true, List.mem_flatMap, mem_link]
    constructor
    · rintro ⟨v, hv, ⟨rfl, hK⟩ | ⟨hf, ⟨hc, i, hi, rfl⟩ | ⟨hc, i, hi, rfl⟩⟩⟩
      · exact ⟨.inl ⟨v, (h.symm u.2 hv).1⟩, rfl, .base ⟨hv, hK⟩⟩
      · let e : Slot S N color := ⟨(v, u.1), (h.symm u.2 hv).1, by simp [h.color hv, hc],
          (h.symm u.2 hv).2, by rw [h.forced_comm u.2 hv, hf]⟩
        exact ⟨.inr ⟨e, i, (piece_links hk _ _).2.2.2 i hi⟩, rfl, .right rfl hi⟩
      · let e : Slot S N color := ⟨(u.1, v), u.2, hc, hv, hf⟩
        exact ⟨.inr ⟨e, i, (piece_links hk _ _).2.2.1 i hi⟩, rfl, .left rfl hi⟩
    · rintro ⟨z, rfl, hz⟩
      cases hz with
      | @base _ v h' => exact ⟨v, h'.1, .inl ⟨rfl, h'.2⟩⟩
      | @left _ e i hu h' =>
        subst hu
        exact ⟨e.1.2, e.2.2.2.1, .inr ⟨e.2.2.2.2, .inr ⟨e.2.2.1, i, h', rfl⟩⟩⟩
      | @right _ e i hu h' =>
        subst hu
        refine ⟨e.1.1, (h.symm e.2.1 e.2.2.2.1).2, .inr ⟨?_, .inl ⟨?_, i, h', rfl⟩⟩⟩
        · exact (h.forced_comm e.2.1 e.2.2.2.1).trans e.2.2.2.2
        · exact (h.color e.2.2.2.1).trans (by rw [e.2.2.1]; rfl)
  · have hi := (piece_degree hk (isFirst N e.1.1 e.1.2) (isFirst N e.1.2 e.1.1) i i.2).2.1
    simp only [label, Sum.elim_inr, thickNbrs, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_map]
    constructor
    · rintro ((⟨h', rfl⟩ | ⟨h', rfl⟩) | ⟨j, hj, rfl⟩)
      · exact ⟨.inl (h.fst e), rfl, .left' rfl h'⟩
      · exact ⟨.inl (h.snd e), rfl, .right' rfl h'⟩
      · obtain ⟨h₁, h₂, h₃⟩ := (hi j).mp hj
        exact ⟨.inr ⟨e, j, h₂⟩, rfl, .inner (fun he => h₁ (congrArg Fin.val he)) h₃⟩
    · rintro ⟨z, rfl, hz⟩
      cases hz with
      | left' hu h' => subst hu; exact .inl (.inl ⟨h', rfl⟩)
      | right' hu h' => subst hu; exact .inl (.inr ⟨h', rfl⟩)
      | @inner _ _ j hij h' =>
        exact .inr ⟨j, (hi j).mpr ⟨fun he => hij (Fin.ext he), j.2, h'⟩, rfl⟩

include hk in
/- The new graph is regular of degree `k`. -/
theorem thick_ncard (x : {v // S v} ⊕ Σ e, Fin (h.slotPiece k e).size) :
    ((h.thick k).neighborSet x).ncard = k := by
  have key : (thickNbrs k N color (h.label k x)).Nodup ∧
      (thickNbrs k N color (h.label k x)).length = k := by
    rcases x with ⟨u, hu⟩ | ⟨e, i⟩
    · simp only [label, Sum.elim_inl, thickNbrs, ite_true]
      have hl {v} (hv : v ∈ N u) : (link k N color u v).Nodup ∧ (link k N color u v).length =
          if forced N u v then if isFirst N u v then k - 2 else 2 else 1 := by
        have h₁ := piece_links hk (isFirst N u v) (isFirst N v u)
        have h₂ := piece_links hk (isFirst N v u) (isFirst N u v)
        have h₃ := piece_ends_degree hk (isFirst N u v) (isFirst N v u)
        have h₄ := piece_ends_degree hk (isFirst N v u) (isFirst N u v)
        have hi (a : α × α) : Function.Injective fun i : ℕ => (a.1, a.2, i + 1) := fun i j h => by
          simpa using h
        cases hf : forced N u v with
        | false => simp [link, kept, hf]
        | true =>
          have hK : kept k N u v =
              decide (k = 5 ∧ isFirst N u v = true ∧ isFirst N v u = true) := by
            simp [kept, hf, Bool.and_assoc]
          cases hc : color u
          · have hm := h₁.1.map (hi (u, v))
            simp only [link, hf, hK, hc, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false,
              List.length_append, List.length_map]
            rw [← h₃.1]
            constructor <;> split_ifs <;> simp [hm, add_comm]
          · have hm := h₂.2.1.map (hi (v, u))
            simp only [link, hf, hK, hc, decide_eq_true_eq, ite_true, List.length_append,
              List.length_map]
            rw [← h₄.2]
            constructor <;> split_ifs <;> simp_all [add_comm]
      have hdis {v w} (hv : v ∈ N u) (hw : w ∈ N u) (hvw : v ≠ w) :
          (link k N color u v).Disjoint (link k N color u w) := by
        have hvu : v ≠ u := by rintro rfl; simpa using h.color hv
        have hwu : w ≠ u := by rintro rfl; simpa using h.color hw
        intro x hx hx'
        rw [mem_link] at hx hx'
        grind
      constructor
      · refine List.nodup_flatMap.mpr ⟨fun v hv => (hl hv).1, ?_⟩
        exact (h.nodup u).imp_of_mem fun hv hw hvw => hdis hv hw hvw
      · have hd := h.nodup u
        rw [List.length_flatMap, List.map_congr_left fun v hv => (hl hv).2]
        rcases h.two_or_three hu with ⟨a, b, e⟩ | ⟨a, b, c, e, -⟩ <;> rw [e] at hd <;>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd <;>
          simp only [e, forced, isFirst] <;> rcases hk with rfl | rfl <;> simp_all
    · have hi := piece_degree hk (isFirst N e.1.1 e.1.2) (isFirst N e.1.2 e.1.1) i i.2
      have hne : e.1.1 ≠ e.1.2 := fun he => h.slot_ne e (Subtype.ext he)
      simp only [label, Sum.elim_inr, thickNbrs, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      constructor
      · have hm : ((inner k (isFirst N e.1.1 e.1.2) (isFirst N e.1.2 e.1.1) i).map
            fun j => (e.1.1, e.1.2, j + 1)).Nodup := hi.1.map fun a b h => by simpa using h
        split_ifs <;> simp [hm, hne]
      · refine Eq.trans ?_ hi.2.2
        split_ifs <;> simp <;> omega
  refine Eq.trans ?_ key.2
  rw [← List.toFinset_card_of_nodup key.1, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (h.label_injective k)]
  congr 1
  ext y
  simp only [Set.mem_image, List.coe_toFinset, Set.mem_ofPred_eq, h.mem_thickNbrs_label hk]
  exact exists_congr fun z => and_comm

end IsTable

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
