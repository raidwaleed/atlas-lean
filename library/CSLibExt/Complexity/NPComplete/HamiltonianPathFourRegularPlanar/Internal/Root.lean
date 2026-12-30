/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
public import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal.Star
import Mathlib.Data.List.Enum

/-!
# The expanded graph

Let `es` be the edge list of a nonempty simple cubic graph. The expanded graph has the edge list
`root es`. Its vertices are the darts of the cubic graph, that is, its edges with a direction, and
twelve new ones. Its edges are the old edges (`old`), the pairs of darts with the same start
(`triangles`), except for one such pair `a, b`, and the edges of a `gadget` between `a` and `b`
(`IsRoot`).

Its line graph has the edge list `linePairs (root es)`. It is 4-regular (`IsRoot.regular`), and it
is planar if the cubic graph is planar (`IsRoot.planar`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal

open ChromaticNumberLineGraphs (linePairs linePairs_adj linePairs_wellFormed)
open Cslib.Complexity.Karp (edgeGraph)

/-! ### Darts -/

/-- The list `es` is a well-formed edge list of a simple graph on `Fin n`, as in
`GraphColoring.WellFormed`. -/
abbrev Simple (n : ℕ) (es : List (ℕ × ℕ)) : Prop := GraphColoring.WellFormed (n, es, 0)

/-- The vertex at which the dart `d` starts: the darts `j` and `es.length + j` of the `j`-th edge
start at its first and at its second end. -/
def start (es : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  if d < es.length then (es.getD d (0, 0)).1 else (es.getD (d - es.length) (0, 0)).2

/-- The other dart of the same edge. -/
def op (es : List (ℕ × ℕ)) (d : ℕ) : ℕ := if d < es.length then es.length + d else d - es.length

variable {n : ℕ} {es : List (ℕ × ℕ)} {d d' : ℕ}

-- The other dart of a dart is a dart.
theorem op_lt (hd : d < 2 * es.length) : op es d < 2 * es.length := by
  unfold op
  split <;> omega

-- The other dart of the other dart of a dart `d` is `d`.
theorem op_op (hd : d < 2 * es.length) : op es (op es d) = d := by
  unfold op
  split_ifs <;> omega

private theorem dart_cases (hd : d < 2 * es.length) : ∃ (j : ℕ) (hj : j < es.length),
    (d = j ∧ start es d = es[j].1 ∧ start es (op es d) = es[j].2) ∨
      (d = es.length + j ∧ start es d = es[j].2 ∧ start es (op es d) = es[j].1) := by
  by_cases h : d < es.length
  · exact ⟨d, h, .inl (by simp [start, op, h])⟩
  · have h' : d - es.length < es.length := by omega
    exact ⟨_, h', .inr ⟨by omega, by simp [start, op, h, h']⟩⟩

private theorem edge_mem (hd : d < 2 * es.length) :
    (start es d, start es (op es d)) ∈ es ∨ (start es (op es d), start es d) ∈ es := by
  obtain ⟨j, hj, ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩⟩ := dart_cases hd <;> rw [h₁, h₂]
  exacts [.inl (List.getElem_mem hj), .inr (List.getElem_mem hj)]

section Simple

variable (hw : Simple n es)

include hw

-- In a simple graph on `Fin n`, every dart starts at a vertex below `n`.
theorem start_lt (hd : d < 2 * es.length) : start es d < n := by
  rcases edge_mem hd with h | h
  exacts [(hw.2 _ h).1, (hw.2 _ h).2.1]

-- In a simple graph, the two darts of an edge start at different vertices.
theorem start_op (hd : d < 2 * es.length) : start es (op es d) ≠ start es d := by
  rcases edge_mem hd with h | h
  exacts [(hw.2 _ h).2.2.1.symm, (hw.2 _ h).2.2.1]

/-- The start of the dart `d` as a vertex of the graph; a number that is no dart goes to `v₀`. -/
def vertex (v₀ : Fin n) (d : ℕ) : Fin n :=
  if h : d < 2 * es.length then ⟨start es d, start_lt hw h⟩ else v₀

variable {v₀ : Fin n}

-- The vertex of a dart is its start.
theorem vertex_lt (hd : d < 2 * es.length) : (vertex hw v₀ d : ℕ) = start es d := by
  simp [vertex, hd]

-- The vertex of a number that is no dart is `v₀`.
theorem vertex_ge (hd : 2 * es.length ≤ d) : vertex hw v₀ d = v₀ := by
  simp [vertex, hd.not_gt]

-- In a simple graph, two vertices are adjacent exactly when some dart starts at the first one and
-- its other dart at the second one.
theorem adj_iff {v w : Fin n} : (edgeGraph n es).Adj v w ↔
    ∃ d < 2 * es.length, start es d = v ∧ start es (op es d) = w := by
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩ <;> obtain ⟨j, hj, h⟩ := List.getElem_of_mem h
    · exact ⟨j, by omega, by simp [start, op, hj, h]⟩
    · exact ⟨es.length + j, by omega, by simp [start, op, hj, h]⟩
  · rintro ⟨d, hd, hv, hw'⟩
    have h := edge_mem hd
    have hne := start_op hw hd
    rw [hv, hw'] at h hne
    exact ⟨fun h => hne (congrArg Fin.val h).symm, h⟩

-- In a simple graph, a dart is determined by its start and the start of its other dart.
theorem dart_inj (hd : d < 2 * es.length) (hd' : d' < 2 * es.length)
    (h : start es d = start es d') (h' : start es (op es d) = start es (op es d')) : d = d' := by
  obtain ⟨i, hi, hi'⟩ := dart_cases hd
  obtain ⟨j, hj, hj'⟩ := dart_cases hd'
  have key (h₁ : es[i].1 = es[j].1) (h₂ : es[i].2 = es[j].2) : i = j :=
    hw.1.getElem_inj_iff.1 (Prod.ext h₁ h₂)
  have key' (h₁ : es[i].1 = es[j].2) (h₂ : es[i].2 = es[j].1) : False := by
    refine (hw.2 _ (List.getElem_mem hi)).2.2.2 ?_
    rw [h₁, h₂]
    exact List.getElem_mem hj
  rcases hi' with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> rcases hj' with ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ <;>
    rw [h₂, h₅] at h <;> rw [h₃, h₆] at h'
  · rw [h₁, h₄, key h h']
  · exact (key' h h').elim
  · exact (key' h' h).elim
  · rw [h₁, h₄, key h' h]

/-- The darts `u v i` are the three different darts that start at `v`. -/
def Darts (es : List (ℕ × ℕ)) (u : Fin n → Fin 3 → ℕ) : Prop :=
  ∀ v, Function.Injective (u v) ∧ ∀ d, d < 2 * es.length ∧ start es d = v ↔ ∃ i, u v i = d

-- In a simple cubic graph, the darts at each vertex can be numbered as in `Darts`.
open Classical in
theorem exists_darts (hr : (edgeGraph n es).IsRegularOfDegree 3) :
    ∃ u : Fin n → Fin 3 → ℕ, Darts es u := by
  suffices ∀ v : Fin n, ∃ u : Fin 3 → ℕ, Function.Injective u ∧
      ∀ d, d < 2 * es.length ∧ start es d = v ↔ ∃ i, u i = d by
    choose u hu using this
    exact ⟨u, hu⟩
  intro v
  let S := (Finset.range (2 * es.length)).filter (start es · = v)
  have mem {d} : d ∈ S ↔ d < 2 * es.length ∧ start es d = v := by simp [S]
  have hS : S.card = 3 := by
    rw [← hr v, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun d hd => ⟨start es (op es d), start_lt hw (op_lt (mem.1 hd).1)⟩)
      (fun d hd => ?_) (fun d hd d' hd' h => ?_) fun w hw' => ?_
    · rw [SimpleGraph.mem_neighborFinset, adj_iff hw]
      exact ⟨d, (mem.1 hd).1, (mem.1 hd).2, rfl⟩
    · exact dart_inj hw (mem.1 hd).1 (mem.1 hd').1 ((mem.1 hd).2.trans (mem.1 hd').2.symm)
        (congrArg Fin.val h)
    · obtain ⟨d, h₁, h₂, h₃⟩ := (adj_iff hw).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw')
      exact ⟨d, mem.2 ⟨h₁, h₂⟩, Fin.ext h₃⟩
  let e := (S.equivFinOfCardEq hS).symm
  refine ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun d => ?_⟩
  rw [← mem]
  exact ⟨fun h => ⟨e.symm ⟨d, h⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩

end Simple

/-! ### The root graph -/

/-- The pair of `d` and `d'` in increasing order. -/
def pair (d d' : ℕ) : ℕ × ℕ := (min d d', max d d')

-- A pair whose first entry is smaller is `pair` of its entries.
theorem pair_of_lt {e : ℕ × ℕ} (h : e.1 < e.2) : pair e.1 e.2 = e := by
  simp [pair, h.le]

-- The entries of `pair d d'` are `d` and `d'`, in this or in the other order.
theorem pair_ends (d d' : ℕ) : ((pair d d').1 = d ∧ (pair d d').2 = d') ∨
    ((pair d d').1 = d' ∧ (pair d d').2 = d) := by
  simp only [pair]
  omega

private theorem pair_sym2 (d d' : ℕ) : s((pair d d').1, (pair d d').2) = s(d, d') := by
  rcases le_total d d' with h | h <;> simp [pair, h, Sym2.eq_swap]

-- Two pairs `pair` are equal exactly when they have the same entries.
theorem pair_eq_pair {d₁ d₂ d₃ d₄ : ℕ} :
    pair d₁ d₂ = pair d₃ d₄ ↔ (d₁ = d₃ ∧ d₂ = d₄) ∨ (d₁ = d₄ ∧ d₂ = d₃) := by
  simp only [pair, Prod.mk.injEq]
  omega

/-- The edge between the two darts of the edge of the graph with the dart `d`. -/
def old (es : List (ℕ × ℕ)) (d : ℕ) : ℕ × ℕ := pair d (op es d)

private theorem old_op (hd : d < 2 * es.length) : old es (op es d) = old es d :=
  pair_eq_pair.2 (.inr ⟨rfl, op_op hd⟩)

-- The edges `old es d` are the pairs `(j, es.length + j)` with `j < es.length`.
theorem mem_old {e : ℕ × ℕ} : (∃ d < 2 * es.length, old es d = e) ↔
    e.1 < es.length ∧ e.2 = es.length + e.1 := by
  unfold old pair op
  constructor
  · rintro ⟨d, hd, rfl⟩
    dsimp only
    split_ifs <;> omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨e.1, by omega, ?_⟩
    rw [ite_eq_left h₁]
    ext <;> dsimp only <;> omega

/-- The pairs `(d, d')` of darts with `d < d'` and the same start. -/
def triangles (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  linePairs (es.map (fun e => (e.1, e.1)) ++ es.map (fun e => (e.2, e.2)))

-- A pair is in `triangles es` exactly when its entries are darts `d < d'` with the same start.
theorem mem_triangles {e : ℕ × ℕ} : e ∈ triangles es ↔
    e.1 < e.2 ∧ e.2 < 2 * es.length ∧ start es e.1 = start es e.2 := by
  obtain ⟨i, j⟩ := e
  have h (k) (hk : k < (es.map (fun e => (e.1, e.1)) ++ es.map (fun e => (e.2, e.2))).length) :
      (es.map (fun e => (e.1, e.1)) ++ es.map (fun e => (e.2, e.2)))[k] =
        (start es k, start es k) := by
    simp only [List.length_append, List.length_map] at hk
    rw [List.getElem_append]
    split <;> rename_i h <;> rw [List.length_map] at h
    · simp [start, h]
    · simp [start, h, show k - es.length < es.length by omega]
  have h' : (i, j) ∈ triangles es ↔ i < j ∧ ∃ (_ : i < 2 * es.length) (_ : j < 2 * es.length),
      start es i = start es j := by
    simp only [triangles, linePairs, List.mem_flatMap, List.exists_mem_zipIdx', h]
    simp only [List.length_append, List.length_map]
    grind
  rw [h']
  grind

-- Two different darts with the same start give a pair in `triangles es`.
theorem pair_mem_triangles (hd : d < 2 * es.length) (hd' : d' < 2 * es.length) (hne : d ≠ d')
    (h : start es d = start es d') : pair d d' ∈ triangles es := by
  rw [mem_triangles]
  rcases lt_or_gt_of_ne hne with h' | h'
  · simp [pair, h', h'.le, hd', h]
  · simp [pair, h', h'.le, hd, h]

/-- The edges of the path `a, g, g + 1, b`, of a block attached at `g` with the vertices
`g + 2, …, g + 6`, and of a block attached at `g + 1` with the vertices `g + 7, …, g + 11`. -/
def gadget (a b g : ℕ) : List (ℕ × ℕ) :=
  [(a, g), (g, g + 1), (b, g + 1),
    (g, g + 2), (g + 2, g + 3), (g + 2, g + 4), (g + 3, g + 5), (g + 3, g + 6), (g + 4, g + 5),
    (g + 4, g + 6), (g + 5, g + 6),
    (g + 1, g + 7), (g + 7, g + 8), (g + 7, g + 9), (g + 8, g + 10), (g + 8, g + 11),
    (g + 9, g + 10), (g + 9, g + 11), (g + 10, g + 11)]

-- Every edge of the gadget goes from `a`, `b` or a vertex from `g` on to a vertex from `g` on.
theorem gadget_ends {a b g : ℕ} :
    ∀ e ∈ gadget a b g, (e.1 = a ∨ e.1 = b ∨ g ≤ e.1) ∧ g ≤ e.2 := by
  simp only [gadget, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    true_or, or_true, true_and]
  omega

private theorem gadget_lt {a b g : ℕ} (ha : a < g) (hb : b < g) :
    ∀ e ∈ gadget a b g, e.1 < e.2 := by
  simp only [gadget, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  omega

-- If `a` and `b` are below `g`, then the gadget lists no edge twice.
theorem nodup_gadget {a b g : ℕ} (ha : a < g) (hb : b < g) : (gadget a b g).Nodup := by
  simp only [gadget, List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
    not_or, not_and, not_false_eq_true, List.nodup_nil, and_true]
  omega

/-- For the edge list `es` of a nonempty simple cubic graph, the edge list of the expanded graph:
the edges `old`, the pairs in `triangles` except the first one, and the gadget that replaces this
first pair. -/
def root (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range es.length).map (fun j => (j, es.length + j)) ++ (triangles es).drop 1 ++
    gadget ((triangles es).headD (0, 0)).1 ((triangles es).headD (0, 0)).2 (2 * es.length)

/-- The list `r` lists, each once, the edges of the expanded graph in which the gadget replaces the
pair `(a, b)` in `triangles es`. -/
structure IsRoot (es : List (ℕ × ℕ)) (a b : ℕ) (r : List (ℕ × ℕ)) : Prop where
  special : (a, b) ∈ triangles es
  nodup : r.Nodup
  mem : ∀ e, e ∈ r ↔ (∃ d < 2 * es.length, old es d = e) ∨
    (e ∈ triangles es ∧ e ≠ (a, b)) ∨ e ∈ gadget a b (2 * es.length)

-- If the graph is simple and has an edge, and its darts are numbered as in `Darts`, then `root es`
-- is such a list for some pair `(a, b)`.
theorem isRoot_root (hw : Simple n es) {u : Fin n → Fin 3 → ℕ} (hu : Darts es u)
    (hn : 0 < es.length) : ∃ a b, IsRoot es a b (root es) := by
  -- there is an edge of a triangle
  obtain ⟨a, b, l, hl⟩ : ∃ a b l, triangles es = (a, b) :: l := by
    have h (i) := ((hu ⟨_, start_lt hw (d := 0) (by omega)⟩).2 _).2 ⟨i, rfl⟩
    have := pair_mem_triangles (h 0).1 (h 1).1 ((hu _).1.ne (by decide))
      ((h 0).2.trans (h 1).2.symm)
    obtain ⟨⟨a, b⟩, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem this)
    exact ⟨a, b, l, hl⟩
  have hab : (a, b) ∈ triangles es := by simp [hl]
  obtain ⟨h₁, h₂, -⟩ := mem_triangles.1 hab
  have h₃ : (triangles es).headD (0, 0) = (a, b) := by simp [hl]
  have h₄ : (triangles es).drop 1 = l := by simp [hl]
  have ht : ((a, b) :: l).Nodup := hl ▸ (linePairs_wellFormed _ 0).1
  have mem_l {e} : e ∈ l ↔ e ∈ triangles es ∧ e ≠ (a, b) := by
    rw [hl]
    have := (List.nodup_cons.1 ht).1
    grind
  have mem_old' {e} : e ∈ (List.range es.length).map (fun j => (j, es.length + j)) ↔
      e.1 < es.length ∧ e.2 = es.length + e.1 := by
    simp only [List.mem_map, List.mem_range]
    grind
  refine ⟨a, b, hab, ?_, fun e => ?_⟩
  · rw [root, h₃, h₄]
    refine ((List.nodup_range.map fun i j h => (Prod.ext_iff.1 h).1).append ht.of_cons
      fun e he he' => ?_).append (nodup_gadget (h₁.trans h₂) h₂) fun e he he' => ?_
    · have h := mem_old'.1 he
      have := start_op hw (d := e.1) (by omega)
      rw [op, ite_eq_left h.1, ← h.2] at this
      exact this (mem_triangles.1 (mem_l.1 he').1).2.2.symm
    · have := (gadget_ends _ he').2
      rcases List.mem_append.1 he with he | he
      · have := mem_old'.1 he
        omega
      · have := (mem_triangles.1 (mem_l.1 he).1).2.1
        omega
  · rw [root, h₃, h₄, List.mem_append, List.mem_append, mem_l, mem_old', mem_old, or_assoc]

/-! ### The stars of the root graph -/

-- The numbers of the corners of a star with the darts `u i`. The first two new vertices of the
-- gadget are its corners `g` and `h`, in one of the two orders.
private def label (es : List (ℕ × ℕ)) (u : Fin 3 → ℕ) (f : Bool) : Corner → ℕ
  | .inn i => u i
  | .out i => op es (u i)
  | .g => 2 * es.length + if f then 1 else 0
  | .h => 2 * es.length + if f then 0 else 1
  | .p i => 2 * es.length + (if f then 7 else 2) + i
  | .q i => 2 * es.length + (if f then 2 else 7) + i

-- The edge `m` of this star, if the gadget replaces `tri s`.
private def edge (es : List (ℕ × ℕ)) (u : Fin 3 → ℕ) (f : Bool) (s : Fin 3) (m : Node) : Sym2 ℕ :=
  s(label es u f (ends s m).1, label es u f (ends s m).2)

private theorem common_iff {α : Type*} {x y z w : α} : (x = z ∨ x = w ∨ y = z ∨ y = w) ↔
    ∃ d, (x = d ∨ y = d) ∧ (z = d ∨ w = d) := by
  constructor
  · rintro (h | h | h | h)
    exacts [⟨x, .inl rfl, .inl h.symm⟩, ⟨x, .inl rfl, .inr h.symm⟩, ⟨y, .inr rfl, .inl h.symm⟩,
      ⟨y, .inr rfl, .inr h.symm⟩]
  · rintro ⟨d, rfl | rfl, rfl | rfl⟩ <;> simp

private theorem mem_edge {u : Fin 3 → ℕ} {f : Bool} {s : Fin 3} {m : Node} {x y : ℕ}
    (h : s(x, y) = edge es u f s m) : (x = d ∨ y = d) ↔
      ∃ c, ((ends s m).1 = c ∨ (ends s m).2 = c) ∧ label es u f c = d := by
  have h₁ : (x = d ∨ y = d) ↔ d ∈ s(x, y) := by rw [Sym2.mem_iff, eq_comm, @eq_comm _ y]
  rw [h₁, h, edge, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  · rintro ⟨c, rfl | rfl, rfl⟩
    exacts [.inl rfl, .inr rfl]

-- The gadget replaces the edge `tri s` in the star of `v₀`.
private def hole (v₀ : Fin n) (s : Fin 3) (v : Fin n) : Option (Fin 3) :=
  if v = v₀ then some s else none

private theorem low_ne_high : ∀ k, low k ≠ high k := by decide

private theorem low_high_inj : ∀ k s, (low k = low s ∧ high k = high s) ∨
    (low k = high s ∧ high k = low s) → k = s := by decide

private theorem exists_low_high : ∀ i j : Fin 3, i ≠ j →
    ∃ s, (low s = i ∧ high s = j) ∨ (low s = j ∧ high s = i) := by decide

private theorem ends_inj : ∀ o m m', Valid o m → Valid o m' →
    s((ends (o.getD 0) m).1, (ends (o.getD 0) m).2) =
      s((ends (o.getD 0) m').1, (ends (o.getD 0) m').2) → m = m' := by
  decide +kernel

-- The edges other than `ext k` do not leave the triangle and the gadget.
private theorem ends_inner : ∀ o m, Valid o m → (∀ k, m ≠ .ext k) →
    ∀ x, (ends (o.getD 0) m).1 = x ∨ (ends (o.getD 0) m).2 = x →
      (∃ k, x = .inn k) ∨ (o ≠ none ∧ ∀ k, x ≠ .out k) := by
  decide +kernel

-- The edges of the gadget are the edges `a, k, b, p i, q i` of its star.
private theorem gadget_edges {a b : ℕ} {u : Fin 3 → ℕ} {s : Fin 3} {f : Bool}
    (hl : u (low s) = if f then b else a) (hh : u (high s) = if f then a else b) {z : Sym2 ℕ} :
    (∃ e ∈ gadget a b (2 * es.length), s(e.1, e.2) = z) ↔
      ∃ m, ((∀ k, m ≠ .tri k) ∧ ∀ k, m ≠ .ext k) ∧ edge es u f s m = z := by
  obtain ⟨l, h, h'⟩ : ∃ l : List Node, (∀ m, m ∈ l ↔ (∀ k, m ≠ .tri k) ∧ ∀ k, m ≠ .ext k) ∧
      (gadget a b (2 * es.length)).map (fun e => s(e.1, e.2)) = l.map (edge es u f s) := by
    cases f
    · exact ⟨[.a, .k, .b, .p 0, .p 1, .p 2, .p 3, .p 4, .p 5, .p 6, .p 7,
        .q 0, .q 1, .q 2, .q 3, .q 4, .q 5, .q 6, .q 7], by decide,
        by simp [gadget, edge, ends, label, block, hl, hh]⟩
    · exact ⟨[.b, .k, .a, .q 0, .q 1, .q 2, .q 3, .q 4, .q 5, .q 6, .q 7,
        .p 0, .p 1, .p 2, .p 3, .p 4, .p 5, .p 6, .p 7], by decide,
        by simp [gadget, edge, ends, label, block, hl, hh, Sym2.eq_swap]⟩
  have : z ∈ (gadget a b (2 * es.length)).map (fun e => s(e.1, e.2)) ↔
      z ∈ l.map (edge es u f s) := by rw [h']
  simpa only [List.mem_map, h] using this

section Stars

variable {u : Fin n → Fin 3 → ℕ} (hu : Darts es u)

namespace Darts

include hu

-- The darts `u v i` are darts.
theorem lt (v i) : u v i < 2 * es.length := (((hu v).2 _).2 ⟨i, rfl⟩).1

private theorem start_eq (v i) : start es (u v i) = v := (((hu v).2 _).2 ⟨i, rfl⟩).2

private theorem vertex_eq (hw : Simple n es) (v₀ v i) : vertex hw v₀ (u v i) = v :=
  Fin.ext ((vertex_lt hw (hu.lt v i)).trans (hu.start_eq v i))

private theorem exists_eq (hw : Simple n es) (v₀ : Fin n) (hd : d < 2 * es.length) :
    ∃ i, u (vertex hw v₀ d) i = d :=
  ((hu _).2 d).1 ⟨hd, (vertex_lt hw hd).symm⟩

private theorem label_inj (hw : Simple n es) (v f) : Function.Injective (label es (u v) f) := by
  have h₁ (i) := hu.lt v i
  have h₂ (i) := op_lt (hu.lt v i)
  have h₃ (i j) : u v i ≠ op es (u v j) := fun h => by
    have := start_op hw (hu.lt v j)
    rw [← h, hu.start_eq, hu.start_eq] at this
    exact this rfl
  have h₄ {i j} (h : op es (u v i) = op es (u v j)) : i = j := by
    have := congrArg (op es) h
    rw [op_op (hu.lt v i), op_op (hu.lt v j)] at this
    exact (hu v).1 this
  intro x y h
  rcases x with i | i | _ | _ | i | i <;> rcases y with j | j | _ | _ | j | j <;>
    simp only [label] at h
  · rw [(hu v).1 h]
  · exact (h₃ i j h).elim
  · have := h₁ i; omega
  · have := h₁ i; omega
  · have := h₁ i; omega
  · have := h₁ i; omega
  · exact (h₃ j i h.symm).elim
  · rw [h₄ h]
  all_goals first
    | have := h₁ i; omega
    | have := h₂ i; omega
    | have := h₁ j; omega
    | have := h₂ j; omega
    | rfl
    | (cases f <;> simp at h <;> omega)
    | (cases f <;> simp at h <;> rw [Fin.ext (by omega : (i : ℕ) = j)])

end Darts

namespace IsRoot

variable {a b : ℕ} {r : List (ℕ × ℕ)} (hr : IsRoot es a b r)

include hr

-- Every pair in the list has a smaller first entry.
theorem lt_of_mem {e : ℕ × ℕ} (he : e ∈ r) : e.1 < e.2 := by
  obtain ⟨h₁, h₂, -⟩ := mem_triangles.1 hr.special
  rcases (hr.mem e).1 he with h | h | h
  · have := mem_old.1 h
    omega
  · exact (mem_triangles.1 h.1).1
  · exact gadget_lt (h₁.trans h₂) h₂ e h

private theorem eq_of_edge {c c' : Fin r.length} (h : s(r[c].1, r[c].2) = s(r[c'].1, r[c'].2)) :
    c = c' := by
  have h₁ := hr.lt_of_mem (List.getElem_mem c.2)
  have h₂ := hr.lt_of_mem (List.getElem_mem c'.2)
  suffices r[c] = r[c'] from Fin.ext (hr.nodup.getElem_inj_iff.1 this)
  rcases Sym2.eq_iff.1 h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Prod.ext h₃ h₄
  · simp only [Fin.getElem_fin] at h₃ h₄
    omega

variable (hw : Simple n es) (hu : Darts es u) {v₀ : Fin n} {s : Fin 3} {f : Bool}
  (hl : u v₀ (low s) = if f then b else a) (hh : u v₀ (high s) = if f then a else b)

omit hr in
include hl hh in
private theorem ends_eq : (u v₀ (low s) = a ∧ u v₀ (high s) = b) ∨
    (u v₀ (low s) = b ∧ u v₀ (high s) = a) := by
  cases f <;> simp_all

include hu hl hh

-- Every edge of a star is in the list.
private theorem exists_mem {v : Fin n} {m : Node} (h : Valid (hole v₀ s v) m) :
    ∃ e ∈ r, s(e.1, e.2) = edge es (u v) f ((hole v₀ s v).getD 0) m := by
  by_cases h₁ : ∃ k, m = .tri k
  · obtain ⟨k, rfl⟩ := h₁
    refine ⟨_, (hr.mem _).2 (.inr (.inl ⟨pair_mem_triangles (hu.lt v _) (hu.lt v _)
      ((hu v).1.ne (low_ne_high k)) ((hu.start_eq v _).trans (hu.start_eq v _).symm),
        fun h' => ?_⟩)), pair_sym2 _ _⟩
    -- the edge `a, b` is not an edge of the star
    have h₂ : (u v (low k) = u v₀ (low s) ∧ u v (high k) = u v₀ (high s)) ∨
        (u v (low k) = u v₀ (high s) ∧ u v (high k) = u v₀ (low s)) := by
      rw [← pair_of_lt (mem_triangles.1 hr.special).1, pair_eq_pair] at h'
      have := ends_eq hl hh
      grind
    obtain rfl : v = v₀ := by
      rcases h₂ with ⟨h₂, -⟩ | ⟨h₂, -⟩ <;>
        exact Fin.ext (by rw [← hu.start_eq v, h₂, hu.start_eq])
    have h₃ : k = s := low_high_inj k s <| h₂.imp
      (And.imp (@(hu v).1 _ _) (@(hu v).1 _ _)) (And.imp (@(hu v).1 _ _) (@(hu v).1 _ _))
    exact h (by simp [hole, h₃])
  by_cases h₂ : ∃ k, m = .ext k
  · obtain ⟨k, rfl⟩ := h₂
    exact ⟨_, (hr.mem _).2 (.inl ⟨_, hu.lt v k, rfl⟩), pair_sym2 _ _⟩
  have hv : v = v₀ := by
    by_contra hv
    cases m <;> simp_all [hole, Valid]
  subst hv
  obtain ⟨e, he, h'⟩ := (gadget_edges hl hh).2 ⟨m, ⟨not_exists.1 h₁, not_exists.1 h₂⟩, rfl⟩
  exact ⟨e, (hr.mem e).2 (.inr (.inr he)), by simpa [hole] using h'⟩

include hw

-- An edge of the list is in the star of the start of any of its darts.
private theorem exists_node {e : ℕ × ℕ} {d : ℕ} (he : e ∈ r) (hd : e.1 = d ∨ e.2 = d) :
    ∃ m, Valid (hole v₀ s (vertex hw v₀ d)) m ∧
      s(e.1, e.2) = edge es (u (vertex hw v₀ d)) f ((hole v₀ s (vertex hw v₀ d)).getD 0) m := by
  rcases (hr.mem e).1 he with ⟨d', hd', rfl⟩ | ⟨h₁, h₂⟩ | h₁
  · have h₁ : d < 2 * es.length ∧ old es d' = old es d := by
      have := pair_ends d' (op es d')
      obtain rfl | rfl : d = d' ∨ d = op es d' := by
        simp only [old] at hd
        omega
      exacts [⟨hd', rfl⟩, ⟨op_lt hd', (old_op hd').symm⟩]
    obtain ⟨k, hk⟩ := hu.exists_eq hw v₀ h₁.1
    refine ⟨.ext k, trivial, ?_⟩
    rw [h₁.2, old, pair_sym2]
    simp only [edge, ends, label, hk]
  · obtain ⟨h₃, h₄, h₅⟩ := mem_triangles.1 h₁
    have h₆ : vertex hw v₀ e.1 = vertex hw v₀ e.2 :=
      Fin.ext (by rw [vertex_lt hw (h₃.trans h₄), vertex_lt hw h₄, h₅])
    have h₇ : vertex hw v₀ e.1 = vertex hw v₀ d := by rcases hd with rfl | rfl <;> simp only [h₆]
    obtain ⟨k₁, hk₁⟩ := hu.exists_eq hw v₀ (h₃.trans h₄)
    obtain ⟨k₂, hk₂⟩ := hu.exists_eq hw v₀ h₄
    rw [← h₆] at hk₂
    rw [← h₇]
    obtain ⟨t, ht⟩ := exists_low_high k₁ k₂ (by rintro rfl; exact h₃.ne (hk₁.symm.trans hk₂))
    refine ⟨.tri t, fun h₈ => ?_, ?_⟩
    · by_cases hv : vertex hw v₀ e.1 = v₀
      · rw [hv] at h₈ hk₁ hk₂
        obtain rfl : s = t := by simpa [hole] using h₈
        have := ends_eq hl hh
        have := (mem_triangles.1 hr.special).1
        refine h₂ (Prod.ext ?_ ?_) <;> rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · simp [hole, hv] at h₈
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [edge, ends, label, hk₁, hk₂, Sym2.eq_swap]
  · have h₂ : vertex hw v₀ d = v₀ := by
      by_cases h₂ : d < 2 * es.length
      · have := gadget_ends e h₁
        have := ends_eq hl hh
        obtain rfl | rfl : u v₀ (low s) = d ∨ u v₀ (high s) = d := by omega
        exacts [hu.vertex_eq hw v₀ v₀ _, hu.vertex_eq hw v₀ v₀ _]
      · exact vertex_ge hw (not_lt.1 h₂)
    obtain ⟨m, h₃, h₄⟩ := (gadget_edges hl hh).1 ⟨e, h₁, rfl⟩
    rw [h₂, show hole v₀ s v₀ = some s from ite_eq_left rfl]
    refine ⟨m, ?_, h₄.symm⟩
    cases m <;> simp_all [Valid]

omit hr hl hh in
-- The edges other than `ext k` contain only darts that start at `v` and new vertices.
private theorem vertex_edge {v : Fin n} {m : Node} {d : ℕ} (hm : Valid (hole v₀ s v) m)
    (h : ∀ k, m ≠ .ext k) {x y : ℕ} (he : s(x, y) = edge es (u v) f ((hole v₀ s v).getD 0) m)
    (hd : x = d ∨ y = d) : vertex hw v₀ d = v := by
  obtain ⟨x, hx, rfl⟩ := (mem_edge he).1 hd
  rcases ends_inner _ _ hm h x hx with ⟨k, rfl⟩ | ⟨h₂, h₃⟩
  · exact hu.vertex_eq hw v₀ v k
  · have hv : v = v₀ := by
      by_contra hv
      exact h₂ (ite_eq_right hv)
    rcases x with k | k | _ | _ | k | k
    · exact hu.vertex_eq hw v₀ v k
    · exact absurd rfl (h₃ k)
    all_goals exact (vertex_ge hw (by simp only [label]; omega)).trans hv.symm

omit hr hl hh in
private theorem edge_inj {v : Fin n} {m m' : Node} (hm : Valid (hole v₀ s v) m)
    (hm' : Valid (hole v₀ s v) m') (h : edge es (u v) f ((hole v₀ s v).getD 0) m =
      edge es (u v) f ((hole v₀ s v).getD 0) m') : m = m' := by
  have inj := hu.label_inj hw v f
  refine ends_inj _ _ _ hm hm' (Sym2.eq_iff.2 ?_)
  exact (Sym2.eq_iff.1 h).imp (And.imp (@inj _ _) (@inj _ _)) (And.imp (@inj _ _) (@inj _ _))

private theorem stars : Stars (edgeGraph n es) (edgeGraph r.length (linePairs r))
    (fun v i => vertex hw v (op es (u v i))) (hole v₀ s) fun v m c =>
      Valid (hole v₀ s v) m ∧
        s(r[c].1, r[c].2) = edge es (u v) f ((hole v₀ s v).getD 0) m := by
  -- an edge that leaves the star of `v` is no other edge of a star
  have ne_ext {v v' m k} (hm : Valid (hole v₀ s v) m) (h₁ : ∀ k, m ≠ .ext k)
      (h : edge es (u v) f ((hole v₀ s v).getD 0) m =
        edge es (u v') f ((hole v₀ s v').getD 0) (.ext k)) : False := by
    have h₂ : vertex hw v₀ (u v' k) = v := vertex_edge hu hw hm h₁ h.symm (.inl rfl)
    have h₃ : vertex hw v₀ (op es (u v' k)) = v := vertex_edge hu hw hm h₁ h.symm (.inr rfl)
    refine start_op hw (hu.lt v' k) ?_
    rw [← vertex_lt hw (op_lt (hu.lt v' k)), h₃, ← h₂, vertex_lt hw (hu.lt v' k)]
  constructor
  · intro v k
    exact (adj_iff hw).2 ⟨u v k, hu.lt v k, hu.start_eq v k,
      (vertex_lt hw (op_lt (hu.lt v k))).symm⟩
  · exact fun v m c h => h.1
  · intro c
    obtain ⟨m, hm⟩ := hr.exists_node hu hw hl hh (List.getElem_mem c.2) (.inl rfl)
    exact ⟨_, m, hm⟩
  · intro v m hm
    obtain ⟨e, he, h⟩ := hr.exists_mem hu hl hh hm
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨c, hc⟩, hm, h⟩
  · rintro v k c ⟨-, h⟩
    have h₁ := op_lt (hu.lt v k)
    obtain ⟨k', hk'⟩ := hu.exists_eq hw v h₁
    refine ⟨k', ⟨trivial, ?_⟩, ?_⟩
    · rw [h]
      simp only [edge, ends, label, hk', op_op (hu.lt v k), Sym2.eq_swap]
    · simp only [hk', op_op (hu.lt v k)]
      exact Fin.ext ((vertex_lt hw (hu.lt v k)).trans (hu.start_eq v k))
  · exact fun v m c c' h h' => hr.eq_of_edge (h.2.trans h'.2.symm)
  · rintro v m v' m' c ⟨hm, h⟩ ⟨hm', h'⟩
    have he := h.symm.trans h'
    by_cases h₁ : ∃ k, m = .ext k <;> by_cases h₂ : ∃ k, m' = .ext k
    · obtain ⟨k, rfl⟩ := h₁
      obtain ⟨k', rfl⟩ := h₂
      rcases Sym2.eq_iff.1 he with ⟨h₃, -⟩ | ⟨h₃, h₄⟩
      · have h₃ : u v k = u v' k' := h₃
        obtain rfl : v = v' := by rw [← hu.vertex_eq hw v₀ v k, h₃, hu.vertex_eq]
        exact .inl ⟨rfl, by rw [(hu v).1 h₃]⟩
      · have h₃ : u v k = op es (u v' k') := h₃
        have h₄ : op es (u v k) = u v' k' := h₄
        refine .inr ⟨k, k', rfl, rfl, ?_, ?_⟩
        · simp only [h₄, hu.vertex_eq]
        · simp only [← h₃, hu.vertex_eq]
    · obtain ⟨k, rfl⟩ := h₁
      exact (ne_ext hm' (not_exists.1 h₂) he.symm).elim
    · obtain ⟨k, rfl⟩ := h₂
      exact (ne_ext hm (not_exists.1 h₁) he).elim
    · obtain rfl : v = v' := by
        rw [← vertex_edge hu hw hm (not_exists.1 h₁) h (.inl rfl)]
        exact vertex_edge hu hw hm' (not_exists.1 h₂) h' (.inl rfl)
      exact .inl ⟨rfl, edge_inj hu hw hm hm' he⟩
  · intro c c'
    rw [linePairs_adj, common_iff]
    constructor
    · rintro ⟨h₁, d, hd, hd'⟩
      obtain ⟨m, hm, h⟩ := hr.exists_node hu hw hl hh (List.getElem_mem c.2) hd
      obtain ⟨m', hm', h'⟩ := hr.exists_node hu hw hl hh (List.getElem_mem c'.2) hd'
      refine ⟨_, m, m', ⟨hm, h⟩, ⟨hm', h'⟩, ?_, hm, hm', ?_⟩
      · rintro rfl
        exact h₁ (hr.eq_of_edge (h.trans h'.symm))
      · obtain ⟨x, hx, h₂⟩ := (mem_edge h).1 hd
        obtain ⟨x', hx', h₃⟩ := (mem_edge h').1 hd'
        obtain rfl := hu.label_inj hw _ f (h₂.trans h₃.symm)
        exact common_iff.2 ⟨x, hx, hx'⟩
    · rintro ⟨v, m, m', ⟨hm, h⟩, ⟨hm', h'⟩, h₁, -, -, h₂⟩
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact h₁ (edge_inj hu hw hm hm' (h.symm.trans h'))
      · obtain ⟨x, hx, hx'⟩ := common_iff.1 h₂
        exact ⟨_, (mem_edge h).2 ⟨x, hx, rfl⟩, (mem_edge h').2 ⟨x, hx', rfl⟩⟩

omit hl hh in
-- The line graph is made of the stars of the vertices.
private theorem exists_stars : ∃ o Is, Stars (edgeGraph n es) (edgeGraph r.length (linePairs r))
    (fun v i => vertex hw v (op es (u v i))) o Is := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_triangles.1 hr.special
  obtain ⟨i, hi⟩ := ((hu ⟨_, start_lt hw h₂⟩).2 a).1 ⟨h₁.trans h₂, h₃⟩
  obtain ⟨j, hj⟩ := ((hu ⟨_, start_lt hw h₂⟩).2 b).1 ⟨h₂, rfl⟩
  obtain ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    exists_low_high i j (by rintro rfl; exact h₁.ne (hi.symm.trans hj))
  · exact ⟨_, _, hr.stars hu hw (f := false) hi hj⟩
  · exact ⟨_, _, hr.stars hu hw (f := true) hj hi⟩

end IsRoot

end Stars

-- The line graph of the expanded graph of a simple cubic graph is 4-regular.
open Classical in
theorem IsRoot.regular {a b : ℕ} {r : List (ℕ × ℕ)} (hr : IsRoot es a b r) (hw : Simple n es)
    (h : (edgeGraph n es).IsRegularOfDegree 3) :
    (edgeGraph r.length (linePairs r)).IsRegularOfDegree 4 := by
  obtain ⟨u, hu⟩ := exists_darts hw h
  obtain ⟨o, Is, hs⟩ := hr.exists_stars hu hw
  exact hs.regular

-- The line graph of the expanded graph of a simple cubic planar graph is planar.
open Classical in
theorem IsRoot.planar {a b : ℕ} {r : List (ℕ × ℕ)} (hr : IsRoot es a b r) (hw : Simple n es)
    (h : (edgeGraph n es).IsRegularOfDegree 3) (hp : (edgeGraph n es).IsPlanar) :
    (edgeGraph r.length (linePairs r)).IsPlanar := by
  obtain ⟨u, hu⟩ := exists_darts hw h
  obtain ⟨x, y, hv, -⟩ := SimpleGraph.VisibleOrder.of_planar h hp
  have val (v i) : (vertex hw v (op es (u v i)) : ℕ) = start es (op es (u v i)) :=
    vertex_lt hw (op_lt (hu.lt v i))
  have ht (v) : Function.Injective fun i => vertex hw v (op es (u v i)) := fun i j hij =>
    (hu v).1 (dart_inj hw (hu.lt v i) (hu.lt v j)
      ((hu.start_eq v i).trans (hu.start_eq v j).symm)
      ((val v i).symm.trans ((congrArg Fin.val hij).trans (val v j))))
  have ha (v w) : (edgeGraph n es).Adj v w ↔ ∃ i, vertex hw v (op es (u v i)) = w := by
    simp only [adj_iff hw, Fin.ext_iff, val]
    constructor
    · rintro ⟨d, h₁, h₂, h₃⟩
      obtain ⟨i, rfl⟩ := ((hu v).2 d).1 ⟨h₁, h₂⟩
      exact ⟨i, h₃⟩
    · rintro ⟨i, h₁⟩
      exact ⟨u v i, hu.lt v i, hu.start_eq v i, h₁⟩
  -- put the neighbors of every vertex into clockwise order
  obtain ⟨x', hv', hc⟩ := exists_centered hv ht ha
  choose σ hσ using fun v => exists_fan hv'.1 hv'.2.1 (ht v) (fun i => ((ha v _).2 ⟨i, rfl⟩).ne')
    (hc v).1 (hc v).2
  have hu' : Darts es fun v => u v ∘ σ v := fun v =>
    ⟨(hu v).1.comp (σ v).injective, fun d => by rw [(hu v).2, (σ v).surjective.exists]; rfl⟩
  obtain ⟨o, Is, hs⟩ := hr.exists_stars hu' hw
  exact hs.planar hv' hσ

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal
