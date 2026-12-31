/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Configurations
public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeqLemmas
public import MathlibExt.Combinatorics.SimpleGraph.Berge.SkewPartition
import Mathlib.Tactic.FinCases

/-! # Berge graphs that contain a rook

The rook graph has the nine cells of a three by three board, adjacent along rows and columns. It is
the line graph of `K₃,₃`. Let a finite Berge graph contain an induced copy of it. Replace the cells
by disjoint sets of vertices, as large as possible, with the same adjacency between different sets.
Then the neighbours of any other vertex on the board lie in one row or column, or this holds in the
complement.

A rook bridge is an induced path outside a rook that joins two rows, or a row and a column, in the
way described in `HasRookBridge`. If there is none in the graph and none in its complement,
connected sets of vertices of the first kind also have all their attachments in one row or column.
This gives a loose skew partition, and hence a balanced one, unless the graph is the rook graph
(`IsBerge.rook_or_skew`).

A graph that contains a rook with a rook bridge also contains a nondegenerate line graph of a
bipartite subdivided tetrahedron (`HasRookBridge.properTetra`). Together these results give 5.4 of
the reference. There it is deduced from a theorem on larger line graphs, while the proof here stays
with the board.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (1.3(2), 4.2 and 5.4)][chudnovsky2006strong]
-/

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

/-- **Rook graph on nine numbers.** The cells `0, …, 8` of a three by three board, numbered row by
row, are adjacent when they lie in the same row or in the same column. This is the graph
`rookGraph 3 3`, whose vertices are pairs of a row and a column, with the pairs numbered. -/
@[expose] public def rookGrid : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/- **Rook bridge.** The graph contains an induced rook graph and an induced path `p 0, …, p k` of
length `k ≥ 1` outside it, with one of two patterns of edges between them. For odd `k`, these edges
join `p 0` to the first row and `p k` to the second row, and there is no other one. For even `k`,
the same holds with the first row and the middle column, without the cell `1` that they share, whose
edges to the path are not restricted. -/
@[expose] public def Internal.HasRookBridge {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (r : rookGrid ↪g G) (p : ℕ → V) (k : ℕ), 0 < k ∧ InducedSeq G p k ∧
    (∀ i ≤ k, ∀ j, p i ≠ r j) ∧
    ((Odd k ∧ ∀ i ≤ k, ∀ j, G.Adj (p i) (r j) ↔
        (i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨ (i = k ∧ (j = 3 ∨ j = 4 ∨ j = 5))) ∨
     (Even k ∧ ∀ i ≤ k, ∀ j, j ≠ 1 → (G.Adj (p i) (r j) ↔
        (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = k ∧ (j = 4 ∨ j = 7)))))

namespace Internal.Rook

/-- The nine cells of the board, numbered row by row. -/
abbrev C := Fin 9

/- Whether two cells of the board are adjacent can be decided. -/
public instance instDecidableRelRook : DecidableRel rookGrid.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)))

/-- A permutation of the cells that turns the board into its complement: rows and columns become the
two families of broken diagonals. -/
def dual (i : C) : C :=
  ⟨((i.val / 3 + i.val % 3) % 3) * 3 + (i.val / 3 + 3 - i.val % 3) % 3, by omega⟩

/-- Different cells have different images under `dual`. -/
theorem dual_ne : ∀ i j, dual i = dual j → i = j := by decide +kernel

/-- Two images under `dual` are adjacent exactly when the two cells are different and not
adjacent. -/
theorem dual_hit : ∀ i j, rookGrid.Adj (dual i) (dual j) ↔ i ≠ j ∧ ¬rookGrid.Adj i j := by
  decide +kernel

/-- Among the cells that are neither equal nor adjacent to `a`, two adjacent ones remain after `d`
is removed. -/
theorem opposite : ∀ a d : C, ∃ i j : C, rookGrid.Adj i j ∧
    i ≠ d ∧ j ≠ d ∧ a ≠ i ∧ a ≠ j ∧ ¬rookGrid.Adj a i ∧ ¬rookGrid.Adj a j := by
  decide +kernel

/-- Every cell has a neighbour. -/
theorem neighbor : ∀ a : C, ∃ b, rookGrid.Adj a b := by decide +kernel

/-- Four cells of the board, in order. -/
abbrev Quad := C × C × C × C

/-- The induced paths with three edges on the board, each in one of its two directions. -/
def quads : List Quad :=
  [(0,1,4,5), (0,1,7,8), (0,2,5,4), (0,2,8,7), (0,3,4,7), (0,3,5,8),
   (0,6,7,4), (0,6,8,5), (1,0,3,5), (1,0,6,8), (1,2,5,3), (1,2,8,6),
   (1,4,3,6), (1,4,5,8), (1,7,6,3), (1,7,8,5), (2,0,3,4), (2,0,6,7),
   (2,1,4,3), (2,1,7,6), (2,5,3,6), (2,5,4,7), (2,8,6,3), (2,8,7,4),
   (3,0,1,7), (3,0,2,8), (3,4,7,8), (3,5,8,7), (4,1,0,6), (4,3,6,8),
   (4,5,8,6), (4,1,2,8), (5,2,0,6), (5,2,1,7), (5,3,6,7), (5,4,7,6)]

/-- The set `f` of cells does not consist, on the path `a, b, c, d`, of exactly the two ends. If `f`
lists the neighbours of a vertex outside an induced copy of the board, then this vertex does not
close the path to a cycle with five vertices. -/
def avoids (f : C → Bool) : Quad → Bool
  | (a,b,c,d) => !f a || f b || f c || !f d

/-- Any two different cells of the set `f` are adjacent, so the set lies in one row or in one
column. -/
def small (f : C → Bool) : Prop := ∀ i j, f i → f j → i ≠ j → rookGrid.Adj i j

/-- The set `f` contains at least one of any two adjacent cells. -/
def large (f : C → Bool) : Prop := ∀ i j, f i = false → f j = false → ¬rookGrid.Adj i j

/-- Apart from `a` itself, the set `f` consists of the neighbours of the cell `a`. -/
def clone (f : C → Bool) (a : C) : Prop := ∀ i, i ≠ a → (f i = true ↔ rookGrid.Adj a i)

/-- Whether a set of cells is small can be decided. -/
instance instDecidableSmall (f : C → Bool) : Decidable (small f) := by unfold small; infer_instance
/-- Whether a set of cells is large can be decided. -/
instance instDecidableLarge (f : C → Bool) : Decidable (large f) := by unfold large; infer_instance
/-- Whether a set of cells is a clone of a given cell can be decided. -/
instance instDecidableClone (f : C → Bool) (a : C) : Decidable (clone f a) := by
  unfold clone; infer_instance

/-- The set of cells given by nine truth values. -/
def board (a b c d e f g h i : Bool) (j : C) : Bool :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => i

/-- A set of cells that avoids every induced path with three edges is small or large, or it is a
clone of some cell. -/
theorem alternatives (f : C → Bool) (ok : quads.all (avoids f)) :
    small f ∨ large f ∨ ∃ a, clone f a := by
  have check : ∀ a b c d e u g h i : Bool,
      let w := board a b c d e u g h i
      quads.all (avoids w) → small w ∨ large w ∨ ∃ z, clone w z := by
    decide +kernel
  have eq : board (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) = f := by
    funext j
    fin_cases j <;> rfl
  have chk := check (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
  dsimp only at chk
  rw [eq] at chk
  exact chk ok

/-- The neighbours of the cell `a`, with the membership of `d` reversed and that of `a` given by
`b`. -/
def changed (a d : C) (b : Bool) (j : C) : Bool :=
  if j = a then b else if j = d then !decide (rookGrid.Adj a j) else decide (rookGrid.Adj a j)

/-- If the neighbourhood of `a` is changed at one other cell, then the new set no longer avoids
every induced path with three edges. -/
theorem rigid : ∀ (a d : C) (b : Bool), d ≠ a →
    quads.all (avoids (changed a d b)) = false := by decide +kernel

/-- Let `f` be a clone of `a`, and let `g` differ from it at most at one cell and avoid every
induced path with three edges. Then `g` is a clone of `a`, too. -/
theorem clone_fixed {f g : C → Bool} {a d : C} (h : clone f a)
    (agree : ∀ i, i ≠ d → g i = f i) (ok : quads.all (avoids g)) : clone g a := by
  intro i ne
  by_cases id : i = d
  · subst i
    by_contra bad
    have eq : g = changed a d (g a) := by
      funext j
      unfold changed
      split
      next e => rw [e]
      next ja =>
        split
        next jd =>
          subst j
          cases hv : g d <;> simp [hv] at bad ⊢ <;> tauto
        next jd => rw [agree j jd, Bool.eq_iff_iff, decide_eq_true_eq]; exact h j ja
    rw [eq, rigid a d _ ne] at ok
    contradiction
  · rw [agree i id]
    exact h i ne

/-- A small and a large set of cells differ at more than one cell. -/
theorem separate {f g : C → Bool} (s : small f) (l : large g) (d : C)
    (eq : ∀ j, j ≠ d → g j = f j) : False := by
  have miss : ∃ a, ∀ j, a ≠ j → ¬rookGrid.Adj a j → f j = false := by
    by_cases h : ∃ a, f a = true
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun j hj hn => Bool.eq_false_iff.mpr fun u => hn (s a j ha u hj)⟩
    · exact ⟨0, fun j _ _ => Bool.eq_false_iff.mpr fun hj => h ⟨j, hj⟩⟩
  obtain ⟨a, h⟩ := miss
  obtain ⟨i, j, ij, id, jd, ai, aj, ni, nj⟩ := opposite a d
  exact l i j ((eq i id).trans (h i ai ni)) ((eq j jd).trans (h j aj nj)) ij

/-- The four cells of a path, numbered from `0` to `3`. -/
def walk4 (q : Quad) (i : Fin 4) : C :=
  match i.val with
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

set_option maxRecDepth 10000 in
/-- The members of `quads` are induced paths with three edges. -/
theorem paths : ∀ q ∈ quads, ∀ i j, (walk4 q i = walk4 q j ↔ i = j) ∧
    (rookGrid.Adj (walk4 q i) (walk4 q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- The set of cells whose vertices `w i` are neighbours of `x`. -/
noncomputable def mask (G : SimpleGraph V) (x : V) (w : C → V) (i : C) := decide (G.Adj x (w i))

/-- A cell belongs to `mask G x w` exactly when its vertex is a neighbour of `x`. -/
theorem seen {x : V} {w : C → V} {i : C} : mask G x w i = true ↔ G.Adj x (w i) :=
  by simp [mask]

/-- In a Berge graph the neighbours of a vertex outside an induced copy of the board avoid every
induced path with three edges. Otherwise there would be an induced cycle with five vertices. -/
theorem valid (hg : IsBerge G) (r : rookGrid ↪g G) {x : V} (out : ∀ i, x ≠ r i) :
    quads.all (avoids (mask G x r)) := by
  apply List.all_eq_true.mpr
  intro q hq
  by_contra h
  let z : pathGraph 4 ↪g rookGrid :=
    ⟨⟨walk4 q, fun {i j} h => (paths q hq i j).1.mp h⟩, fun {i j} => by
      rw [pathGraph_adj]
      exact (paths q hq i j).2⟩
  have touch : ∀ i : Fin 4, G.Adj (r (walk4 q i)) x ↔ i.val = 0 ∨ i.val = 3 := by
    rcases q with ⟨a, b, c, d⟩
    have facts : G.Adj x (r a) ∧ ¬G.Adj x (r b) ∧ ¬G.Adj x (r c) ∧ G.Adj x (r d) := by
      simp [avoids, mask] at h
      tauto
    intro i
    rw [G.adj_comm]
    fin_cases i <;> simp [walk4, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2]
  obtain ⟨e⟩ := nonempty_cycleGraph_embedding (m := 3) (r.comp z)
    (fun i => (out (walk4 q i)).symm) touch
  exact (hg 5 (by decide) (by decide)).1.false e

/-- Nine nonempty disjoint sets of vertices, one for each cell. Vertices of two different sets are
adjacent exactly when the two cells are. Nothing is assumed about edges inside a set. -/
structure Frame (G : SimpleGraph V) (B : C → Set V) : Prop where
  /-- No set is empty. -/
  live : ∀ i, (B i).Nonempty
  /-- Between two different sets the edges are those of the board. -/
  between : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j,
    x ≠ y ∧ (G.Adj x y ↔ rookGrid.Adj i j)

/-- The vertices of the nine sets. -/
def area (B : C → Set V) : Set V := {x | ∃ i, x ∈ B i}

/-- The vertex `x` has a neighbour in the set of the cell `i`. -/
def Hit (G : SimpleGraph V) (B : C → Set V) (x : V) (i : C) : Prop := ∃ y ∈ B i, G.Adj x y

/-- The sets in which `x` has a neighbour belong to one row or to one column. -/
def Minor (G : SimpleGraph V) (B : C → Set V) (x : V) : Prop :=
  ∀ i j, Hit G B x i → Hit G B x j → i ≠ j → rookGrid.Adj i j

/-- The sets in which `x` has a nonneighbour belong to cells that are pairwise nonadjacent. -/
def Major (G : SimpleGraph V) (B : C → Set V) (x : V) : Prop :=
  ∀ i j, Hit Gᶜ B x i → Hit Gᶜ B x j → ¬rookGrid.Adj i j

variable {B : C → Set V} {x : V}

/-- One vertex from each set gives a copy of the board. -/
theorem Frame.copy (F : Frame G B) {w : C → V} (sel : ∀ i, w i ∈ B i) :
    ∀ i j, (w i = w j ↔ i = j) ∧ (G.Adj (w i) (w j) ↔ rookGrid.Adj i j) := by
  intro i j
  by_cases e : i = j
  · subst j; simp
  obtain ⟨ne, eq⟩ := F.between i j e _ (sel i) _ (sel j)
  exact ⟨iff_of_false ne e, eq⟩

/-- One vertex from each set gives an induced copy of the board. -/
def Frame.embed (F : Frame G B) {w : C → V} (sel : ∀ i, w i ∈ B i) : rookGrid ↪g G :=
  ⟨⟨w, fun {i j} h => (F.copy sel i j).1.mp h⟩, fun {i j} => (F.copy sel i j).2⟩

/-- In a Berge graph, take a vertex outside the nine sets and one vertex from each of them. The
neighbours of the first vertex among these nine avoid every induced path with three edges. -/
theorem Frame.check (F : Frame G B) (hg : IsBerge G) (out : x ∉ area B)
    {w : C → V} (sel : ∀ i, w i ∈ B i) : quads.all (avoids (mask G x w)) := by
  apply valid hg (F.embed sel)
  exact fun i eq => out ⟨i, eq.symm ▸ sel i⟩

/-- No larger sets with the same edges between them cover more vertices. -/
def MaximalBags (G : SimpleGraph V) (B : C → Set V) : Prop :=
  ∀ D, Frame G D → (∀ i, B i ⊆ D i) → area D ⊆ area B

/-- An induced copy of the board in a finite graph extends to nine sets that cover as many vertices
as possible. -/
theorem maximize [Finite V] (r : rookGrid ↪g G) :
    ∃ B : C → Set V, Frame G B ∧ MaximalBags G B ∧ ∀ i, r i ∈ B i := by
  classical
  let _ := Fintype.ofFinite V
  let fs := Finset.univ.filter fun B : C → Set V => Frame G B ∧ ∀ i, r i ∈ B i
  have init : Frame G (fun i => {r i}) := by
    refine ⟨fun i => ⟨r i, rfl⟩, ?_⟩
    rintro i j ne _ (rfl : _ = r i) _ (rfl : _ = r j)
    exact ⟨r.injective.ne ne, r.map_adj_iff⟩
  obtain ⟨B, mem, most⟩ := Finset.exists_max_image fs (fun B => (area B).ncard)
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init, fun _ => rfl⟩⟩
  obtain ⟨_, ok, inc⟩ := Finset.mem_filter.mp mem
  refine ⟨B, ok, ?_, inc⟩
  intro D fd sub
  by_contra bad
  have sub' : area B ⊆ area D := by
    rintro z ⟨i, hi⟩
    exact ⟨i, sub i hi⟩
  have lt := Set.ncard_lt_ncard (show area B ⊂ area D from ⟨sub', bad⟩)
  exact lt.not_ge (most D (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fd, fun i => sub i (inc i)⟩))

/-- If the nine sets are maximal, then no vertex outside them has the same neighbours as the set of
a cell `a` in the sets of all other cells. -/
theorem Frame.add (F : Frame G B) (out : x ∉ area B) (a : C)
    (matchAt : ∀ j, j ≠ a → ∀ y ∈ B j, G.Adj x y ↔ rookGrid.Adj a j)
    (maximal : MaximalBags G B) : False := by
  let D := fun i => {z | z ∈ B i ∨ i = a ∧ z = x}
  have fd : Frame G D := by
    refine ⟨fun i => (F.live i).mono fun _ h => .inl h, ?_⟩
    rintro i j ne y (hy | ⟨rfl, rfl⟩) z (hz | ⟨rfl, rfl⟩)
    · exact F.between i j ne y hy z hz
    · refine ⟨fun e => out ⟨i, e ▸ hy⟩, ?_⟩
      rw [G.adj_comm, rookGrid.adj_comm]
      exact matchAt i ne y hy
    · exact ⟨fun e => out ⟨j, e.symm ▸ hz⟩, matchAt j ne.symm z hz⟩
    · exact (ne rfl).elim
  exact out (maximal D fd (fun _ _ h => .inl h) ⟨a, Or.inr ⟨rfl, rfl⟩⟩)

/-- In a Berge graph let the nine sets be maximal. Then the neighbours of a vertex outside them,
among nine vertices chosen from the sets, form a small or a large set of cells. -/
theorem Frame.types (F : Frame G B) (hg : IsBerge G) (maximal : MaximalBags G B)
    (out : x ∉ area B) {w : C → V} (sel : ∀ i, w i ∈ B i) :
    small (mask G x w) ∨ large (mask G x w) := by
  rcases alternatives _ (F.check hg out sel) with s | l | ⟨a, h⟩
  · exact .inl s
  · exact .inr l
  · exfalso
    refine F.add out a ?_ maximal
    intro j ja y hy
    let u := Function.update w j y
    have su : ∀ i, u i ∈ B i := by
      intro i
      by_cases e : i = j
      · subst i; simpa [u] using hy
      · simpa [u, e] using sel i
    have same : ∀ i, i ≠ j → mask G x u i = mask G x w i := by
      intro i ij
      simp [mask, u, ij]
    have h' := clone_fixed h same (F.check hg out su) j ja
    rw [seen] at h'
    simpa [u] using h'

/-- In a Berge graph let the nine sets be maximal, and let the neighbours of an outside vertex among
nine chosen vertices form a small set. Then the same holds for every other choice of the nine
vertices. -/
theorem Frame.spread (F : Frame G B) (hg : IsBerge G) (maximal : MaximalBags G B)
    (out : x ∉ area B) {w z : C → V} (sw : ∀ i, w i ∈ B i) (sz : ∀ i, z i ∈ B i)
    (h : small (mask G x w)) : small (mask G x z) := by
  let mix (s : Finset C) (i : C) := if i ∈ s then z i else w i
  have all : ∀ s, small (mask G x (mix s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [mix] using h
    | @insert d s _ ih =>
      have sel : ∀ i, mix (insert d s) i ∈ B i := by
        intro i
        unfold mix
        split
        · exact sz i
        · exact sw i
      rcases F.types hg maximal out sel with ok | bad
      · exact ok
      · exact (separate ih bad d (by intro j ne; simp [mask, mix, ne])).elim
  simpa [mix] using all Finset.univ

/-- In a Berge graph let the nine sets be maximal. Then every vertex outside them is minor or
major. -/
theorem Frame.classify (F : Frame G B) (hg : IsBerge G) (maximal : MaximalBags G B)
    (out : x ∉ area B) : Minor G B x ∨ Major G B x := by
  classical
  have pick (H : SimpleGraph V) : ∀ i, ∃ y ∈ B i, Hit H B x i → H.Adj x y := by
    intro i
    by_cases h : Hit H B x i
    · obtain ⟨y, hy, xy⟩ := h
      exact ⟨y, hy, fun _ => xy⟩
    · obtain ⟨y, hy⟩ := F.live i
      exact ⟨y, hy, fun t => (h t).elim⟩
  choose u su hu using pick G
  choose v sv hv using pick Gᶜ
  rcases F.types hg maximal out sv with sm | bg
  · have s := F.spread hg maximal out sv su sm
    exact .inl fun i j hi hj => s i j (seen.mpr (hu i hi)) (seen.mpr (hu j hj))
  · have off (i) (h : Hit Gᶜ B x i) : mask G x v i = false :=
      Bool.eq_false_iff.mpr fun hit => (hv i h).2 (seen.mp hit)
    exact .inr fun i j hi hj => bg i j (off i hi) (off j hj)

/-- Nine sets as in `Frame`, together with a division of the remaining vertices into a set `M` of
minor vertices and a set `N` of major ones. -/
structure Cover (G : SimpleGraph V) (B : C → Set V) (M N : Set V) : Prop extends Frame G B where
  /-- Every vertex lies in one of the nine sets, in `M` or in `N`. -/
  cover : ∀ x, x ∈ area B ∨ x ∈ M ∨ x ∈ N
  /-- The set `M` contains no vertex of the nine sets. -/
  outM : ∀ x ∈ M, x ∉ area B
  /-- The set `N` contains no vertex of the nine sets. -/
  outN : ∀ x ∈ N, x ∉ area B
  /-- No vertex lies in both `M` and `N`. -/
  apart : Disjoint M N
  /-- The vertices of `M` are minor. -/
  sm : ∀ x ∈ M, Minor G B x
  /-- The vertices of `N` are major. -/
  bg : ∀ x ∈ N, Major G B x

/-- In a Berge graph, maximal sets divide the remaining vertices into minor and major ones. -/
theorem Frame.covered (F : Frame G B) (hg : IsBerge G) (maximal : MaximalBags G B) :
    ∃ M N : Set V, Cover G B M N := by
  let M := {x | x ∉ area B ∧ Minor G B x}
  let N := {x | x ∉ area B ∧ ¬Minor G B x}
  refine ⟨M, N, F, ?_, fun _ h => h.1, fun _ h => h.1, ?_, fun _ h => h.2, ?_⟩
  · intro y
    exact or_iff_not_imp_left.mpr fun o => (Classical.em (Minor G B y)).imp
      (fun h => ⟨o, h⟩) (fun h => ⟨o, h⟩)
  · exact Set.disjoint_left.mpr fun _ u v => v.2 u.2
  · exact fun _ h => (F.classify hg maximal h.1).resolve_left h.2

variable {M N : Set V}

/-- In the complement, with the cells renamed by `dual`, the minor vertices become major and the
major ones minor. -/
theorem Cover.flip (H : Cover G B M N) : Cover Gᶜ (B ∘ dual) N M := by
  have eq : area (B ∘ dual) = area B := by
    have onto : ∀ i : C, ∃ j, dual j = i := by decide +kernel
    ext y
    constructor
    · rintro ⟨i, hi⟩; exact ⟨dual i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := onto i
      exact ⟨j, hi⟩
  have F : Frame Gᶜ (B ∘ dual) := by
    refine ⟨fun i => H.live _, ?_⟩
    intro i j ne u hu v hv
    obtain ⟨uv, e⟩ := H.between _ _ (mt (dual_ne i j) ne) u hu v hv
    exact ⟨uv, by rw [compl_adj, e, dual_hit]; tauto⟩
  refine ⟨F, ?_, ?_, ?_, H.apart.symm, ?_, ?_⟩
  · intro y
    rw [eq]
    exact (H.cover y).imp_right Or.symm
  · rw [eq]; exact H.outN
  · rw [eq]; exact H.outM
  · intro y hy i j hi hj ne
    by_contra bad
    exact H.bg y hy (dual i) (dual j) hi hj ((dual_hit i j).mpr ⟨ne, bad⟩)
  · intro y hy i j hi hj edge
    rw [compl_compl] at hi hj
    have ne := mt (dual_ne i j) edge.ne
    exact ((dual_hit i j).mp (H.sm y hy _ _ hi hj ne)).2 edge

/-- Some vertex of `K` has a neighbour in the set of the cell `i`. -/
def touch (G : SimpleGraph V) (B : C → Set V) (K : Set V) (i : C) : Prop :=
  ∃ x ∈ K, Hit G B x i

/-- For every connected subset of `M`, the sets in which it has neighbours belong to one row or to
one column. -/
def Local (G : SimpleGraph V) (B : C → Set V) (M : Set V) : Prop :=
  ∀ K ⊆ M, (G.induce K).Preconnected → ∀ i j, touch G B K i → touch G B K j →
    i ≠ j → rookGrid.Adj i j

/-- The vertices in the sets of the neighbours of the cell `a`. -/
def AdjacentBags (B : C → Set V) (a : C) : Set V := {x | ∃ i, x ∈ B i ∧ rookGrid.Adj a i}

/-- The vertices in the sets of the cells that are neither equal nor adjacent to `a`. -/
def Far (B : C → Set V) (a : C) : Set V := {x | ∃ i, x ∈ B i ∧ a ≠ i ∧ ¬rookGrid.Adj a i}

/-- A vertex lies in the set of at most one cell. -/
theorem Frame.pos (F : Frame G B) {i j : C} {u : V} (hi : u ∈ B i) (hj : u ∈ B j) : i = j := by
  by_contra ne
  exact (F.between i j ne _ hi _ hj).1 rfl

/-- Let nine such sets cover a finite Berge graph. If one of them has two vertices, then the graph
has a balanced skew partition. -/
theorem Frame.star [Finite V] (F : Frame G B) (hg : IsBerge G) (full : ∀ z, z ∈ area B)
    (a : C) {v y : V} (hv : v ∈ B a) (hy : y ∈ B a) (ne : y ≠ v) : HasBalancedSkewPartition G := by
  let A := B a \ {v}
  let S := AdjacentBags B a
  let T := Far B a
  obtain ⟨b, ab⟩ := neighbor a
  obtain ⟨t, ht⟩ := F.live b
  obtain ⟨c, _, _, _, _, ac, _, nc, _⟩ := opposite a a
  obtain ⟨w, hw⟩ := F.live c
  have off : ∀ z ∈ B a, z ∉ S := by
    rintro z hz ⟨i, hi, ai⟩
    exact ai.ne (F.pos hz hi)
  have eq : ∀ z ∈ T, z ∉ B a ∧ z ∉ S := by
    rintro z ⟨i, hi, ai, ni⟩
    refine ⟨fun h => ai (F.pos h hi), ?_⟩
    rintro ⟨j, hj, aj⟩
    exact ni (F.pos hj hi ▸ aj)
  apply HasBalancedSkewPartition.of_star hg (A₁ := A) (A₂ := T) (D := S) (v := v)
  refine ⟨⟨y, hy, ne⟩, ⟨w, c, hw, ac, nc⟩, ⟨v, rfl⟩, ⟨t, b, ht, ab⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨i, hi⟩ := full z
    by_cases e : a = i
    · subst i
      by_cases zv : z = v
      · exact .inr (.inr (.inl zv))
      · exact .inl ⟨hi, zv⟩
    by_cases ai : rookGrid.Adj a i
    · exact .inr (.inr (.inr ⟨i, hi, ai⟩))
    · exact .inr (.inl ⟨i, hi, e, ai⟩)
  · exact Set.disjoint_left.mpr fun z az tz => (eq z tz).1 az.1
  · exact Set.disjoint_left.mpr fun z az hz => hz.elim az.2 (off z az.1)
  · refine Set.disjoint_left.mpr fun z tz hz => hz.elim ?_ (eq z tz).2
    rintro (rfl : z = v)
    exact (eq z tz).1 hv
  · rintro z hz u ⟨i, hi, ai, ni⟩ e
    exact ni ((F.between _ _ ai z hz.1 u hi).2.mp e)
  · rintro z hz u ⟨i, hi, ai⟩
    have zv : z = v := hz
    subst z
    exact (F.between _ _ ai.ne v hv u hi).2.mpr ai

/-- No edge joins `K` to the rest of `M`. -/
def closed (G : SimpleGraph V) (M K : Set V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ M, y ∉ K → ¬G.Adj x y

/-- The vertices of `M` whose component in `M` has a neighbour in the set of the cell `a`. -/
def linked (G : SimpleGraph V) (B : C → Set V) (M : Set V) (a : C) : Set V :=
  {x | x ∈ M ∧ ∀ K ⊆ M, x ∈ K → closed G M K → touch G B K a}

/-- In a finite Berge graph, let connected sets of minor vertices have neighbours only in the sets
of one row or of one column, and let the same hold in the complement for the major vertices. Then
the existence of a major vertex gives a balanced skew partition. -/
theorem Cover.cut [Finite V] (H : Cover G B M N) (hg : IsBerge G) (loc : Local G B M)
    (back : Local Gᶜ (B ∘ dual) N) (live : N.Nonempty) : HasBalancedSkewPartition G := by
  classical
  obtain ⟨u, hu⟩ := live
  obtain ⟨D, sub, ud, conn, block⟩ := exists_connected_part Gᶜ hu
  have stable : ∀ i j, touch Gᶜ B D i → touch Gᶜ B D j → ¬rookGrid.Adj i j := by
    intro i j h k e
    have onto : ∀ a : C, ∃ b, dual b = a := by decide +kernel
    obtain ⟨i, rfl⟩ := onto i
    obtain ⟨j, rfl⟩ := onto j
    obtain ⟨ne, off⟩ := (dual_hit i j).mp e
    exact off (back D sub conn i j h k ne)
  have choice : ∃ a, ∀ i, rookGrid.Adj a i → ¬touch Gᶜ B D i := by
    by_cases h : ∃ a, touch Gᶜ B D a
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun i ai hi => stable _ _ ha hi ai⟩
    · exact ⟨0, fun i _ hi => h ⟨i, hi⟩⟩
  obtain ⟨a, near⟩ := choice
  have complete {i} (h : ¬touch Gᶜ B D i) {z} (hz : z ∈ B i) : ∀ v ∈ D, G.Adj v z := by
    intro v hv
    by_contra bad
    have vz : v ≠ z := fun e => H.outN v (sub hv) ⟨i, e.symm ▸ hz⟩
    exact h ⟨v, hv, z, hz, vz, bad⟩
  have oppositeBag : ∃ c, a ≠ c ∧ ¬rookGrid.Adj a c ∧ ¬touch Gᶜ B D c := by
    obtain ⟨i, j, ij, _, _, ai, aj, ni, nj⟩ := opposite a a
    by_cases m : touch Gᶜ B D i
    · exact ⟨j, aj, nj, fun h => stable i j m h ij⟩
    · exact ⟨i, ai, ni, m⟩
  obtain ⟨c, ac, nc, unseen⟩ := oppositeBag
  obtain ⟨z, hz⟩ := H.live c
  let L := linked G B M a
  let A := B a ∪ L
  let S := (N \ D) ∪ AdjacentBags B a
  let T := {v | v ∉ A ∧ v ∉ D ∧ v ∉ S}
  have off {i : C} {v : V} (vi : v ∈ B i) (h : a ≠ i) (n : ¬rookGrid.Adj a i) :
      v ∈ T := by
    have out := H.outM v
    have nm : v ∉ M := fun vm => out vm ⟨i, vi⟩
    have nn : v ∉ N := fun vn => H.outN v vn ⟨i, vi⟩
    refine ⟨fun mem => mem.elim (fun va => h (H.toFrame.pos va vi)) (fun hl => nm hl.1),
      fun d => nn (sub d), ?_⟩
    rintro (d | ⟨j, vj, aj⟩)
    · exact nn d.1
    · exact n (H.toFrame.pos vj vi ▸ aj)
  have zt : z ∈ T := off hz ac nc
  have free : ∀ v ∈ A, v ∉ N ∧ v ∉ AdjacentBags B a := by
    rintro v (va | vl)
    · refine ⟨fun vn => H.outN v vn ⟨a, va⟩, ?_⟩
      rintro ⟨i, vi, ai⟩
      exact ai.ne (H.toFrame.pos va vi)
    · exact ⟨Set.disjoint_left.mp H.apart vl.1, fun ⟨i, vi, _⟩ => H.outM v vl.1 ⟨i, vi⟩⟩
  have cut : ∀ v ∈ A, ∀ w ∈ T, ¬G.Adj v w := by
    intro v va w wt e
    rcases H.cover w with ⟨i, wi⟩ | wm | wn
    · have ai : a ≠ i := fun eq => wt.1 (.inl (eq.symm ▸ wi))
      have na : ¬rookGrid.Adj a i := fun t => wt.2.2 (.inr ⟨i, wi, t⟩)
      apply na
      rcases va with h | h
      · exact (H.between _ _ ai v h w wi).2.mp e
      · obtain ⟨K, ks, vk, con, sep⟩ := exists_connected_part G h.1
        exact loc K ks con a i (h.2 K ks vk sep) ⟨v, vk, w, wi, e⟩ ai
    · apply wt.1
      right
      refine ⟨wm, ?_⟩
      intro K ks wk sep
      rcases va with h | h
      · exact ⟨w, wk, v, h, e.symm⟩
      · exact h.2 K ks (Classical.byContradiction fun nv => sep w wk v h.1 nv e.symm) sep
    · exact wt.2.2 (.inl ⟨wn, wt.2.1⟩)
  obtain ⟨b, ab⟩ := neighbor a
  obtain ⟨v, vb⟩ := H.live b
  refine HasBalancedSkewPartition.of_loose_compl hg (A₁ := A) (A₂ := T) (C₁ := D) (C₂ := S)
    (a := z) ?_ (.inr zt) (complete unseen hz)
  refine ⟨(H.live a).mono Set.subset_union_left, ⟨z, zt⟩, ⟨u, ud⟩,
    ⟨v, .inr ⟨b, vb, ab⟩⟩, ?_, ?_, ?_, ?_, cut, ?_⟩
  · intro y
    change y ∈ A ∨ (y ∉ A ∧ y ∉ D ∧ y ∉ S) ∨ y ∈ D ∨ y ∈ S
    by_cases ha : y ∈ A
    · exact .inl ha
    by_cases hd : y ∈ D
    · exact .inr (.inr (.inl hd))
    by_cases hs : y ∈ S
    · exact .inr (.inr (.inr hs))
    · exact .inr (.inl ⟨ha, hd, hs⟩)
  · exact Set.disjoint_left.mpr fun _ ya yt => yt.1 ya
  · refine Set.disjoint_left.mpr ?_
    rintro y ya (yd | yn | yt)
    · exact (free _ ya).1 (sub yd)
    · exact (free _ ya).1 yn.1
    · exact (free _ ya).2 yt
  · exact Set.disjoint_left.mpr fun _ yt h => h.elim yt.2.1 yt.2.2
  · rintro y yd w (wn | ⟨i, wi, ai⟩)
    · by_contra bad
      exact block y yd w wn.1 wn.2 ⟨fun e => wn.2 (e ▸ yd), bad⟩
    · exact complete (near i ai) wi y yd

/-- The row of a cell, or its column if `t` is true. -/
def axis (t : Bool) (i : C) := if t then i.val % 3 else i.val / 3

/-- If any two different cells of a nonempty set are adjacent, then the set lies in one row or in
one column. -/
theorem line {X : C → Prop} {a} (ha : X a)
    (small : ∀ i j, X i → X j → i ≠ j → rookGrid.Adj i j) :
    ∃ t, ∀ i, X i → axis t i = axis t a := by
  by_cases h : ∀ i, X i → axis false i = axis false a
  · exact ⟨false, h⟩
  push Not at h
  obtain ⟨b, hb, diff⟩ := h
  have same (i j) (hi : X i) (hj : X j) :
      axis false i = axis false j ∨ axis true i = axis true j := by
    by_cases e : i = j
    · exact .inl (congrArg _ e)
    · exact (small _ _ hi hj e).2
  have col := (same _ _ hb ha).resolve_left diff
  refine ⟨true, ?_⟩
  intro i hi
  rcases same i a hi ha with ia | ia
  · exact ((same i b hi hb).resolve_left fun ib => diff (ib.symm.trans ia)).trans col
  · exact ia

/-- The permutation of `0, 1, 2` with the values `a` and `b` at `0` and `1`, for different `a` and
`b`. -/
def permute (a b i : ℕ) : ℕ := if i = 0 then a else if i = 1 then b else 3 - a - b

/-- A symmetry of the board that takes the cells `0` and `4` to two given nonadjacent cells. It
takes rows to rows if `t` is false, and columns to rows if `t` is true. -/
def place (a b : C) (t : Bool) (i : C) : C :=
  let x := permute (a.val / 3) (b.val / 3) (axis t i)
  let y := permute (a.val % 3) (b.val % 3) (axis (!t) i)
  ⟨(3*x + y) % 9, Nat.mod_lt _ (by decide)⟩

/-- The cells of the first row. -/
def front (i : C) : Prop := i = 0 ∨ i = 1 ∨ i = 2

/-- The cells of the second row if `f` is true, and those of the middle column otherwise. -/
def rear (f : Bool) (i : C) : Prop := if f then i = 3 ∨ i = 4 ∨ i = 5 else i = 1 ∨ i = 4 ∨ i = 7

/-- Whether a cell lies in the first row can be decided. -/
instance instDecidableFront (i : C) : Decidable (front i) := by unfold front; infer_instance
/-- Whether a cell lies in the chosen second line can be decided. -/
instance instDecidableRear (f : Bool) (i : C) : Decidable (rear f i) := by
  unfold rear; split <;> infer_instance

/-- For different nonadjacent cells `a` and `b`, the map `place a b t` is a symmetry of the board
with the value `a` at `0` and `b` at `4`. The cells that it takes to the line of `a` chosen by `t`
lie in the first row. Those that it takes to the parallel line of `b` lie in the second row, and
those that it takes to the other line of `b` in the middle column. -/
theorem place_ok : ∀ a b, a ≠ b → ¬rookGrid.Adj a b → ∀ t,
    let h := place a b t
    h 0 = a ∧ h 4 = b ∧ (∀ i j, h i = h j → i = j) ∧
      (∀ i j, rookGrid.Adj (h i) (h j) ↔ rookGrid.Adj i j) ∧
      (∀ i, axis t (h i) = axis t a → front i) ∧
      (∀ f i, axis (if f = true then t else !t) (h i) =
        axis (if f = true then t else !t) b → rear f i) := by
  decide +kernel

/-- An induced path outside an induced copy of the board, from a neighbour of the cell `0` to a
neighbour of the cell `4`. Its vertices before the last one have neighbours only in the first row,
and its vertices after the first one only in the second row or only in the middle column, depending
on `f`. -/
structure Scene (G : SimpleGraph V) (r : rookGrid ↪g G) (p : ℕ → V) (k : ℕ) (f : Bool) : Prop where
  /-- The path has at least one edge. -/
  pos : 0 < k
  /-- The path is induced. -/
  path : InducedSeq G p k
  /-- The path avoids the board. -/
  off : ∀ i ≤ k, ∀ j, p i ≠ r j
  /-- The first vertex is a neighbour of the cell `0`. -/
  first : G.Adj (p 0) (r 0)
  /-- The last vertex is a neighbour of the cell `4`. -/
  last : G.Adj (p k) (r 4)
  /-- Before the last vertex there are neighbours only in the first row. -/
  left : ∀ i < k, ∀ j, G.Adj (p i) (r j) → front j
  /-- After the first vertex there are neighbours only in the chosen second line. -/
  right : ∀ i ≤ k, 0 < i → ∀ j, G.Adj (p i) (r j) → rear f j

/-- Some induced path with `k` edges inside `K` joins neighbours of two different cells that are not
adjacent. -/
def conflict (G : SimpleGraph V) (r : rookGrid ↪g G) (K : Set V) (k : ℕ) : Prop :=
  ∃ p : ℕ → V, InducedSeq G p k ∧ (∀ i ≤ k, p i ∈ K) ∧
    ∃ a b, G.Adj (p 0) (r a) ∧ G.Adj (p k) (r b) ∧ a ≠ b ∧ ¬rookGrid.Adj a b

/-- If a set of minor vertices contains an induced path between neighbours of two different
nonadjacent cells, then a shortest such path and a suitable copy of the board form a `Scene`. -/
theorem Cover.scene (H : Cover G B M N) {K : Set V} (sub : K ⊆ M)
    (r : rookGrid ↪g G) (sel : ∀ i, r i ∈ B i) (bad : ∃ k, conflict G r K k) :
    ∃ (s : rookGrid ↪g G), ∃ p k f, Scene G s p k f := by
  classical
  let k := Nat.find bad
  obtain ⟨p, hp, inside, a, b, ha, hb, ne, non⟩ := Nat.find_spec bad
  have hk : 0 < k := by
    by_contra! e
    have eq : Nat.find bad = 0 := Nat.eq_zero_of_le_zero e
    rw [eq] at hb
    exact non (H.sm _ (sub (inside 0 (Nat.zero_le _))) _ _ ⟨_, sel a, ha⟩ ⟨_, sel b, hb⟩ ne)
  have same (i j : ℕ) (ij : i ≤ j) (jk : j ≤ k) (lt : j - i < k)
      (u v : C) (hu : G.Adj (p i) (r u)) (hv : G.Adj (p j) (r v)) (uv : u ≠ v) :
      rookGrid.Adj u v := by
    by_contra badEdge
    apply Nat.find_min bad lt
    refine ⟨fun z => p (i + z), hp.segment ij jk, fun z hz => inside _ (by omega),
      u, v, ?_, ?_, uv, badEdge⟩
    · simpa using hu
    · simpa [Nat.add_sub_of_le ij] using hv
  have pair (i j : ℕ) (ik : i ≤ k) (jk : j ≤ k) (lt : i < k ∧ j < k ∨ 0 < i ∧ 0 < j)
      (u v : C) (hu : G.Adj (p i) (r u)) (hv : G.Adj (p j) (r v)) (uv : u ≠ v) :
      rookGrid.Adj u v := by
    rcases le_total i j with h | h
    · exact same i j h jk (by omega) u v hu hv uv
    · exact (same j i h ik (by omega) v u hv hu uv.symm).symm
  obtain ⟨t, ht⟩ := line (X := fun u => ∃ i < k, G.Adj (p i) (r u)) (a := a) ⟨0, hk, ha⟩
    (by rintro u v ⟨i, hi, hu⟩ ⟨j, hj, hv⟩; exact pair i j hi.le hj.le (.inl ⟨hi, hj⟩) u v hu hv)
  obtain ⟨w, hw⟩ := line (X := fun u => ∃ i ≤ k, 0 < i ∧ G.Adj (p i) (r u)) (a := b)
    ⟨k, le_rfl, hk, hb⟩ (by
      rintro u v ⟨i, hi, pi, hu⟩ ⟨j, hj, pj, hv⟩
      exact pair i j hi hj (.inr ⟨pi, pj⟩) u v hu hv)
  obtain ⟨ea, eb, inj, adj, left, right⟩ := place_ok a b ne non t
  let s : rookGrid ↪g G := r.comp ⟨⟨place a b t, fun {i j} => inj i j⟩, fun {i j} => adj i j⟩
  let f := decide (w = t)
  have index : (if f = true then t else !t) = w := by cases t <;> cases w <;> decide
  refine ⟨s, p, k, f, hk, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j e
    apply H.outM _ (sub (inside _ hi))
    rw [e]
    exact ⟨_, sel (place a b t j)⟩
  · change G.Adj (p 0) (r (place a b t 0))
    rwa [ea]
  · change G.Adj (p k) (r (place a b t 4))
    rwa [eb]
  · exact fun i hi j h => left j (ht _ ⟨i, hi, h⟩)
  · intro i hi pi j h
    apply right f j
    rw [index]
    exact hw _ ⟨i, hi, pi, h⟩

/-- Six induced paths on the board from the cell `0` to the cell `4`. Such a path and the path of a
`Scene` close to a cycle, unless an inner cell has a neighbour on the path of the scene. -/
def detour (s : Fin 6) : List C :=
  match s.val with
  | 0 => [0, 6, 7, 4]
  | 1 => [0, 1, 4]
  | 2 => [0, 3, 4]
  | 3 => [0, 2, 8, 7, 4]
  | 4 => [0, 6, 8, 5, 4]
  | _ => [0, 2, 5, 4]

/-- The cell at position `i` of a detour. -/
def road (s : Fin 6) (i : ℕ) := (detour s)[i]?.getD 0

/-- The number of edges of a detour. -/
def len (s : Fin 6) := (detour s).length - 1

/-- The detours are induced paths from `0` to `4` with at least two and at most four edges. -/
theorem roadFacts : ∀ s : Fin 6, 2 ≤ len s ∧ len s < 5 ∧ road s 0 = 0 ∧ road s (len s) = 4 ∧
    ∀ i j : Fin 5, i.val < j.val → j.val ≤ len s → road s i.val ≠ road s j.val ∧
      (rookGrid.Adj (road s i.val) (road s j.val) ↔ j.val = i.val + 1) := by decide +kernel

variable {r : rookGrid ↪g G} {p : ℕ → V} {k : ℕ} {f : Bool}

/-- Only the first vertex of the path is a neighbour of the cell `0`. -/
theorem Scene.zero (S : Scene G r p k f) (i : ℕ) (hi : i ≤ k) :
    G.Adj (p i) (r 0) ↔ i = 0 := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ S.first⟩
  by_contra hn
  exact (show ∀ t, ¬rear t 0 by decide) f (S.right i hi (Nat.pos_of_ne_zero hn) 0 h)

/-- Only the last vertex of the path is a neighbour of the cell `4`. -/
theorem Scene.endCell (S : Scene G r p k f) (i : ℕ) (hi : i ≤ k) :
    G.Adj (p i) (r 4) ↔ i = k := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ S.last⟩
  by_contra hn
  exact (show ¬front 4 by decide) (S.left i (lt_of_le_of_ne hi hn) 4 h)

/-- The cell `j` has a neighbour on the path. -/
def Met (G : SimpleGraph V) (r : rookGrid ↪g G) (p : ℕ → V) (k : ℕ) (j : C) : Prop :=
  ∃ i ≤ k, G.Adj (p i) (r j)

/-- Cells with a neighbour on the path lie in the first row or in the chosen second line. -/
theorem Scene.range (S : Scene G r p k f) {j : C} (h : Met G r p k j) : front j ∨ rear f j := by
  obtain ⟨i, hi, e⟩ := h
  rcases Nat.eq_zero_or_pos i with eq | pos
  · exact .inl (S.left i (eq.symm ▸ S.pos) j e)
  · exact .inr (S.right i hi pos j e)

/-- In a Berge graph, let `a` be the only inner cell of a detour that lies in the first row or in
the chosen second line. Then the path of the scene and the detour have an even number of edges in
total, or `a` has a neighbour on the path. -/
theorem Scene.test (S : Scene G r p k f) (hg : IsBerge G) (s : Fin 6) (a : C)
    (only : ∀ j : Fin 5, 0 < j.val → j.val < len s →
      front (road s j.val) ∨ rear f (road s j.val) → road s j.val = a) :
    (k + len s) % 2 = 0 ∨ Met G r p k a := by
  classical
  by_cases hit : Met G r p k a
  · exact .inr hit
  left
  obtain ⟨u, hu, u0, um, uk⟩ := S.path.exists_caps (x := r 0) (z := r 4)
    (r.injective.ne (by decide)) (by rw [r.map_adj_iff]; decide) (fun i hi => S.off i hi 0) S.zero
    (fun i hi => S.off i hi 4) S.endCell
  obtain ⟨two, five, first, last, steps⟩ := roadFacts s
  have hq : InducedSeq G (fun j => r (road s j)) (len s) := by
    intro i j ij jl
    have step := steps ⟨i, by omega⟩ ⟨j, by omega⟩ ij jl
    exact ⟨r.injective.ne step.1, r.map_adj_iff.trans step.2⟩
  have even := hg.even_add hu hq (by omega) two ((congrArg (r ·) first).trans u0.symm)
    ((congrArg (r ·) last).trans uk.symm) (by
      intro i j lo hi pos lt
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have b : i ≤ k := by omega
      rw [um i b]
      refine ⟨S.off _ b _, fun e => hit ?_⟩
      have meet : Met G r p k (road s j) := ⟨_, b, e⟩
      have eq := only ⟨j, by omega⟩ pos lt (S.range meet)
      exact eq ▸ meet)
  rw [Nat.even_iff] at even
  omega

/-- A cell outside the second line that has a neighbour on the path is adjacent to its first
vertex. -/
theorem Scene.headHit (S : Scene G r p k f) {j} (m : Met G r p k j) (h : ¬rear f j) :
    G.Adj (p 0) (r j) := by
  obtain ⟨i, hi, e⟩ := m
  rcases Nat.eq_zero_or_pos i with eq | pos
  · rwa [eq] at e
  · exact (h (S.right i hi pos _ e)).elim

/-- A cell outside the first row that has a neighbour on the path is adjacent to its last vertex. -/
theorem Scene.tailHit (S : Scene G r p k f) {j} (m : Met G r p k j) (h : ¬front j) :
    G.Adj (p k) (r j) := by
  obtain ⟨i, hi, e⟩ := m
  rcases hi.eq_or_lt with eq | lt
  · rwa [eq] at e
  · exact (h (S.left i lt j e)).elim

/-- Only the two end vertices of the path have neighbours on the board, the first one in the first
row and the last one in the second line. The cell `1` is excepted if the second line is the middle
column. -/
theorem Scene.limit (S : Scene G r p k f) {i j} (hi : i ≤ k) (avoid : f = false → j ≠ 1)
    (e : G.Adj (p i) (r j)) : i = 0 ∧ front j ∨ i = k ∧ rear f j := by
  by_cases a : i = 0
  · exact .inl ⟨a, S.left i (a.symm ▸ S.pos) j e⟩
  have m := S.right i hi (Nat.pos_of_ne_zero a) j e
  rcases hi.eq_or_lt with eq | lt
  · exact .inr ⟨eq, m⟩
  · have disj : ∀ (t : Bool) (u : C), front u → rear t u → t = false ∧ u = 1 := by decide
    obtain ⟨t, u⟩ := disj f j (S.left i lt _ e) m
    exact (avoid t u).elim

/-- In a Berge graph every `Scene` is a rook bridge. -/
theorem Scene.bridge (S : Scene G r p k f) (hg : IsBerge G) : HasRookBridge G := by
  refine ⟨r, p, k, S.pos, S.path, S.off, ?_⟩
  cases f
  case true =>
    have odd : k % 2 = 1 := by
      rcases S.test hg 0 8 (by decide) with h | h
      · change (k + 3) % 2 = 0 at h; omega
      · exact (show ¬(front 8 ∨ rear true 8) by decide) (S.range h) |>.elim
    have m₁ := (S.test hg 1 1 (by decide)).resolve_left (show (k + 2) % 2 ≠ 0 by omega)
    have m₃ := (S.test hg 2 3 (by decide)).resolve_left (show (k + 2) % 2 ≠ 0 by omega)
    have m₂ := (S.test hg 3 2 (by decide)).resolve_left (show (k + 4) % 2 ≠ 0 by omega)
    have m₅ := (S.test hg 4 5 (by decide)).resolve_left (show (k + 4) % 2 ≠ 0 by omega)
    refine .inl ⟨Nat.odd_iff.mpr odd, ?_⟩
    intro i hi j
    refine ⟨S.limit hi (by simp), ?_⟩
    rintro (⟨eq, h⟩ | ⟨eq, h⟩) <;> rw [eq]
    · rcases h with rfl | rfl | rfl
      · exact S.first
      · exact S.headHit m₁ (by decide)
      · exact S.headHit m₂ (by decide)
    · rcases h with rfl | rfl | rfl
      · exact S.tailHit m₃ (by decide)
      · exact S.last
      · exact S.tailHit m₅ (by decide)
  case false =>
    have even : k % 2 = 0 := by
      rcases S.test hg 2 8 (by decide) with h | h
      · change (k + 2) % 2 = 0 at h; omega
      · exact (show ¬(front 8 ∨ rear false 8) by decide) (S.range h) |>.elim
    have m₂ := (S.test hg 5 2 (by decide)).resolve_left (show (k + 3) % 2 ≠ 0 by omega)
    have m₇ := (S.test hg 0 7 (by decide)).resolve_left (show (k + 3) % 2 ≠ 0 by omega)
    refine .inr ⟨Nat.even_iff.mpr even, ?_⟩
    intro i hi j ne
    constructor
    · intro h
      simpa [front, rear, ne] using S.limit hi (fun _ => ne) h
    · rintro (⟨eq, h⟩ | ⟨eq, h⟩) <;> rw [eq]
      · rcases h with rfl | rfl
        · exact S.first
        · exact S.headHit m₂ (by decide)
      · rcases h with rfl | rfl
        · exact S.last
        · exact S.tailHit m₇ (by decide)

/-- In a Berge graph without a rook bridge, connected sets of minor vertices have neighbours only in
the sets of one row or of one column. -/
theorem Cover.support (H : Cover G B M N) (hg : IsBerge G) (none : ¬HasRookBridge G) :
    Local G B M := by
  classical
  rintro K sub conn i j ⟨a, ha, u, hu, au⟩ ⟨b, hb, v, hv, bv⟩ ne
  by_contra e
  choose z sz using H.live
  let w (q : C) := if q = i then u else if q = j then v else z q
  have sel : ∀ q, w q ∈ B q := by
    intro q
    unfold w
    split
    next eq => exact eq.symm ▸ hu
    next =>
      split
      next eq => exact eq.symm ▸ hv
      next => exact sz q
  let s := H.toFrame.embed sel
  have reps : ∀ q, s q ∈ B q := sel
  have ui : s i = u := by change w i = u; simp [w]
  have vj : s j = v := by change w j = v; simp [w, ne.symm]
  obtain ⟨p, k, path, first, last, inside⟩ := exists_inducedSeq_within conn ha hb
  have bad : ∃ k, conflict G s K k := by
    refine ⟨k, p, path, fun t _ => inside t, i, j, ?_, ?_, ne, e⟩
    · rwa [ui, first]
    · rwa [vj, last]
  obtain ⟨r, q, m, f, scene⟩ := H.scene sub s reps bad
  exact none (scene.bridge hg)

/-- Let neither a finite Berge graph nor its complement have a rook bridge. Then a major vertex
gives a balanced skew partition. -/
theorem Cover.reduce [Finite V] (H : Cover G B M N) (hg : IsBerge G)
    (h : ¬HasRookBridge G) (hc : ¬HasRookBridge Gᶜ) (live : N.Nonempty) : HasBalancedSkewPartition
        G :=
  H.cut hg (H.support hg h) (H.flip.support hg.compl hc) live

end Internal.Rook

/- The three by three rook is isomorphic to its complement, so a graph contains it as an induced
subgraph as soon as the complement of the graph does. -/
public theorem Internal.nonempty_rook_of_compl {V : Type*} {G : SimpleGraph V} (r : rookGrid ↪g Gᶜ)
    :
    Nonempty (rookGrid ↪g G) := by
  refine ⟨⟨⟨fun i => r (Rook.dual i), fun i j e => Rook.dual_ne i j (r.injective e)⟩,
    fun {i j} => ?_⟩⟩
  change G.Adj (r (Rook.dual i)) (r (Rook.dual j)) ↔ rookGrid.Adj i j
  have a : Gᶜ.Adj (r (Rook.dual i)) (r (Rook.dual j)) ↔ i ≠ j ∧ ¬rookGrid.Adj i j :=
    r.map_adj_iff.trans (Rook.dual_hit i j)
  by_cases e : i = j
  · subst e
    exact iff_of_false (G.loopless.irrefl _) (rookGrid.loopless.irrefl _)
  · have n : r (Rook.dual i) ≠ r (Rook.dual j) := fun k => e (Rook.dual_ne i j (r.injective k))
    rw [compl_adj] at a
    tauto

open Rook in
/- **Berge graphs with a rook.** Let a finite Berge graph `G` contain an induced copy of the rook
graph, and let neither `G` nor its complement have a rook bridge (`HasRookBridge`). Then this copy
covers all vertices of `G`, or `G` has a balanced skew partition. Together with
`HasRookBridge.properTetra` this implies the cited statement 5.4, without the 2-joins that it
allows.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(5.4)][chudnovsky2006strong]. -/
public theorem _root_.SimpleGraph.IsBerge.rook_or_skew {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) (r : rookGrid ↪g G) (h : ¬HasRookBridge G) (hc : ¬HasRookBridge Gᶜ) :
    Function.Surjective r ∨ HasBalancedSkewPartition G := by
  classical
  obtain ⟨B, F, maxB, inc⟩ := maximize r
  obtain ⟨M, N, H⟩ := F.covered hG maxB
  by_cases live : N.Nonempty
  · exact .inr (H.reduce hG h hc live)
  by_cases small : M.Nonempty
  · exact .inr (HasBalancedSkewPartition.of_compl
      (H.flip.reduce hG.compl hc (by rwa [compl_compl]) small))
  have full (v : V) : v ∈ area B := by
    rcases H.cover v with b | m | n
    · exact b
    · exact (small ⟨v, m⟩).elim
    · exact (live ⟨v, n⟩).elim
  by_cases skew : HasBalancedSkewPartition G
  · exact .inr skew
  left
  intro v
  obtain ⟨i, hi⟩ := full v
  refine ⟨i, ?_⟩
  by_contra ne
  exact skew (F.star hG full i (inc i) hi (Ne.symm ne))

namespace Internal.Rook

/-- A number for each of the six branches `01, 02, 03, 12, 13, 23`: in this order
`1, 2, 3, 6, 7, 11`. -/
def label (e : Branch) : ℕ := 4 * e.val.1.val + e.val.2.val

/-- The cell of the board without its last corner that stands for the edge number `i` of a
branch. -/
def cornerCell (e : Branch) (i : ℕ) : Fin 8 :=
  match label e with
  | 1 => if i = 0 then 2 else 5
  | 2 => 0
  | 3 => 1
  | 6 => 3
  | 7 => 4
  | _ => if i = 0 then 6 else 7

/-- The lengths of the six branches whose line graph is the board without a corner: two for `01` and
`23`, one for the others. -/
def cornerLength (e : Branch) := if label e = 1 ∨ label e = 11 then 2 else 1

/-- It is decidable whether an edge of a branch has a given corner as an end. -/
instance instDecidableAtCorner (d : Branch → ℕ) (e : Branch) (i : ℕ) (v : Fin 4) :
    Decidable (Branch.AtCorner d e i v) := by unfold Branch.AtCorner; infer_instance

/-- Whether two branches have a common corner can be decided. -/
instance instDecidableMeet (e f : Branch) : Decidable (Branch.Meet e f) := by
  unfold Branch.Meet; infer_instance

/-- Two edges of the subdivided tetrahedron have a common end: they follow one another on a branch,
or they lie on two different branches and have the same corner as an end. -/
def tied (d : Branch → ℕ) (e : Branch) (i : ℕ) (f : Branch) (j : ℕ) : Prop :=
  e = f ∧ (i + 1 = j ∨ j + 1 = i) ∨
    e ≠ f ∧ ∃ v, Branch.AtCorner d e i v ∧ Branch.AtCorner d f j v

/-- Whether two edges of the subdivided tetrahedron have a common end can be decided. -/
instance instDecidableTied (d : Branch → ℕ) (e : Branch) (i : ℕ) (f : Branch) (j : ℕ) :
    Decidable (tied d e i f j) := by unfold tied; infer_instance

/-- Different edges belong to different cells of the board without a corner, and two cells are
adjacent exactly when the edges have a common end. -/
theorem cornerTable : ∀ e i, i < cornerLength e → ∀ f j, j < cornerLength f →
    let a := cornerCell e i
    let b := cornerCell f j
    (a = b ↔ e = f ∧ i = j) ∧
      (a ≠ b ∧ (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3) ↔ tied cornerLength e i f j) := by
  have lim : ∀ e, cornerLength e ≤ 2 := by decide +kernel
  have h : ∀ (e f : Branch) (i j : Fin 2), i.val < cornerLength e → j.val < cornerLength f →
      let a := cornerCell e i.val
      let b := cornerCell f j.val
      (a = b ↔ e = f ∧ i.val = j.val) ∧
        (a ≠ b ∧ (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3) ↔
          tied cornerLength e i.val f j.val) := by decide +kernel
  intro e i hi f j hj
  exact h e f ⟨i, hi.trans_le (lim e)⟩ ⟨j, hj.trans_le (lim f)⟩ hi hj

end Internal.Rook

open Rook in
/- The rook graph without a corner is the line graph of the complete graph on four vertices with
two opposite edges subdivided once. So a graph that contains it has an induced line graph of a
subdivided tetrahedron (`HasTetraLine`). -/
public theorem Internal.HasRookCorner.tetra {V : Type*} {G : SimpleGraph V} (h : HasRookCorner G) :
    HasTetraLine G := by
  obtain ⟨r, hr⟩ := h
  refine ⟨cornerLength, fun e i => r (cornerCell e i), ⟨fun a => decide (2 ≤ a.val), ?_⟩, ?_⟩
  · simp only [Nat.odd_iff]
    decide +kernel
  · intro e i hi f j hj
    rw [r.injective.eq_iff, hr]
    exact cornerTable e i hi f j hj

namespace Internal.Rook

/-- The branch `01`, which the path of a rook bridge forms. It has `k + 1` edges if the path has `k`
edges. -/
def flex : Branch := ⟨(0, 1), by decide⟩

/-- The lengths of the other five branches, where `t` says whether the path of the bridge has odd
length. For the branch `01` the value is only a lower bound. -/
def spanSize (t : Bool) (e : Branch) : ℕ :=
  match label e with
  | 1 => 2
  | 2 => 2
  | 6 => if t then 2 else 1
  | 7 => if t then 1 else 2
  | _ => 1

/-- The cell of the board that stands for the edge number `i` of one of the other five branches. -/
def position (t : Bool) (e : Branch) (i : ℕ) : C :=
  match label e with
  | 2 => if t then (if i = 0 then 1 else 7) else (if i = 0 then 2 else 5)
  | 3 => 0
  | 6 => if t then (if i = 0 then 5 else 8) else 4
  | 7 => if t then 3 else (if i = 0 then 7 else 6)
  | _ => if t then 6 else 3

/-- A colouring of the four corners with two colours that fits the parities of the branches. -/
def colour (t : Bool) (i : Fin 4) : Bool := decide (i = 3 ∨ t = false ∧ i = 1)

/-- The cells adjacent to the first vertex of the path of a rook bridge. -/
def startAt (t : Bool) (j : C) : Prop := j = 0 ∨ j = 2 ∨ t = true ∧ j = 1

/-- The cells adjacent to the last vertex of the path of a rook bridge. -/
def stopAt (t : Bool) (j : C) : Prop := j = 4 ∨ t = true ∧ (j = 3 ∨ j = 5) ∨ t = false ∧ j = 7

/-- Whether a cell is adjacent to the first vertex of the path can be decided. -/
instance instDecidableStartAt (t : Bool) (j : C) : Decidable (startAt t j) := by
  unfold startAt; infer_instance
/-- Whether a cell is adjacent to the last vertex of the path can be decided. -/
instance instDecidableStopAt (t : Bool) (j : C) : Decidable (stopAt t j) := by
  unfold stopAt; infer_instance

/-- The other five branches have positive length, which is odd exactly when the two corners have
different colours. -/
theorem fixedSides : ∀ t e, e ≠ flex → 0 < spanSize t e ∧
    (spanSize t e % 2 = 1 ↔ colour t e.val.1 ≠ colour t e.val.2) := by decide +kernel

/-- Every branch has a corner in common with another branch of length at least two. -/
theorem longNeighbor : ∀ t e, ∃ f, f ≠ e ∧ Branch.Meet e f ∧ 2 ≤ spanSize t f := by
  decide +kernel

/-- Among the cells of the other five branches, those adjacent to the first vertex of the path
belong to the edges at the corner `0`, and those adjacent to its last vertex to the edges at the
corner `1`. The cell `1` is not used if the path has even length. -/
theorem fixedEnds : ∀ t e, e ≠ flex → ∀ i, i < spanSize t e →
    let z := position t e i
    (t = false → z ≠ 1) ∧ (startAt t z ↔ Branch.AtCorner (spanSize t) e i 0) ∧
    (stopAt t z ↔ Branch.AtCorner (spanSize t) e i 1) := by decide +kernel

/-- Different edges of the other five branches belong to different cells, and two cells are adjacent
exactly when the edges have a common end. -/
theorem fixedTable : ∀ t e, e ≠ flex → ∀ i, i < spanSize t e → ∀ f, f ≠ flex →
    ∀ j, j < spanSize t f → (position t e i = position t f j ↔ e = f ∧ i = j) ∧
      (rookGrid.Adj (position t e i) (position t f j) ↔ tied (spanSize t) e i f j) := by
  have lim : ∀ t e, spanSize t e ≤ 2 := by decide +kernel
  have h : ∀ t (e f : Branch) (i j : Fin 2), e ≠ flex → f ≠ flex →
      i.val < spanSize t e → j.val < spanSize t f →
      (position t e i.val = position t f j.val ↔ e = f ∧ i.val = j.val) ∧
        (rookGrid.Adj (position t e i.val) (position t f j.val) ↔
          tied (spanSize t) e i.val f j.val) := by decide +kernel
  intro t e ne i hi f nf j hj
  exact h t e f ⟨i, hi.trans_le (lim t e)⟩ ⟨j, hj.trans_le (lim t f)⟩ ne nf hi hj

variable {V : Type*} {G : SimpleGraph V}

/-- A rook bridge gives a nondegenerate line graph of a subdivided tetrahedron. The value `t` says
whether its path has odd length. -/
theorem bridgeTetra (r : rookGrid ↪g G) (p : ℕ → V) (k : ℕ) (pos : 0 < k)
    (path : InducedSeq G p k) (out : ∀ i ≤ k, ∀ j, p i ≠ r j) (t : Bool)
    (par : (k % 2 = 1 ↔ t = true))
    (ends : ∀ i ≤ k, ∀ j, (t = false → j ≠ 1) →
      (G.Adj (p i) (r j) ↔ i = 0 ∧ startAt t j ∨ i = k ∧ stopAt t j)) :
    HasProperTetraLine G := by
  let d (e : Branch) := if e = flex then k + 1 else spanSize t e
  let w (e : Branch) (i : ℕ) := if e = flex then p i else r (position t e i)
  have fixed (e : Branch) (ne : e ≠ flex) (i v) :
      Branch.AtCorner d e i v ↔ Branch.AtCorner (spanSize t) e i v := by
    simp only [Branch.AtCorner, d, ne, ↓reduceIte]
  have cross (i : ℕ) (hi : i ≤ k) (e : Branch) (ne : e ≠ flex) (j : ℕ)
      (hj : j < spanSize t e) :
      G.Adj (p i) (r (position t e j)) ↔
        ∃ v, Branch.AtCorner d flex i v ∧ Branch.AtCorner d e j v := by
    obtain ⟨away, h₀, h₁⟩ := fixedEnds t e ne j hj
    rw [ends i hi _ away, h₀, h₁, ← fixed e ne, ← fixed e ne]
    have h (v) : Branch.AtCorner d flex i v ↔ i = 0 ∧ v = 0 ∨ i = k ∧ v = 1 := by
      simp [Branch.AtCorner, d, flex]
    constructor
    · rintro (⟨eq, a⟩ | ⟨eq, a⟩)
      · exact ⟨0, (h _).mpr (.inl ⟨eq, rfl⟩), a⟩
      · exact ⟨1, (h _).mpr (.inr ⟨eq, rfl⟩), a⟩
    · rintro ⟨v, hit, a⟩
      rcases (h _).mp hit with ⟨eq, rfl⟩ | ⟨eq, rfl⟩
      · exact .inl ⟨eq, a⟩
      · exact .inr ⟨eq, a⟩
  refine ⟨d, w, ⟨⟨colour t, ?_⟩, ?_⟩, ?_⟩
  · intro e
    rw [Nat.odd_iff]
    by_cases ne : e = flex
    · subst e
      simp only [d, ↓reduceIte]
      cases t <;> simp [colour, flex] at par ⊢ <;> omega
    · simpa [d, ne] using fixedSides t e ne
  · intro e i hi f j hj
    by_cases a : e = flex
    · subst e
      have ik : i ≤ k := by simpa [d] using hi
      by_cases b : f = flex
      · subst f
        have jk : j ≤ k := by simpa [d] using hj
        simp only [w, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        exact ⟨⟨path.inj ik jk, congrArg p⟩,
          (path.adj_iff ik jk).trans (by omega)⟩
      · have fj : j < spanSize t f := by simpa [d, b] using hj
        simp only [w, ↓reduceIte, b, Ne.symm b, false_and, ne_eq,
          not_false_eq_true, true_and, false_or]
        exact ⟨iff_false_intro (out i ik _), cross i ik f b j fj⟩
    · have ei : i < spanSize t e := by simpa [d, a] using hi
      by_cases b : f = flex
      · subst f
        have jk : j ≤ k := by simpa [d] using hj
        simp only [w, ↓reduceIte, a, false_and, ne_eq, not_false_eq_true, true_and,
          false_or]
        rw [G.adj_comm, cross j jk e a i ei]
        exact ⟨iff_false_intro (out j jk _).symm, exists_congr fun _ => and_comm⟩
      · have fj : j < spanSize t f := by simpa [d, b] using hj
        simp only [w, a, b, ↓reduceIte, r.injective.eq_iff, r.map_adj_iff, fixed e a, fixed f b]
        exact fixedTable t e a i ei f b j fj
  · intro e
    obtain ⟨f, ne, meet, two⟩ := longNeighbor t e
    refine ⟨f, ne, meet, ?_⟩
    unfold d
    split
    · omega
    · exact two

end Internal.Rook

open Rook in
/- A graph with a rook bridge contains a nondegenerate line graph of a subdivided tetrahedron
(`HasProperTetraLine`). -/
public theorem Internal.HasRookBridge.properTetra {V : Type*} {G : SimpleGraph V}
    (h : HasRookBridge G) : HasProperTetraLine G := by
  obtain ⟨r, p, k, pos, path, out, h⟩ := h
  rcases h with ⟨odd, ends⟩ | ⟨even, ends⟩
  · refine bridgeTetra r p k pos path out true (by simp [Nat.odd_iff.mp odd]) ?_
    intro i hi j _
    rw [ends _ hi]
    simp only [startAt, stopAt, Bool.true_eq_false, true_and, false_and, or_false]
    tauto
  · refine bridgeTetra r p k pos path out false (by simp [Nat.even_iff.mp even]) ?_
    intro i hi j hj
    rw [ends _ hi _ (hj rfl)]
    simp [startAt, stopAt]

end SimpleGraph.Berge
