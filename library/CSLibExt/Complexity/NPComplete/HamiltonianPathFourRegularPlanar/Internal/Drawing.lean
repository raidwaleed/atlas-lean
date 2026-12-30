/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsMemNP
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# The edges at an expanded vertex

Expand every vertex of a cubic graph `G` to a triangle, and replace one edge of one triangle by a
path with two inner vertices, each of which carries a block. The star of a vertex `v` of `G`
consists of the edges of its triangle and the three edges that leave it, and at one vertex also of
the edges of the path and of the blocks.

This module gives every edge of a star a horizontal and a vertical place, `posX` and `posY`. They
depend only on the sides of the three neighbors of `v` in an order `SimpleGraph.VisibleOrder` of
`G`, and on the edge `tri s` of the triangle that the path replaces. Hence the condition of such an
order on the line graph has only finitely many cases inside one star, and `near_visible` checks
them all.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal

/-! ### One star -/

/-- The edges at an expanded vertex: the edge `tri i` of its triangle that misses the corner `i`,
the edge `ext i` that leaves the triangle at the corner `i`, and the edges `a`, `k`, `b`, `p i`,
`q i` of the path and the blocks that replace one edge of a triangle. -/
inductive Node | tri (i : Fin 3) | ext (i : Fin 3) | a | k | b | p (i : Fin 8) | q (i : Fin 8)
  deriving DecidableEq, Fintype

/-- The ends of the edges in `Node`: the corners `inn i` of the triangle, the other ends `out i` of
the edges `ext i`, the inner vertices `g` and `h` of the path, and the vertices `p i` and `q i` of
the blocks. -/
inductive Corner | inn (i : Fin 3) | out (i : Fin 3) | g | h | p (i : Fin 5) | q (i : Fin 5)
  deriving DecidableEq, Fintype

/-- The smaller of the two elements of `Fin 3` other than `i`. -/
def low (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- The larger of the two elements of `Fin 3` other than `i`. -/
def high (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

/-- The eight edges of a block attached at `r`: the edge from `r` to `f 0`, and the complete graph
on `f 1, …, f 4` with the edge from `f 1` to `f 2` subdivided by `f 0`. -/
def block {α : Type*} (r : α) (f : Fin 5 → α) : Fin 8 → α × α :=
  ![(r, f 0), (f 0, f 1), (f 0, f 2), (f 1, f 3), (f 1, f 4), (f 2, f 3), (f 2, f 4), (f 3, f 4)]

/-- The two ends of each edge at an expanded vertex, if the path replaces the edge `tri s`. -/
def ends (s : Fin 3) : Node → Corner × Corner
  | .tri i => (.inn (low i), .inn (high i))
  | .ext i => (.inn i, .out i)
  | .a => (.inn (low s), .g)
  | .k => (.g, .h)
  | .b => (.inn (high s), .h)
  | .p i => block .g .p i
  | .q i => block .h .q i

instance instDecidableMeet {α : Type} [DecidableEq α] (e f : α × α) :
    Decidable (ThreeColorabilityLineGraphs.Meet e f) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The edges at an expanded vertex: `tri i` and `ext i` if the path is elsewhere (`none`), and all
edges but `tri s` if the path replaces `tri s` (`some s`). -/
def Valid : Option (Fin 3) → Node → Prop
  | _, .ext _ => True
  | o, .tri i => o ≠ some i
  | o, _ => o ≠ none

instance instDecidableValid (o : Option (Fin 3)) (n : Node) : Decidable (Valid o n) := by
  cases n <;> unfold Valid <;> infer_instance

/-- The edges `e` and `f` at an expanded vertex are different, occur there and share an end. -/
def Near (o : Option (Fin 3)) (e f : Node) : Prop :=
  e ≠ f ∧ Valid o e ∧ Valid o f ∧
    ThreeColorabilityLineGraphs.Meet (ends (o.getD 0) e) (ends (o.getD 0) f)

instance instDecidableNear (o : Option (Fin 3)) (e f : Node) : Decidable (Near o e f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

-- Two edges `ext i` and `ext j` are never adjacent at an expanded vertex.
theorem near_ext {o : Option (Fin 3)} {i j : Fin 3} : ¬Near o (.ext i) (.ext j) := by
  revert o i j
  decide

-- An edge at an expanded vertex shares an end with exactly four other edges there, or with two if
-- it is an edge `ext i`.
theorem card_near : ∀ (o : Option (Fin 3)) (n : Node), Valid o n →
    (Finset.univ.filter (Near o n)).card = if ∃ i, n = .ext i then 2 else 4 := by
  decide +kernel

/-! ### The order inside a star -/

/-- The sides of the three neighbors of a vertex: `0` for an earlier neighbor on the left, `2` for
an earlier neighbor on the right, and `1` for a later neighbor. -/
abbrev Sides := Fin 3 → Fin 3

/-- The sides `w 0`, `w 1`, `w 2` do not decrease, and they are neither all `0` nor all `2`. -/
def Clockwise (w : Sides) : Prop :=
  (w 1 = 0 → w 0 = 0) ∧ w 2 ≠ 0 ∧ w 0 ≠ 2 ∧ (w 1 = 2 → w 2 = 2)

private instance instDecidablePredClockwise : DecidablePred Clockwise :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The horizontal places of the eight edges of a block, relative to each other. -/
def blockX : Fin 8 → ℕ := ![0, 7, 1, 5, 6, 2, 3, 4]

/-- The vertical places of the eight edges of a block, relative to each other. -/
def blockY : Fin 8 → ℕ := ![1, 0, 2, 3, 4, 5, 7, 6]

/-- The horizontal places of the edges `tri i`. -/
def triX : Fin 3 → ℕ := ![82, 42, 22]

/-- The vertical places of the edges `tri i`, which depend on whether `w 1 = 2`. -/
def triY (w : Sides) : Fin 3 → ℕ := if w 1 = 2 then ![41, 1, 61] else ![61, 1, 41]

/-- The horizontal place of each edge at an expanded vertex whose neighbors have the sides `w`, if
the path replaces `tri s`. -/
def posX (w : Sides) (s : Fin 3) : Node → ℕ
  | .tri i => triX i
  | .ext i => match w i with
    | 0 => 1 - i
    | 1 => ![2, 62, 102] i
    | 2 => 202 - i
  | .a => triX s
  | .k => triX s + 9
  | .b => triX s + 18
  | .p i => triX s + if s = 0 then 8 - blockX i else 1 + blockX i
  | .q i => triX s + if s = 0 then 17 - blockX i else 10 + blockX i

/-- The vertical place of each edge at an expanded vertex whose neighbors have the sides `w`, if the
path replaces `tri s`. Only the edges to earlier neighbors get `0`. -/
def posY (w : Sides) (s : Fin 3) : Node → ℕ
  | .tri i => triY w i
  | .ext i => if w i = 1 then ![21, 81, 22] i else 0
  | .a => triY w s + if s = 0 then 18 else 0
  | .k => triY w s + 9
  | .b => triY w s + if s = 0 then 0 else 18
  | .p i => triY w s + if s = 0 then 10 + blockY i else 1 + blockY i
  | .q i => triY w s + if s = 0 then 1 + blockY i else 10 + blockY i

/-- The edge `c` lies strictly between `e` and `f` in `posX`, and below the higher of them in
`posY`. -/
def Hides (w : Sides) (s : Fin 3) (e f c : Node) : Prop :=
  posX w s e < posX w s c ∧ posX w s c < posX w s f ∧ posY w s c < max (posY w s e) (posY w s f)

private instance instDecidableHides (w : Sides) (s : Fin 3) (e f c : Node) :
    Decidable (Hides w s e f c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The edge `c` is no edge to a later neighbor, and no edge that shares an end with `c` is higher
than both `e` and `f` in `posY`. -/
def Done (w : Sides) (o : Option (Fin 3)) (e f c : Node) : Prop :=
  (∀ i, c = .ext i → w i ≠ 1) ∧
    ∀ d, Near o c d → posY w (o.getD 0) d ≤ max (posY w (o.getD 0) e) (posY w (o.getD 0) f)

private instance instDecidableDone (w : Sides) (o : Option (Fin 3)) (e f c : Node) :
    Decidable (Done w o e f c) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- For clockwise sides, if two adjacent edges `e` and `f` at an expanded vertex hide an edge `c`
-- there, then `Done` holds for them.
set_option maxRecDepth 100000 in
theorem near_visible (o : Option (Fin 3)) : ∀ w, Clockwise w → ∀ e f, Near o e f →
    ∀ c, Valid o c → Hides w (o.getD 0) e f c → Done w o e f c := by
  rcases o with _ | s
  · decide +kernel
  · fin_cases s
    · decide +kernel
    · decide +kernel
    · decide +kernel

-- For clockwise sides, different edges at an expanded vertex have different horizontal places.
theorem posX_inj : ∀ o w, Clockwise w → ∀ e f, Valid o e → Valid o f →
    posX w (o.getD 0) e = posX w (o.getD 0) f → e = f := by
  decide +kernel

-- For clockwise sides, different edges at an expanded vertex that are not edges to earlier
-- neighbors have different vertical places.
theorem posY_inj : ∀ o w, Clockwise w → ∀ e f, Valid o e → Valid o f →
    (∀ i, e = .ext i → w i = 1) → (∀ i, f = .ext i → w i = 1) →
    posY w (o.getD 0) e = posY w (o.getD 0) f → e = f := by
  decide +kernel

-- An edge that is not an edge to an earlier neighbor has a horizontal place in `2, …, 199`.
theorem posX_bounds : ∀ w s n, (∀ i, n = .ext i → w i = 1) →
    2 ≤ posX w s n ∧ posX w s n < 200 := by
  decide +kernel

-- An edge that is not an edge to an earlier neighbor has a vertical place in `1, …, 199`.
theorem posY_bounds : ∀ w s n, (∀ i, n = .ext i → w i = 1) →
    1 ≤ posY w s n ∧ posY w s n < 200 := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal
