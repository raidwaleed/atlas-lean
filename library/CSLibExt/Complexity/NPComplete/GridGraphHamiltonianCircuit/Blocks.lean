/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Tour
import Mathlib.Tactic

/-!
# The blocks of the grid graph of a formula

The grid graph of a formula is put together from pictures of eight by eight positions. There is a
row of blocks at the top, one for each clause and one at the bottom, and a column of blocks on the
left, one for each variable and one on the right. For the clause `x ∨ ¬ y` the points are:

    ........|........|........|.
    ........|........|........|.
    ...#####|####.###|####.###|#
    ...#....|.###.#..|.###.#..|#
    ...#....|##.###..|##.###..|#
    ...#....|####....|####....|#
    ...#.###|#..#####|#..#####|#
    ...#.#..|####....|####....|.
    ...#.###|#..#####|#..#####|#
    ...#....|####....|######..|#
    ...#####|#..#####|#....###|#
    ........|######..|######..|.
    ...#####|#....###|#..#####|#
    ...#....|######..|####....|#
    ...#.###|#..#####|#..#####|#
    ...#.#..|####....|####....|.
    ...#.###|#..#####|#..#####|#
    ...#....|####....|####....|#
    ...#....|##.###..|##.###..|#
    ...#....|.###.#..|.###.#..|#
    ...#####|####.###|####.###|#

* A variable is a *rail*: two vertical sides, joined by *rungs* on the odd rows and closed at both
  ends. *Lines* run from left to right on the even rows. The inner points of rungs and lines have
  two neighbours, so a tour uses all their edges, and at a point of a side it uses exactly one of
  the two vertical edges. So it uses every other edge of the sides. Which ones is the state of the
  rail, one for each truth value, and the lines cross the rail in both states.
* Where a variable occurs in a clause, the picture is changed at the right side of the rail. There,
  a tour can join the two middle lines of the clause row if the state of the rail makes the literal
  true, and only then.
* The wiring on the left and right joins the lines in pairs, in such a way that a tour has to join
  the two middle lines of every clause row at some rail.

Everything about a single block is a finite fact. A tour uses the edges of a block in one of a few
ways: `fill` lists them row by row, `mem_fill` proves that the list is complete, and the facts that
the correctness proof needs are then evaluated by the kernel (`borders`, `cut` and `good_pick`).
The pictures were drawn for this formalization.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks

/- The kinds of block rows: at the top, of a clause, at the bottom, or outside the picture. -/
inductive Band
  | top | mid | bot | out
  deriving DecidableEq

/- The kinds of block columns: on the left, of a variable, on the right, or outside the picture. -/
inductive Strip
  | left | rail | right | out
  deriving DecidableEq

/- The picture of a block, one binary numeral per row, for its variable's sign in the clause. -/
def pic : Band → Strip → Option Bool → List ℕ
  | .top, .left, _ =>
    [0b00000000,
     0b00000000,
     0b00011111,
     0b00010000,
     0b00010000,
     0b00010000,
     0b00010111,
     0b00010100]
  | .top, .rail, _ =>
    [0b00000000,
     0b00000000,
     0b11110111,
     0b01110100,
     0b11011100,
     0b11110000,
     0b10011111,
     0b11110000]
  | .top, .right, _ =>
    [0b00000000,
     0b00000000,
     0b10000000,
     0b10000000,
     0b10000000,
     0b10000000,
     0b10000000,
     0b00000000]
  | .mid, .left, _ =>
    [0b00010111,
     0b00010000,
     0b00011111,
     0b00000000,
     0b00011111,
     0b00010000,
     0b00010111,
     0b00010100]
  | .mid, .rail, none =>
    [0b10011111,
     0b11110000,
     0b10011111,
     0b11110000,
     0b10011111,
     0b11110000,
     0b10011111,
     0b11110000]
  | .mid, .rail, some true =>
    [0b10011111,
     0b11110000,
     0b10011111,
     0b11111100,
     0b10000111,
     0b11111100,
     0b10011111,
     0b11110000]
  | .mid, .rail, some false =>
    [0b10011111,
     0b11111100,
     0b10000111,
     0b11111100,
     0b10011111,
     0b11110000,
     0b10011111,
     0b11110000]
  | .mid, .right, _ =>
    [0b10000000,
     0b10000000,
     0b10000000,
     0b00000000,
     0b10000000,
     0b10000000,
     0b10000000,
     0b00000000]
  | .bot, .left, _ =>
    [0b00010111,
     0b00010000,
     0b00010000,
     0b00010000,
     0b00011111]
  | .bot, .rail, _ =>
    [0b10011111,
     0b11110000,
     0b11011100,
     0b01110100,
     0b11110111]
  | .bot, .right, _ =>
    [0b10000000,
     0b10000000,
     0b10000000,
     0b10000000,
     0b10000000]
  | _, _, _ => []

/- Whether the picture of a block has a point in row `i` and column `j`, both below `8`. -/
def isPt (b : Band) (s : Strip) (o : Option Bool) (i j : ℕ) : Bool :=
  ((pic b s o).getD i 0).testBit (7 - j)

/- The points of a block and, for `i = 8`, those of the first row of the block below it. -/
def isPt' (b : Band) (s : Strip) (o : Option Bool) (i j : ℕ) : Bool :=
  if i = 8 then
    match b with
    | .top | .mid => isPt .mid s none 0 j
    | _ => false
  else isPt b s o i j

/- Whether a line runs from left to right in a row of a block row. -/
def line : Band → ℕ → Bool
  | .top, i => i == 2 || i == 6
  | .mid, i => i % 2 == 0
  | .bot, i => i == 0 || i == 4
  | .out, _ => false

/- The columns in which used edges cross between block rows, for the state of the rail. -/
def side : Strip → Bool → ℕ → Bool
  | .left, _, j => j == 3 || j == 5
  | .rail, a, j => a && (j == 0 || j == 3)
  | _, _, _ => false

/- The used edges on the left border of a block. -/
def lefts (b : Band) : Strip → ℕ → Bool
  | .rail, i | .right, i => line b i
  | _, _ => false

/- The used edges on the right border of a block. -/
def rights (b : Band) : Strip → ℕ → Bool
  | .left, i | .rail, i => line b i
  | _, _ => false

/- The used edges on the top border of a block, for the state of the rail. -/
def tops : Band → Strip → Bool → ℕ → Bool
  | .mid, s, a, j | .bot, s, a, j => side s a j
  | _, _, _, _ => false

/- The used edges on the bottom border of a block, for the state of the rail. -/
def bots : Band → Strip → Bool → ℕ → Bool
  | .top, s, a, j | .mid, s, a, j => side s a j
  | _, _, _, _ => false

/-! ### Listing the tours of a block -/

/- The used edges of a block to the right and down, row by row. -/
abbrev Used := List (List Bool × List Bool)

/- The ways to use the right and down edges at a position, with the notation of `okCell`. -/
private def choices (p q l u : Bool) : List (Bool × Bool) :=
  match p, l, u with
  | false, false, false => [(false, false)]
  | false, _, _ => []
  | true, true, true => [(false, false)]
  | true, false, false => bif q then [(true, true)] else []
  | true, _, _ => (true, false) :: bif q then [(false, true)] else []

private theorem mem_choices : ∀ p q l u r d : Bool, okCell p q l u r d = true →
    (r, d) ∈ choices p q l u := by
  decide

/- All ways to use the edges along a row with points `p` above a row with points `q`, when `l`
says whether the edge entering from the left is used and `u` which edges entering from above are. -/
private def fillRow : List Bool → List Bool → Bool → List Bool → Used
  | p :: ps, q :: qs, l, u :: us =>
    (choices p q l u).flatMap fun e =>
      (fillRow ps qs e.1 us).map fun x => (e.1 :: x.1, e.2 :: x.2)
  | _, _, _, _ => [([], [])]

/- All choices of used edges in a block that satisfy `okCell`, given its left and top borders. -/
@[no_expose] def fill : List (List Bool) → List Bool → List Bool → List Used
  | p :: q :: ps, l :: ls, u =>
    (fillRow p q l u).flatMap fun x => (fill (q :: ps) ls x.2).map (x :: ·)
  | _, _, _ => [[]]

private theorem mem_fillRow (n : ℕ) (p q u r d : ℕ → Bool) (l : Bool)
    (h : ∀ j < n, okCell (p j) (q j) (j.casesOn l r) (u j) (r j) (d j) = true) :
    ((List.range n).map r, (List.range n).map d) ∈
      fillRow ((List.range n).map p) ((List.range n).map q) l ((List.range n).map u) := by
  induction n generalizing p q u r d l with
  | zero => simp [fillRow]
  | succ n ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, fillRow]
    refine List.mem_flatMap.mpr ⟨(r 0, d 0), mem_choices _ _ _ _ _ _ (h 0 (by omega)), ?_⟩
    refine List.mem_map.mpr ⟨_, ih _ _ _ (r ∘ Nat.succ) (d ∘ Nat.succ) _ fun j hj => ?_, rfl⟩
    have := h (j + 1) (by omega)
    cases j <;> exact this

/- `fill` lists every choice of used edges that satisfies `okCell` and fits the two borders. -/
theorem mem_fill (m n : ℕ) (p r d : ℕ → ℕ → Bool) (l u : ℕ → Bool)
    (h : ∀ i < m, ∀ j < n, okCell (p i j) (p (i + 1) j) (j.casesOn (l i) (r i))
      (i.casesOn (u j) fun i => d i j) (r i j) (d i j) = true) :
    (List.range m).map (fun i => ((List.range n).map (r i), (List.range n).map (d i))) ∈
      fill ((List.range (m + 1)).map fun i => (List.range n).map (p i)) ((List.range m).map l)
        ((List.range n).map u) := by
  induction m generalizing p r d l u with
  | zero => simp [fill]
  | succ m ih =>
    rw [List.range_succ_eq_map (n := m + 1), List.range_succ_eq_map (n := m)]
    simp only [List.map_cons, List.map_map, fill]
    refine List.mem_flatMap.mpr ⟨((List.range n).map (r 0), (List.range n).map (d 0)),
      mem_fillRow _ _ _ _ _ _ _ fun j hj => h 0 (by omega) j hj, ?_⟩
    have := ih (fun i => p (i + 1)) (fun i => r (i + 1)) (fun i => d (i + 1)) (fun i => l (i + 1))
      (d 0) fun i hi j hj => by
        have := h (i + 1) (by omega) j hj
        cases i <;> exact this
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map] at this
    exact List.mem_map.mpr ⟨_, this, rfl⟩

/- Whether the edge to the right of the position in row `i` and column `j` is used. -/
def rt (x : Used) (i j : ℕ) : Bool := (x.getD i ([], [])).1.getD j false

/- Whether the edge below the position in row `i` and column `j` is used. -/
def dn (x : Used) (i j : ℕ) : Bool := (x.getD i ([], [])).2.getD j false

/- The tours of a block: the choices of `fill` for its points, if `a` is the state of the rail. -/
def tours (b : Band) (s : Strip) (o : Option Bool) (a : Bool) : List Used :=
  fill ((List.range 9).map fun i => (List.range 8).map (isPt' b s o i))
    ((List.range 8).map (lefts b s)) ((List.range 8).map (tops b s a))

/- A tour of a block has the borders `rights` and `bots`; at the top, `dn x 7 0` is the state. -/
theorem borders : ∀ b s o a, ∀ x ∈ tours b s o a, (∀ i < 8, rt x i 7 = rights b s i) ∧
    ∀ j < 8, dn x 7 j = bots b s (if b = .top then dn x 7 0 else a) j := by
  intro b s
  cases b <;> cases s <;> decide +kernel

/-! ### Paths inside a block -/

/- The neighbours of a position along used edges inside the block. -/
private def nbrs (x : Used) (c : ℕ × ℕ) : List (ℕ × ℕ) :=
  (if c.2 < 7 ∧ rt x c.1 c.2 = true then [(c.1, c.2 + 1)] else []) ++
  ((if c.1 < 7 ∧ dn x c.1 c.2 = true then [(c.1 + 1, c.2)] else []) ++
  ((if 0 < c.2 ∧ rt x c.1 (c.2 - 1) = true then [(c.1, c.2 - 1)] else []) ++
  (if 0 < c.1 ∧ dn x (c.1 - 1) c.2 = true then [(c.1 - 1, c.2)] else [])))

/- At most `n` steps along used edges from `c`, not going back to `p` at first. -/
private def walk (x : Used) : ℕ → ℕ × ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, _, c => [c]
  | n + 1, p, c => c :: ((nbrs x c).filter (· ≠ p)).head?.elim [] (walk x n c)

/- The positions met from `c` along used edges inside the block, in at most `40` steps. -/
@[no_expose] def path (x : Used) (c : ℕ × ℕ) : List (ℕ × ℕ) := walk x 40 c c

/- The set `A` contains both or none of the ends of every used edge inside the block. -/
def Closed (x : Used) (A : ℕ → ℕ → Prop) : Prop :=
  (∀ i < 8, ∀ j < 7, rt x i j = true → (A i j ↔ A i (j + 1))) ∧
    ∀ i < 7, ∀ j < 8, dn x i j = true → (A i j ↔ A (i + 1) j)

private theorem mem_nbrs {x : Used} {A : ℕ → ℕ → Prop} (hA : Closed x A) {c q : ℕ × ℕ}
    (h₁ : c.1 < 8) (h₂ : c.2 < 8) (hq : q ∈ nbrs x c) :
    (q.1 < 8 ∧ q.2 < 8) ∧ (A q.1 q.2 ↔ A c.1 c.2) := by
  obtain ⟨i, j⟩ := c
  simp only [nbrs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hq h₁ h₂
  rcases hq with ⟨⟨h, h'⟩, rfl⟩ | ⟨⟨h, h'⟩, rfl⟩ | ⟨⟨h, h'⟩, rfl⟩ | ⟨⟨h, h'⟩, rfl⟩
  · exact ⟨⟨h₁, by simp only; omega⟩, (hA.1 i h₁ j h h').symm⟩
  · exact ⟨⟨by simp only; omega, h₂⟩, (hA.2 i h j h₂ h').symm⟩
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact ⟨⟨h₁, by simp only; omega⟩, hA.1 i h₁ j (by omega) h'⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨⟨by simp only; omega, h₂⟩, hA.2 i (by omega) j h₂ h'⟩

private theorem mem_walk {x : Used} {A : ℕ → ℕ → Prop} (hA : Closed x A) (n : ℕ) (p c : ℕ × ℕ)
    (h₁ : c.1 < 8) (h₂ : c.2 < 8) : ∀ q ∈ walk x n p c, (A q.1 q.2 ↔ A c.1 c.2) := by
  induction n generalizing p c with
  | zero => intro q hq; rw [walk, List.mem_singleton] at hq; rw [hq]
  | succ n ih =>
    intro q hq
    rw [walk, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · cases h : ((nbrs x c).filter (· ≠ p)).head? with
      | none => rw [h] at hq; simp at hq
      | some e =>
        have he := mem_nbrs hA h₁ h₂ (List.mem_filter.mp (List.mem_of_mem_head? h)).1
        rw [h, Option.elim_some] at hq
        exact (ih _ _ he.1.1 he.1.2 q hq).trans he.2

/- A closed set contains both or none of two positions joined inside the block. -/
theorem mem_path {x : Used} {A : ℕ → ℕ → Prop} (hA : Closed x A) {i j i' j' : ℕ} (h₁ : i < 8)
    (h₂ : j < 8) (h : (i', j') ∈ path x (i, j)) : A i j ↔ A i' j' :=
  (mem_walk hA _ _ _ h₁ h₂ _ h).symm

/-! ### A clause without a true literal -/

/- The positions joined to the two upper lines or the top border, as binary digits of a number. -/
def upper (s : Strip) (a : Bool) (x : Used) : ℕ :=
  (((List.range 3).filter (lefts .mid s)).flatMap (fun i => path x (i, 0)) ++
    (((List.range 3).filter (rights .mid s)).flatMap (fun i => path x (i, 7)) ++
      ((List.range 8).filter (tops .mid s a)).flatMap fun j => path x (0, j))).foldl
    (fun m c => m ||| 2 ^ (8 * c.1 + c.2)) 0

/- No used edge leaves `U`, which has the upper lines and the top border, not the lower ones. -/
structure Cut (s : Strip) (a : Bool) (x : Used) (U : ℕ) : Prop where
  right : ∀ i < 8, ∀ j < 7, rt x i j = true →
    U.testBit (8 * i + j) = U.testBit (8 * i + (j + 1))
  down : ∀ i < 7, ∀ j < 8, dn x i j = true →
    U.testBit (8 * i + j) = U.testBit (8 * (i + 1) + j)
  line : ∀ i < 8, (lefts .mid s i = true → U.testBit (8 * i + 0) = decide (i < 3)) ∧
    (rights .mid s i = true → U.testBit (8 * i + 7) = decide (i < 3))
  side : ∀ j < 8, (tops .mid s a j = true → U.testBit (8 * 0 + j) = true) ∧
    (bots .mid s a j = true → U.testBit (8 * 7 + j) = false)

private instance instDecidableCut (s : Strip) (a : Bool) (x : Used) (U : ℕ) :
    Decidable (Cut s a x U) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/- Without a true literal, every tour of a clause block is cut in two by `upper`. -/
theorem cut : ∀ s o a, (s = .rail → o ≠ some a) → ∀ x ∈ tours .mid s o a,
    Cut s a x (upper s a x) := by
  intro s
  cases s <;> decide +kernel

/-! ### Tours with a flip in every clause -/

/- The pairs of border positions to join, given the state and whether the middle lines join. -/
def links : Band → Strip → Bool → Bool → List ((ℕ × ℕ) × (ℕ × ℕ))
  | .top, .left, _, _ => [((7, 5), (6, 7)), ((7, 3), (2, 7))]
  | .mid, .left, _, _ =>
    [((7, 5), (6, 7)), ((7, 3), (4, 7)), ((0, 5), (0, 7)), ((0, 3), (2, 7))]
  | .bot, .left, _, _ => [((0, 5), (0, 7)), ((0, 3), (4, 7))]
  | .top, .rail, a, _ =>
    [((2, 0), (2, 7)), ((6, 0), (6, 7))] ++ if a then [((7, 0), (7, 3))] else []
  | .mid, .rail, a, false =>
    [((0, if a then 3 else 0), (0, 7)), ((2, 0), (2, 7)), ((4, 0), (4, 7)), ((6, 0), (6, 7))] ++
      if a then [((7, 0), (7, 3))] else []
  | .mid, .rail, a, true =>
    [((0, if a then 3 else 0), (0, 7)), ((2, 0), (4, 0)), ((2, 7), (4, 7)), ((6, 0), (6, 7))] ++
      if a then [((7, 0), (7, 3))] else []
  | .bot, .rail, a, _ => [((0, if a then 3 else 0), (0, 7)), ((4, 0), (4, 7))]
  | .top, .right, _, _ => [((2, 0), (6, 0))]
  | .mid, .right, _, _ => [((0, 0), (2, 0)), ((4, 0), (6, 0))]
  | .bot, .right, _, _ => [((0, 0), (4, 0))]
  | _, _, _, _ => []

/- The first tour of a block that has the bottom border `bots` and joins the pairs in `links`. -/
def pick (b : Band) (s : Strip) (o : Option Bool) (a f : Bool) : Used :=
  ((tours b s o a).find? fun x => (List.range 8).all (fun j => dn x 7 j == bots b s a j) &&
    (links b s a f).all fun e => (path x e.1).contains e.2).getD []

/- The middle lines join (`f`) only in a clause block whose literal the state `a` makes true. -/
def Fits (b : Band) (s : Strip) (o : Option Bool) (a f : Bool) : Prop :=
  f = true → b = .mid ∧ s = .rail ∧ o = some a

private instance instDecidableFits (b : Band) (s : Strip) (o : Option Bool) (a f : Bool) :
    Decidable (Fits b s o a f) := by
  unfold Fits
  infer_instance

/- The ends of the lines of a block, and `(7, 0)` if the edge below that position is used. -/
def ends (b : Band) (s : Strip) (a : Bool) : List (ℕ × ℕ) :=
  ((List.range 8).filter (lefts b s)).map (·, 0) ++
    (((List.range 8).filter (rights b s)).map (·, 7) ++ if bots b s a 0 then [(7, 0)] else [])

/- The edges `x` satisfy `okCell`, fit the borders, join the `links` and all points to `ends`. -/
structure Good (b : Band) (s : Strip) (o : Option Bool) (a f : Bool) (x : Used) : Prop where
  cell : ∀ i < 8, ∀ j < 8, okCell (isPt' b s o i j) (isPt' b s o (i + 1) j)
    (if j = 0 then lefts b s i else rt x i (j - 1))
    (if i = 0 then tops b s a j else dn x (i - 1) j) (rt x i j) (dn x i j) = true
  right : ∀ i < 8, rt x i 7 = rights b s i
  bottom : ∀ j < 8, dn x 7 j = bots b s a j
  cover : ∀ i < 8, ∀ j < 8, isPt b s o i j = true →
    ((ends b s a).any fun c => (path x c).contains (i, j)) = true
  link : ∀ e ∈ links b s a f, e.2 ∈ path x e.1

private instance instDecidableGood (b : Band) (s : Strip) (o : Option Bool) (a f : Bool)
    (x : Used) : Decidable (Good b s o a f x) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/- If `Fits` allows the choice `f`, then the tour `pick` of the block is good. -/
theorem good_pick : ∀ b s o a f, Fits b s o a f → Good b s o a f (pick b s o a f) := by
  intro b s
  cases b <;> cases s <;> decide +kernel

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks
