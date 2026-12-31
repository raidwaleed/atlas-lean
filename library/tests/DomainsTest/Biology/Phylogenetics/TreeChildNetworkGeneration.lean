/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeChildNetworkGeneration

/-!
# Tests of insertion and rotation

The rooted tree has arcs $\rho\to a$, $a\to b$, $a\to3$, $b\to1$, and $b\to2$.
The two-edge rotation moves leaf $3$ under the new reticulation and leaf $4$ under its
first parent. The tests distinguish head ancestry from tail ancestry, and check the
incomparability of parents in the resulting graph.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (four-leaf example and normality criterion)][atlasTreeChildGeneration].
-/

namespace DomainsTest.Biology.Phylogenetics.TreeChildNetworkGeneration

open Domains.Biology.Phylogenetics.TreeChildNetworkGeneration Straddle Relation

private inductive Base where
  | root | a | b | one | two | three
  deriving DecidableEq

open Base

private def pred : Base → Base
  | root | a => root
  | b | three => a
  | one | two => b

private def tree : Digraph Base where
  Adj x y := y ≠ root ∧ pred y = x

private def height : Base → Nat
  | root => 0
  | a => 1
  | b | three => 2
  | one | two => 3

private theorem rises {x y : Base} (h : tree.Adj x y) : height x < height y := by
  obtain ⟨hn, rfl⟩ := h
  cases y <;> simp_all [pred, height]

private theorem pathRises {x y : Base} (h : TransGen tree.Adj x y) : height x < height y := by
  induction h with
  | single he => exact rises he
  | tail _ he hi => exact Nat.lt_trans hi (rises he)

private theorem noThreeOne : ¬ TransGen tree.Adj three one := by
  intro h
  obtain ⟨z, he, _⟩ := TransGen.head'_iff.mp h
  cases z <;> simp [tree, pred] at he

-- Case 1 starts with a network which already has a reticulation.
example :
    let M := retInsertOne tree one
    let N := leafInsert M (old two)
    N.Adj (some (some (old b))) (some none) ∧ N.Adj (some none) none ∧
      N.Adj (some none) (some (some (old two))) ∧
      N.Adj (some (some hybrid)) (some (some leaf)) := by
  simp [leafInsert, retInsertOne, tree, pred]

-- Case 2(a), both the repeated edge and two separate edges.
example : (retInsertOne tree one).Adj first second ∧
    (retInsertOne tree one).Adj hybrid leaf ∧ (retInsertPair tree three one).Adj hybrid leaf ∧
    ¬ (retInsertPair tree three one).Adj first second := by
  simp [retInsertOne, retInsertPair]

-- Case 2(b): after rotation the *lower* subdivision point carries the new leaf.
example :
    let N := exchangeChildren (retInsertOne tree one) (old one) leaf
    N.Adj first second ∧ N.Adj second leaf ∧ N.Adj hybrid (old one) ∧ ¬ N.Adj hybrid leaf := by
  simp [exchangeChildren, retInsertOne]

-- Case 2(c): the two tails are comparable, but the relevant heads are not.
example : TransGen tree.Adj a b ∧ ¬ TransGen tree.Adj three one ∧
    ¬ TransGen (retInsertPair tree three one).Adj first second :=
  ⟨.single ⟨by decide, rfl⟩, noThreeOne, fun hp => noThreeOne (subdivision_ancestry_iff.mp hp)⟩

example :
    let N := exchangeChildren (retInsertPair tree three one) (old three) leaf
    N.Adj (old a) first ∧ N.Adj (old b) second ∧ N.Adj second (old one) ∧
      N.Adj first hybrid ∧ N.Adj second hybrid ∧ N.Adj first leaf ∧ N.Adj hybrid (old three) ∧
      ¬ N.Adj (old a) (old three) ∧ ¬ N.Adj hybrid leaf := by
  simp [exchangeChildren, retInsertPair, tree, pred]

private theorem oneParent {x z y : Base} (hx : tree.Adj x y) (hz : tree.Adj z y) : x = z :=
  hx.2.symm.trans hz.2

-- The four-leaf roadmap witness satisfies the normal-network parent condition.
example : Separated (rotated tree three one) := by
  apply (rotated_separated_iff (fun _ h => Nat.lt_irrefl _ (pathRises h))
    (fun _ _ _ hx hz hne => (hne (oneParent hx hz)).elim)
    (fun _ _ => oneParent) (fun _ _ => oneParent) (by decide) noThreeOne
    (fun h => (by decide : ¬ height one < height three) (pathRises h))).2
  rintro ⟨_, _, _, hx, hz, hne, _⟩
  exact hne (oneParent hx hz)

open WantedExt.Biology.TreeChildNetworkGrowthWanted

private abbrev Vertex := Option (Fin 9)

private def arcs : Finset (Vertex × Vertex) :=
  {(none, some 0), (some 0, some 1), (some 0, some 2), (some 1, some 3), (some 1, some 6),
    (some 2, some 4), (some 2, some 8), (some 3, some 4), (some 3, some 5), (some 4, some 7)}

private def witness : Digraph Vertex where
  Adj x y := (x, y) ∈ arcs

private instance instDecidableWitnessAdj : DecidableRel witness.Adj :=
  fun x y => inferInstanceAs (Decidable ((x, y) ∈ arcs))

private def level : Vertex → ℕ
  | none => 0
  | some i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 | 3 => 3
    | 4 => 4
    | _ => 5

private def code : Straddle Base → Vertex
  | old root => none
  | old a => some 0
  | old b => some 1
  | first => some 2
  | second => some 3
  | hybrid => some 4
  | old one => some 5
  | old two => some 6
  | old three => some 7
  | leaf => some 8

-- The encoded witness has precisely the arcs of the concrete rotation.
example (x y : Straddle Base) :
    (rotated tree three one).Adj x y ↔ witness.Adj (code x) (code y) := by
  cases x <;> cases y <;> try casesm* Base
  all_goals
    simp only [rotated, code, tree, pred, witness]
    decide

private def indeg (y : Vertex) := (Finset.univ.filter (fun x => witness.Adj x y)).card
private def outdeg (x : Vertex) := (Finset.univ.filter (witness.Adj x)).card

private theorem indeg_eq (x : Vertex) : inDegree witness x = indeg x := by
  classical
  unfold inDegree indeg
  congr 1
  ext y
  simp [Digraph.mem_parentsOf]

private theorem outdeg_eq (x : Vertex) : outDegree witness x = outdeg x := by
  rw [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, outdeg]

private theorem level_edge : ∀ x y, witness.Adj x y → level x < level y := by decide

private theorem level_path {x y} (h : TransGen witness.Adj x y) : level x < level y := by
  induction h with
  | single he => exact level_edge _ _ he
  | tail _ he hi => exact Nat.lt_trans hi (level_edge _ _ he)

private theorem reaches (x : Vertex) : ReflTransGen witness.Adj none x := by
  induction hn : level x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases he : x = none
    · simpa only [he] using (ReflTransGen.refl : ReflTransGen witness.Adj none none)
    have hasP : ∀ y : Vertex, y ≠ none → ∃ p, witness.Adj p y := by decide
    obtain ⟨p, hp⟩ := hasP x he
    exact (ih _ (hn ▸ level_edge _ _ hp) p rfl).tail hp

private theorem witnessTC : IsTreeChild 9 witness := by
  refine ⟨fun v hp => Nat.lt_irrefl _ (level_path hp), ?_, ?_, reaches, ?_, ?_⟩
  · rw [indeg_eq]
    decide
  · rw [outdeg_eq]
    decide
  · simp only [indeg_eq, outdeg_eq]
    decide
  · simp only [indeg_eq, outdeg_eq]
    decide

private def labels : Fin 4 ↪ Vertex where
  toFun i := some ⟨i + 5, by omega⟩
  inj' := by intro i j h; apply Fin.ext; simpa using h

private def presentation : LeafLabelledPresentation 4 1 := by
  refine ⟨(witness, labels), witnessTC, ?_, ?_⟩
  · change Nat.card {v // inDegree witness v = 2} = 1
    simp only [indeg_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  · change ∀ v : Vertex, outDegree witness v = 0 ↔ ∃ i, labels i = v
    simp only [outdeg_eq]
    decide

/-- **Four-leaf normal rotation.** There is a normal tree-child network with four labelled leaves
and one reticulation in which leaf $4$ is beside the reticulation and its parents are nonadjacent.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (Theorem (tree-child networks), four-leaf example)][atlasTreeChildGeneration]. -/
public theorem fourLeaf_normal_straddling : ∃ M : LeafLabelledPresentation 4 1,
    Separated M.val.1 ∧ Fits M.val.1 (M.val.2 (Fin.last 3)) .straddling := by
  refine ⟨presentation, ?_, ?_⟩
  · intro x z y hxy hzy hxz hp
    have same : ∀ x z y, witness.Adj x y → witness.Adj z y → level x = level z := by decide
    exact (Nat.ne_of_lt (level_path hp)) (same x z y hxy hzy)
  · change ∃ w s p, witness.Adj w (some 8) ∧ inDegree witness w = 1 ∧ witness.Adj w s ∧
      s ≠ some 8 ∧ inDegree witness s = 2 ∧ witness.Adj p s ∧ p ≠ w ∧ ¬ witness.Adj p w
    simp only [indeg_eq]
    decide

end DomainsTest.Biology.Phylogenetics.TreeChildNetworkGeneration
