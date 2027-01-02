/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Normalize
public import MathlibExt.GroupTheory.ThompsonSpreadOne.EndpointLengths
import MathlibExt.GroupTheory.ThompsonSpreadOne.Gluing

/-!
# A fixed partner for normalized branches

The outer branches push inwards, removing one bit at both extremes. Inside `101`, two
invariant cones carry the root and right rotations. The branch table is an ordered pair of
full trees; both lists of leaves are checked against the trees they describe.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne.Partner
open ThompsonV ThompsonV.Cantor ThompsonV.PrefixTree CannonFloydParry Equiv

/-- The first cone on which a generator is prescribed. -/
abbrev j : List Bool := Triple.third ++ [false, true]
/-- The second cone on which a generator is prescribed. -/
abbrev k : List Bool := Triple.third ++ [true, false]

/-- Binary digits used to spell out the finite branch table. -/
def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- Ordered domain and range addresses. -/
def rules : List (List Bool × List Bool) :=
  ([ ("0000", "000"), ("0001", "001"), ("001", "010"), ("010", "0110"),
     ("0110", "0111"), ("0111", "100"), ("100", "101000"), ("10100", "101001"),
     ("1010100", "101010"), ("1010101", "1010110"), ("101011", "1010111"),
     ("101100", "101100"), ("10110100", "1011010"), ("10110101", "10110110"),
     ("1011011", "10110111"), ("10111", "101110"), ("110", "101111"),
     ("1110", "110"), ("1111", "111") ] : List (String × String)).map (Prod.map bits bits)

private def subtree (b : Bool) (l : List (List Bool)) := l.filterMap fun w =>
  match w with
  | [] => none
  | c::t => if c = b then some t else none

private def trie : ℕ → List (List Bool) → PrefixTree
  | 0, _ => leaf
  | n+1, l => if [] ∈ l then leaf else node (trie n (subtree false l)) (trie n (subtree true l))

/-- The two lists of branch addresses are the leaf lists of full trees and can be realized. -/
theorem realize : ∃ y : ThompsonGroupF, ∀ u v, (u, v) ∈ rules → Rule (treeAction y) u v := by
  let p := rules.map (fun z => Piece.mark z.1 z.2)
  obtain ⟨f, hf, hr⟩ := realize_pieces p (trie 8 (rules.map Prod.fst))
    (trie 8 (rules.map Prod.snd)) (by decide) (by decide)
  rw [← range_treeAction] at hf
  obtain ⟨y, rfl⟩ := hf
  exact ⟨y, fun u v h => hr _ _ (List.mem_map.mpr ⟨(u, v), h, rfl⟩)⟩

/-- The partner in the ambient presentation. -/
def word : ThompsonGroupF := Classical.choose realize

/-- Every row is a prefix substitution of `word`. -/
theorem branch {u v : List Bool} (h : (u, v) ∈ rules) : Rule (treeAction word) u v :=
  Classical.choose_spec realize u v h

/-- Both endpoint exponents are one. -/
theorem exponents : endpoints word = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  apply Prod.ext <;> apply Multiplicative.toAdd.injective
  · simpa using endpoint_of_rule (d := false) (m := 4) (n := 3) (branch (by decide))
  · simpa using endpoint_of_rule (d := true) (m := 4) (n := 3) (branch (by decide))

private theorem j00 : Rule (treeAction word) (j ++ [false, false]) (j ++ [false]) :=
  branch (by decide)
private theorem j01 : Rule (treeAction word) (j ++ [false, true]) (j ++ [true, false]) :=
  branch (by decide)
private theorem j1 : Rule (treeAction word) (j ++ [true]) (j ++ [true, true]) := branch (by decide)

/-- `word` restricts to the root rotation in the coordinates of the first cone. -/
theorem on_j (q : Cantor) : treeAction word (pre j q) = pre j (x0 q) := by
  rw [← cons_tail q]
  cases q 0
  · rw [← cons_tail (tail q)]
    cases tail q 0
    · exact j00 _
    · exact j01 _
  · exact j1 _

/-- `word` restricts to the right rotation in the coordinates of the second cone. -/
theorem on_k (q : Cantor) : treeAction word (pre k q) = pre k (iota [true] x0 q) := by
  rw [← cons_tail q]
  cases q 0
  · exact branch (u := k ++ [false]) (v := k ++ [false]) (by decide) _
  · rw [← cons_tail (tail q)]
    cases tail q 0
    · rw [← cons_tail (tail (tail q))]
      cases tail (tail q) 0
      · exact branch (u := k ++ [true, false, false]) (v := k ++ [true, false]) (by decide) _
      · exact branch (u := k ++ [true, false, true]) (v := k ++ [true, true, false]) (by decide) _
    · exact branch (u := k ++ [true, true]) (v := k ++ [true, true, true]) (by decide) _

end ThompsonSpreadOne.Partner
