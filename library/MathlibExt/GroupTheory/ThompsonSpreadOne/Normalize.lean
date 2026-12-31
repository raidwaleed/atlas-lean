/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.MovedBranch
import MathlibExt.GroupTheory.ThompsonSpreadOne.Matching

/-!
# A common position for three moved branches

Conjugation in the ambient group carries three successive branches, after taking the inverse
if necessary, to the fixed cones `001`, `011`, `101`. The spacings are important: a spare leaf
on each side of each marked branch allows the matching conjugator to exist.
-/

@[expose] public section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.Cantor ThompsonV.PrefixTree CannonFloydParry Equiv

namespace Triple
/-- The first fixed address, `001`. -/
abbrev first : List Bool := [false, false, true]
/-- The intermediate address, `011`. -/
abbrev second : List Bool := [false, true, true]
/-- The last address, `101`. -/
abbrev third : List Bool := [true, false, true]
end Triple

private abbrev seed := vine 2
private abbrev mark := [true, true, false]
private theorem seedLayout : Gapped seed.leaves [[true, false]] :=
  .next [false] [] [true, false] (.stop [true, true] [])

private theorem adjoin {T : PrefixTree} {l : List (List Bool)} (hl : Gapped T.leaves l) (n : ℕ) :
    Gapped (node (frame (List.replicate n false) T) seed).leaves
      (l.map (List.replicate n.succ false ++ ·) ++ [mark]) := by
  simpa [List.map_map, Function.comp_def, List.replicate_succ] using
    (hl.frame (List.replicate n false)).node seedLayout

private theorem inputLayout (q : List Bool) (n : ℕ) :
    let z := List.replicate n.succ false
    ∃ T : PrefixTree, Gapped T.leaves [q ++ z ++ z ++ mark, q ++ z ++ mark, q ++ mark] := by
  have hleaf : Gapped leaf.leaves [] := .stop [] []
  have hb : Gapped (node leaf seed).leaves [mark] := hleaf.node seedLayout
  have h := ((adjoin (adjoin hb n) n).frame q)
  exact ⟨_, by simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc] using h⟩

private theorem outputLayout : Gapped (full 3).leaves [Triple.first, Triple.second, Triple.third] :=
  .next [false, false, false] [] _ (.next [false, true, false] [] _
    (.next [true, false, false] [] _ (.stop [true, true, false] [[true, true, true]])))

/-- Every nonidentity element, up to inversion and ambient conjugation, moves the three fixed
cones successively by prefix substitution. -/
theorem normalized_branches {x : ThompsonGroupF} (hx : x ≠ 1) :
    ∃ e ∈ ({x, x⁻¹} : Set ThompsonGroupF), ∃ c : ThompsonGroupF,
      Rule (treeAction (c * e * c⁻¹)) Triple.first Triple.second ∧
      Rule (treeAction (c * e * c⁻¹)) Triple.second Triple.third := by
  obtain ⟨e, he, q, k, hk, hr⟩ := exists_dilating_branch hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let z := List.replicate n.succ false
  obtain ⟨T, hT⟩ := inputLayout q n
  obtain ⟨c, hc, hcT⟩ := match_marks hT outputLayout rfl
  rw [← range_treeAction] at hc
  obtain ⟨g, rfl⟩ := hc
  obtain ⟨hu, hv, hw, _⟩ := List.forall₂_cons.mp hcT |>.imp_right fun h =>
    (List.forall₂_cons.mp h).imp_right List.forall₂_cons.mp
  have h₁ := hr.append (z ++ mark)
  have h₂ := hr.append mark
  refine ⟨e, he, g, ?_, ?_⟩ <;> simp only [map_mul, map_inv]
  · exact hu.inv.comp ((by simpa only [List.append_assoc, z] using h₁ :
      Rule (treeAction e) (q ++ z ++ z ++ mark) (q ++ z ++ mark)).comp hv)
  · exact hv.inv.comp (h₂.comp hw)

end ThompsonSpreadOne
