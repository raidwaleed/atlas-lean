/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreePairs

/-!
# Gluing specified ordered branches

A marked pair of leaves prescribes a prefix substitution, while a gap consists of a nonempty
block of leaves on each side. Splitting leaves in the gaps makes their two lengths equal
without disturbing any marked pair. The resulting two trees have a common leaf count.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.PrefixTree ThompsonV.Cantor Equiv

/-- An individual prescribed branch, or a positive-width gap on both sides. -/
inductive Piece where
  | mark (u v : List Bool)
  | gap (u : List Bool) (us : List (List Bool)) (v : List Bool) (vs : List (List Bool))

/-- The source leaves of a gluing piece. -/
def Piece.dom : Piece → List (List Bool)
  | .mark u _ => [u]
  | .gap u us _ _ => u :: us

/-- The target leaves of a gluing piece. -/
def Piece.ran : Piece → List (List Bool)
  | .mark _ v => [v]
  | .gap _ _ v vs => v :: vs

private theorem enlarge (n : ℕ) (T : PrefixTree) (p t : List (List Bool))
    (w : List Bool) (ws : List (List Bool)) (ht : T.leaves = p ++ w :: (ws ++ t)) :
    ∃ U : PrefixTree, ∃ l : List (List Bool),
      U.leaves = p ++ (l ++ t) ∧ l.length = ws.length+1+n := by
  induction n generalizing T w ws with
  | zero => exact ⟨T, w::ws, ht, by simp⟩
  | succ n ih =>
    have hlt : p.length < T.size := by rw [← length_leaves, ht]; simp
    have hs : (T.split p.length).leaves =
        p ++ (w ++ [false]) :: (w ++ [true]) :: (ws ++ t) := by
      rw [leaves_split hlt]
      simp [ht, List.drop_append, List.getElem_append_right, List.append_assoc]
    obtain ⟨U, l, hU, hl⟩ := ih _ _ ((w ++ [true]) :: ws) hs
    exact ⟨U, l, hU, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl⟩

private theorem prefix_rel {α β : Type*} {R : α → β → Prop} {a c : List α} {b d : List β}
    (hl : a.length = b.length) (h : List.Forall₂ R (a ++ c) (b ++ d)) : List.Forall₂ R a b := by
  have ht := List.forall₂_take a.length h
  rwa [List.take_left, hl, List.take_left] at ht

private theorem matchPieces (P : List Piece) (T U : PrefixTree) (a b : List (List Bool))
    (ha : T.leaves = a ++ P.flatMap Piece.dom) (hb : U.leaves = b ++ P.flatMap Piece.ran)
    (hl : a.length = b.length) : ∃ f ∈ treeGroup, List.Forall₂ (Rule f) a b ∧
      ∀ u v, Piece.mark u v ∈ P → Rule f u v := by
  induction P generalizing T U a b with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil] at ha hb
    obtain ⟨f, hf, h⟩ := realize_tree_pair T U (by simpa [← length_leaves, ha, hb] using hl)
    exact ⟨f, treeGroup_eq_closure ▸ hf, ha ▸ hb ▸ h, by simp⟩
  | cons p P ih =>
    cases p with
    | mark u v =>
      obtain ⟨f, hf, hp, hr⟩ := ih T U (a ++ [u]) (b ++ [v])
        (by simpa [List.append_assoc, Piece.dom] using ha)
        (by simpa [List.append_assoc, Piece.ran] using hb) (by simp [hl])
      refine ⟨f, hf, prefix_rel hl hp, fun x y hm => ?_⟩
      rcases List.mem_cons.mp hm with he | he
      · obtain ⟨rfl, rfl⟩ := Piece.mark.inj he
        simpa [hl, List.getElem_append_right] using
          (List.forall₂_iff_get.mp hp).2 a.length (by simp) (by simp [hl])
      · exact hr x y he
    | gap u us v vs =>
      obtain ⟨T', l, hT, hL⟩ := enlarge vs.length T a (P.flatMap Piece.dom) u us
        (by simpa [Piece.dom] using ha)
      obtain ⟨U', r, hU, hR⟩ := enlarge us.length U b (P.flatMap Piece.ran) v vs
        (by simpa [Piece.ran] using hb)
      obtain ⟨f, hf, hp, hr⟩ := ih T' U' (a ++ l) (b ++ r)
        (by simpa only [List.append_assoc] using hT) (by simpa only [List.append_assoc] using hU)
        (by simp [hl, hL, hR]; omega)
      exact ⟨f, hf, prefix_rel hl hp, by simpa using hr⟩

/-- All prescribed branches of two ordered leaf lists are simultaneously realizable if every
unprescribed gap is nonempty on both sides. -/
theorem realize_pieces (P : List Piece) (T U : PrefixTree) (ha : T.leaves = P.flatMap Piece.dom)
    (hb : U.leaves = P.flatMap Piece.ran) :
    ∃ f ∈ treeGroup, ∀ u v, Piece.mark u v ∈ P → Rule f u v := by
  obtain ⟨f, hf, _, hr⟩ := matchPieces P T U [] [] ha hb rfl
  exact ⟨f, hf, hr⟩

end ThompsonSpreadOne
