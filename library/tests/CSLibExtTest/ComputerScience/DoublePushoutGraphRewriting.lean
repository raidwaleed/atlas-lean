/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.DoublePushoutGraphRewriting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Tests for double-pushout graph rewriting

The examples apply `double_pushout_graph_rewriting_characterizations` to small rules over one vertex
letter and one edge letter. Deleting a vertex is impossible when a loop is attached to it and
possible when it is isolated; identifying two vertices is impossible when both are deleted and
possible when both are kept. The system that deletes a vertex terminates, the system of an identity
rule is cyclic and does not terminate, and some system has an infinite derivation without being
cyclic.
-/

namespace CSLibExtTest.ComputerScience.DoublePushoutGraphRewriting

open CategoryTheory
open MathlibExt.ComputerScience.DoublePushoutGraphRewritingWanted

/-- The graph with `n` vertices and no edges. -/
def points (n : ℕ) : Graph 1 1 where
  vertexCount := n
  edgeCount := 0
  edges := ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
  vertexLabel _ := 0

/-- The graph with one vertex and one loop. -/
def loop : Graph 1 1 where
  vertexCount := 1
  edgeCount := 1
  edges := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  vertexLabel _ := 0

/-- A map of vertices is a morphism between graphs without edges. -/
def pointsHom {m n : ℕ} (f : Fin m → Fin n) : points m ⟶ points n :=
  Hom.mk (G := points m) (H := points n) f (fun x => x) (fun x => x.elim0) (fun x => x.elim0)
    (fun _ => rfl) (fun x => x.elim0)

/-- The rule that deletes `n` vertices. -/
def deletePoints (n : ℕ) : Rule 1 1 where
  left := points n
  interface := points 0
  right := points 0
  leftInclusion := pointsHom fun x => x.elim0
  rightInclusion := pointsHom fun x => x
  left_injective := ⟨fun x => x.elim0, fun x => x.elim0⟩
  right_injective := ⟨fun x => x.elim0, fun x => x.elim0⟩

/-- The rule that keeps `n` vertices and changes nothing. -/
def keepPoints (n : ℕ) : Rule 1 1 where
  left := points n
  interface := points n
  right := points n
  leftInclusion := 𝟙 _
  rightInclusion := 𝟙 _
  left_injective := ⟨fun _ _ h => h, fun _ _ h => h⟩
  right_injective := ⟨fun _ _ h => h, fun _ _ h => h⟩

/-- Every vertex in the image of a match of `deletePoints n` is deleted. -/
theorem mem_deleted {n : ℕ} {G : Graph 1 1} (f : (deletePoints n).left ⟶ G) (x : Fin n) :
    f.vertex x ∈ Deleted (deletePoints n).leftInclusion.vertex f.vertex :=
  ⟨⟨x, rfl⟩, fun ⟨i, _⟩ => Fin.elim0 i⟩

/-- Dangling condition: a vertex with a loop cannot be deleted. -/
example (H : Graph 1 1) : ¬ DoublePushout (deletePoints 1) loop H := by
  rintro ⟨f, D, a, d, b, c, hl, hr⟩
  have hf : Gluing (deletePoints 1) f :=
    (double_pushout_graph_rewriting_characterizations.1 _ _ _ _ f).2 ⟨D, H, a, d, b, c, hl, hr⟩
  have hsrc : loop.edges.src (0 : Fin 1) = f.vertex (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  refine (hf.1 (0 : Fin 1) fun ⟨x, _⟩ => Fin.elim0 x).1 ?_
  rw [hsrc]
  exact mem_deleted f 0

/-- An isolated vertex can be deleted. -/
example : ∃ H, DoublePushout (deletePoints 1) (points 1) H := by
  let f : (deletePoints 1).left ⟶ points 1 := 𝟙 (points 1)
  have hf : Gluing (deletePoints 1) f :=
    ⟨fun x => Fin.elim0 x, fun x y hne => (hne (Subsingleton.elim (α := Fin 1) x y)).elim,
      fun x => Fin.elim0 x⟩
  obtain ⟨D, H, a, d, b, c, hl, hr⟩ :=
    (double_pushout_graph_rewriting_characterizations.1 _ _ _ _ f).1 hf
  exact ⟨H, f, D, a, d, b, c, hl, hr⟩

/-- Identification condition: two deleted vertices cannot be matched to the same vertex. -/
example (H : Graph 1 1) : ¬ DoublePushout (deletePoints 2) (points 1) H := by
  rintro ⟨f, D, a, d, b, c, hl, hr⟩
  have hf : Gluing (deletePoints 2) f :=
    (double_pushout_graph_rewriting_characterizations.1 _ _ _ _ f).2 ⟨D, H, a, d, b, c, hl, hr⟩
  obtain ⟨⟨i, _⟩, _⟩ := hf.2.1 (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)
    (Subsingleton.elim (α := Fin 1) _ _)
  exact Fin.elim0 i

/-- Two kept vertices can be matched to the same vertex, so matches need not be injective. -/
example : ∃ (f : (keepPoints 2).left ⟶ points 1), ¬ Function.Injective f.vertex ∧
    Gluing (keepPoints 2) f := by
  refine ⟨pointsHom fun _ => 0, fun h => ?_, ?_⟩
  · exact (by decide : (0 : Fin 2) ≠ 1) (h rfl)
  · exact (double_pushout_graph_rewriting_characterizations.1 _ _ _ _ _).2
      ⟨_, _, _, _, _, _, IsPushout.id_horiz _, IsPushout.id_horiz _⟩

/-- Deleting one vertex decreases the number of vertices. -/
theorem vertexCount_lt {G H : Graph 1 1} (h : DoublePushout (deletePoints 1) G H) :
    H.vertexCount < G.vertexCount := by
  obtain ⟨f, -, D, J, a, d, b, c, -, ⟨⟨hd, -⟩, hdv, -⟩, ⟨hb, -⟩, ⟨i⟩⟩ :=
    (double_pushout_graph_rewriting_characterizations.2.1 _ _ _ G H).2 h
  have h₁ : D.vertexCount < G.vertexCount := by
    simpa using Fintype.card_lt_of_injective_of_notMem _ hd
      fun hx => (hdv _).1 hx (mem_deleted f 0)
  have hbs : Function.Surjective b.vertex := fun z =>
    (hb.2.2.2.2 z).elim id fun ⟨x, _⟩ => Fin.elim0 x
  have h₂ : J.vertexCount ≤ D.vertexCount := by
    simpa using Fintype.card_le_of_surjective _ hbs
  have hi : Function.Surjective i.hom.vertex := fun z =>
    ⟨i.inv.vertex z, congrFun (congrArg (fun q : H ⟶ H => q.vertex) i.inv_hom_id) z⟩
  have h₃ : H.vertexCount ≤ J.vertexCount := by
    simpa using Fintype.card_le_of_surjective _ hi
  omega

/-- The system that deletes one vertex terminates. -/
theorem terminating_deletePoints : Relation.Terminating (Step ⟨{deletePoints 1}⟩) := by
  refine (double_pushout_graph_rewriting_characterizations.2.2.1 _ _ _).2 ?_
  rintro ⟨chain, hchain⟩
  have hlt (n : ℕ) : (chain (n + 1)).vertexCount < (chain n).vertexCount := by
    obtain ⟨r, hr, h⟩ := hchain n
    obtain rfl := Finset.mem_singleton.1 hr
    exact vertexCount_lt ((double_pushout_graph_rewriting_characterizations.2.1 _ _ _ _ _).1 h)
  have hle (n : ℕ) : (chain n).vertexCount + n ≤ (chain 0).vertexCount := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := hlt n; omega
  have := hle ((chain 0).vertexCount + 1)
  omega

/-- The system that deletes one vertex is not cyclic, since cyclic systems do not terminate. -/
example : ¬ Cyclic (⟨{deletePoints 1}⟩ : System 1 1) := fun h =>
  double_pushout_graph_rewriting_characterizations.2.2.2.1 _ _ _ h terminating_deletePoints

/-- The system of an identity rule is cyclic. -/
theorem cyclic_keepPoints : Cyclic (⟨{keepPoints 1}⟩ : System 1 1) := by
  refine ⟨points 1, points 1, .single ⟨_, Finset.mem_singleton_self _, ?_⟩, ⟨Iso.refl _⟩⟩
  exact (double_pushout_graph_rewriting_characterizations.2.1 _ _ _ _ _).2
    ⟨𝟙 (points 1), points 1, 𝟙 (points 1), 𝟙 (points 1), 𝟙 (points 1), 𝟙 (points 1),
      IsPushout.id_horiz _, IsPushout.id_horiz _⟩

/-- The system of an identity rule does not terminate. -/
example : ¬ Relation.Terminating (Step (⟨{keepPoints 1}⟩ : System 1 1)) :=
  double_pushout_graph_rewriting_characterizations.2.2.2.1 _ _ _ cyclic_keepPoints

/-- Some system has an infinite derivation although no graph derives an isomorphic copy of itself
in a positive number of steps. -/
example : ∃ (v e : ℕ) (s : System v e),
    (∃ chain : ℕ → Graph v e, ∀ n, Step s (chain n) (chain (n + 1))) ∧
      ∀ G H : Graph v e, Relation.TransGen (Step s) G H → IsEmpty (G ≅ H) := by
  obtain ⟨-, -, hchain, -, v, e, s, hs, hcyc⟩ := double_pushout_graph_rewriting_characterizations
  exact ⟨v, e, s, not_not.1 fun h => hs ((hchain v e s).2 h),
    fun G H h => ⟨fun i => hcyc ⟨G, H, h, ⟨i⟩⟩⟩⟩

end CSLibExtTest.ComputerScience.DoublePushoutGraphRewriting
