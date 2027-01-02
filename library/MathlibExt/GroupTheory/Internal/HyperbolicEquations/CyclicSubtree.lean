/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.FirstHit
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.OrbitEdges

/-!
# Finite overlap modulo powers of a fixed-point-free tree automorphism
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] [MulAction G X] {T : SimpleGraph X}

private theorem walk_on_component {B : SimpleGraph X} (hle : B ≤ T) (o : X) :
    LinkedVertices T {x | B.Reachable o x} := by
  intro x hx y hy
  obtain ⟨w⟩ := Reachable.trans (Reachable.symm hx) hy
  classical
  refine ⟨w.mapLe hle, fun z hz => ?_⟩
  have hh : z ∈ w.support := by simpa using hz
  exact Reachable.trans hx ⟨w.takeUntil z hh⟩

private theorem component_covered {K : Set X} {o : X} (ho : o ∈ K) {x : X}
    (h : (orbitEdges G T K).Reachable o x) : ∃ g : G, g • x ∈ K := by
  obtain ⟨w⟩ := h.symm
  cases w with
  | nil => exact ⟨1, by rwa [one_smul]⟩
  | cons he _ =>
    obtain ⟨g, hg, -⟩ := he.2
    exact ⟨g, hg⟩

private theorem component_preserved
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    {g : G} {o : X} (h : T.Reachable o (g • o)) (y : X) :
    T.Reachable o (g • y) ↔ T.Reachable o y := by
  let u : T →g T := ⟨fun x => g • x, fun {x y} => hact g x y⟩
  let v : T →g T := ⟨fun x => g⁻¹ • x, fun {x y} => hact g⁻¹ x y⟩
  refine ⟨fun hy => ?_, fun hy => h.trans (hy.map u)⟩
  have he : T.Reachable (g⁻¹ • g • o) (g⁻¹ • g • y) := (h.symm.trans hy).map v
  simpa using he

-- A path to a translate by a fixed-point-free element meets each commuting translate
-- of its saturation under powers of that element.
theorem cyclic_overlap (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    {g : G} (hg : ∀ x : X, g • x ≠ x) {o : X} (p : T.Walk o (g • o))
    {b : G} (hb : Commute b g) :
    ∃ x ∈ p.support, ∃ t ∈ Subgroup.zpowers g, (t * b) • x ∈ p.support := by
  let A := Subgroup.zpowers g
  let K := {x | x ∈ p.support}
  let B := orbitEdges A T K
  have hB : ∀ a : A, ∀ x y, B.Adj x y → B.Adj (a • x) (a • y) :=
    orbitEdges_invariant (fun a => hact (a : G))
  have hr : B.Reachable o (g • o) := by
    have he {x y : X} (w : T.Walk x y) : (∀ z ∈ w.support, z ∈ K) → B.Reachable x y := by
      intro hh
      induction w with
      | nil => exact Reachable.refl _
      | @cons x y z hxy w ih =>
        rw [Walk.support_cons, List.forall_mem_cons] at hh
        have ha : B.Adj x y := ⟨hxy, 1, by rw [one_smul]; exact hh.1,
          by rw [one_smul]; exact hh.2 _ w.start_mem_support⟩
        exact ha.reachable.trans (ih hh.2)
    exact he p (fun _ hz => hz)
  let u : T →g T := ⟨fun x => b • x, fun {x y} => hact b x y⟩
  have he : u (g • o) = g • u o := by
    change b • g • o = g • b • o
    rw [← mul_smul, hb.eq, mul_smul]
  let q := (p.map u).copy rfl he
  let y := {x | B.Reachable o x}
  have hi (x : X) : g • x ∈ y ↔ x ∈ y :=
    component_preserved hB (g := (⟨g, Subgroup.mem_zpowers _⟩ : A)) hr x
  obtain ⟨z, hz, hm⟩ := meets_invariant hT hact hg
    (walk_on_component (orbitEdges_le A T K) o) ⟨o, Reachable.refl _⟩ hi q
  change z ∈ ((p.map u).copy rfl he).support at hz
  rw [Walk.support_copy, Walk.support_map] at hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  obtain ⟨t, ht⟩ := component_covered (G := A) (T := T) (K := K) p.start_mem_support hm
  exact ⟨x, hx, t.val, t.property, by rw [mul_smul]; exact ht⟩

end MathlibExt.GroupTheory.Shortening.Internal
