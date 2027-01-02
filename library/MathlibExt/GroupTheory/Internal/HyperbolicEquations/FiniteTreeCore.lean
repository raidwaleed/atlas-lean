/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.FiniteSeeds
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.OrbitEdges

/-!
# Assembly on the finitely supported part of a simplicial action
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

private theorem orbit_subgraph (hd : Detects G) (hc : Captures A X) (ha : RelativeFG A)
    (hT : T.Connected) (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) :
    ∃ (B : SimpleGraph X) (o : X), B ≤ T ∧ FiniteEdges A B ∧
      (∀ g : A, ∀ x y, B.Adj x y → B.Adj (g • x) (g • y)) ∧ ∀ g : A, B.Reachable o (g • o) := by
  obtain ⟨o⟩ := hT.nonempty
  obtain ⟨D, hf, hD⟩ := finite_seeds hd hc ha o
  obtain ⟨K, hk, hreach⟩ := finite_tracks A hT o hf
  let B := orbitEdges A T K
  have hb : ∀ g : A, ∀ x y, B.Adj x y → B.Adj (g • x) (g • y) := orbitEdges_invariant hact
  refine ⟨B, o, orbitEdges_le _ _ _, orbitEdges_finite hk hact, hb, ?_⟩
  let L := componentGroup B hb o
  have he : L = ⊤ := by
    refine hD L (fun _ h => hreach _ h) (fun x hx g hg => ?_)
    let u : B →g B := ⟨fun y => g • y, fun {a b} => hb g a b⟩
    have hh : B.Reachable (g • x) (g • o) := (hreach x hx).symm.map u
    rw [show g • x = x from hg] at hh
    exact (hreach x hx).trans hh
  exact fun g => (show g ∈ L by rw [he]; exact Subgroup.mem_top _)

-- A capturing action with relatively generated edge groups gives a step on vertex stabilizers.
theorem step_of_action (hd : Detects G) (hc : Captures A X) (ha : RelativeFG A)
    (hT : T.IsTree) (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hedge : ∀ x y, T.Adj x y → RelativeFG (vertex A x ⊓ vertex A y)) :
    ∃ M, Step A M ∧ (∀ C ∈ M, ∃ x : X, C = vertex A x) ∧
      ∀ x : X, ∃ C ∈ M, ∃ g : A, vertex A x ≤ C.map (MulAut.conj (g : G)).toMonoidHom := by
  obtain ⟨B, o, hle, hf, hb, ho⟩ := orbit_subgraph hd hc ha hT.connected hact
  let Y := {x | B.Reachable o x}
  have hi (g : A) (x : X) (hx : x ∈ Y) : g • x ∈ Y := by
    let u : B →g B := ⟨fun y => g • y, fun {a b} => hb g a b⟩
    exact (ho g).trans (Reachable.map u hx)
  let action : MulAction A Y := {
    smul := fun g x => ⟨g • x.val, hi g x.val x.property⟩
    one_smul := fun x => Subtype.ext (one_smul A x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g k x.val) }
  have he (y : Y) : vertex A y = vertex A y.val := by
    unfold vertex
    congr 1
    ext g
    exact ⟨fun h => congrArg Subtype.val (show g • y = y from h),
      fun h => Subtype.ext (show g • y.val = y.val from h)⟩
  have hconn : (B.induce Y).Connected := reachable_component B o
  have hm : B.induce Y ≤ T.induce Y := fun _ _ h => hle h
  have hgate (x : X) : ∃ y : Y, vertex A x ≤ vertex A y := by
    obtain ⟨y, hy, hh⟩ := fixed_in_induce hT hact hi (hconn.mono hm) x
    exact ⟨⟨y, hy⟩, by rw [he]; exact hh⟩
  have hcapt : Captures A Y := by
    intro E ht hae
    obtain ⟨x, D, hD, hx, hS⟩ := hc E ht hae
    obtain ⟨y, hy⟩ := hgate x
    exact ⟨y, D, hD, hx.trans hy, hS⟩
  obtain ⟨s⟩ := SectionOf.exists_section A Y
  have ht : (B.induce Y).IsTree := ⟨hconn, (hT.isAcyclic.anti hle).induce _⟩
  refine ⟨s.marks, s.step hd ha ht (fun g _ _ h => hb g _ _ h) ?_
      (finite_induce (fun _ _ => rfl) hf) ?_ hcapt, ?_, ?_⟩
  · intro g x y hxy h₁ h₂
    exact hni g x.val y.val (hle hxy) (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
  · intro x y hxy
    rw [he, he]; exact hedge _ _ (hle hxy)
  · rintro _ ⟨x, rfl⟩; exact ⟨_, he (s.r x)⟩
  · intro x
    obtain ⟨y, hy⟩ := hgate x
    refine ⟨_, (s.ix y).property, s.t y, ?_⟩
    change vertex A x ≤ (vertex A (s.r y)).map _
    rw [← vertex_conj, s.back]; exact hy

end MathlibExt.GroupTheory.Shortening.Internal
