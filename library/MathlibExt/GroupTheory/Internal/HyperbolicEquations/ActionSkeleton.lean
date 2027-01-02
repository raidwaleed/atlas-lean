/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeResolution
public import MathlibExt.GroupTheory.TreeAction.FiniteEdges

/-!
# Markings on a simplicial skeleton
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Filter Set Metric Topology MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]

-- Subgroups fixing a point of the action.
def Elliptic (G : Type*) [Group G] (T : Type*) [MulAction G T] : Set (Subgroup G) :=
  {A | ∃ t : T, A ≤ stabilizer G t}

omit [MetricSpace T] in
-- Conjugating an elliptic subgroup preserves ellipticity.
theorem elliptic_conj {A : Subgroup G} (hA : A ∈ Elliptic G T) (g : G) :
    A.map (MulAut.conj g).toMonoidHom ∈ Elliptic G T := by
  obtain ⟨t, ht⟩ := hA
  refine ⟨g • t, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change (g * x * g⁻¹) • g • t = g • t
  rw [mul_smul, inv_smul_smul, mul_smul, show x • t = t from ht hx]

omit [MetricSpace T] in
-- View an elliptic subgroup inside another subgroup by restriction.
theorem elliptic_subgroupOf {A : Subgroup G} (hA : A ∈ Elliptic G T) (B : Subgroup G) :
    A.subgroupOf B ∈ Elliptic B T := by
  obtain ⟨t, ht⟩ := hA
  exact ⟨t, fun _ hx => ht hx⟩

-- Recurrence persists after forgetting some marked subgroups.
theorem Recurrent.mono {H H' : Set (Subgroup G)} (h : Recurrent G T H) (hs : H' ⊆ H) :
    Recurrent G T H' := by
  obtain ⟨F, Q, hF, hQ, hfg, q, hq, p, D, y, S, I, J, hI, hJ, a, w, hπ, hD,
      hpres, hy, hS, hdisp, hw, hconj, ha⟩ := h
  exact ⟨F, Q, hF, hQ, hfg, q, hq, p, D, y, S, I, J, hI, hJ, a, w, hπ, hD,
      hpres, hy, hS, hdisp, hw, hconj, fun _ hA => ha _ (hs hA)⟩

-- All conjugates of the specified subgroups.
def Conjugates (H : Set (Subgroup G)) : Set (Subgroup G) :=
  {B | ∃ A ∈ H, ∃ g : G, A.map (MulAut.conj g).toMonoidHom = B}

-- A countable family in a countable group has countably many conjugates.
theorem conjugates_countable [Countable G] {H : Set (Subgroup G)} (hc : H.Countable) :
    (Conjugates H).Countable := by
  refine ((hc.prod (Set.countable_univ (α := G))).image (fun p =>
    p.1.map (MulAut.conj p.2).toMonoidHom)).mono ?_
  rintro B ⟨A, hA, g, rfl⟩
  exact ⟨(A, g), ⟨hA, Set.mem_univ _⟩, rfl⟩

-- Conjugating a member gives another member of the same saturation.
theorem conjugates_closed {H : Set (Subgroup G)} {B : Subgroup G} (hb : B ∈ Conjugates H)
    (g : G) : B.map (MulAut.conj g).toMonoidHom ∈ Conjugates H := by
  obtain ⟨A, ha, k, rfl⟩ := hb
  refine ⟨A, ha, g * k, ?_⟩
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change g * k * x * (g * k)⁻¹ = g * (k * x * k⁻¹) * g⁻¹
  group

-- Each subgroup is among its conjugates.
theorem subset_conjugates (H : Set (Subgroup G)) : H ⊆ Conjugates H := by
  intro A ha
  refine ⟨A, ha, 1, ?_⟩
  have he : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by
    apply MonoidHom.ext; intro x; simp
  rw [he, Subgroup.map_id]

omit [MetricSpace T] in
-- A conjugacy saturation of elliptic subgroups is still elliptic.
theorem conjugates_elliptic {H : Set (Subgroup G)} (h : H ⊆ Elliptic G T) :
    Conjugates H ⊆ Elliptic G T := by
  rintro _ ⟨A, hA, g, rfl⟩; exact elliptic_conj (h hA) g

variable {X : Type v} [MulAction G X]

-- A countable vertex set gives only countably many edge groups.
theorem edgeGroups_countable [Countable X] (A : SimpleGraph X) :
    (edgeStabilizers G A).Countable := by
  refine (Set.countable_range (fun p : X × X => stabilizer G p.1 ⊓ stabilizer G p.2)).mono ?_
  rintro _ ⟨x, y, -, rfl⟩; exact ⟨(x, y), rfl⟩

-- Each edge group fixes a vertex.
theorem edgeGroups_elliptic (A : SimpleGraph X) : edgeStabilizers G A ⊆ Elliptic G X := by
  rintro _ ⟨x, y, -, rfl⟩; exact ⟨x, inf_le_left⟩

-- The alternatives for an action on an individual piece.
def BasicAction (G : Type v) [Group G] (T : Type u) [MetricSpace T] [MulAction G T] : Prop :=
  (∃ t : T, ∀ g : G, g • t = t) ∨ Axial G T (Elliptic G T) ∨
    (Recurrent G T (Elliptic G T) ∧ ∀ A ∈ Elliptic G T, A.FG)

end MathlibExt.GroupTheory.Shortening.Internal
