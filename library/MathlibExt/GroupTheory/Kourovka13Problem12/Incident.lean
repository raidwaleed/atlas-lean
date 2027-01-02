/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Elementary
public import MathlibExt.GroupTheory.InnerAutomorphisms

/-!
# Finite windows for the conjugates of finite subgroups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup

universe u

attribute [local instance] normalConj

/- Automorphisms modulo conjugations. -/
abbrev Outer (G : Type u) [Group G] := MulAut G ⧸ (MulAut.conj (G := G)).range

/- In a hyperbolic group, the image of every finite subgroup under every automorphism is conjugate
into one fixed finite set. -/
theorem finite_conjugacy_window {G : Type u} [Group G] (hG : Group.IsHyperbolic G) :
    ∃ S : Set G, S.Finite ∧ ∀ H : Subgroup G, Finite H → ∀ φ : MulAut G,
      ∃ p : G, ∀ x : H, p⁻¹ * (φ x.val * p) ∈ S := by
  obtain ⟨ι, hι, P, δ, hδ⟩ := hG
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  refine ⟨_, ball_finite P (2 * c + 1), ?_⟩
  intro H hH φ
  let K := H.map φ.toMonoidHom
  have : Finite K := ((Set.finite_coe_iff.mp hH).image φ).to_subtype
  obtain ⟨p, hp⟩ := finite_subgroup_conjugate P hδ hc K
  exact ⟨p, fun x => hp ⟨_, x.val, x.property, rfl⟩⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
