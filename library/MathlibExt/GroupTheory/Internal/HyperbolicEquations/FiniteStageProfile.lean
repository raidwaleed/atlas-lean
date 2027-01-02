/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LimitFiniteSubgroups
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SkeletonProfile
public import MathlibExt.GroupTheory.TreeAction.FiniteAccessibility

/-!
# Assembly on finitely generated subgroups before passing to relative generation
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

universe v

open Set MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G : Type v} [Group G] {H : Set (Subgroup G)}

-- The order bound on finite subgroups is inherited by all subgroups.
private theorem bounded_subgroup (h : HasBoundedFiniteSubgroups G)
    (A : Subgroup G) : HasBoundedFiniteSubgroups A := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun E he => ?_⟩
  let e := E.equivMapOfInjective A.subtype A.subtype_injective
  rw [Nat.card_congr e.toEquiv]
  exact hn _ (Finite.of_surjective _ e.surjective)

private theorem edges_generated {A : Subgroup G} {X : Type v} [MulAction A X]
    {D : SimpleGraph X} (hs : IsFiniteEdgeSplitting A X D) (x y : X) (hxy : D.Adj x y) :
    RelativeFG (vertex A x ⊓ vertex A y) := by
  let E := stabilizer A x ⊓ stabilizer A y
  have : Finite E := hs.2.2.2.2 _ ⟨x, y, hxy, rfl⟩
  rw [vertex, vertex, ← Subgroup.map_inf _ _ _ A.subtype_injective]
  have hf : (E.map A.subtype : Set G).Finite := (Set.finite_coe_iff.mp ‹Finite E›).image _
  exact RelativeFG.of_fg ((Subgroup.fg_iff _).mpr ⟨_, Subgroup.closure_eq _, hf⟩)

-- Complete steps for terminal finitely generated subgroups suffice for assembly on all
-- finitely generated subgroups, without finite presentation of all of them.
private theorem fg_steps (hd : Detects G) (hb : HasBoundedFiniteSubgroups G)
    (ht : ∀ A : Subgroup G, Group.FG A → IsTerminal A → CompleteStep A H) : FgSteps H := by
  intro A hA
  have := (Group.fg_iff_subgroup_fg _).mpr hA
  obtain ⟨X, act, D, hs, hp⟩ := finite_accessibility A (bounded_subgroup hb A)
  have hc : Captures A X := captures_subgroup hs.2.1 hs.2.2.1 hs.2.2.2.2
  obtain ⟨M, hm, hv, -⟩ := step_of_action hd hc (RelativeFG.of_fg hA) hs.2.1 hs.2.2.1
    hs.2.2.2.1 (edges_generated hs)
  refine hm.over ?_
  intro B hB
  obtain ⟨x, rfl⟩ := hv B hB
  let e := (stabilizer A x).equivMapOfInjective A.subtype A.subtype_injective
  have := (hp x).1
  have hfg : Group.FG (vertex A x) := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨N, hn, hN, -⟩ := ht _ hfg (terminal_of_equiv (hp x).2 e)
  exact ⟨N, hn, hN⟩

-- Two applications of the first-profile information supply full terminal profiles.
theorem terminal_profiles (hd : Detects G) (hb : HasBoundedFiniteSubgroups G)
    (ht : ∀ A : Subgroup G, Group.FG A → IsTerminal A → FirstProfile A H)
    (A : Subgroup G) [Group.FG A] (ha : IsTerminal A) : Profile A H := by
  have hp := ht A inferInstance ha
  exact ⟨hp.1, hp.2 (fg_steps hd hb (fun B hB h => (ht B hB h).1))⟩

end MathlibExt.GroupTheory.Shortening.Internal
