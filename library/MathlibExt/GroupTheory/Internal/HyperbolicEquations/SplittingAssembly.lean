/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.ProfileRestriction

/-!
# Assembly over a splitting with finite edge stabilizers
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

universe v

open Set MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type v} [Group G] [MulAction G X] {B : Subgroup G}

-- If `B` fixes a vertex, a profile for `H` is also one for the members of `H` that fix a vertex.
private theorem Profile.inter {H : Set (Subgroup G)} (h : Profile B H) {x : X}
    (hx : B ≤ stabilizer G x) :
    Profile B (H ∩ Elliptic G X) := by
  obtain ⟨⟨M, hm, hM, hc⟩, hr⟩ := h
  refine ⟨⟨M, hm, fun E he => ⟨hM he, x, (hm.sub E he).trans hx⟩,
    fun E he => hc E he.1⟩, fun A ha hf => ?_⟩
  obtain ⟨N, hn, hN⟩ := hr A ha hf
  exact ⟨N, hn, fun E he => ⟨hN he, x, (hn.sub E he).trans (ha.trans hx)⟩⟩

-- A capturing finite-edge splitting with terminal profiles gives marks for both levels.
theorem assembly_of_split [Group.FG G] (hd : Detects G) {T : Type*} [MulAction G T]
    {D : SimpleGraph X} (hs : IsFiniteEdgeSplitting G X D)
    (hp : ∀ x : X, Group.FG (stabilizer G x) ∧ IsTerminal (stabilizer G x))
    (hc : Captures (⊤ : Subgroup G) X)
    (hv : ∀ x : X, Profile (stabilizer G x) (Elliptic G T)) :
    ∃ M, Step (⊤ : Subgroup G) M ∧ AdmitsSteps M ∧ Pieces G M ∧ M ⊆ Elliptic G T := by
  let H := Elliptic G T ∩ Elliptic G X
  have h (x : X) : Profile (vertex (⊤ : Subgroup G) x) H := by
    rw [vertex_top]; exact (hv x).inter (x := x) le_rfl
  have he (x y : X) (hxy : D.Adj x y) (E : Subgroup G)
      (hle : E ≤ vertex (⊤ : Subgroup G) x ⊓ vertex (⊤ : Subgroup G) y) : RelativeFG E := by
    rw [vertex_top, vertex_top] at hle
    have hf := hs.2.2.2.2 (stabilizer G x ⊓ stabilizer G y) ⟨x, y, hxy, rfl⟩
    have hfin := (Set.finite_coe_iff.mp hf).subset (show (E : Set G) ⊆ _ from hle)
    exact RelativeFG.of_fg ((Subgroup.fg_iff _).mpr ⟨_, Subgroup.closure_eq E, hfin⟩)
  have hfix (E : Subgroup G) (hE : E ∈ H) (_ : E ≤ ⊤) : ∃ x : X, E ≤ vertex (⊤ : Subgroup G) x := by
    obtain ⟨x, hx⟩ := hE.2
    exact ⟨x, by rwa [vertex_top]⟩
  have ha : Profile (⊤ : Subgroup G) H :=
    profile_of_action hd hc (RelativeFG.of_fg (by infer_instance)) hs.2.1
      (fun g => hs.2.2.1 g) (fun g => hs.2.2.2.1 g) he
      (fun E hh g => ⟨elliptic_conj hh.1 g, elliptic_conj hh.2 g⟩) hfix
      (fun x _ => (h x).1) (fun x => (h x).2)
  obtain ⟨M, hm, hM, he⟩ := ha.admits
  exact ⟨M, hm, hM, ⟨X, inferInstance, D, hs, fun _ h => (he h).2, hp⟩, fun _ h => (he h).1⟩

end MathlibExt.GroupTheory.Shortening.Internal
