/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AssemblyProfile

/-!
# Restriction of the assembly step to subgroups
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open MulAction Set

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] {A B : Subgroup G} [MulAction A X]
  {H : Set (Subgroup G)} {T : SimpleGraph X}

private theorem vertex_at [MulAction B X] (h : B ≤ A)
    (hact : ∀ g : B, ∀ x : X, g • x = Subgroup.inclusion h g • x) (x : X) :
    vertex B x = B ⊓ vertex A x := by
  refine le_antisymm (le_inf (vertex_le _ _) ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (mem_vertex (g := Subgroup.inclusion h g)).mpr (by rw [← hact]; exact hg)
  · intro g hg
    let a : B := ⟨g, hg.1⟩
    refine (mem_vertex (g := a)).mpr ?_
    rw [hact]; exact (mem_vertex (g := Subgroup.inclusion h a)).mp hg.2

-- A capturing action restricts to a capturing action on any subgroup.
private theorem _root_.MathlibExt.GroupTheory.TreeAction.Internal.Captures.restrict
    [MulAction B X] (hc : Captures A X) (h : B ≤ A)
    (hact : ∀ g : B, ∀ x : X, g • x = Subgroup.inclusion h g • x) : Captures B X := by
  intro E he hE
  obtain ⟨x, D, hd, hx, hs⟩ := hc E he (hE.trans h)
  exact ⟨x, D, hd, (vertex_at h hact x).symm ▸ le_inf (hd.trans hE) hx, hs⟩

-- Hereditary assembly on vertex groups descends through a capturing tree action.
theorem hereditary_of_action (hd : Detects G) (hc : Captures A X) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hedge : ∀ x y, T.Adj x y → ∀ C ≤ vertex A x ⊓ vertex A y, RelativeFG C)
    (hv : ∀ x : X, Hereditary (vertex A x) H) : Hereditary A H := by
  intro B hB hb
  let p := Subgroup.inclusion hB
  let act : MulAction B X := MulAction.compHom X p
  have he (g : B) (x : X) : g • x = Subgroup.inclusion hB g • x := rfl
  have hl (x : X) : vertex B x ≤ vertex A x := by rw [vertex_at hB he]; exact inf_le_right
  obtain ⟨M, hm, hM, -⟩ := step_of_action hd (hc.restrict hB he) hb hT
    (fun g => hact (p g)) (fun g => hni (p g))
    (fun x y hxy => hedge x y hxy _ (inf_le_inf (hl x) (hl y)))
  refine hm.over ?_
  intro C hC
  obtain ⟨x, rfl⟩ := hM _ hC
  exact hv x _ (hl x) (hm.generated _ hC)

-- Profiles at vertices give a profile for the action when the marked groups fix vertices.
theorem profile_of_action (hd : Detects G) (hc : Captures A X) (ha : RelativeFG A) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hedge : ∀ x y, T.Adj x y → ∀ C ≤ vertex A x ⊓ vertex A y, RelativeFG C)
    (hconj : ∀ E ∈ H, ∀ g : G, E.map (MulAut.conj g).toMonoidHom ∈ H)
    (hfix : ∀ E ∈ H, E ≤ A → ∃ x : X, E ≤ vertex A x)
    (hv : ∀ x : X, RelativeFG (vertex A x) → CompleteStep (vertex A x) H)
    (hr : ∀ x : X, Hereditary (vertex A x) H) : Profile A H :=
  ⟨complete_of_action hd hc ha hT hact hni (fun x y h => hedge x y h _ le_rfl) hconj hfix hv,
    hereditary_of_action hd hc hT hact hni hedge hr⟩

end MathlibExt.GroupTheory.Shortening.Internal
