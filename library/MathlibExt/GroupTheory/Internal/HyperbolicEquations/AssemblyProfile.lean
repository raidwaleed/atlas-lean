/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.FiniteTreeCore

/-!
# Assembly relative to the elliptic subgroups of an action
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] {A : Subgroup G} {H M : Set (Subgroup G)}

-- A step into `H` that dominates every member of `H` contained in `A` up to conjugation.
def CompleteStep (A : Subgroup G) (H : Set (Subgroup G)) : Prop :=
  ∃ M, Step A M ∧ M ⊆ H ∧ ∀ E ∈ H, E ≤ A → ∃ C ∈ M, ∃ g : G,
    E ≤ C.map (MulAut.conj g).toMonoidHom

-- Relative generation allows a step over `H` on each subgroup of `A` to which it applies.
def Hereditary (A : Subgroup G) (H : Set (Subgroup G)) : Prop :=
  ∀ B : Subgroup G, B ≤ A → RelativeFG B → ∃ M, Step B M ∧ M ⊆ H

-- Full assembly on `A` and assembly on its relatively finitely generated subgroups.
def Profile (A : Subgroup G) (H : Set (Subgroup G)) : Prop :=
  CompleteStep A H ∧ Hereditary A H

-- At the whole group a profile gives a single finite family admitting refinements.
theorem Profile.admits (h : Profile (⊤ : Subgroup G) H) :
    ∃ M, Step ⊤ M ∧ AdmitsSteps M ∧ M ⊆ H := by
  obtain ⟨⟨M, hm, hM, hc⟩, hr⟩ := h
  refine ⟨M, hm, fun B hB => ?_, hM⟩
  obtain ⟨N, hn, hN⟩ := hr B le_top hB
  refine ⟨N, hn, fun E he => ?_⟩
  obtain ⟨C, hC, g, hg⟩ := hc E (hN he) le_top
  exact ⟨_, ⟨C, hC, g, rfl⟩, hg⟩

-- Conjugating both groups preserves an inclusion.
private theorem map_conj_le {E B : Subgroup G} (g : G) (h : E ≤ B) :
    E.map (MulAut.conj g).toMonoidHom ≤ B.map (MulAut.conj g).toMonoidHom := Subgroup.map_mono h

private theorem translate_le {E B : Subgroup G} {g : G}
    (h : E ≤ B.map (MulAut.conj g).toMonoidHom) : E.map (MulAut.conj g⁻¹).toMonoidHom ≤ B :=
  (map_conj_le g⁻¹ h).trans (conj_conj g B).le

private theorem translate_twice {E B : Subgroup G} {g t : G}
    (h : E.map (MulAut.conj g⁻¹).toMonoidHom ≤ B.map (MulAut.conj t).toMonoidHom) :
    E ≤ B.map (MulAut.conj (g * t)).toMonoidHom := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h (Subgroup.mem_map_of_mem _ hx)
  change t * y * t⁻¹ = g⁻¹ * x * (g⁻¹)⁻¹ at he
  refine ⟨y, hy, ?_⟩
  change g * t * y * (g * t)⁻¹ = x
  calc
    _ = g * (t * y * t⁻¹) * g⁻¹ := by group
    _ = _ := by rw [he]; group

-- A step lifts complete steps on its pieces when the relevant subgroups fix some piece.
private theorem Step.complete (h : Step A M)
    (hconj : ∀ E ∈ H, ∀ g : G, E.map (MulAut.conj g).toMonoidHom ∈ H)
    (hfix : ∀ E ∈ H, E ≤ A → ∃ B ∈ M, ∃ g : G, E ≤ B.map (MulAut.conj g).toMonoidHom)
    (hpieces : ∀ B ∈ M, CompleteStep B H) : CompleteStep A H := by
  choose R hr hR hc using fun B : M => hpieces B.val B.2
  refine ⟨_, h.comp R hr, iUnion_subset hR, fun E he hE => ?_⟩
  obtain ⟨B, hb, g, hle⟩ := hfix E he hE
  obtain ⟨C, hC, t, ht⟩ := hc ⟨B, hb⟩ _ (hconj E he g⁻¹) (translate_le hle)
  exact ⟨C, mem_iUnion.mpr ⟨⟨B, hb⟩, hC⟩, g * t, translate_twice ht⟩

-- Replace the marks of a step by subordinate steps over the target family.
theorem Step.over (h : Step A M) (hr : ∀ B ∈ M, ∃ C, Step B C ∧ C ⊆ H) :
    ∃ C, Step A C ∧ C ⊆ H := by
  choose R hR hb using fun B : M => hr B B.2
  exact ⟨_, h.comp R hR, iUnion_subset hb⟩

-- Assume `Detects G`. Let a relatively finitely generated subgroup `A` act without inversions on
-- a tree capturing its testable subgroups, with relatively finitely generated edge groups. Suppose
-- `H` is conjugation-invariant and every member of `H` lying in `A` fixes a vertex. If every
-- relatively finitely generated vertex group has a complete step over `H`, so does `A`.
theorem complete_of_action [MulAction A X] {T : SimpleGraph X} (hd : Detects G)
    (hc : Captures A X) (ha : RelativeFG A) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hedge : ∀ x y, T.Adj x y → RelativeFG (vertex A x ⊓ vertex A y))
    (hconj : ∀ E ∈ H, ∀ g : G, E.map (MulAut.conj g).toMonoidHom ∈ H)
    (hfix : ∀ E ∈ H, E ≤ A → ∃ x : X, E ≤ vertex A x)
    (hv : ∀ x : X, RelativeFG (vertex A x) → CompleteStep (vertex A x) H) : CompleteStep A H := by
  obtain ⟨M, hm, hM, hdom⟩ := step_of_action hd hc ha hT hact hni hedge
  refine hm.complete hconj ?_ ?_
  · intro E he hE
    obtain ⟨x, hx⟩ := hfix E he hE
    obtain ⟨C, hC, g, hg⟩ := hdom x
    exact ⟨C, hC, g, hx.trans hg⟩
  · intro B hb
    obtain ⟨x, rfl⟩ := hM B hb
    exact hv x (hm.generated _ hb)

end MathlibExt.GroupTheory.Shortening.Internal
