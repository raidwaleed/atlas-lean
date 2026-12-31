/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CosetSwitch
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.NetTree

/-!
# The assembly step of a simplicial action
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Set Filter MulAction

namespace MathlibExt.GroupTheory.TreeAction.Internal

open Approx

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

-- Reduction of testable subgroups to elliptic subgroups for the action.
def Captures (A : Subgroup G) (X : Type*) [MulAction A X] : Prop :=
  ∀ E : Subgroup G, Testable E → E ≤ A → ∃ x : X, ∃ D : Subgroup G,
    D ≤ E ∧ D ≤ vertex A x ∧ ∃ S : Set G, S.Finite ∧ Subgroup.closure (S ∪ (D : Set G)) = E

namespace SectionOf

variable (s : SectionOf A X)

private theorem range_finite (hT : T.Connected) (hf : FiniteEdges A T) : (range s.r).Finite := by
  obtain ⟨o⟩ := hT.nonempty
  obtain ⟨F, hF, _, ho⟩ := hf
  refine ((hF.image (fun p => s.r p.1)).insert (s.r o)).subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨w⟩ := hT x o
  cases w with
  | nil => exact mem_insert _ _
  | cons hxy _ =>
    obtain ⟨p, hp, g, he, -⟩ := ho _ _ hxy
    exact mem_insert_of_mem _ ⟨p, hp, (s.invariant g p.1).symm.trans (congrArg s.r he)⟩

private theorem marks_finite (hT : T.Connected) (hf : FiniteEdges A T) : s.marks.Finite := by
  refine ((s.range_finite hT hf).image (vertex A)).subset ?_
  rintro _ ⟨x, rfl⟩; exact ⟨_, mem_range_self x, rfl⟩

private theorem reduces (hd : Detects G) (h : Captures A X) : Reduces A s.marks := by
  intro E he ha
  obtain ⟨x, D, hD, hx, S, hf, hs⟩ := h E he ha
  have hn : ¬ D.FG := by
    intro hfg
    rw [Subgroup.closure_union, Subgroup.closure_eq] at hs
    have ht : (Subgroup.closure S).FG := (Subgroup.fg_iff _).mpr ⟨S, rfl, hf⟩
    exact he.2.1 (hs ▸ ht.sup hfg)
  exact ⟨_, (s.ix x).property, (s.t x : G)⁻¹, A.inv_mem (s.t x).property, D,
    hd _ (fun a h₁ b h₂ => he.1 _ (hD h₁) _ (hD h₂)) hn, hD, s.conj_le x hx, S, hf, hs⟩

-- The representative vertex stabilizers give an assembly step.
theorem step (hd : Detects G) (hfg : RelativeFG A) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hf : FiniteEdges A T) (he : ∀ x y, T.Adj x y → RelativeFG (vertex A x ⊓ vertex A y))
    (hc : Captures A X) : Step A s.marks := by
  have ha := s.assembles hd hT hact hni hf he
  have hr := s.reduces hd hc
  have hb : ∀ B ∈ s.marks, B ≤ A := by
    rintro _ ⟨x, rfl⟩; exact vertex_le _ _
  exact ⟨s.marks_finite hT.connected hf, hb,
    fun B hB => generated_of_assembly hd hfg hr ha B hB (hb B hB), hr, ha⟩

end SectionOf

end MathlibExt.GroupTheory.TreeAction.Internal
