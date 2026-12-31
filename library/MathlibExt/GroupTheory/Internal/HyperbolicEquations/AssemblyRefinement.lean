/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.NetAlignment

/-!
# Refining one finite family at a time
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

variable {G : Type*} [Group G] {M H : Set (Subgroup G)} {A : Subgroup G}

-- A finite assembling family with relative generation and reduction data.
structure Step (A : Subgroup G) (M : Set (Subgroup G)) : Prop where
  finite : M.Finite
  sub : ∀ B ∈ M, B ≤ A
  generated : ∀ B ∈ M, RelativeFG B
  reduces : Reduces A M
  assembles : AssemblesAt A M

private theorem Step.testable (h : Step A M) (ht : Testable A) : ∃ B ∈ M, Testable B := by
  obtain ⟨C, hc, t, hta, E, he, hea, hec, S, hf, hs⟩ := h.reduces A ht le_rfl
  have hE : E ≤ C := by
    intro x hx
    have hh := hec (Subgroup.mem_map_of_mem (MulAut.conj t).toMonoidHom hx)
    change t * x * t⁻¹ ∈ C at hh
    rwa [(ht.1 t hta x (hea hx)).eq, mul_inv_cancel_right] at hh
  obtain ⟨x, hx, hi⟩ := he.2.2
  refine ⟨C, hc, fun a ha b hb => ht.1 _ (h.sub C hc ha) _ (h.sub C hc hb), ?_, x, hE hx, hi⟩
  intro hfg
  have heq : Subgroup.closure S ⊔ C = A := by
    rw [← hs, Subgroup.closure_union, Subgroup.closure_eq]
    exact le_antisymm (sup_le le_sup_left ((h.sub _ hc).trans hs.ge |>.trans (by
      rw [Subgroup.closure_union, Subgroup.closure_eq]))) (sup_le_sup_left hE _)
  exact ht.2.1 (heq ▸ (show (Subgroup.closure S ⊔ C).FG from
    ((Subgroup.fg_iff _).mpr ⟨S, rfl, hf⟩).sup hfg))

-- A step for the whole group gives the assembly property.
theorem Step.top (h : Step (⊤ : Subgroup G) M) : Assembles M := h.assembles

-- A relatively finitely generated subgroup is a step over itself.
theorem Step.singleton (h : RelativeFG A) : Step A {A} := by
  refine ⟨finite_singleton _, by simp, by simpa, ?_, ?_⟩
  · intro E he hE
    refine ⟨A, mem_singleton _, 1, A.one_mem, E, he, le_rfl, ?_, ∅, finite_empty, by simp⟩
    rintro _ ⟨x, hx, rfl⟩; simpa using hE hx
  · intro N a _
    refine ⟨a ⟨A, mem_singleton _⟩, ?_⟩
    rintro ⟨B, hb⟩
    have he : B = A := mem_singleton_iff.mp hb
    subst B; exact Eventually.of_forall fun _ _ _ => rfl

-- Assembly persists under substitution of compatible families at the marks.
theorem assembly_union (h : AssemblesAt A M) (R : M → Set (Subgroup G))
    (hr : ∀ A : M, Step A.val (R A)) : AssemblesAt A (⋃ A, R A) := by
  intro N a hc
  let j (A : M) (B : R A) : (↑(⋃ A, R A)) := ⟨B.val, mem_iUnion.mpr ⟨A, B.property⟩⟩
  choose b hb using fun A : M => (hr A).assembles N (fun B => a (j A B))
    (fun B C => hc (j A B) (j A C))
  have he (A : M) (B : (↑(⋃ A, R A))) : Compatible (b A) (a B) := by
    refine Compatible.enlarge (hr A).reduces (fun C hC => ?_)
    exact ⟨a (j A ⟨C, hC⟩), hc _ _, hb A ⟨C, hC⟩⟩
  have hb' (A B : M) : Compatible (b A) (b B) := by
    refine Compatible.enlarge (hr A).reduces (fun C hC => ?_)
    exact ⟨a (j A ⟨C, hC⟩), (he B _).symm, hb A ⟨C, hC⟩⟩
  obtain ⟨c, hcb⟩ := h N b hb'
  refine ⟨c, fun B => ?_⟩
  obtain ⟨A, ha⟩ := mem_iUnion.mp B.2
  filter_upwards [hcb A, hb A ⟨B.val, ha⟩] with i hi hi' x hx
  exact (hi x ((hr A).sub _ ha hx)).trans (hi' x hx)

-- Existence of steps over the family for relatively finitely generated groups.
def AdmitsSteps (H : Set (Subgroup G)) : Prop :=
  ∀ A : Subgroup G, RelativeFG A → ∃ M, Step A M ∧ Below M H

-- Refine a usable family using the available steps.
theorem AdmitsSteps.refine (h : AdmitsSteps H) (u : Usable M) :
    ∃ B, Usable B ∧ Below B M ∧ Below B H := by
  choose R hr hR using fun A : M => h A.val (u.2.2.1 A A.property)
  have : Finite M := u.1.to_subtype
  refine ⟨⋃ A, R A, ⟨finite_iUnion fun A => (hr A).finite,
      assembly_union (A := ⊤) u.2.1 R hr, ?_, ?_⟩,
    ?_, ?_⟩
  · intro C hc
    obtain ⟨A, ha⟩ := mem_iUnion.mp hc
    exact (hr A).generated C ha
  · intro hn
    obtain ⟨A, ha, ht⟩ := u.2.2.2 hn
    obtain ⟨B, hb, ht'⟩ := (hr ⟨A, ha⟩).testable ht
    exact ⟨B, mem_iUnion.mpr ⟨⟨A, ha⟩, hb⟩, ht'⟩
  · intro C hc
    obtain ⟨A, ha⟩ := mem_iUnion.mp hc
    exact ⟨_, subset_conjugates _ A.2, (hr A).sub C ha⟩
  · intro C hc
    obtain ⟨A, ha⟩ := mem_iUnion.mp hc
    exact hR A C ha

end MathlibExt.GroupTheory.Shortening.Internal
