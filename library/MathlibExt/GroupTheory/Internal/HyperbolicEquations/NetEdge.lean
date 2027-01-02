/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AssemblyRefinement

/-!
# Agreement of compatible lifts on relatively finitely generated subgroups
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Set Filter

namespace MathlibExt.GroupTheory.TreeAction.Internal

variable {G : Type*} [Group G] {N : Approx G} {A B E : Subgroup G} {g : G}

private theorem _root_.MathlibExt.GroupTheory.Shortening.Internal.RelativeFG.images
    (h : RelativeFG E) (p : G →* G) : RelativeFG (E.map p) := by
  obtain ⟨S, D, hs, hd, ha, he⟩ := h
  refine ⟨p '' S, (fun B => B.map p) '' D, hs.image _, hd.image _, ?_, ?_⟩
  · rintro _ ⟨C, hc, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (ha C hc x hx y hy).map p
  · rw [← he, Subgroup.map_sup, MonoidHom.map_closure]
    congr 1
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨A, ha, rfl⟩; exact Subgroup.map_mono (le_sSup ha)
    · rw [Subgroup.map_le_iff_le_comap]
      exact sSup_le fun A ha => Subgroup.map_le_iff_le_comap.mp (le_sSup ⟨A, ha, rfl⟩)

namespace Approx

variable {a : N.Lift A} {b : N.Lift B}

private theorem align_fg (a : N.Lift A) (b : N.Lift B) (hf : E.FG) (ha : E ≤ A)
    (hb : E.map (MulAut.conj g).toMonoidHom ≤ B) : Align a b g E := by
  obtain ⟨S, he, hs⟩ := (Subgroup.fg_iff _).mp hf
  apply align_of_generators he ha hb
  refine hs.eventually_all.mpr fun x hx => ?_
  have hm : x ∈ E := he ▸ Subgroup.subset_closure hx
  exact a.align_single b g x (ha hm) (hb (Subgroup.mem_map_of_mem _ hm))

-- Alignment on relatively finitely generated subgroups under detection.
theorem Compatible.relative (h : Compatible a b) (hd : Detects G) (hr : RelativeFG E)
    (ha : E ≤ A) (hb : E.map (MulAut.conj g).toMonoidHom ≤ B) : Align a b g E := by
  obtain ⟨S, D, hs, hf, hD, he⟩ := hr
  have ht : Subgroup.closure (S ∪ ⋃ C : D, (C.val : Set G)) = E := by
    rw [Subgroup.closure_union, ← Subgroup.iSup_eq_closure (fun C : D => C.val), ← sSup_eq_iSup']
    exact he
  have hS : S ⊆ E := by rw [← ht]; exact subset_union_left.trans Subgroup.subset_closure
  have h₁ : ∀ᶠ i in N.l, ∀ x ∈ S, b.val (g * x * g⁻¹) i = N.rep g i * a.val x i * (N.rep g i)⁻¹ :=
    hs.eventually_all.mpr fun x hx => a.align_single b g x (ha (hS hx))
      (hb (Subgroup.mem_map_of_mem _ (hS hx)))
  have h₂ : ∀ᶠ i in N.l, ∀ C ∈ D, ∀ x ∈ C,
      b.val (g * x * g⁻¹) i = N.rep g i * a.val x i * (N.rep g i)⁻¹ := by
    refine hf.eventually_all.mpr fun C hc => ?_
    have hce : C ≤ E := he ▸ le_sup_of_le_right (le_sSup hc)
    have hca := hce.trans ha
    have hcb := (Subgroup.map_mono hce).trans hb
    by_cases hfg : C.FG
    · exact align_fg a b hfg hca hcb
    · exact h g C (hd C (hD _ hc) hfg) hca hcb
  apply align_of_generators ht ha hb
  filter_upwards [h₁, h₂] with i hi hj x hx
  rcases hx with hx | hx
  · exact hi x hx
  · obtain ⟨C, hm⟩ := mem_iUnion.mp hx
    exact hj C C.property x hm

-- Compatible lifts agree on the specified edge subgroup after transport.
theorem Compatible.edge (h : Compatible a b) (hd : Detects G) (hr : RelativeFG E)
    {s t : G} (ha : E.map (MulAut.conj s⁻¹).toMonoidHom ≤ A)
    (hb : E.map (MulAut.conj t⁻¹).toMonoidHom ≤ B) :
    ∀ᶠ i in N.l, ∀ x ∈ E,
      N.rep s i * a.val (s⁻¹ * x * s) i * (N.rep s i)⁻¹ =
        N.rep t i * b.val (t⁻¹ * x * t) i * (N.rep t i)⁻¹ := by
  have hle : (E.map (MulAut.conj s⁻¹).toMonoidHom).map (MulAut.conj (t⁻¹ * s)).toMonoidHom ≤ B := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change t⁻¹ * s * (s⁻¹ * x * (s⁻¹)⁻¹) * (t⁻¹ * s)⁻¹ ∈ B
    rw [show t⁻¹ * s * (s⁻¹ * x * (s⁻¹)⁻¹) * (t⁻¹ * s)⁻¹ = t⁻¹ * x * (t⁻¹)⁻¹ by group]
    exact hb (Subgroup.mem_map_of_mem _ hx)
  filter_upwards [h.relative hd (hr.images _) ha hle, N.mul t⁻¹ s, N.inv t]
    with i hi hm ht x hx
  have hh := hi _ (Subgroup.mem_map_of_mem (MulAut.conj s⁻¹).toMonoidHom hx)
  change b.val (t⁻¹ * s * (s⁻¹ * x * (s⁻¹)⁻¹) * (t⁻¹ * s)⁻¹) i =
    N.rep (t⁻¹ * s) i * a.val (s⁻¹ * x * (s⁻¹)⁻¹) i * (N.rep (t⁻¹ * s) i)⁻¹ at hh
  rw [inv_inv, show t⁻¹ * s * (s⁻¹ * x * s) * (t⁻¹ * s)⁻¹ = t⁻¹ * x * t by group, hm, ht] at hh
  rw [hh]; group

end Approx

end MathlibExt.GroupTheory.TreeAction.Internal
