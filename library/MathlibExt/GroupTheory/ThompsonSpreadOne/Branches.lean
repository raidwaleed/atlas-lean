/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Dynamics
public import MathlibExt.GroupTheory.ThompsonSpreadOne.ConeRestrictions

/-!
# Branches available in a normalized generating pair

The partner sends `001` onto each child of `011` by a power. The other generator sends `001`
to `011` and `011` to `101`. These rules allow every suffix in `101`, both for transporting
local actions and for moving compact supports into prescribed subcones.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.Cantor Equiv

private def Linked (H : Subgroup (Perm Cantor)) (u v : List Bool) : Prop :=
  ∃ g ∈ H, Rule g u v

private theorem Linked.symm {H : Subgroup (Perm Cantor)} {u v : List Bool} (h : Linked H u v) :
    Linked H v u := by obtain ⟨g, hg, hr⟩ := h; exact ⟨g⁻¹, H.inv_mem hg, hr.inv⟩

private theorem Linked.trans {H : Subgroup (Perm Cantor)} {u v w : List Bool}
    (h₁ : Linked H u v) (h₂ : Linked H v w) : Linked H u w := by
  obtain ⟨f, hf, hr⟩ := h₁
  obtain ⟨g, hg, hs⟩ := h₂
  exact ⟨g*f, H.mul_mem hg hf, hr.comp hs⟩

private theorem Linked.append {H : Subgroup (Perm Cantor)} {u v : List Bool} (h : Linked H u v)
    (s : List Bool) : Linked H (u ++ s) (v ++ s) := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, hf, hr.append s⟩

private theorem suffixes {H : Subgroup (Perm Cantor)} {u : List Bool}
    (h : ∀ d : Bool, Linked H u (u ++ [d])) (s : List Bool) : Linked H u (u ++ s) := by
  induction s with
  | nil => exact ⟨1, H.one_mem, fun q => by simp⟩
  | cons d r ih =>
    simpa only [List.append_assoc, List.singleton_append] using ih.trans ((h d).append r)

private theorem link_third {H : Subgroup (Perm Cantor)} {x : Perm Cantor} (hx : x ∈ H)
    (hy : treeAction Partner.word ∈ H) (hu : Rule x Triple.first Triple.second)
    (hv : Rule x Triple.second Triple.third) (s : List Bool) :
    Linked H Triple.third (Triple.third ++ s) := by
  have xy : Linked H Triple.first Triple.second := ⟨x, hx, hu⟩
  have xz := xy.trans (show Linked H Triple.second Triple.third from ⟨x, hx, hv⟩)
  have step {u v} (h : (u, v) ∈ Partner.rules) : Linked H u v := ⟨_, hy, Partner.branch h⟩
  have left : Linked H Triple.first (Triple.second ++ [false]) :=
    (step (u := Triple.first) (v := Partner.bits "010") (by decide)).trans (step (by decide))
  have right : Linked H Triple.first (Triple.second ++ [true]) := left.trans (step (by decide))
  have hs := suffixes (u := Triple.first) (H := H) (fun d => by
    cases d
    · exact left.trans (xy.symm.append [false])
    · exact right.trans (xy.symm.append [true])) s
  exact (xz.symm.trans hs).trans (xz.append s)

/-- The normalized pair realizes both local generators and captures each middle region inside
any prescribed subcone of the third address. -/
theorem normalized_actions {H : Subgroup (Perm Cantor)} {x : Perm Cantor} (hx : x ∈ H)
    (hy : treeAction Partner.word ∈ H) (hu : Rule x Triple.first Triple.second)
    (hv : Rule x Triple.second Triple.third) : treeGroup ≤ coneRestrictions H Partner.j ∧
      ∀ (n : ℕ) (s : List Bool), ∃ f ∈ H, Set.MapsTo f (middle n) (cone (Triple.third ++ s)) := by
  have go := link_third hx hy hu hv
  constructor
  · obtain ⟨z, hz, hr⟩ := (go [false, true]).symm.trans (go [true, false])
    exact treeGroup_le_restrictions hy hz hr Partner.on_j Partner.on_k
  · intro n s
    obtain ⟨z, hz, hr⟩ := go s
    refine ⟨z * treeAction Partner.word ^ (5+n), H.mul_mem hz (H.pow_mem hy _), ?_⟩
    intro p hp
    obtain ⟨q, hq⟩ := Partner.capture_middle n hp
    rw [Perm.mul_apply, ← hq, hr]; exact ⟨q, rfl⟩

end ThompsonSpreadOne
